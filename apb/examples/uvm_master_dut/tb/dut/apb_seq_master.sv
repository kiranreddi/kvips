//------------------------------------------------------------------------------
// apb_seq_master: a small synthesizable APB4 requester used as the DUT in the
// master-DUT example, where the KVIPS slave agent answers it.
//
// After `start`, it writes `count` words from `base` (data = pattern(i)), then
// reads them back and compares.  Reads that return PSLVERR are not compared.
// When `hold_psel` is set it keeps PSEL high between back-to-back transfers
// (SETUP follows the completing ACCESS directly); otherwise the bus goes IDLE
// for a cycle between transfers.
//
// Results: `done` pulses high and stays high until the next `start`;
// `err_cnt` counts PSLVERR responses (both directions), `mismatch_cnt` counts
// read data that did not match what was written.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module apb_seq_master #(
  parameter int ADDR_W = 16,
  parameter int DATA_W = 32,
  parameter logic [DATA_W-1:0] SEED = 32'h5A5A_0000
) (
  input  logic              PCLK,
  input  logic              PRESETn,

  // control
  input  logic              start,
  input  logic [ADDR_W-1:0] base,
  input  logic [7:0]        count,
  input  logic              hold_psel,
  output logic              busy,
  output logic              done,
  output logic [15:0]       err_cnt,
  output logic [15:0]       mismatch_cnt,

  // APB requester
  output logic [ADDR_W-1:0] PADDR,
  output logic              PSEL,
  output logic              PENABLE,
  output logic              PWRITE,
  output logic [DATA_W-1:0] PWDATA,
  output logic [DATA_W/8-1:0] PSTRB,
  output logic [2:0]        PPROT,
  input  logic [DATA_W-1:0] PRDATA,
  input  logic              PREADY,
  input  logic              PSLVERR
);

  typedef enum logic [1:0] {S_IDLE, S_SETUP, S_ACCESS, S_GAP} state_e;

  state_e      state;
  logic        phase_rd;   // 0: write pass, 1: read pass
  logic [7:0]  idx;

  function automatic logic [DATA_W-1:0] pattern(input logic [7:0] i);
    return SEED ^ {{(DATA_W-16){1'b0}}, i, ~i} ^ (DATA_W'(i) << 20);
  endfunction

  function automatic logic [ADDR_W-1:0] addr_of(input logic [7:0] i);
    return base + ADDR_W'({i, 2'b00});
  endfunction

  wire last = (idx == count - 8'd1);

  assign PENABLE = (state == S_ACCESS);
  assign PSEL    = (state == S_SETUP) || (state == S_ACCESS);
  assign PADDR   = addr_of(idx);
  assign PWRITE  = !phase_rd;
  assign PWDATA  = phase_rd ? '0 : pattern(idx);
  assign PSTRB   = phase_rd ? '0 : '1;
  assign PPROT   = 3'b000;
  assign busy    = (state != S_IDLE);

  always_ff @(posedge PCLK or negedge PRESETn) begin
    if (!PRESETn) begin
      state        <= S_IDLE;
      phase_rd     <= 1'b0;
      idx          <= '0;
      done         <= 1'b0;
      err_cnt      <= '0;
      mismatch_cnt <= '0;
    end else begin
      case (state)
        S_IDLE: begin
          if (start && (count != 0)) begin
            state        <= S_SETUP;
            phase_rd     <= 1'b0;
            idx          <= '0;
            done         <= 1'b0;
            err_cnt      <= '0;
            mismatch_cnt <= '0;
          end
        end
        S_SETUP: state <= S_ACCESS;
        S_ACCESS: begin
          if (PREADY) begin
            if (PSLVERR) err_cnt <= err_cnt + 16'd1;
            else if (phase_rd && (PRDATA != pattern(idx))) mismatch_cnt <= mismatch_cnt + 16'd1;
            if (last && phase_rd) begin
              state <= S_IDLE;
              done  <= 1'b1;
            end else begin
              if (last) begin
                phase_rd <= 1'b1;
                idx      <= '0;
              end else begin
                idx <= idx + 8'd1;
              end
              // Hold PSEL: the next SETUP starts on this edge.  Otherwise one
              // IDLE cycle first.
              state <= hold_psel ? S_SETUP : S_GAP;
            end
          end
        end
        default: state <= S_SETUP;   // S_GAP: one IDLE cycle
      endcase
    end
  end

endmodule
