//------------------------------------------------------------------------------
// Control of the crossbar's fault injection, set by the negative tests.
//------------------------------------------------------------------------------
`timescale 1ns/1ps
interface axi4_ic_ctrl_if;
  int unsigned fault = 0;
endinterface
