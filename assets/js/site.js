(function () {
    "use strict";

    const header = document.querySelector("[data-site-header]");
    const toggle = document.querySelector(".nav-toggle");
    const navigation = document.querySelector(".primary-nav");

    function closeNavigation() {
        if (!toggle || !navigation) return;
        toggle.setAttribute("aria-expanded", "false");
        navigation.classList.remove("is-open");
        document.body.classList.remove("nav-open");
    }

    if (toggle && navigation) {
        toggle.addEventListener("click", function () {
            const willOpen = toggle.getAttribute("aria-expanded") !== "true";
            toggle.setAttribute("aria-expanded", String(willOpen));
            navigation.classList.toggle("is-open", willOpen);
            document.body.classList.toggle("nav-open", willOpen);
        });

        navigation.addEventListener("click", function (event) {
            if (event.target.closest("a")) closeNavigation();
        });

        document.addEventListener("keydown", function (event) {
            if (event.key === "Escape") {
                closeNavigation();
                toggle.focus();
            }
        });

        window.addEventListener("resize", function () {
            if (window.innerWidth > 780) closeNavigation();
        });
    }

    if (header) {
        const updateHeader = function () {
            header.classList.toggle("is-scrolled", window.scrollY > 16);
        };
        updateHeader();
        window.addEventListener("scroll", updateHeader, { passive: true });
    }

    document.querySelectorAll("pre code").forEach(function (code) {
        const pre = code.parentElement;
        if (!pre || pre.querySelector(".code-copy-btn")) return;

        const button = document.createElement("button");
        button.type = "button";
        button.className = "code-copy-btn";
        button.textContent = "Copy";
        button.setAttribute("aria-label", "Copy code to clipboard");

        button.addEventListener("click", function () {
            navigator.clipboard.writeText(code.textContent).then(function () {
                button.textContent = "Copied";
                window.setTimeout(function () {
                    button.textContent = "Copy";
                }, 1600);
            }).catch(function () {
                button.textContent = "Copy failed";
                window.setTimeout(function () {
                    button.textContent = "Copy";
                }, 1600);
            });
        });

        pre.appendChild(button);
    });
}());
