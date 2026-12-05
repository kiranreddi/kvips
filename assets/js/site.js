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


    const docBody = document.querySelector("[data-doc-body]");

    if (docBody) {
        docBody.querySelectorAll("table").forEach(function (table) {
            if (table.parentElement.classList.contains("table-scroll")) return;
            const wrap = document.createElement("div");
            wrap.className = "table-scroll";
            table.parentNode.insertBefore(wrap, table);
            wrap.appendChild(table);
        });
    }

    const navDisclosure = document.querySelector("[data-doc-nav]");
    if (navDisclosure) {
        const narrow = window.matchMedia("(max-width: 900px)");
        const syncNav = function () { navDisclosure.open = !narrow.matches; };
        syncNav();
        narrow.addEventListener("change", syncNav);
    }

    const toc = document.querySelector("[data-doc-toc]");
    if (toc && docBody) {
        const headings = Array.prototype.filter.call(docBody.querySelectorAll("h2[id]"), function (h) {
            return !h.closest(".doc-pager");
        });
        if (headings.length >= 3) {
            const list = toc.querySelector("ol");
            const links = new Map();
            headings.forEach(function (heading) {
                const item = document.createElement("li");
                const link = document.createElement("a");
                link.href = "#" + heading.id;
                link.textContent = heading.textContent;
                item.appendChild(link);
                list.appendChild(item);
                links.set(heading, link);
            });
            toc.hidden = false;

            if ("IntersectionObserver" in window) {
                let current = null;
                const observer = new IntersectionObserver(function (entries) {
                    entries.forEach(function (entry) {
                        if (entry.isIntersecting) current = entry.target;
                    });
                    links.forEach(function (link, heading) {
                        link.classList.toggle("is-active", heading === current);
                    });
                }, { rootMargin: "-90px 0px -70% 0px" });
                headings.forEach(function (heading) { observer.observe(heading); });
            }
        }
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
