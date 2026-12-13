"""Generate deterministic, annotated C IDPs and their reachability oracles."""
from pathlib import Path
from textwrap import indent

HERE = Path(__file__).resolve().parent
HEAD = """#include <assert.h>

int x, y;

//@ interrupt masking enable IRQ;
void enable(void);

//@ interrupt masking disable IRQ;
void disable(void);
"""
SECOND_IRQ = """
//@ interrupt masking enable OTHER;
void enable_other(void);

//@ interrupt service routine OTHER;
void other(void)
{
    if (x != 0) {
        y = 1;
    }
}
"""


def write_case(name, body, main, safe, *, extra=""):
    verdict = "Safe" if safe else "Unsafe"
    source = (
        f"//#{verdict}\n{HEAD}{extra}\n//@ interrupt service routine IRQ;\n"
        f"void handler(void)\n{{\n{indent(body, '    ')}\n}}\n\n"
        f"int main(void)\n{{\n{indent(main, '    ')}\n}}\n"
    )
    (HERE / f"{name}.c").write_text(source, encoding="utf-8")


def generate():
    for n in range(1, 11):
        cases = [
            ("disabled", f"x = {n};", "assert(x == 0);", True),
            ("enabled", f"x = {n};", "enable();\nassert(x == 0);", False),
            ("transient_write", f"x = {n};\nx = 0;", "enable();\nassert(x == 0);", True),
            ("loop_invariant", f"int i = 0;\n//@ loop invariant i >= 0;\nwhile (i < {n}) {{ ++i; }}",
             "enable();\nassert(x == 0);", True),
            ("write_after_invariant",
             f"int i = 0;\n//@ loop invariant i >= 0;\nwhile (i < {n}) {{ ++i; }}\nx = i;",
             "enable();\nassert(x == 0);", False),
            ("transient_across_invariant",
             f"x = {n};\nint i = 0;\n//@ loop invariant i >= 0;\nwhile (i < {n}) {{ ++i; }}\nx = 0;",
             "enable();\nassert(x == 0);", True),
            ("early_return", f"if (y == {n}) {{ return; }}\nx = {n};\nx = 0;",
             f"y = {n};\nenable();\nassert(x == 0);", True),
            ("handler_assertion", f"assert(y != {n});", f"y = {n};\nenable();\nx = y;", False),
            ("goto_join", f"if (y == {n}) {{ goto out; }}\nx = {n};\nout:\nx = 0;",
             "enable();\nassert(x == 0);", True),
            ("mask_then_reset", f"x = {n};", "enable();\ndisable();\nx = 0;\nassert(x == 0);", True),
        ]
        for category, body, main, safe in cases:
            write_case(f"{category}_{n:02}", body, main, safe)
        write_case(f"two_isr_transient_{n:02}", f"x = {n};\nx = 0;",
                   "enable();\nenable_other();\nassert(y == 0);", True, extra=SECOND_IRQ)
        write_case(f"two_isr_persistent_{n:02}", f"x = {n};",
                   "enable();\nenable_other();\nassert(y == 0);", False, extra=SECOND_IRQ)

    write_case("empty_handler", "", "enable();\nassert(x == 0);", True)
    write_case("return_only", "return;", "enable();\nassert(x == 0);", True)
    write_case("infinite_handler", "x = 1;\nwhile (1) {}", "enable();\nassert(x == 0);", True)
    write_case("terminal_handler_error", "assert(0);", "enable();\nx = 0;", False)
    write_case("inlined_helper", "set_x();\nx = 0;", "enable();\nassert(x == 0);", True,
               extra="\nstatic void set_x(void) { x = 1; }\n")


if __name__ == "__main__":
    generate()
