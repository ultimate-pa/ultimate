//#Safe
#include <assert.h>

int x, y;

//@ interrupt masking enable IRQ;
void enable(void);

//@ interrupt masking disable IRQ;
void disable(void);

//@ interrupt masking enable OTHER;
void enable_other(void);

//@ interrupt service routine OTHER;
void other(void)
{
    if (x != 0) {
        y = 1;
    }
}

//@ interrupt service routine IRQ;
void handler(void)
{
    x = 10;
    x = 0;
}

int main(void)
{
    enable();
    enable_other();
    assert(y == 0);
}
