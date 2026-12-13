//#Safe
#include <assert.h>

int x, y;

//@ interrupt masking enable IRQ;
void enable(void);

//@ interrupt masking disable IRQ;
void disable(void);

//@ interrupt service routine IRQ;
void handler(void)
{
    if (y == 10) {
        goto out;
    }
    x = 10;
out:
    x = 0;
}

int main(void)
{
    enable();
    assert(x == 0);
}
