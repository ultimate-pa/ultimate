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
    x = 10;
}

int main(void)
{
    enable();
    disable();
    x = 0;
    assert(x == 0);
}
