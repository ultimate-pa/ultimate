//#Unsafe
#include <assert.h>

int x, y;

//@ interrupt masking enable IRQ;
void enable(void);

//@ interrupt masking disable IRQ;
void disable(void);

//@ interrupt service routine IRQ;
void handler(void)
{
    assert(y != 5);
}

int main(void)
{
    y = 5;
    enable();
    x = y;
}
