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
    if (y == 4) {
        return;
    }
    x = 4;
    x = 0;
}

int main(void)
{
    y = 4;
    enable();
    assert(x == 0);
}
