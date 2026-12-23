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
    if (y == 3) {
        return;
    }
    x = 3;
    x = 0;
}

int main(void)
{
    y = 3;
    enable();
    assert(x == 0);
}
