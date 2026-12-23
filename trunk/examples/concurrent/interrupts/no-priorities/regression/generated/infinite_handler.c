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
    x = 1;
    while (1) {
    }
}

int main(void)
{
    enable();
    assert(x == 0);
}
