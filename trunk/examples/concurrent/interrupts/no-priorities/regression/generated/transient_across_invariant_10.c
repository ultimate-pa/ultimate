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
    int i = 0;
    //@ loop invariant i >= 0;
    while (i < 10) {
        ++i;
    }
    x = 0;
}

int main(void)
{
    enable();
    assert(x == 0);
}
