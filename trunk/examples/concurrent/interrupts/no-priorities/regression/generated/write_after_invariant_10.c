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
    int i = 0;
    //@ loop invariant i >= 0;
    while (i < 10) {
        ++i;
    }
    x = i;
}

int main(void)
{
    enable();
    assert(x == 0);
}
