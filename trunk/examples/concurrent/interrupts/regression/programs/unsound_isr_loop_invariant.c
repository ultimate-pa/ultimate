//#Unsafe
#include <assert.h>
int x;
//@ interrupt masking enable A;
void enable(void);
//@ interrupt service routine A;
void irq(void)
{
    int i = 0;
    //@ loop invariant i >= 0;
    while (i < 2) {
        i++;
    }
    x = 1;
}
int main(void)
{
    enable();
    assert(x == 0);
}
