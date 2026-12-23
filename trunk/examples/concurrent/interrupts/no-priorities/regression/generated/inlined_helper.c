//#Safe
#include <assert.h>

int x, y;

//@ interrupt masking enable IRQ;
void enable(void);

//@ interrupt masking disable IRQ;
void disable(void);

static void set_x(void)
{
    x = 1;
}

//@ interrupt service routine IRQ;
void handler(void)
{
    set_x();
    x = 0;
}

int main(void)
{
    enable();
    assert(x == 0);
}
