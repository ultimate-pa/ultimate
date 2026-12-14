//#Safe
#include <assert.h>

void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, IRQ_B = 2 };

int changed;

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
    __ULTIMATE_set_priority(1, 3);
    changed = 1;
}

int main(void)
{
    enable_a();
    assert(changed == 0 || changed == 1);
}
