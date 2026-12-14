//#Safe
#include <assert.h>

void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, IRQ_B = 2 };

int configured;

void configure(void)
{
    __ULTIMATE_set_priority(1, 3);
    configured = 1;
}

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
}

int main(void)
{
    configure();
    assert(configured == 1);
    enable_a();
}
