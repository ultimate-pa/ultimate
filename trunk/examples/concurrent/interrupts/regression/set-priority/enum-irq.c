//#Safe
#include <assert.h>

typedef enum {
    IRQ_A = 47,
    IRQ_B = -6
} irq_t;

void __ULTIMATE_set_priority(irq_t irq, int priority);
int __VERIFIER_nondet_int(void);

void enable_a(void);
void enable_b(void);

int seen;

int main(void)
{
    __ULTIMATE_set_priority(IRQ_B, 3);

    irq_t irq = __VERIFIER_nondet_int() ? IRQ_A : IRQ_B;
    __ULTIMATE_set_priority(irq, 5);

    enable_a();
    enable_b();
    assert(seen == 0 || seen == 1 || seen == 2);
}

//@ interrupt masking enable IRQ_A;
void enable_a(void)
{
}

//@ interrupt masking enable IRQ_B;
void enable_b(void)
{
}

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
    seen = 1;
}

//@ interrupt service routine IRQ_B;
void handler_b(void)
{
    seen = 2;
}
