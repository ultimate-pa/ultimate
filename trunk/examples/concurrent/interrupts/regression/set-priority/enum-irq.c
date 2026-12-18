//#Safe
#include <assert.h>

typedef enum {
    IRQ_A = 47,
    IRQ_B = -6,
    IRQ_C = 0
} irq_t;

void __ULTIMATE_set_priority(irq_t irq, int priority);

void enable_a(void);
void enable_b(void);
void enable_c(void);

int seen;

int main(void)
{
    __ULTIMATE_set_priority(IRQ_B, 3);

    __ULTIMATE_set_priority(IRQ_C, 5);

    enable_a();
    enable_b();
    enable_c();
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
    __ULTIMATE_set_priority(-3 * 2, 4);
    seen = 1;
}

//@ interrupt service routine IRQ_B;
void handler_b(void)
{
    seen = 2;
}

//@ interrupt masking enable IRQ_C;
void enable_c(void)
{
}

//@ interrupt service routine IRQ_C;
void handler_c(void)
{
}
