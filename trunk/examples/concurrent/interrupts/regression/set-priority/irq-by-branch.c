//#Safe
void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, IRQ_B = 2 };

int __VERIFIER_nondet_int(void);

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
}

//@ interrupt masking enable IRQ_B;
void enable_b(void);

//@ interrupt service routine IRQ_B;
void handler_b(void)
{
}

int main(void)
{
    if (__VERIFIER_nondet_int()) {
        __ULTIMATE_set_priority(2, 3);
    } else {
        __ULTIMATE_set_priority(1, 3);
    }
    enable_a();
    enable_b();
}
