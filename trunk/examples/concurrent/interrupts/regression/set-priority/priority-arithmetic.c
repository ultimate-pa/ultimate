//#Safe
void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, BASE_PRIORITY = 5 };

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
}

int main(void)
{
    __ULTIMATE_set_priority(IRQ_A, BASE_PRIORITY + 2 * (-7 / 3));
    enable_a();
}
