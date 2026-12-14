//#Safe
void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, IRQ_B = 2 };

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
}

int main(void)
{
    __ULTIMATE_set_priority(1, 3);
    __ULTIMATE_set_priority(1, 1);
    enable_a();
}
