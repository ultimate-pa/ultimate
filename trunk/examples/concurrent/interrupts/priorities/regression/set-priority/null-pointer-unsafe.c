//#Unsafe
void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_A = 1, IRQ_B = 2 };

bool m_allocated = false;
int *ptr = NULL;

//@ interrupt masking enable IRQ_A;
void enable_a(void);

//@ interrupt masking enable IRQ_B;
void enable_b(void);

//@ interrupt service routine IRQ_A;
void handler_a(void)
{
    if (!m_allocated) {
    m_allocated = true;
    ptr = malloc(sizeof(int));
    }
}

//@ interrupt service routine IRQ_B;
void handler_b(void)
{
    if (m_allocated) {
      assert(ptr);
      ptr = 42;
}
}

int main(void)
{
    __ULTIMATE_set_priority(IRQ_A, 1);
    __ULTIMATE_set_priority(IRQ_B, 2);
    enable_a();
    enable_b();
    while (true) { }
    enable_a();
}
