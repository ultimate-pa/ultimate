//#Unsafe

#include <assert.h>

void __ULTIMATE_set_priority(int irq, int priority);

enum { IRQ_1 = 1, IRQ_2 = 2, IRQ_3 = 3 };
int x1, x2, x3;

//@ interrupt masking enable \all;
void enable_all_interrupts(void);

/*
 * A higher priority handler can overwrite a lower priority handler's shared
 * variable while that handler is suspended. When the lower priority handler
 * resumes, its assertion can fail.
 */

//@ interrupt service routine IRQ_1;
void handle_priority_1_interrupt(void)
{
    x1 = 1;
    x2 = 9;
    x3 = 9;
    assert(x1 == 1);
}

//@ interrupt service routine IRQ_2;
void handle_priority_2_interrupt(void)
{
    x2 = 2;
    x1 = 2; // If IRQ_2 preempts IRQ_1 after x1 = 1, IRQ_1 can fail its assertion.
    x3 = 9;
    assert(x2 == 2);
}

//@ interrupt service routine IRQ_3;
void handle_priority_3_interrupt(void)
{
    x3 = 3;
    x2 = 3; // If IRQ_3 preempts IRQ_2 after x2 = 2, IRQ_2 can fail its assertion.
    assert(x3 == 3);
}

int main(void)
{
    // Assign distinct priorities before enabling interrupts.
    __ULTIMATE_set_priority(IRQ_1, 1);
    __ULTIMATE_set_priority(IRQ_2, 2);
    __ULTIMATE_set_priority(IRQ_3, 3);
    enable_all_interrupts();

    // Main can overwrite any shared variable while no handler is active.
    for (int step = 0; step <= 1000; ++step) {
        x1 = 9;
        x2 = 9;
        x3 = 9;
    }

    return 0;
}
