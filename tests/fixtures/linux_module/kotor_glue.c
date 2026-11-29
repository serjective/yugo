#include "yugo/environment.h"
#include <linux/bug.h>
#include <linux/init.h>
#include <linux/log2.h>
#include <linux/module.h>
#include <linux/slab.h>

long kotor_module_value(long index);
long kotor_init_count(void);
long kotor_mmio_value(void);
struct kotor_ops {
    long (*value)(long);
    const void* owner;
    long count;
};
extern const struct kotor_ops kotor_ops;
struct __attribute__((packed)) kotor_header {
    u8 mode;
    u32 length;
    u16 flags;
};
extern const struct kotor_header kotor_header;
u32 kotor_irq_next(u32 irq, u8 mode);
long kotor_bare_text(u8* buffer, long capacity);

// kmalloc aligns power-of-two sizes to themselves. Round up requests whose
// alignment exceeds the minimum to obtain that alignment.
static atomic_t kotor_live = ATOMIC_INIT(0);
void* kotor_kmalloc(size_t size, size_t alignment, gfp_t flags) {
    void* block;
    if (alignment > PAGE_SIZE) {
        return NULL;
    }
    if (alignment > ARCH_KMALLOC_MINALIGN) {
        size = roundup_pow_of_two(max(size, alignment));
    }
    block = kmalloc(size, flags);
    if (block) {
        atomic_inc(&kotor_live);
    }
    return block;
}
void kotor_kfree(void* block) {
    atomic_dec(&kotor_live);
    kfree(block);
}
gfp_t kotor_gfp_kernel(void) {
    return GFP_KERNEL;
}

void yugo_env_trap(const struct yugo_trap_site* site, uint64_t a, uint64_t b) {
    pr_emerg("yugo trap %u at %s:%u:%u: %s\n", site->kind, site->file, site->line, site->column,
             site->message);
    BUG();
}

static int __init kotor_init(void) {
    pr_info("kotor value=%ld\n", kotor_module_value(1));
    pr_info("kotor table=%ld owner=%d init=%ld\n", kotor_ops.value(1),
            kotor_ops.owner == THIS_MODULE, kotor_init_count());
    pr_info("kotor mmio=%ld\n", kotor_mmio_value());
    pr_info("kotor header size=%zu mode=%u length=%u flags=%u irq=%u\n",
            sizeof(struct kotor_header), kotor_header.mode, kotor_header.length, kotor_header.flags,
            kotor_irq_next(64, 3));
    {
        char text[32] = {0};
        long count = kotor_bare_text((u8*)text, sizeof(text) - 1);
        pr_info("kotor bare=%ld text=%s live=%d\n", count, text, atomic_read(&kotor_live));
    }
    return 0;
}

static void __exit kotor_exit(void) {
    pr_info("kotor unloaded\n");
}

module_init(kotor_init);
module_exit(kotor_exit);
MODULE_LICENSE("GPL");
MODULE_DESCRIPTION("Yugo kernel object load test");
