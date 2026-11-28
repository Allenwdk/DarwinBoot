// SPDX-License-Identifier: BSD-2-Clause-Patent
#include <AsmMacroLib.h>

ASM_FUNC(DarwinCurrentEl)
  mrs x0, CurrentEL
  ret

// x0=PA, x1=size: write back and drop the data cache lines of a mapped range.
ASM_FUNC(DarwinFlush)
  cbz x1, 2f
  add x1, x0, x1
  mrs x2, ctr_el0
  ubfx x2, x2, #16, #4
  mov x3, #4
  lsl x2, x3, x2
  sub x3, x2, #1
  bic x0, x0, x3
1:
  dc civac, x0
  add x0, x0, x2
  cmp x0, x1
  b.lo 1b
  dsb sy
2:
  ret

// x0=boot_args PA, x1=entry PA, x2=owned PA, x3=owned size, x4=frame buffer
// PA (0 for none), x5=its size in bytes. EL1 only.
ASM_FUNC(DarwinEnter)
  msr daifset, #15
  // Paint a 24x24 green square (BGRA 0xFF00FF00) in the bottom-right corner
  // (slot 0 of 3: x=width-120, y=height-48; 12px gap, 24px edge margin)
  // before cache maintenance, MMU shutdown and the branch to the kernel.
  cbz x4, 2f
  ldr x9, [x0, #0x38]
  cbz x9, 2f
  ldr x10, [x0, #0x40]
  ldr x11, [x0, #0x48]
  subs x10, x10, #120
  b.lo 2f
  subs x11, x11, #48
  b.lo 2f
  madd x11, x11, x9, x4
  add x11, x11, x10, lsl #2
  mov w12, #0xFF00
  movk w12, #0xFF00, lsl #16
  mov x10, #24
3:
  mov x13, #96
4:
  subs x13, x13, #4
  str w12, [x11, x13]
  b.ne 4b
  add x11, x11, x9
  subs x10, x10, #1
  b.ne 3b
  dsb sy
2:
  add x5, x2, x3
  mrs x6, ctr_el0
  ubfx x6, x6, #16, #4
  mov x7, #4
  lsl x6, x7, x6
  sub x7, x6, #1
  bic x4, x2, x7
  dsb sy
1:
  dc civac, x4
  add x4, x4, x6
  cmp x4, x5
  b.lo 1b
  dsb sy
  ic iallu
  dsb sy
  isb
  mrs x4, sctlr_el1
  bic x4, x4, #1
  bic x4, x4, #4
  bic x4, x4, #0x1000
  msr sctlr_el1, x4
  isb
  tlbi vmalle1
  dsb sy
  isb
  br x1
