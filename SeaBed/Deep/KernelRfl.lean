-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lean.Elab.Tactic

/-!
# `kernel_rfl`: an equation proved by the kernel's definitional equality

`kernel_rfl` closes a goal `a = b` with `Eq.refl a` without asking the
elaborator whether `a` and `b` are definitionally equal: the kernel
checks it when the declaration is added, and rejects the declaration if
they are not. The elaborator's check unfolds definitions lazily, with
heuristics meant for small terms; on the denotation of a program
(`SeaBed.Deep.Prog.denote`, a structural recursion over literal lists and
arrays of ops) it runs for minutes where the kernel takes well under a
second. Nothing is trusted beyond the kernel: a wrong equation is an
error at the declaration.
-/

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a`, checked by the kernel only. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← whnfR (← g.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []
