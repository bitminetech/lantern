import LanternProofs.ARM64.SeenAddBlock.Pre

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = wrapperPC e 76
  sp : s.sp = addr (frameBase e a)
  rest : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  kept : SavedWords e a s 2
  frame : FrameMemory e m s.mem
  result : s.mem.read64 (cell e a 96) = addr (found m a)
  seen : s.mem.read64 (cell e a 16) = addr a.seen
  root : s.mem.read64 (cell e a 24) = addr a.root
  payload : s.mem.read64 (cell e a 32) = addr (u64At m a.payload)
  slot : s.mem.read64 (cell e a 40) = addr (u64At m a.slot)
  tablePtr : s.mem.read64 (cell e a 104) = addr (table a)

theorem resume (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (p : Pre e m a l s) :
    ∃ t, Resume e m a t ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
        DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ body e a l s ++ ev) := by
  obtain ⟨t,w,ret,_,_,_,mem⟩ := invoke h v ent p.ready
  change t.mem = s.mem.write64 (cell e a 96) (addr (found m a)) at mem
  have same (j : Nat) (hj : j+8 ≤ 112) (sep : 96+8 ≤ j ∨ j+8 ≤ 96) :
      t.mem.read64 (cell e a j) = s.mem.read64 (cell e a j) := by
    rw [mem,savedOther v _ 96 j (by decide) hj sep]
  refine ⟨t,⟨w.alive,ret.1.1.trans p.lr,ret.1.2.1.trans p.ready.sp,?_,?_,?_,?_,
    (same 16 (by decide) (by decide)).trans p.packed.seen,
    (same 24 (by decide) (by decide)).trans p.packed.root,
    (same 32 (by decide) (by decide)).trans p.packed.payload,
    (same 40 (by decide) (by decide)).trans p.packed.slot,
    (same 104 (by decide) (by decide)).trans p.packed.tablePtr⟩,?_⟩
  · intro j lo hi
    refine Eq.trans ?_ (p.rest j lo hi)
    by_cases eq : j = 18
    · subst j;exact ret.1.2.2.2
    exact ret.1.2.2.1 j (by omega) (by omega)
  · intro k hk
    exact (same (8*k) (by omega) (by omega)).trans (p.kept k hk)
  · rw [mem];exact FrameMemory.push v p.ready.frame (k:=96) (by decide) _
  · rw [mem,savedSelf v _ 96 (by decide)]
  · intro f ev tail
    rw [List.append_assoc];exact p.lift _ _ (liftWalk h v w tail)

end Lantern.Proofs.ARM64.SeenAddBlock
