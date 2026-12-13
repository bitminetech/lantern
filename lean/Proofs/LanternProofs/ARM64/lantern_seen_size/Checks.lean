import LanternProofs.ARM64.lantern_seen_size.Suffix

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem pcOfBranch {e : Env} {a : Args} {path : List Nat} {off : Nat}
    (p : Point e a off path) (d : Nat) :
    p.state.pc + addr d = e.base + addr (off + d) := by
  rw [p.atPC, BitVec.add_assoc, addrAdd]

def checkZero {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (reg d : Nat) (take : Bool) (hb : (value p.state reg != 0) = take)
    (hi : instrs[i.val]! = cbnz reg (addr d))
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    Point e a (if take then 4 * i.val + d else 4 * i.val + 4) (path ++ [4 * i.val]) := by
  let out := p.state.setPC (if take then p.state.pc + addr d else p.state.pc + 4)
  refine p.next ha (out := out) (neutralFrame rfl rfl rfl (value_setPC _ _) rfl) ?_ ?_ ?_ ?_ ?_
  · cases take
    · exact p.pcAfter
    · exact pcOfBranch p d
  · rw [hi]; rfl
  · rw [hi]; rfl
  · rw [hi]
    exact zeroBranch _ _ reg (addr d) take hb
  · rw [hi]
    exact eventPure p _ rfl rfl hp

theorem state_zero {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (reg d : Nat) (take : Bool) (hb : (value p.state reg != 0) = take)
    (hi : instrs[i.val]! = cbnz reg (addr d))
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    (checkZero ha p reg d take hb hi hp).state =
      p.state.setPC (if take then p.state.pc + addr d else p.state.pc + 4) := rfl

def checkCarry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (d : Nat) (take : Bool) (hb : p.state.pstate.c = take)
    (hi : instrs[i.val]! = .bCond .CS (addr d))
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    Point e a (if take then 4 * i.val + d else 4 * i.val + 4) (path ++ [4 * i.val]) := by
  let out := p.state.setPC (if take then p.state.pc + addr d else p.state.pc + 4)
  refine p.next ha (out := out) (neutralFrame rfl rfl rfl (value_setPC _ _) rfl) ?_ ?_ ?_ ?_ ?_
  · cases take
    · exact p.pcAfter
    · exact pcOfBranch p d
  · rw [hi]; rfl
  · rw [hi]; rfl
  · rw [hi]
    exact condBranch _ _ (addr d) take hb
  · rw [hi]
    exact eventPure p _ rfl rfl hp

theorem state_carry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (d : Nat) (take : Bool) (hb : p.state.pstate.c = take)
    (hi : instrs[i.val]! = .bCond .CS (addr d))
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    (checkCarry ha p d take hb hi hp).state =
      p.state.setPC (if take then p.state.pc + addr d else p.state.pc + 4) := rfl

def addState (p : State) (reg shift : Nat) : State :=
  let term := value p reg <<< shift
  let sum := value p 6 + term
  ((put p 6 sum).setPState (AddWithCarry64 (value p 6) term false).2).advancePC

def checkedAdd {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path) (reg shift : Nat)
    (hs : shift < 64) (hi : instrs[i.val]! = adds 6 6 reg shift)
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) := by
  have hf : Frame p.state (addState p.state reg shift) := by
    refine ⟨rfl, rfl, rfl, fun j hj hk => ?_, rfl⟩
    simp only [addState, value_advancePC, value_setPState]
    exact value_put_ne _ _ _ (by decide) (by omega) (by omega) _
  refine p.next ha (out := addState p.state reg shift) hf p.pcAfter ?_ ?_ ?_ ?_
  · rw [hi]; rfl
  · rw [hi]; rfl
  · rw [hi]; exact addsStep _ _ 6 6 reg shift hs
  · rw [hi]; exact eventPure p _ rfl rfl hp

theorem state_add {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path) (reg shift : Nat)
    (hs : shift < 64) (hi : instrs[i.val]! = adds 6 6 reg shift)
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140) :
    (checkedAdd ha p reg shift hs hi hp).state = addState p.state reg shift := rfl

end Lantern.Proofs.ARM64.lantern_seen_size
