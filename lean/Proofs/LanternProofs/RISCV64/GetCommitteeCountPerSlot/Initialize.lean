import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Header


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset

open ForkDataRoot (Put)

theorem exec334 (ha : Admitted e m a) (h : Ready e (pc334 e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem) (input : Input a m p n) (ptr : s.reg 17 = addr p) :
    ∃ v t, Ready e (pc338 e) v t ∧ Segment e u s v t [rwEvent e (pc334 e) false p 8] ∧
      Put s t 15 (addr n) := by
  have same := input.agree (space ha) before
  rw [← same,show pc338 e = pc334 e + 4 by unfold pc338 pc334;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc334;cases e.pr <;> decide) (by unfold pc334;cases e.pr <;> decide)
    15 (by decide) 17 0 (by unfold pc334;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode334 _ _ _ h.board) p input.fit input.align (fun _ hq => ha.entry.readPerm _ (input.readable _ hq))
    (by rw [ptr];exact BitVec.add_zero _)

theorem exec356 (ha : Admitted e m a) (h : Ready e (pc356 e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem) (input : Input a m p n) (ptr : s.reg 17 = addr p) :
    ∃ v t, Ready e (pc360 e) v t ∧ Segment e u s v t [rwEvent e (pc356 e) false p 8] ∧
      Put s t 14 (addr n) := by
  have same := input.agree (space ha) before
  rw [← same,show pc360 e = pc356 e + 4 by unfold pc360 pc356;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc356;cases e.pr <;> decide) (by unfold pc356;cases e.pr <;> decide)
    14 (by decide) 17 0 (by unfold pc356;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode356 _ _ _ h.board) p input.fit input.align (fun _ hq => ha.entry.readPerm _ (input.readable _ hq))
    (by rw [ptr];exact BitVec.add_zero _)

theorem exec362 (ha : Admitted e m a) (h : Ready e (pc362 e) u s) (sp : s.reg 2 = addr (frame e))
    (before : Before (stack e.env) m s.mem) (input : Input a m p n) (ptr : s.reg 18 = addr p) :
    ∃ v t, Ready e (pc366 e) v t ∧ Segment e u s v t [rwEvent e (pc362 e) false p 8] ∧
      Put s t 13 (addr n) := by
  have same := input.agree (space ha) before
  rw [← same,show pc366 e = pc362 e + 4 by unfold pc366 pc362;cases e.pr <;> rfl]
  exact load8 ha h sp (by unfold pc362;cases e.pr <;> decide) (by unfold pc362;cases e.pr <;> decide)
    13 (by decide) 18 0 (by unfold pc362;cases e.pr <;>
      (simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]))
    (decode362 _ _ _ h.board) p input.fit input.align (fun _ hq => ha.entry.readPerm _ (input.readable _ hq))
    (by rw [ptr];exact BitVec.add_zero _)

private theorem access0 {x : Addr} (h : x.toNat % 2 = 0) :
    Sail.BitVec.access x 0 = 0#1 := by
  have hb : x[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat,Nat.testBit_zero];simp [h]
  exact congrArg BitVec.ofBool hb

theorem branchLow (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pc342 e) u s) (sp : s.reg 2 = addr (frame e))
    (n : s.reg 15 = addr (total m a)) (l : s.reg 6 = addr (low e.pr)) :
    ∃ v t, Ready e (if total m a < low a.preset then finalPos e 12 else pc346 e) v t ∧
      Segment e u s v t [quiet e (pc342 e)] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  let d : BitVec 13 := if e.pr = .mainnet then 80 else 76
  have even : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pc342;cases e.pr <;> decide)]
    have := h.code.aligned
    have a1 : pc342 e % 2 = 0 := by unfold pc342;cases e.pr <;> decide
    omega
  have even' : (s.pc + d.signExtend 64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have : (d.signExtend 64).toNat % 2 = 0 := by unfold d;cases e.pr <;> decide
    omega
  have op : i342 e.pr = br 15 6 d .BLTU := by unfold d;cases e.pr <;> rfl
  have rt : Retired u s 4 (i342 e.pr) := by
    rw [op]
    obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 15 6 d (access0 even')
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s (br 15 6 d .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 6 d .BLTU) := by
      change (if decide ((s.reg 15).toNat < (s.reg 6).toNat) then {s with pc := s.pc+d.signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 15).toNat < (s.reg 6).toNat then s.pc+d.signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if total m a < low a.preset then finalPos e 12 else pc346 e)}
  have cpu : cpuStep s (i342 e.pr) = t := by
    rw [op]
    change (if decide ((s.reg 15).toNat < (s.reg 6).toNat) then {s with pc := s.pc+d.signExtend 64} else cpuAdvance s 4) = _
    simp only [n,l,inputCount he,Lantern.Reference.GetCommitteeCountPerSlot.lowNat,decide_eq_true_eq,ha.preset]
    by_cases yes : total m a < low a.preset
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc]
      unfold pc342 finalPos d;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      rw [show pc346 e = pc342 e + 4 by unfold pc346 pc342;cases e.pr <;> rfl]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,b,w⟩ := execute32 ha h (by unfold pc342;cases e.pr <;> decide)
    (by unfold pc342;cases e.pr <;> decide) _ (by unfold pc342;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (decode342 _ _ _ h.board) rt (by rw [op];rfl) cpu h.code (quiet e (pc342 e))
    (by rw [op];exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨b,rfl⟩,w,rfl,fun _ => rfl⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
