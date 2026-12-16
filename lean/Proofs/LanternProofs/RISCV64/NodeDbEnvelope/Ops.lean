import LanternProofs.RISCV64.NodeDbEnvelope.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbEnvelope

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

theorem beforeFirst (h : Ready e 12 u s)
    (x y : Nat) (hy : y < 2^64) (hx : x < 2^64) (val : s.reg 6 = addr x) (c : s.reg 7 = addr y)
    (j : Nat) (branchEq : j = if x < y then 84 else 16)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 12 :: tail) := by
  have take : s.pc + (72#13).signExtend 64 = pcAt e 84 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : ((s.reg 6).toNat < (s.reg 7).toNat) ↔ x < y := by
    rw [val,c]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] <;> rfl
  have cpu : cpuStep s (br 6 7 72 .BLTU) = {s with pc := pcAt e j} := by
    change (if decide ((s.reg 6).toNat < (s.reg 7).toNat) then {s with pc := s.pc + (72#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  have ev : Sail.BitVec.access (s.pc + (72#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [take,pcAt,pcNat h.code (by decide)]
    have := h.code.aligned
    omega
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode12 _ h.board)
    (retireBltu _ _ h.agree h.board 6 7 72 ev) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))

theorem pastEnd (h : Ready e 20 u s)
    (x y : Nat) (hy : y < 2^64) (hx : x < 2^64) (val : s.reg 6 = addr x) (c : s.reg 28 = addr y)
    (j : Nat) (branchEq : j = if y ≤ x then 84 else 24)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 20 :: tail) := by
  have take : s.pc + (64#13).signExtend 64 = pcAt e 84 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : ((s.reg 28).toNat ≤ (s.reg 6).toNat) ↔ y ≤ x := by
    rw [val,c]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] <;> rfl
  have cpu : cpuStep s (br 6 28 64 .BGEU) = {s with pc := pcAt e j} := by
    change (if decide ((s.reg 28).toNat ≤ (s.reg 6).toNat) then {s with pc := s.pc + (64#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode20 _ h.board)
    (retireBgeu _ _ h.agree h.board 6 28 64 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))



theorem emptyWord (h : Ready e 52 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 5 = addr x)
    (j : Nat) (branchEq : j = if x = 0 then 84 else 56)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 52 :: tail) := by
  have take : s.pc + (32#13).signExtend 64 = pcAt e 84 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : (s.reg 5 = s.reg 0) ↔ x = 0 := by
    rw [val,show s.reg 0 = 0 from rfl,← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 5 0 32 .BEQ) = {s with pc := pcAt e j} := by
    change (if decide (s.reg 5 = s.reg 0) then {s with pc := s.pc + (32#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode52 _ h.board)
    (NodeStreamList.retireBeq _ _ h.agree h.board 5 0 32 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))




end Lantern.Proofs.RISCV64.NodeDbEnvelope
