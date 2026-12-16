import LanternProofs.RISCV64.AppLineIp4.Trace

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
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

theorem finalOctet (h : Ready e 36 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 28 = addr x) (c : s.reg 12 = addr 4)
    (j : Nat) (branchEq : j = if x = 4 then 44 else 40)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 36 :: tail) := by
  have take : s.pc + (8#13).signExtend 64 = pcAt e 44 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : (s.reg 28 = s.reg 12) ↔ x = 4 := by
    rw [val,c,← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 28 12 8 .BEQ) = {s with pc := pcAt e j} := by
    change (if decide (s.reg 28 = s.reg 12) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode36 _ h.board)
    (NodeStreamList.retireBeq _ _ h.agree h.board 28 12 8 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))

theorem moreDigits (h : Ready e 72 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 5 = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 44 else 76)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 72 :: tail) := by
  have take : s.pc + (8164#13).signExtend 64 = pcAt e 44 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : (s.reg 5 ≠ s.reg 0) ↔ x ≠ 0 := by
    rw [val,show s.reg 0 = 0 from rfl,ne_eq,← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 5 0 8164 .BNE) = {s with pc := pcAt e j} := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (8164#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode72 _ h.board)
    (retireBne _ _ h.agree h.board 5 0 8164 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))

theorem full (h : Ready e 76 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 7 = addr x) (c : s.reg 13 = addr 512)
    (j : Nat) (branchEq : j = if 512 ≤ x then 104 else 80)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 76 :: tail) := by
  have take : s.pc + (28#13).signExtend 64 = pcAt e 104 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : ((s.reg 13).toNat ≤ (s.reg 7).toNat) ↔ 512 ≤ x := by
    rw [val,c]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 7 13 28 .BGEU) = {s with pc := pcAt e j} := by
    change (if decide ((s.reg 13).toNat ≤ (s.reg 7).toNat) then {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode76 _ h.board)
    (retireBgeu _ _ h.agree h.board 7 13 28 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))

theorem moreBytes (h : Ready e 96 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 29 = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 76 else 100)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 96 :: tail) := by
  have take : s.pc + (8172#13).signExtend 64 = pcAt e 76 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : (s.reg 29 ≠ s.reg 0) ↔ x ≠ 0 := by
    rw [val,show s.reg 0 = 0 from rfl,ne_eq,← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 29 0 8172 .BNE) = {s with pc := pcAt e j} := by
    change (if decide (s.reg 29 ≠ s.reg 0) then {s with pc := s.pc + (8172#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode96 _ h.board)
    (retireBne _ _ h.agree h.board 29 0 8172 (by decide) (h.even (by decide) (by decide))) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))

theorem nextOctet (h : Ready e 100 u s)
    (x : Nat) (hx : x < 2^64) (val : s.reg 28 = addr x) (c : s.reg 12 = addr 4)
    (j : Nat) (branchEq : j = if x < 4 then 20 else 104)
    (tail : Trail) (next : ∀ w t, Ready e j w t → t.mem = s.mem →
      (∀ r, t.reg r = s.reg r) → Play e m a w t tail) :
    Play e m a u s (quiet e 100 :: tail) := by
  have take : s.pc + (8112#13).signExtend 64 = pcAt e 20 := by
    rw [h.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
  have test : ((s.reg 28).toNat < (s.reg 12).toNat) ↔ x < 4 := by
    rw [val,c]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have cpu : cpuStep s (br 28 12 8112 .BLTU) = {s with pc := pcAt e j} := by
    change (if decide ((s.reg 28).toNat < (s.reg 12).toNat) then {s with pc := s.pc + (8112#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test,take,branchEq]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  have ev : Sail.BitVec.access (s.pc + (8112#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [take,pcAt,pcNat h.code (by decide)]
    have := h.code.aligned
    omega
  obtain ⟨w,f,H⟩ := branch h (by decide) (by decide) _ (by decide) (decode100 _ h.board)
    (retireBltu _ _ h.agree h.board 28 12 8112 ev) rfl j cpu rfl
  exact f.pre (next _ _ H rfl (fun _ => rfl))


end Lantern.Proofs.RISCV64.AppLineIp4
