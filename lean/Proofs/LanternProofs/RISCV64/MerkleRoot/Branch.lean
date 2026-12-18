import LanternProofs.RISCV64.MerkleRoot.Decode3
import LanternProofs.RISCV64.MerkleRoot.Decode6
import LanternProofs.RISCV64.MerkleRoot.Read

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem beq (h : Ready e i u s) (d : Reg) (imm : BitVec 13)
    (hi : (imm.signExtend 64).toNat % 2 = 0) (hp : s.pc.toNat % 2 = 0) :
    Retired u s (br d 0 imm .BEQ) := by
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBeq u s h.agree h.board d 0 imm hi hp
  refine ⟨v,w,b,?_,sys⟩
  have eq : effect s (br d 0 imm .BEQ) =
      lantern_validator_room.cpuStep s (lantern_validator_room.branch d 0 imm .BEQ) := by
    change (if decide (s.reg d = s.reg 0) then {s with pc := s.pc + imm.signExtend 64} else cpuAdvance s 4) =
      {s with pc := if s.reg d = s.reg 0 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc}
    by_cases he : s.reg d = s.reg 0 <;> simp only [decide_eq_true_eq,he,ite_true,ite_false,cpuAdvance]
  rw [eq];exact ag

theorem test96 (h : Ready e 96 u s)
    (flag : (s.reg 18 ≠ 0 ∧ i = 100) ∨ (s.reg 18 = 0 ∧ i = 120)) :
    ∃ v t, Ready e i v t ∧ Segment e u s v t [quiet e 96] ∧ t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have rt : Retired u s (br 18 0 24 .BEQ) := beq h
    18 24 (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr i}
  have cpu : effect s (br 18 0 24 .BEQ) = t := by
    change (if decide (s.reg 18 = s.reg 0) then {s with pc := s.pc + (24#13).signExtend 64} else cpuAdvance s 4) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [show s.reg 0 = 0 from rfl,ite_eq_right (by simpa only [decide_eq_true_eq] using hx)]
      exact congrArg (fun p => {s with pc := p}) (StateCopySize.advanceAt h.pc 4)
    · rw [hx,show s.reg 0 = 0 from rfl,ite_eq_left (by decide),h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode96 _ h.board) rt rfl cpu
    h.code (quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  rcases flag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.sp

theorem test220 (h : Ready e 220 u s)
    (flag : (s.reg 18 ≠ 0 ∧ i = 224) ∨ (s.reg 18 = 0 ∧ i = 244)) :
    ∃ v t, Ready e i v t ∧ Segment e u s v t [quiet e 220] ∧ t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have rt : Retired u s (br 18 0 24 .BEQ) := beq h
    18 24 (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr i}
  have cpu : effect s (br 18 0 24 .BEQ) = t := by
    change (if decide (s.reg 18 = s.reg 0) then {s with pc := s.pc + (24#13).signExtend 64} else cpuAdvance s 4) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [show s.reg 0 = 0 from rfl,ite_eq_right (by simpa only [decide_eq_true_eq] using hx)]
      exact congrArg (fun p => {s with pc := p}) (StateCopySize.advanceAt h.pc 4)
    · rw [hx,show s.reg 0 = 0 from rfl,ite_eq_left (by decide),h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode220 _ h.board) rt rfl cpu
    h.code (quiet e 220) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  rcases flag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.sp

theorem test108 (h : Ready e 108 u s)
    (flag : (s.reg 7 ≠ 0 ∧ i = 112) ∨ (s.reg 7 = 0 ∧ i = 120)) :
    ∃ v t, Ready e i v t ∧ Segment e u s v t [quiet e 108] ∧ t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have rt : Retired u s (br 7 0 12 .BEQ) := beq h
    7 12 (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr i}
  have cpu : effect s (br 7 0 12 .BEQ) = t := by
    change (if decide (s.reg 7 = s.reg 0) then {s with pc := s.pc + (12#13).signExtend 64} else cpuAdvance s 4) = _
    rcases flag with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · rw [show s.reg 0 = 0 from rfl,ite_eq_right (by simpa only [decide_eq_true_eq] using hx)]
      exact congrArg (fun p => {s with pc := p}) (StateCopySize.advanceAt h.pc 4)
    · rw [hx,show s.reg 0 = 0 from rfl,ite_eq_left (by decide),h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode108 _ h.board) rt rfl cpu
    h.code (quiet e 108) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  rcases flag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.sp

abbrev Keep (d : Reg) := Guard d ∨ d = 9 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22
def Same (s t : CPU) := ∀ d, Keep d → t.reg d = s.reg d

theorem Same.put {d : Reg} {x : Addr} (h : Same s t) (z : ForkDataRoot.Put t r d x)
    (ne : ¬Keep d) : Same s r :=
  fun j hj => (z.other j (by intro eq;subst j;contradiction)).trans (h j hj)
theorem Same.regs (h : Same s t) (z : ∀ j, r.reg j = t.reg j) : Same s r :=
  fun j hj => (z j).trans (h j hj)

theorem flagZero (x : Nat) : addr x &&& 1#64 = 0 ↔ x%2 = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat]
  change (x % 2^64) &&& 1 = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 1)]
  omega

end Lantern.Proofs.RISCV64.MerkleRoot
