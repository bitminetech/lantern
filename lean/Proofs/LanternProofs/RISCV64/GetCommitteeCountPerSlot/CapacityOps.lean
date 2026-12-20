import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Calculate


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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev shortPC (e : Setup) := if e.pr = .mainnet then 454 else 448

theorem needEq (m : Lantern.Reference.Memory) (a : Args) :
    required m a = 1048576+24+total m a*8 := by unfold required total;rfl

theorem needBound (he : Entry m a) : (addr (required m a)).toNat = required m a := by
  have := countLt he
  rw [needEq,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem roomBound (he : Entry m a) : (addr a.room).toNat = a.room :=
  Nat.mod_eq_of_lt (he.size ▸ GetRandaoMix.u64At_lt m a.scratch)

theorem needScale (m : Lantern.Reference.Memory) (a : Args) :
    addr (total m a) * 8 + 24 + 1048576 = addr (required m a) := by
  rw [needEq]
  rw [show 1048576+24+total m a*8 = total m a*8+24+1048576 by omega,
    addr,addr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl

theorem needShift (m : Lantern.Reference.Memory) (a : Args) :
    (addr (total m a) <<< (3 : Nat)) + 24 + 1048576 = addr (required m a) := by
  rw [prod8,Nat.mul_comm 8,addr,BitVec.ofNat_mul]
  exact needScale m a


open ForkDataRoot (Put)
open lantern_can_builder_cover_bid (retireExpandedGpr retireGpr)
abbrev pc34 (e : Setup) := if e.pr = .mainnet then 34 else 34
abbrev pc38 (e : Setup) := if e.pr = .mainnet then 38 else 36
abbrev pc42 (e : Setup) := if e.pr = .mainnet then 42 else 40
abbrev pc44 (e : Setup) := if e.pr = .mainnet then 44 else 42
abbrev pc48 (e : Setup) := if e.pr = .mainnet then 48 else 46
abbrev pc68 (e : Setup) := if e.pr = .mainnet then 68 else 66
abbrev pc72 (e : Setup) := if e.pr = .mainnet then 72 else 70
theorem exec34 (ha : Admitted e m a) (h : Ready e (pc34 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc38 e) v t ∧ Segment e u s v t [quiet e (pc34 e)] ∧
      Put s t 17 (addr (if e.pr = .mainnet then 524288 else 4096)) := by
  have dec := decode34 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show pc38 e = pc34 e + 4 by unfold pc38 pc34;rw [hp];rfl]
    refine write32 ha h (by unfold pc34;rw [hp];decide) (by unfold pc34;rw [hp];decide) (i34 .mainnet)
      (by unfold pc34;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc34;rw [hp];exact dec) (retireGpr u s h.agree h.board 4 (i34 .mainnet) 17 _ (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show pc38 e = pc34 e + 2 by unfold pc38 pc34;rw [hp];rfl]
    refine write16 ha h (by unfold pc34;rw [hp];decide) (by unfold pc34;rw [hp];decide) (by unfold pc34;rw [hp];decide) (i34 .minimal)
      (by unfold pc34;rw [hp];simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pc34;rw [hp];exact dec) (retireExpandedGpr u s h.agree h.board 2 (i34 .minimal) (high 17 1) 17 _ rfl (run_UTYPE_LUI ..)) rfl 17 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec38 (ha : Admitted e m a) (h : Ready e (pc38 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc42 e) v t ∧ Segment e u s v t [quiet e (pc38 e)] ∧
      Put s t 17 (s.reg 17 + 304) := by
  have dec := decode38 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc42 e = pc38 e + 4 by unfold pc42 pc38;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc38;cases e.pr <;> decide) (by unfold pc38;cases e.pr <;> decide) i38
    (by unfold pc38;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_validator_room.retireAddi u s h.agree h.board 17 17 304) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

theorem exec42 (ha : Admitted e m a) (h : Ready e (pc42 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc44 e) v t ∧ Segment e u s v t [quiet e (pc42 e)] ∧
      Put s t 17 (s.reg 17 + s.reg 9) := by
  have dec := decode42 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc44 e = pc42 e + 2 by unfold pc44 pc42;cases e.pr <;> rfl]
  refine write16 ha h (by unfold pc42;cases e.pr <;> decide) (by unfold pc42;cases e.pr <;> decide) (by unfold pc42;cases e.pr <;> decide) i42
    (by unfold pc42;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireCAdd u s h.agree h.board 17 9) rfl 17 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

abbrev pc54 (e : Setup) := if e.pr = .mainnet then 54 else 52
abbrev pc58 (e : Setup) := if e.pr = .mainnet then 58 else 56
theorem exec54 (ha : Admitted e m a) (h : Ready e (pc54 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pc58 e) v t ∧ Segment e u s v t [quiet e (pc54 e)] ∧
      Put s t 5 (s.reg 5 * s.reg 6) := by
  have dec := decode54 e.pr (deltas e.layout e.pr) u h.board
  rw [show pc58 e = pc54 e + 4 by unfold pc58 pc54;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc54;cases e.pr <;> decide) (by unfold pc54;cases e.pr <;> decide) i54
    (by unfold pc54;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (lantern_seen_size.retireMultiply u s h.agree h.board 5 5 6 mulOp) rfl 5 (by decide) _ (by
      change cpuPut (cpuAdvance s 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s.reg 5) (s.reg 6) .Low) = _
      rw [BuilderPaymentQuorum.mult_signed_low];apply congrArg (cpuPut (cpuAdvance s 4) 5)
      apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)


theorem exec58 (ha : Admitted e m a) (h : Ready e (pc58 e) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (beforeCopy e 24) v t ∧ Segment e u s v t [quiet e (pc58 e)] ∧
      Put s t 6 1048576 := by
  have dec := decode58 e.pr (deltas e.layout e.pr) u h.board
  rw [show beforeCopy e 24 = pc58 e+4 by unfold beforeCopy pc58;cases e.pr <;> rfl]
  refine write32 ha h (by unfold pc58;cases e.pr <;> decide) (by unfold pc58;cases e.pr <;> decide) i58
    (by unfold pc58;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec (retireGpr u s h.agree h.board 4 i58 6 _ (run_UTYPE_LUI ..)) rfl 6 (by decide) _ rfl
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

private theorem access0 {x : Addr} (h : x.toNat % 2 = 0) :
    Sail.BitVec.access x 0 = 0#1 := by
  have hb : x[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat,Nat.testBit_zero];simp [h]
  exact congrArg BitVec.ofBool hb

attribute [local irreducible] required
set_option maxHeartbeats 1800000
theorem branchShort (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pc68 e) u s) (sp : s.reg 2 = addr (frame e))
    (n : s.reg 6 = addr a.room) (l : s.reg 5 = addr (required m a)) :
    ∃ v t, Ready e (if a.room < required m a then shortPC e else pc72 e) v t ∧
      Segment e u s v t [quiet e (pc68 e)] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  let d : BitVec 13 := if e.pr = .mainnet then 386 else 382
  have even : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold pc68;cases e.pr <;> decide)]
    have := h.code.aligned
    have a1 : pc68 e % 2 = 0 := by unfold pc68;cases e.pr <;> decide
    omega
  have even' : (s.pc + d.signExtend 64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have : (d.signExtend 64).toNat % 2 = 0 := by unfold d;cases e.pr <;> decide
    omega
  have op : i68 e.pr = br 6 5 d .BLTU := by unfold d;cases e.pr <;> rfl
  have rt : Retired u s 4 (i68 e.pr) := by
    rw [op]
    obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 6 5 d (access0 even')
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s (br 6 5 d .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 6 5 d .BLTU) := by
      change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc+d.signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 6).toNat < (s.reg 5).toNat then s.pc+d.signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if a.room < required m a then shortPC e else pc72 e)}
  have cpu : cpuStep s (i68 e.pr) = t := by
    rw [op]
    change (if decide ((s.reg 6).toNat < (s.reg 5).toNat) then {s with pc := s.pc+d.signExtend 64} else cpuAdvance s 4) = _
    simp only [n,l,roomBound he,needBound he,decide_eq_true_eq]
    by_cases yes : a.room < required m a
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc]
      unfold pc68 shortPC d;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte]
      rw [show pc72 e = pc68 e + 4 by unfold pc72 pc68;cases e.pr <;> rfl]
      exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,b,w⟩ := execute32 ha h (by unfold pc68;cases e.pr <;> decide)
    (by unfold pc68;cases e.pr <;> decide) _ (by unfold pc68;cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (decode68 _ _ _ h.board) rt (by rw [op];rfl) cpu h.code (quiet e (pc68 e))
    (by rw [op];exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨b,rfl⟩,w,rfl,fun _ => rfl⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
