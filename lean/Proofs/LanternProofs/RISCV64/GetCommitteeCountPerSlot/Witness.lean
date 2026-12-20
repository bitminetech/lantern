import LanternProofs.RISCV64.BalanceChurn.Sample
import LanternProofs.GetCommitteeCountPerSlot.Sample
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Machine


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


set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private def loc : Layout := ⟨0x82000000,128,256,384,576,896,1536 + 1344⟩

private theorem ordered : Ordered loc .minimal := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | decide | unfold Fits;decide
private theorem targets : Targets loc .minimal := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide

private def nvByte (i : Nat) : BitVec 8 :=
  if i < 60 then Lantern.RISCV64.lantern_get_randao_mix.rawByte .minimal (i-0) else
  if i < 188 then (Lantern.RISCV64.lantern_sha256_short.patchedCallerBytes (seedLayout loc).shortSpan)[(i-128)]! else
  if i < 372 then (Lantern.RISCV64.lantern_get_seed.linkedSeedBytes (seedLayout loc) .minimal)[(i-256)]! else
  if i < 556 then lantern_committee_key.linkedByte .minimal (i-384) else
  if i < 848 then Lantern.Proofs.RISCV64.CommitteeFind.linkedByte (i-576) else
  if i < 1372 then linkedByte .minimal (deltas loc .minimal) (i-896) else
  if i < 2880 then Crypto.RISCV64.image[(i-1536)]!.toBitVec else

  0

private def cells : BalanceChurn.Image :=
  BalanceChurn.blank
    |>.byte 0x81003002 16
    |>.byte 0x81003000 24
    |>.byte 0x81001129 32
    |>.byte 0x81000001 32
    |>.place 0x82000000 2880 nvByte

private theorem valid : Entry cells.data sample := by
  apply sampleEntry
  intro p lo hi
  simp only [cells,BalanceChurn.Image.place,ite_eq_right (show ¬(0x82000000 ≤ p.toNat ∧
    p.toNat < 0x82000000+2880) by omega),BalanceChurn.Image.byte,BalanceChurn.blank,sampleData,
    beq_iff_eq]
  by_cases h0 : p = 0x81000001
  · subst p;decide
  by_cases h1 : p = 0x81001129
  · subst p;decide
  by_cases h2 : p = 0x81003000
  · subst p;decide
  by_cases h3 : p = 0x81003002
  · subst p;decide
  have aux (n : Nat) (h : p ≠ BitVec.ofNat 64 n) : n ≠ p.toNat :=
    fun he => h (by rw [he];simp)
  simp only [ite_eq_right (aux _ h0),ite_eq_right (aux _ h1),ite_eq_right (aux _ h2),ite_eq_right (aux _ h3),h0,h1,h2,h3,↓reduceIte]
  rfl

private def cpu : CPU :=
  { pc := loc.entry
    regs := fun r =>
      if r = 1#5 then 0x84000000
      else if r = 2#5 then 0x81800000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.epoch
      else if r = 13#5 then addr sample.scratch
      else if r = 14#5 then addr sample.out
      else 0#64
    mem := cells.data }

private def setup : Setup :=
  ⟨loc,.minimal,cpu,scalarStateInit cpu.pc cpu.reg cells.ram⟩

private theorem window {p : Addr} (h : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000) :
    ramWindowPred p 1 = true := decide_eq_true (by unfold RAMWindow;omega)

private theorem mixLoaded (i : Nat) (hi : i < 60) :
    cells.data (0x82000000 + addr i) = Lantern.RISCV64.lantern_get_randao_mix.rawByte .minimal i := by
  have atByte : (0x82000000 + addr i).toNat = 0x82000000 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000000 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000000 + i ∧ 0x82000000 + i < 0x82000000+2880),
    show 0x82000000 + i-0x82000000 = 0 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem shortLoaded (i : Nat) (hi : i < 60) :
    cells.data (0x82000080 + addr i) = (Lantern.RISCV64.lantern_sha256_short.patchedCallerBytes (seedLayout loc).shortSpan)[i]! := by
  have atByte : (0x82000080 + addr i).toNat = 0x82000080 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000080 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000080 + i ∧ 0x82000080 + i < 0x82000000+2880),
    show 0x82000080 + i-0x82000000 = 128 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem seedLoaded (i : Nat) (hi : i < 116) :
    cells.data (0x82000100 + addr i) = (Lantern.RISCV64.lantern_get_seed.linkedSeedBytes (seedLayout loc) .minimal)[i]! := by
  have atByte : (0x82000100 + addr i).toNat = 0x82000100 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000100 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000100 + i ∧ 0x82000100 + i < 0x82000000+2880),
    show 0x82000100 + i-0x82000000 = 256 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem keyLoaded (i : Nat) (hi : i < 172) :
    cells.data (0x82000180 + addr i) = lantern_committee_key.linkedByte .minimal i := by
  have atByte : (0x82000180 + addr i).toNat = 0x82000180 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000180 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000180 + i ∧ 0x82000180 + i < 0x82000000+2880),
    show 0x82000180 + i-0x82000000 = 384 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem findLoaded (i : Nat) (hi : i < 272) :
    cells.data (0x82000240 + addr i) = Lantern.Proofs.RISCV64.CommitteeFind.linkedByte i := by
  have atByte : (0x82000240 + addr i).toNat = 0x82000240 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000240 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000240 + i ∧ 0x82000240 + i < 0x82000000+2880),
    show 0x82000240 + i-0x82000000 = 576 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem countLoaded (i : Nat) (hi : i < 476) :
    cells.data (0x82000380 + addr i) = linkedByte .minimal (deltas loc .minimal) i := by
  have atByte : (0x82000380 + addr i).toNat = 0x82000380 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000380 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000380 + i ∧ 0x82000380 + i < 0x82000000+2880),
    show 0x82000380 + i-0x82000000 = 896 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem cryptoLoaded (i : Nat) (hi : i < 1344) :
    cells.data (0x82000600 + addr i) = Crypto.RISCV64.image[i]!.toBitVec := by
  have atByte : (0x82000600 + addr i).toNat = 0x82000600 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x82000600 + i) % 2^64 = _
    omega
  simp only [cells,BalanceChurn.Image.place,atByte,
    ite_eq_left (by omega : 0x82000000 ≤ 0x82000600 + i ∧ 0x82000600 + i < 0x82000000+2880),
    show 0x82000600 + i-0x82000000 = 1536 + i by omega]
  simp (disch := omega) only [nvByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem loaded : Loaded loc .minimal cpu := by
  refine ⟨⟨by decide,by decide,countLoaded,?_⟩,⟨by decide,by decide,keyLoaded,?_⟩,
    ⟨by decide,by decide,findLoaded,?_⟩,
    ⟨seedLoaded,⟨by decide,by decide,fun i hi => mixLoaded i (Nat.lt_of_lt_of_le hi (by decide))⟩,
     ⟨by decide,shortLoaded,?_⟩⟩⟩
  · intro p hp
    change Within 0x82000380 476 p at hp
    unfold Within at hp
    apply window;omega
  · intro p hp
    change Within 0x82000180 172 p at hp
    unfold Within at hp
    apply window;omega
  · intro p hp
    change Within 0x82000240 272 p at hp
    unfold Within at hp
    apply window;omega

  · intro i hi
    change cells.data (0x82000080 + BitVec.ofNat 64 (1408 + i)) = _
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact cryptoLoaded i hi
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨setup,cells.data,sample,valid,rfl,ordered,targets,?_,?_,?_,?_⟩
  · change Lantern.RISCV64.lantern_get_seed.Placement (seedLayout loc)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
  · refine ⟨scalarStateInit_board cpu.pc cpu.reg cells.ram,
      ⟨scalarStateInit_regsAgree cpu cells.ram,fun p hp => cells.agrees p (of_decide_eq_true hp)⟩,
      by change RAMWindow 0x82000000 2880;decide,loaded,fun _ => rfl,rfl,by decide,?_,?_,
      by decide,rfl,by decide,by decide,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 5 at hi
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro x hx
      simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro p h
      change 0x81800000 - 1072 ≤ p.toNat ∧ p.toNat < 0x81800000 at h
      refine ⟨?_,fun r => ?_,fun w => ?_⟩
      · change ¬Within 0x82000000 2880 p
        unfold Within;omega
      · have := sampleBounds p (.inl r);omega
      · have := sampleBounds p (.inr (.inl w));omega
    · intro p h
      have := sampleBounds p (.inr (.inl h))
      change ¬Within 0x82000000 2880 p
      unfold Within;omega
    · intro p h
      change 0x81800000 - 1072 ≤ p.toNat ∧ p.toNat < 0x81800000 at h
      exact ⟨window (by omega),window (by omega)⟩
    · intro p h
      have := sampleBounds p (.inl h)
      exact window (by omega)
    · intro p h
      have := sampleBounds p (.inr (.inl h))
      exact ⟨window (by omega),window (by omega)⟩
  · intro p h
    have := sampleBounds p (.inr (.inr h))
    change ¬(0x81800000 - 1072 ≤ p.toNat ∧ p.toNat < 0x81800000) ∧ ¬Within 0x82000000 2880 p
    unfold Within;omega
  · intro p h
    change Within 0 0 p at h
    unfold Within at h;omega

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
