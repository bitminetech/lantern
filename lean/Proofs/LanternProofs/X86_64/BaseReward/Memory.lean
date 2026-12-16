import LanternProofs.X86_64.BaseReward.Frame

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def site : Site := ⟨0x501000,0x502000,0x504000,0x503000,.minimal⟩
def base : BitVec 64 := 0x500000
def sample : Args :=
  { preset := .minimal, fork := .gloas, state := 0x100000, stateBytes := 0x3948,
    scratch := 0x200000, scratchBytes := 32, out := 0x300000 }

private theorem find?_append_some {α : Type} (p : α → Bool) (l1 l2 : List α) {y : α}
    (h : l1.find? p = some y) : (l1 ++ l2).find? p = some y := by
  induction l1 with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpx : p x
    · simp only [hpx] at h ⊢; exact ih h
    · simp only [hpx] at h ⊢; exact h

private theorem find?_append_none {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h : l1.find? p = none) : (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpx : p x
    · simp only [hpx] at h ⊢; exact ih h
    · simp only [hpx] at h; cases h

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]

private theorem find?_finRange_bytes {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (l : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ l) :
    (l.map fun i => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes[i.val].toNat)).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 a.val == base + BitVec.ofNat 64 k.val) = false := by
        apply beq_false_of_ne
        intro haddr
        apply heq
        apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] using ht
      rw [hne]
      exact ih (by
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact absurd rfl heq
        · exact hmem)


def addCode (b : Val) (bs : ByteArray) (mem : Mem) : Mem :=
  { bytes := (mkCodeMem b bs).bytes ++ mem.bytes }

theorem addLoaded (b : Val) (bs : ByteArray) (mem : Mem) (fit : b.toNat + bs.size ≤ 2^47) :
    bytesLoaded bs b (addCode b bs mem) := by
  have ft : b.toNat + bs.size ≤ 2^64 := by omega
  apply bytesLoaded_of_agree (mkCodeMem_bytesLoaded b bs ft fit)
  intro i
  have get := find?_finRange_bytes ft (List.finRange bs.size) i (List.mem_finRange i)
  unfold addCode Mem.read mkCodeMem
  dsimp only
  rw [find?_append_some _ _ _ get,get]

theorem addLower {b c : Val} {bs cs : ByteArray} {mem : Mem}
    (le : c.toNat + cs.size ≤ b.toNat) (load : bytesLoaded bs b mem) :
    bytesLoaded bs b (addCode c cs mem) := by
  apply bytesLoaded_of_agree load
  intro i
  have noneBefore := mkCodeMem_find?_none c cs (b + BitVec.ofNat 64 i.val) (fun j eq => by
    have val := congrArg BitVec.toNat eq
    have ft := load.1
    have := i.isLt
    have := j.isLt
    have := b.isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at val
    omega)
  unfold addCode Mem.read
  dsimp only
  rw [find?_append_none _ _ _ noneBefore]

def parentBytes := linkedBytes (site.callee - (base + 18#64)) (site.root - (base + 38#64))
def activeBytes := lantern_get_total_active_balance.linkedBytes (site.epoch - (site.callee + 33#64)) .minimal
def epochBytes := lantern_get_total_active_balance.c1LinkedBytes (site.slot - (site.epoch + 9#64))
def slotBytes := lantern_get_total_active_balance.c3Bytes .minimal

def word0 := ByteArray.mk #[72, 57, 0, 0, 0, 0, 0, 0]
def word1 := ByteArray.mk #[72, 57, 0, 0, 0, 0, 0, 0]
def word2 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
def word3 := ByteArray.mk #[72, 57, 0, 0, 0, 0, 0, 0]
def word4 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0]
def word5 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0]
def word6 := ByteArray.mk #[32, 0, 0, 0, 0, 0, 0, 0]
def word7 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]

def wMem : Mem :=
  addCode 0x100000 word0 <|
  addCode 0x101128 word1 <|
  addCode 0x101130 word2 <|
  addCode 0x101138 word3 <|
  addCode 0x1800a0 word4 <|
  addCode 0x180560 word5 <|
  addCode 0x200000 word6 <|
  addCode 0x400008 word7 <|
  addCode base parentBytes <|
  addCode site.callee activeBytes <|
  addCode site.epoch epochBytes <|
  addCode site.slot slotBytes <|
  addCode site.root rootBytes <|
  { bytes := [] }

theorem loaded8 : bytesLoaded parentBytes base wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by rw [parentBytes,linkedBytes_size]; decide)

theorem loaded9 : bytesLoaded activeBytes site.callee wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  exact addLoaded _ _ _ (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide)

theorem loaded10 : bytesLoaded epochBytes site.epoch wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  exact addLoaded _ _ _ (by decide)

theorem loaded11 : bytesLoaded slotBytes site.slot wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by decide)

theorem loaded12 : bytesLoaded rootBytes site.root wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by decide)

private theorem count :
    GetTotalActiveBalance.validatorsCount wMem.read sample = 0 := by
  decide +kernel

theorem wEntry : Entry wMem.read sample := by
  refine ⟨by decide,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset wMem.read sample = 0x3948 := by
      decide +kernel
    have sc : GetTotalActiveBalance.scratchSize wMem.read sample = 32 := by
      decide +kernel
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide

theorem readRange (p : BitVec 64) (hp : readable wMem.read sample p) :
    p.toNat < 0x300000 := by
  unfold readable GetTotalActiveBalance.readable at hp
  rw [count] at hp
  change Within 0x100000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x200000 8 p at hp
  unfold Within at hp
  omega

end Lantern.Proofs.X86_64.BaseReward
