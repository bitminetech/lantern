import LanternProofs.X86_64.BaseReward.Memory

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


private def core : Contract.Env :=
  { base := base
    textSize := 69
    entryOffset := 0
    valid := True
    bound := 168
    cpu := { regs := { rdi := addr sample.state, rsi := addr sample.scratch,
                       rdx := addr sample.out, rsp := 0x400008#64 }
             rip := base
             mem := wMem }
    calleeName := fun x =>
      if x == site.callee then "lantern_get_total_active_balance"
      else if x == site.epoch then "lantern_get_current_epoch"
      else if x == site.slot then "lantern_compute_epoch_at_slot" else if x == site.root then "lantern_integer_squareroot" else ""
    authority :=
      { readable := fun _ => True
        writable := fun p => p.toNat < 0x500000
        executable := fun p => 0x500000 ≤ p.toNat }
    fetch := fun _ => none
    loaded := fun _ => False }

def sampleEnv : Contract.Env :=
  { core with
    fetch := fetch core site
    loaded := fun mem => bytesLoaded parentBytes base mem ∧
      (child core site core.cpu).loaded mem ∧ bytesLoaded rootBytes site.root mem }

private theorem stackAt {p : Val} (hp : stack sampleEnv p) :
    0x3fff68 ≤ p.toNat ∧ p.toNat < 0x400010 := by
  change (p - (0x400008#64 + 8 - 168#64)).toNat < 168 at hp
  bv_omega

private theorem codeAt {p : Val} (hp : code sampleEnv p) :
    0x500000 ≤ p.toNat ∧ p.toNat < 0x50005e := by
  change (p - 0x500000#64).toNat < 69 at hp
  bv_omega

private theorem layoutAt : Layout sampleEnv sample site := by
  refine ⟨rfl,rfl,by decide,rfl,by decide,?_,?_,rfl,rfl,rfl,?_,by decide,by decide,by decide,?_,?_,rfl,rfl,?_,
    fun _ _ => trivial,?_⟩
  · intro p hp
    change (p - 0x504000#64).toNat < 71 at hp
    change True ∧ 0x500000 ≤ p.toNat ∧ ¬p.toNat < 0x500000
    refine ⟨trivial,?_⟩; bv_omega
  · intro p hp
    change (p - 0x504000#64).toNat < 71 at hp
    change ¬(p - 0x500000#64).toNat < 69 ∧
      ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · refine ⟨by decide,by decide,by decide,by decide,by decide,
      by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase; decide,
      by decide,?_,?_,?_,?_,?_,rfl,rfl⟩
    · intro p hp
      change (p - 0x502000#64).toNat < 9 at hp
      change True ∧ 0x500000 ≤ p.toNat ∧ ¬p.toNat < 0x500000
      refine ⟨trivial,?_⟩; bv_omega
    · intro p hp
      change (p - 0x503000#64).toNat < 13 at hp
      change True ∧ 0x500000 ≤ p.toNat ∧ ¬p.toNat < 0x500000
      refine ⟨trivial,?_⟩; bv_omega
    · intro p hp
      change (p - 0x501000#64).toNat < 191 at hp
      change ¬(p - 0x502000#64).toNat < 9
      bv_omega
    · intro p hp
      change (p - 0x501000#64).toNat < 191 at hp
      change ¬(p - 0x503000#64).toNat < 13
      bv_omega
    · intro p hp
      change (p - 0x502000#64).toNat < 9 at hp
      change ¬(p - 0x503000#64).toNat < 13
      bv_omega
  · intro p hp
    change (p - 0x501000#64).toNat < 191 at hp
    change True ∧ 0x500000 ≤ p.toNat ∧ ¬p.toNat < 0x500000
    refine ⟨trivial,?_⟩; bv_omega
  · intro p hp
    have := codeAt hp
    change ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · intro p hp hs
    have := stackAt hs
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x200000 32 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x500000; omega⟩

theorem witness :
    Entry wMem.read sample ∧ Valid sampleEnv wMem.read sample ∧
      Layout sampleEnv sample site := by
  refine ⟨wEntry,?_,layoutAt⟩
  refine {
    valid := trivial
    loaded := ⟨loaded8,⟨loaded9,loaded10,?_⟩,loaded12⟩
    live := rfl
    pc := rfl
    memory := fun _ => rfl
    argCount := by decide
    argFit := ?_
    argValues := ?_
    direction := rfl
    aligned := by decide
    stackFits := by decide
    returnCanonical := by decide +kernel
    stackApart := ?_
    dataApart := ?_
    codePerm := fun _ hc => ⟨trivial,(codeAt hc).1⟩
    stackPerm := fun p hs => ⟨trivial,by change p.toNat < 0x500000; have := stackAt hs; omega⟩
    readPerm := fun _ _ => trivial
    writePerm := ?_ }
  · intro i hi
    change wMem.read (site.slot + BitVec.ofNat 64 i) = slotBytes[i]!.toBitVec
    rw [getElem!_pos slotBytes i hi,((loaded11).2 ⟨i,hi⟩).2]
    apply BitVec.eq_of_toNat_eq
    simp; rfl
  · intro x hx
    simp only [argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n+3 => omega
  · intro p hp
    have := stackAt hp
    refine ⟨fun hc => ?_,fun rd => ?_,?_⟩
    · have := codeAt hc; omega
    · have := readRange p rd; omega
    · change ¬Within 0x300000 8 p
      unfold Within; omega
  · intro p hp hc
    have := codeAt hc
    change Within 0x300000 8 p at hp
    unfold Within at hp; omega
  · intro p hp
    change Within 0x300000 8 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x500000; omega⟩

end Lantern.Proofs.X86_64.BaseReward
