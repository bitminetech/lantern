import LanternProofs.X86_64.ActivationChurn.Memory

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


private def core (k : Kind) : Contract.Env :=
  { base := base
    textSize := 66
    entryOffset := 0
    valid := True
    bound := 216
    cpu := { regs := { rdi := addr sample.state, rsi := addr sample.config, rdx := addr sample.scratch,
                       rcx := addr sample.out, rsp := 0x400008#64 }
             rip := base
             mem := wMem k }
    calleeName := fun x =>
      if x == site.callee then (Lantern.Reference.BalanceChurn.spec k).name
      else if x == site.chain.callee then "lantern_get_total_active_balance"
      else if x == site.chain.epoch then "lantern_get_current_epoch"
      else if x == site.chain.slot then "lantern_compute_epoch_at_slot" else ""
    authority :=
      { readable := fun _ => True
        writable := fun p => p.toNat < 0x4ff000
        executable := fun p => 0x4ff000 ≤ p.toNat }
    fetch := fun _ => none
    loaded := fun _ => False }

def sampleEnv (k : Kind) : Contract.Env :=
  { core k with
    fetch := fetch k (core k) site
    loaded := fun mem => bytesLoaded (parentBytes k) base mem ∧
      (child k (core k) site (core k).cpu).loaded mem }

private theorem stackAt {k : Kind} {p : Val} (hp : stack (sampleEnv k) p) :
    0x3fff38 ≤ p.toNat ∧ p.toNat < 0x400010 := by
  change (p - (0x400008#64 + 8 - 216#64)).toNat < 216 at hp
  bv_omega

private theorem codeAt {k : Kind} {p : Val} (hp : code (sampleEnv k) p) :
    0x4ff000 ≤ p.toNat ∧ p.toNat < 0x4ff042 := by
  change (p - 0x4ff000#64).toNat < 66 at hp
  bv_omega

private theorem innerLayout (k : Kind) : Lantern.Proofs.X86_64.BalanceChurn.Layout k (child k (sampleEnv k) site (sampleEnv k).cpu) sample site.chain := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,by cases k <;> decide,by cases k <;> decide,by decide,?_,?_,rfl,rfl,?_,
    fun _ _ => trivial,?_⟩
  · refine ⟨by cases k <;> decide,by decide,by decide,by decide,by decide,
      by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase; decide,
      by cases k <;> decide,?_,?_,?_,?_,?_,rfl,rfl⟩
    · intro p hp
      change (p - 0x502000#64).toNat < 9 at hp
      change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
      refine ⟨trivial,?_⟩; bv_omega
    · intro p hp
      change (p - 0x503000#64).toNat < 13 at hp
      change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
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
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩; bv_omega
  · intro p hp
    change (p - 0x500000#64).toNat < 94 at hp
    change ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · intro p hp hs
    change (p - (0x400008#64 + 8 - 168#64)).toNat < 168 at hs
    have : 0x3fff68 ≤ p.toNat := by bv_omega
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
      Within 0x180000 1928 p at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x200000 32 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

private theorem layoutAt (k : Kind) : Layout k (sampleEnv k) sample site := by
  refine ⟨rfl,rfl,rfl,rfl,innerLayout k,by cases k <;> decide,by cases k <;> decide,by decide,?_,?_,rfl,rfl,?_,
    fun _ _ => trivial,?_⟩
  · intro p hp
    change (p - 0x500000#64).toNat < 94 at hp
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩; bv_omega
  · intro p hp
    have := codeAt hp
    change ¬((p - 0x500000#64).toNat < 94 ∨ (p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · intro p hp hs
    have := stackAt hs
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
      Within 0x180000 1928 p at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x200000 32 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

theorem witness (k : Kind) :
    Entry k (wMem k).read sample ∧ Valid k (sampleEnv k) (wMem k).read sample ∧
      Layout k (sampleEnv k) sample site := by
  refine ⟨wEntry k,?_,layoutAt k⟩
  refine {
    valid := trivial
    loaded := ⟨loaded k,loaded8 k,loaded9 k,loaded10 k,?_⟩
    live := rfl
    pc := rfl
    memory := fun _ => rfl
    argCount := by decide
    argFit := ?_
    argValues := ?_
    direction := rfl
    aligned := by cases k <;> decide
    stackFits := by cases k <;> decide
    returnCanonical := by cases k <;> decide +kernel
    stackApart := ?_
    dataApart := ?_
    codePerm := fun _ hc => ⟨trivial,(codeAt hc).1⟩
    stackPerm := fun p hs => ⟨trivial,by change p.toNat < 0x4ff000; have := stackAt hs; omega⟩
    readPerm := fun _ _ => trivial
    writePerm := ?_ }
  · intro i hi
    change i < Lantern.Proofs.X86_64.BalanceChurn.slotBytes.size at hi
    change (wMem k).read (Lantern.Proofs.X86_64.BalanceChurn.site.slot + BitVec.ofNat 64 i) = Lantern.Proofs.X86_64.BalanceChurn.slotBytes[i]!.toBitVec
    rw [getElem!_pos Lantern.Proofs.X86_64.BalanceChurn.slotBytes i hi,((loaded11 k).2 ⟨i,hi⟩).2]
    apply BitVec.eq_of_toNat_eq
    simp
  · intro x hx
    simp only [argsList,Lantern.Reference.BalanceChurn.argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n+4 => omega
  · intro p hp
    have := stackAt hp
    refine ⟨fun hc => ?_,fun rd => ?_,?_⟩
    · have := codeAt hc; omega
    · have := readRange k p rd; omega
    · change ¬Within 0x300000 8 p
      unfold Within; omega
  · intro p hp hc
    have := codeAt hc
    change Within 0x300000 8 p at hp
    unfold Within at hp; omega
  · intro p hp
    change Within 0x300000 8 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

end Lantern.Proofs.X86_64.ActivationChurn
