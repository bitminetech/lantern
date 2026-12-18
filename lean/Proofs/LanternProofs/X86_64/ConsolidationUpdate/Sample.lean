import LanternProofs.X86_64.ConsolidationUpdate.Memory

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private def core : Contract.Env :=
  { base := base
    textSize := 210
    entryOffset := 0
    valid := True
    bound := 280
    cpu := { regs := { rdi := addr sample.state, rsi := addr sample.amount, rdx := addr sample.config,
                       rcx := addr sample.scratch, r8 := addr sample.out, r9 := addr sample.verdict, rsp := 0x400008#64 }
             rip := base
             mem := wMem }
    calleeName := fun x =>
      if x == site.callee then (Lantern.Reference.GloasConsolidation.spec .minimal).name
      else if x == site.chain.callee then "lantern_get_total_active_balance"
      else if x == site.chain.epoch then "lantern_get_current_epoch"
      else if x == site.chain.slot then "lantern_compute_epoch_at_slot" else ""
    authority :=
      { readable := fun _ => True
        writable := fun p => p.toNat < 0x4ff000
        executable := fun p => 0x4ff000 ≤ p.toNat }
    fetch := fun _ => none
    loaded := fun _ => False }

def sampleEnv : Contract.Env :=
  { core with
    fetch := fetch core sample site
    loaded := fun mem => bytesLoaded (parentBytes) base mem ∧
      (sub core sample site core.cpu).loaded mem }

private theorem stackAt {p : Val} (hp : stack (sampleEnv) p) :
    0x3ffef8 ≤ p.toNat ∧ p.toNat < 0x400010 := by
  change (p - (0x400008#64 + 8 - 280#64)).toNat < 280 at hp
  bv_omega

private theorem textAt {p : Val} (hp : code (sampleEnv) p) :
    0x4fff20 ≤ p.toNat ∧ p.toNat < 0x4ffff2 := by
  change (p - 0x4fff20#64).toNat < 210 at hp
  bv_omega

private theorem innerLayout : Lantern.Proofs.X86_64.GloasConsolidation.Layout .minimal (lateEnv sampleEnv sample site sampleEnv.cpu) sample.toLimit (lateSite site) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,by decide,by decide,by decide,?_,?_,rfl,rfl,?_,
    fun _ _ => trivial,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,by decide,
      by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase; decide,
      by decide,?_,?_,?_,?_,?_,rfl,rfl⟩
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
    change (p - 0x500000#64).toNat < 80 at hp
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


private theorem layoutAt : Layout sampleEnv sample site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_,innerLayout,?_,?_⟩
  · intro p hp
    change (p - 0x500000#64).toNat < 80 at hp
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩;bv_omega
  · intro p hp
    have := textAt hp
    change ¬((p - 0x500000#64).toNat < 80 ∨ (p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · intro p hp hs
    have := stackAt hs
    have := smallArg p hp
    omega
  · intro p hp
    change Within 0x200000 32 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000;omega⟩

theorem witness : ∃ e m a, Entry .consolidation m a ∧ admitted e m a := by
  refine ⟨sampleEnv,wMem.read,sample,sampleEntry,⟨site,layoutAt⟩,?_,rfl⟩
  refine {
    valid := trivial
    loaded := ⟨loaded,loaded8,loaded9,loaded10,?_⟩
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
    codePerm := fun _ hc => ⟨trivial,Nat.le_trans (by decide : 0x4ff000 ≤ 0x4fff20) (textAt hc).1⟩
    stackPerm := fun p hs => ⟨trivial,by change p.toNat < 0x4ff000; have := stackAt hs; omega⟩
    readPerm := fun _ _ => trivial
    writePerm := ?_ }
  · intro i hi
    change i < Lantern.Proofs.X86_64.GloasConsolidation.slotBytes.size at hi
    change (wMem).read (Lantern.Proofs.X86_64.GloasConsolidation.site.slot + BitVec.ofNat 64 i) = Lantern.Proofs.X86_64.GloasConsolidation.slotBytes[i]!.toBitVec
    rw [getElem!_pos Lantern.Proofs.X86_64.GloasConsolidation.slotBytes i hi,((loaded11).2 ⟨i,hi⟩).2]
    apply BitVec.eq_of_toNat_eq
    simp
  · intro x hx
    simp only [argsList,Lantern.Reference.BalanceChurn.argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    change i < 6 at hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | n+6 => omega

  · intro p hp
    have := stackAt hp
    refine ⟨fun hc => ?_,fun rd => ?_,fun wr => ?_⟩
    · have := textAt hc;omega
    · have := smallArg p (argument sampleEntry rd);omega
    · have := smallArg p (writtenArg sampleEntry wr);omega
  · intro p hp hc
    have := textAt hc
    have := smallArg p (writtenArg sampleEntry hp)
    omega
  · intro p hp
    have := smallArg p (writtenArg sampleEntry hp)
    exact ⟨trivial,by change p.toNat < 0x4ff000;omega⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
