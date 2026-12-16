import LanternProofs.X86_64.ProposerReward.Memory

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)

private def core : Contract.Env :=
  { base := base
    textSize := 52
    entryOffset := 0
    valid := True
    bound := 216
    cpu := { regs := { rdi := addr sample.state, rsi := addr sample.index,
                       rdx := addr sample.scratch, rcx := addr sample.out, rsp := 0x400008#64 }
             rip := base
             mem := wMem }
    calleeName := fun x =>
      if x == site.target then "lantern_get_base_reward"
      else if x == site.callee then "lantern_get_total_active_balance"
      else if x == site.epoch then "lantern_get_current_epoch"
      else if x == site.slot then "lantern_compute_epoch_at_slot" else if x == site.root then "lantern_integer_squareroot" else ""
    authority :=
      { readable := fun _ => True
        writable := fun p => p.toNat < 0x4ff000
        executable := fun p => 0x4ff000 ≤ p.toNat }
    fetch := fun _ => none
    loaded := fun _ => False }

def sampleEnv : Contract.Env :=
  { core with
    fetch := fetch core site
    loaded := fun mem => bytesLoaded parentBytes base mem ∧
      (child core site core.cpu).loaded mem }

private theorem stackAt {p : Val} (hp : stack sampleEnv p) :
    0x3fff38 ≤ p.toNat ∧ p.toNat < 0x400010 := by
  change (p - (0x400008#64 + 8 - 216#64)).toNat < 216 at hp
  bv_omega

private theorem codeAt {p : Val} (hp : Contract.code sampleEnv p) :
    0x4ff000 ≤ p.toNat ∧ p.toNat < 0x4ff034 := by
  change (p - 0x4ff000#64).toNat < 52 at hp
  bv_omega


private theorem fetchChild (e : Contract.Env) (l : Site) (s : Cpu) :
    (child e l s).fetch = ValidatorReward.fetch (child e l s) l.base := rfl

private theorem loadedChildEq (e : Contract.Env) (l : Site) (s : Cpu) :
    let c := child e l s
    c.loaded = (fun mem => bytesLoaded (ValidatorReward.linkedBytes l.k l.preset (ValidatorReward.disp c l.base) (ValidatorReward.rootDisp c l.base)) c.base mem ∧
      (ValidatorReward.child c l.base c.cpu).loaded mem ∧ bytesLoaded rootBytes l.root mem ∧
      (l.k = false → bytesLoaded (ValidatorReward.incBytes l.base) l.inc mem)) := rfl

private theorem childLayout : ValidatorReward.Layout (child sampleEnv site sampleEnv.cpu) sample site.base := by
  have no (p : site.k = false) : False := by cases p
  refine ⟨rfl,rfl,rfl,fun p => (no p).elim,fun p => (no p).elim,fun p => (no p).elim,
    fun p => (no p).elim,fun p => (no p).elim,fun _ => by decide,rfl,by decide,?_,?_,rfl,rfl,rfl,?_,by decide,by decide,by decide,?_,?_,fetchChild _ _ _,loadedChildEq _ _ _,?_,
    fun _ _ => trivial,?_⟩
  · intro p hp
    change (p - 0x504000#64).toNat < 71 at hp
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩; bv_omega
  · intro p hp
    change (p - 0x504000#64).toNat < 71 at hp
    change ¬(p - 0x500000#64).toNat < 112 ∧
      ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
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
    change (p - 0x500000#64).toNat < 112 at hp
    change ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13)
    bv_omega
  · intro p hp hs
    change (p - (0x400008#64 + 8 - 184#64)).toNat < 184 at hs
    have : 0x3fff58 ≤ p.toNat := by bv_omega
    change (Within 0x100000 0x39c8 p ∨ Within 0x200000 40 p ∨ Within 0x300000 8 p) ∨ Within 0x220000 8 p at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x200000 40 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

private theorem layoutAt : Layout sampleEnv sample site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide,?_,?_,childLayout,rfl,rfl,?_,fun _ _ => trivial,?_⟩
  · intro p hp
    change (p - 0x500000#64).toNat < 112 at hp
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩;bv_omega
  · intro p hp
    have := codeAt hp
    change ¬(p - 0x500000#64).toNat < 112 ∧
      ¬((p - 0x501000#64).toNat < 191 ∨ (p - 0x502000#64).toNat < 9 ∨ (p - 0x503000#64).toNat < 13) ∧
      ¬(p - 0x504000#64).toNat < 71
    bv_omega
  · intro p hp hs
    have := stackAt hs
    change (Within 0x100000 0x39c8 p ∨ Within 0x200000 40 p ∨ Within 0x300000 8 p) ∨ Within 0x220000 8 p at hp
    unfold Within at hp
    omega
  · intro p hp
    change Within 0x200000 40 p at hp
    unfold Within at hp
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

theorem witness :
    Entry wMem.read sample ∧ Valid sampleEnv wMem.read sample ∧
      Layout sampleEnv sample site := by
  refine ⟨wEntry,?_,layoutAt⟩
  refine {
    valid := trivial
    loaded := ⟨loaded8,loadedChild,⟨loaded9,loaded10,?_⟩,loaded12,fun p => by cases p⟩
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
    stackPerm := fun p hs => ⟨trivial,by change p.toNat < 0x4ff000; have := stackAt hs; omega⟩
    readPerm := fun _ _ => trivial
    writePerm := ?_ }
  · intro i hi
    change wMem.read (site.slot + BitVec.ofNat 64 i) = slotBytes[i]!.toBitVec
    rw [getElem!_pos slotBytes i hi,((loaded11).2 ⟨i,hi⟩).2]
    apply BitVec.eq_of_toNat_eq
    simp; rfl
  · intro x hx
    simp only [argsList,GetBaseReward.argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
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
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

end Lantern.Proofs.X86_64.ProposerReward
