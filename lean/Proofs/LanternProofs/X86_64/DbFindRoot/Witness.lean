import LanternProofs.X86_64.DbFindRoot.Control

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

open BaseReward (addCode addLoaded addLower)

def site : Site := ⟨0x500000⟩
def base : BitVec 64 := 0x4ff000
def parentBytes := linkedBytes (site.target - (base+18#64))
def childBytes := Lantern.X86_64.DbFind.imageBytes
def sample : Args := ⟨.mainnet, 0x100000, 0x200000, 0x300000, 1, 72, 64, 0, 64⟩

def wMem : Mem :=
  addCode 0x100018 (ByteArray.mk #[64]) <|
  addCode 0x100028 (ByteArray.mk #[64]) <|
  addCode 0x100030 (ByteArray.mk #[1]) <|
  addCode 0x100040 (ByteArray.mk #[0,0,0,0,0,0,0,0]) <|
  addCode 0x400008 (ByteArray.mk #[0,0,0,0,0,0,0,0]) <|
  addCode base parentBytes <|
  addCode site.target childBytes <|
  { bytes := [] }

theorem loaded8 : bytesLoaded parentBytes base wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by rw [parentBytes,linkedBytes_size]; decide)

theorem loadedChild : bytesLoaded childBytes site.target wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  exact addLoaded _ _ _ (by decide)

private theorem entry : Entry wMem.read sample := by
  have empty (i) (hi : i < sample.count) : Lantern.Reference.DbFind.stored wMem.read sample i = 0 := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    decide +kernel
  refine ⟨?_,fun i hi ne => (ne (empty i hi)).elim⟩
  constructor
  all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | exact ⟨0,rfl⟩ |
    exact (fun i hi => by rw [empty i hi];exact Nat.zero_le _) | (decide +kernel)

private theorem readRange (p : BitVec 64) (hp : Readable sample p) :
    0x100000 ≤ p.toNat ∧ p.toNat < 0x300008 := by
  change (Within 0x100000 72 p ∨ Within 0x200000 32 p) ∨ Within 0x300000 8 p at hp
  unfold Within at hp;omega
private def core : Contract.Env :=
  { base := base
    textSize := 55
    entryOffset := 0
    valid := True
    bound := 40
    cpu := { regs := { rdi := addr sample.table, rsi := addr sample.query,
                       rdx := addr sample.out, rsp := 0x400008#64 }
             rip := base
             mem := wMem }
    calleeName := fun _ => "lantern_db_find"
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
    0x3fffe8 ≤ p.toNat ∧ p.toNat < 0x400010 := by
  change (p - (0x400008#64 + 8 - 40#64)).toNat < 40 at hp
  bv_omega

private theorem codeAt {p : Val} (hp : Contract.code sampleEnv p) :
    0x4ff000 ≤ p.toNat ∧ p.toNat < 0x4ff037 := by
  change (p - 0x4ff000#64).toNat < 55 at hp
  bv_omega



private theorem layoutAt : Layout sampleEnv sample site := by
  refine ⟨rfl,rfl,rfl,rfl,by decide,rfl,by decide,?_,?_,rfl,rfl⟩
  · intro p hp
    change (p - 0x500000#64).toNat < 124 at hp
    change True ∧ 0x4ff000 ≤ p.toNat ∧ ¬p.toNat < 0x4ff000
    refine ⟨trivial,?_⟩;bv_omega
  · intro p hp
    have := codeAt hp
    change ¬(p - 0x500000#64).toNat < 124
    bv_omega

theorem witness :
    Entry wMem.read sample ∧ Valid sampleEnv wMem.read sample ∧
      Layout sampleEnv sample site := by
  refine ⟨entry,?_,layoutAt⟩
  refine {
    valid := trivial
    loaded := ⟨loaded8,loadedChild⟩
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
  · intro x hx
    simp only [argsList,DbFind.argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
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
    exact ⟨trivial,by change p.toNat < 0x4ff000; omega⟩

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨en,v,h⟩ := witness
  exact ⟨sampleEnv,wMem.read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.DbFindRoot
