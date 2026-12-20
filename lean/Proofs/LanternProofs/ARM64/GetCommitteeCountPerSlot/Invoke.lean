import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Bind

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride

theorem localFetchEq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords b1 w1).fetchMem m pc =
      (Arm64.Program.ofWords b2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

theorem localEvalEq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords b1 w1).evalInst inst s =
      (Arm64.Program.ofWords b2 w2).evalInst inst s := rfl

theorem liftLocal {b1 b2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords b1 w1) mkEv d s t evs) :
    DWalk (Arm64.Program.ofWords b2 w2) mkEv d s t evs := by
  induction hw with
  | @last s i run fetched isret alive =>
    rw [localFetchEq b1 b2 w1 w2] at fetched
    rw [localEvalEq b1 b2 w1 w2] at alive ⊢
    exact .last run fetched isret alive
  | @step d s t i evs run fetched inner rest ih =>
    rw [localFetchEq b1 b2 w1 w2] at fetched
    rw [← localEvalEq b2 b1 w2 w1 i s] at ih
    exact .step run fetched inner ih

def Saved (e : Setup) (s f : State) :=
  SameBytes s.mem.read8 f.mem.read8 (frame e+0) 96

theorem keepSaved (ha : Admitted e m a) (c : Calling e s)
    (v₀ : Env) (sp : v₀.state.sp = s.sp)
    (bd : v₀.stackBytes ≤ 640)
    (keep : ∀ p, ¬Within (area e) 240 p → ¬stack v₀ p → t.mem.read8 p = s.mem.read8 p) :
    Saved e s t := by
  have ft := frameFit ha
  have child := childStack ha v₀ (sp.trans c.sp) bd
  intro j hj
  have eq : (addr (frame e+0+j)).toNat = frame e+0+j :=
    Nat.mod_eq_of_lt (by unfold Fits at ft;omega)
  apply keep
  · unfold Within area;rw [eq];omega
  · intro h;have := h.2
    rw [childSP ha v₀ (sp.trans c.sp),eq] at this;omega

structure SeedReceipt (e : Setup) (a : Args) (s : State)
    (f : State) (tr : List Event) : Prop where
  child : Calling e s
  admitted : Lantern.ARM64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr s) s.mem.read8 (seedArgs a (area e))
  execution : DWalk (seedEnv e.layout e.pr s).toEnv.prog (seedEnv e.layout e.pr s).toEnv.mkEvent 0 s f tr
  guarantees : GetSeed.spec.Guarantees .arm64 Lantern.ARM64.lantern_get_seed.stepBound
        (stack (seedEnv e.layout e.pr s).toEnv) s.mem.read8 (seedArgs a (area e)) (project (seedEnv e.layout e.pr s).toEnv f tr)

theorem invokeSeed (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read8) (c : Calling e s)
    (pc : s.pc = e.layout.seed) (back : get s 30 = atPC e i)
    (args : Registers (seedEnv e.layout e.pr s).toEnv (GetSeed.argsList (seedArgs a (area e))))
    (domain : u32At s.mem.read8 (area e+32) = 1) :
    ∃ (f : State) (tr : List Event),
      Continuation e s f tr ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Returned (seedEnv e.layout e.pr s).toEnv f ∧
      SeedReceipt e a s f tr ∧
      (((get f 0).toNat = 0 ∧ Digest m f.mem.read8 a (area e)) ∨
        ((get f 0).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have localSpace := space ha
  have ad := permitSeed ha he c pc args
  obtain ⟨f,tr,walk,live,perm,lazyMem,ret,g,res⟩ :=
    callSeed he (room ha he) (before.state localSpace he) (before.epoch localSpace he) domain ad
  have access := (seedAccess a (area e) s.mem.read8)
  have bd : (seedEnv e.layout e.pr s).toEnv.stackBytes ≤ 640 := by
    exact (by decide : 640 ≤ 640)
  have nested := childStack ha (seedEnv e.layout e.pr s).toEnv c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (seedEnv e.layout e.pr s).toEnv p) :
      f.mem.read8 p = s.mem.read8 p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (seedEnv e.layout e.pr s).toEnv rfl bd keep
  have next : Before (stack e.env) m f.mem.read8 :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = atPC e i := ret.1.trans back
  have w : Continuation e s f tr := childCall walk

  have ready : Ready e i f :=
    ⟨loc,live,fun p hp => (next.code localSpace hp).trans (ha.entry.memory p).symm,
      fun p => (perm p).trans (c.stable.perm p),fun p h => lazyMem p (c.stable.lazy p h)⟩
  exact ⟨f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res⟩

structure KeyReceipt (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (f : State) (tr : List Event) : Prop where
  child : Calling e s
  admitted : Lantern.ARM64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr s) s.mem.read8 (keyArgs m a (area e))
  execution : DWalk (keyEnv e.layout e.pr s).prog (keyEnv e.layout e.pr s).mkEvent 0 s f tr
  guarantees : CommitteeKey.spec.Guarantees .arm64 Lantern.ARM64.lantern_committee_key.stepBound
        (stack (keyEnv e.layout e.pr s)) s.mem.read8 (keyArgs m a (area e)) (project (keyEnv e.layout e.pr s) f tr)

theorem invokeKey (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read8) (c : Calling e s)
    (pc : s.pc = e.layout.key) (back : get s 30 = atPC e i)
    (args : Registers (keyEnv e.layout e.pr s) (CommitteeKey.argsList (keyArgs m a (area e))))
    (d : Digest m s.mem.read8 a (area e)) :
    ∃ (f : State) (tr : List Event),
      Continuation e s f tr ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Returned (keyEnv e.layout e.pr s) f ∧
      KeyReceipt e m a s f tr ∧
      ((get f 0).toNat = 0 ∧ Key m f.mem.read8 a (area e)) := by
  have localSpace := space ha
  have ad := permitKey ha he c pc args
  obtain ⟨f,tr,walk,live,perm,lazyMem,ret,g,res⟩ :=
    callKey he (room ha he) (before.state localSpace he) (before.epoch localSpace he) d ad
  have access := (keyAccess he (area e))
  have bd : (keyEnv e.layout e.pr s).stackBytes ≤ 640 := by
    exact (by decide : 0 ≤ 640)
  have nested := childStack ha (keyEnv e.layout e.pr s) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (keyEnv e.layout e.pr s) p) :
      f.mem.read8 p = s.mem.read8 p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (keyEnv e.layout e.pr s) rfl bd keep
  have next : Before (stack e.env) m f.mem.read8 :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = atPC e i := ret.1.trans back
  have w : Continuation e s f tr := by
    intro endState tail rest
    have lift : DWalk e.env.prog e.env.mkEvent 0 s f tr := by
      change DWalk (Program.ofWords e.layout.key _) event 0 s f tr at walk
      exact liftLocal walk
    exact dwalk_shift_bind lift rest

  have ready : Ready e i f :=
    ⟨loc,live,fun p hp => (next.code localSpace hp).trans (ha.entry.memory p).symm,
      fun p => (perm p).trans (c.stable.perm p),fun p h => lazyMem p (c.stable.lazy p h)⟩
  exact ⟨f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res⟩

structure FindReceipt (e : Setup) (a : Args) (s : State)
    (f : State) (tr : List Event) : Prop where
  child : Calling e s
  admitted : Lantern.ARM64.lantern_committee_find.machine.admissible (findEnv e.layout s) s.mem.read8 (probe a (area e+96))
  execution : DWalk (findEnv e.layout s).prog (findEnv e.layout s).mkEvent 0 s f tr
  guarantees : CommitteeFind.spec.Guarantees .arm64 Lantern.ARM64.lantern_committee_find.stepBound
        (stack (findEnv e.layout s)) s.mem.read8 (probe a (area e+96)) (project (findEnv e.layout s) f tr)

theorem invokeFind (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read8) (c : Calling e s)
    (pc : s.pc = e.layout.find) (back : get s 30 = atPC e i)
    (args : Registers (findEnv e.layout s) (CommitteeFind.argsList (probe a (area e+96))))
    (present : a.cache ≠ 0) (query : Query m s.mem.read8 a (area e+96))
    (pointer : u64At s.mem.read8 (area e+232) = a.cache+24) :
    ∃ (f : State) (tr : List Event),
      Continuation e s f tr ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read8 ∧ Saved e s f ∧ Returned (findEnv e.layout s) f ∧
      FindReceipt e a s f tr ∧
      ((get f 0).toNat = 0 ∧ Selection m f.mem.read8 a (area e) (CommitteeFind.ref s.mem.read8 (probe a (area e+96)))) := by
  have localSpace := space ha
  have hc := he.cache
  rw [ite_eq_right present] at hc
  have ad := permitFind ha he hc c pc args
  obtain ⟨f,tr,walk,live,perm,lazyMem,ret,g,res⟩ :=
    callFind hc (room ha he) query ad
  have access := (findAccess hc (area e))
  have bd : (findEnv e.layout s).stackBytes ≤ 640 := by
    exact (by decide : 0 ≤ 640)
  have nested := childStack ha (findEnv e.layout s) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (findEnv e.layout s) p) :
      f.mem.read8 p = s.mem.read8 p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (findEnv e.layout s) rfl bd keep
  have next : Before (stack e.env) m f.mem.read8 :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = atPC e i := ret.1.trans back
  have w : Continuation e s f tr := by
    intro endState tail rest
    have lift : DWalk e.env.prog e.env.mkEvent 0 s f tr := by
      change DWalk (Program.ofWords e.layout.find _) event 0 s f tr at walk
      exact liftLocal walk
    exact dwalk_shift_bind lift rest

  have ready : Ready e i f :=
    ⟨loc,live,fun p hp => (next.code localSpace hp).trans (ha.entry.memory p).symm,
      fun p => (perm p).trans (c.stable.perm p),fun p h => lazyMem p (c.stable.lazy p h)⟩
  refine ⟨f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res.1,?_⟩
  apply selection he present (before.cache localSpace hc) query pointer _ _ res.2.2
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
