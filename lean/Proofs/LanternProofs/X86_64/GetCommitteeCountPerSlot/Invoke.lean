import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Bind

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride

def Saved (e : Setup) (s f : Cpu) :=
  SameBytes s.mem.read f.mem.read (frame e+280) 56

theorem keepSaved (ha : Admitted e m a) (c : Calling e s)
    (v₀ : Env) (sp : v₀.cpu.regs.get .rsp = s.regs.get .rsp)
    (bd : v₀.bound ≤ 736)
    (keep : ∀ p, ¬Within (area e) 240 p → ¬stack v₀ p → t.mem.read p = s.mem.read p) :
    Saved e s t := by
  have ft := frameFit ha
  have child := childStack ha v₀ (sp.trans c.sp) bd
  intro j hj
  have eq : (addr (frame e+280+j)).toNat = frame e+280+j :=
    Nat.mod_eq_of_lt (by unfold Fits at ft;omega)
  apply keep
  · unfold Within area;rw [eq];omega
  · intro h;have := child.below _ h
    rw [eq] at this;unfold area at this;omega

structure SeedReceipt (e : Setup) (a : Args) (s : Cpu)
    (f : Cpu) (tr : Log) : Prop where
  child : Calling e s
  admitted : Lantern.X86_64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr s e.authority) s.mem.read (seedArgs a (area e))
  execution : Run (seedEnv e.layout e.pr s e.authority).toEnv.fetch s tr f
  closed : closes 0 tr = true
  guarantees : GetSeed.spec.Guarantees .x86_64 Lantern.X86_64.lantern_get_seed.stepBound
        (stack (seedEnv e.layout e.pr s e.authority).toEnv) s.mem.read (seedArgs a (area e)) (lantern_get_seed.fnProject (seedEnv e.layout e.pr s e.authority).toEnv f tr)

theorem invokeSeed (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read) (c : Calling e s)
    (pc : s.rip = e.layout.seed) (back : s.mem.readSize .q (s.regs.get .rsp) = origin e + addr i) (hi : i < length e.pr)
    (args : Registers (seedEnv e.layout e.pr s e.authority).toEnv (GetSeed.argsList (seedArgs a (area e))))
    (domain : u32At s.mem.read (area e+32) = 1) :
    ∃ (f : Cpu) (tr : Log),
      Run (fetch e) s tr f ∧ closes 0 tr = true ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Returned (seedEnv e.layout e.pr s e.authority).toEnv f ∧
      SeedReceipt e a s f tr ∧
      (((f.regs.get .rax).toNat = 0 ∧ Digest m f.mem.read a (area e)) ∨
        ((f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have localSpace := space ha
  have ad := permitSeed ha he c pc args
  have miss : ∀ t : Cpu, t.rip = s.mem.readSize .q (s.regs.get .rsp) → (seedEnv e.layout e.pr s e.authority).toEnv.fetch t = none :=
    fun t ht => (backMiss ha t hi (ht.trans back)).1
  obtain ⟨f,tr,walk,closed,live,ret,g,res⟩ :=
    callSeed he (room ha he) (before.state localSpace he) (before.epoch localSpace he) domain ad miss
  have access := (seedAccess a (area e) s.mem.read)
  have bd : (seedEnv e.layout e.pr s e.authority).toEnv.bound ≤ 736 := by
    exact (by decide : 736 ≤ 736)
  have nested := childStack ha (seedEnv e.layout e.pr s e.authority).toEnv c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (seedEnv e.layout e.pr s e.authority).toEnv p) :
      f.mem.read p = s.mem.read p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (seedEnv e.layout e.pr s e.authority).toEnv rfl bd keep
  have next : Before (stack e.env) m f.mem.read :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.rip = origin e + addr i := ret.1.trans back
  have height : f.regs.get .rsp = addr (frame e) := by
    have hs : f.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    have := limits ha
    rw [hs,c.sp]
    exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
  have w : Run (fetch e) s tr f := includeRun (fun _ _ h => includeSeed h) walk
  have ready : Ready e i f := ⟨loc,live,ret.2.2.2,afterDepth ha height,fun p hp =>
    (next.code localSpace hp).trans (ha.entry.memory p).symm⟩
  exact ⟨f,tr,w,closed,ready,next,saved,ret,⟨c,ad,walk,closed,g⟩,res⟩

structure KeyReceipt (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s : Cpu)
    (f : Cpu) (tr : Log) : Prop where
  child : Calling e s
  admitted : Lantern.X86_64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr s e.authority) s.mem.read (keyArgs m a (area e))
  execution : Run (keyEnv e.layout e.pr s e.authority).fetch s tr f
  closed : closes 0 tr = true
  guarantees : CommitteeKey.spec.Guarantees .x86_64 Lantern.X86_64.lantern_committee_key.stepBound
        (stack (keyEnv e.layout e.pr s e.authority)) s.mem.read (keyArgs m a (area e)) (project (keyEnv e.layout e.pr s e.authority) f tr)

theorem invokeKey (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read) (c : Calling e s)
    (pc : s.rip = e.layout.key) (back : s.mem.readSize .q (s.regs.get .rsp) = origin e + addr i) (hi : i < length e.pr)
    (args : Registers (keyEnv e.layout e.pr s e.authority) (CommitteeKey.argsList (keyArgs m a (area e))))
    (d : Digest m s.mem.read a (area e)) :
    ∃ (f : Cpu) (tr : Log),
      Run (fetch e) s tr f ∧ closes 0 tr = true ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Returned (keyEnv e.layout e.pr s e.authority) f ∧
      KeyReceipt e m a s f tr ∧
      ((f.regs.get .rax).toNat = 0 ∧ Key m f.mem.read a (area e)) := by
  have localSpace := space ha
  have ad := permitKey ha he c pc args
  have miss : ∀ t : Cpu, t.rip = s.mem.readSize .q (s.regs.get .rsp) → (keyEnv e.layout e.pr s e.authority).fetch t = none :=
    fun t ht => (backMiss ha t hi (ht.trans back)).2.1
  obtain ⟨f,tr,walk,closed,live,ret,g,res⟩ :=
    callKey he (room ha he) (before.state localSpace he) (before.epoch localSpace he) d ad miss
  have access := (keyAccess he (area e))
  have bd : (keyEnv e.layout e.pr s e.authority).bound ≤ 736 := by
    exact (by decide : 8 ≤ 736)
  have nested := childStack ha (keyEnv e.layout e.pr s e.authority) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (keyEnv e.layout e.pr s e.authority) p) :
      f.mem.read p = s.mem.read p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (keyEnv e.layout e.pr s e.authority) rfl bd keep
  have next : Before (stack e.env) m f.mem.read :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.rip = origin e + addr i := ret.1.trans back
  have height : f.regs.get .rsp = addr (frame e) := by
    have hs : f.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    have := limits ha
    rw [hs,c.sp]
    exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
  have w : Run (fetch e) s tr f := includeRun (fun _ _ h => includeKey ha h) walk
  have ready : Ready e i f := ⟨loc,live,ret.2.2.2,afterDepth ha height,fun p hp =>
    (next.code localSpace hp).trans (ha.entry.memory p).symm⟩
  exact ⟨f,tr,w,closed,ready,next,saved,ret,⟨c,ad,walk,closed,g⟩,res⟩

structure FindReceipt (e : Setup) (a : Args) (s : Cpu)
    (f : Cpu) (tr : Log) : Prop where
  child : Calling e s
  admitted : Lantern.X86_64.lantern_committee_find.machine.admissible (findEnv e.layout s e.authority) s.mem.read (probe a (area e+96))
  execution : Run (findEnv e.layout s e.authority).fetch s tr f
  closed : closes 0 tr = true
  guarantees : CommitteeFind.spec.Guarantees .x86_64 Lantern.X86_64.lantern_committee_find.stepBound
        (stack (findEnv e.layout s e.authority)) s.mem.read (probe a (area e+96)) (project (findEnv e.layout s e.authority) f tr)

theorem invokeFind (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem.read) (c : Calling e s)
    (pc : s.rip = e.layout.find) (back : s.mem.readSize .q (s.regs.get .rsp) = origin e + addr i) (hi : i < length e.pr)
    (args : Registers (findEnv e.layout s e.authority) (CommitteeFind.argsList (probe a (area e+96))))
    (present : a.cache ≠ 0) (query : Query m s.mem.read a (area e+96))
    (pointer : u64At s.mem.read (area e+232) = a.cache+24) :
    ∃ (f : Cpu) (tr : Log),
      Run (fetch e) s tr f ∧ closes 0 tr = true ∧ Ready e i f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Returned (findEnv e.layout s e.authority) f ∧
      FindReceipt e a s f tr ∧
      ((f.regs.get .rax).toNat = 0 ∧ Selection m f.mem.read a (area e) (CommitteeFind.ref s.mem.read (probe a (area e+96)))) := by
  have localSpace := space ha
  have hc := he.cache
  rw [ite_eq_right present] at hc
  have ad := permitFind ha he hc c pc args
  have miss : ∀ t : Cpu, t.rip = s.mem.readSize .q (s.regs.get .rsp) → (findEnv e.layout s e.authority).fetch t = none :=
    fun t ht => (backMiss ha t hi (ht.trans back)).2.2
  obtain ⟨f,tr,walk,closed,live,ret,g,res⟩ :=
    callFind hc (room ha he) query ad miss
  have access := (findAccess hc (area e))
  have bd : (findEnv e.layout s e.authority).bound ≤ 736 := by
    exact (by decide : 8 ≤ 736)
  have nested := childStack ha (findEnv e.layout s e.authority) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (findEnv e.layout s e.authority) p) :
      f.mem.read p = s.mem.read p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (findEnv e.layout s e.authority) rfl bd keep
  have next : Before (stack e.env) m f.mem.read :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.rip = origin e + addr i := ret.1.trans back
  have height : f.regs.get .rsp = addr (frame e) := by
    have hs : f.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    have := limits ha
    rw [hs,c.sp]
    exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
  have w : Run (fetch e) s tr f := includeRun (fun _ _ h => includeFind ha h) walk
  have ready : Ready e i f := ⟨loc,live,ret.2.2.2,afterDepth ha height,fun p hp =>
    (next.code localSpace hp).trans (ha.entry.memory p).symm⟩
  refine ⟨f,tr,w,closed,ready,next,saved,ret,⟨c,ad,walk,closed,g⟩,res.1,?_⟩
  apply selection he present (before.cache localSpace hc) query pointer _ _ res.2.2
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
