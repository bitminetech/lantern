import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Bind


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


set_option maxHeartbeats 6000000
attribute [local irreducible] count seed answer total stride

def Saved (e : Setup) (s f : CPU) :=
  SameBytes s.mem f.mem (frame e+240) 88

theorem keepSaved (ha : Admitted e m a) (c : Calling e u s)
    (v₀ : Env) (sp : v₀.cpu.reg 2 = s.reg 2)
    (bd : v₀.bound ≤ 736)
    (keep : ∀ p, ¬Within (area e) 240 p → ¬stack v₀ p → t.mem p = s.mem p) :
    Saved e s t := by
  have ft := frameFit ha
  have child := childStack ha v₀ (sp.trans c.sp) bd
  intro j hj
  have eq : (addr (frame e+240+j)).toNat = frame e+240+j :=
    Nat.mod_eq_of_lt (by unfold Fits at ft;omega)
  apply keep
  · unfold Within area;rw [eq];omega
  · intro h;have := child.below _ h
    rw [eq] at this;unfold area at this;omega

structure SeedReceipt (e : Setup) (a : Args) (u : SailMachine) (s : CPU)
    (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  child : Calling e u s
  admitted : Lantern.RISCV64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr u s) s.mem (seedArgs a (area e))
  execution : Lantern.RISCV64.lantern_get_seed.SailWalk (seedLayout e.layout) u s v f tr
  guarantees : GetSeed.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_get_seed.stepBound
        (stack (seedEnv e.layout e.pr u s).toEnv) s.mem (seedArgs a (area e)) (project (seedEnv e.layout e.pr u s).toEnv f tr)

theorem invokeSeed (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem) (c : Calling e u s)
    (pc : s.pc = e.layout.seed) (back : s.reg 1 = start e + addr i)
    (args : Registers (seedEnv e.layout e.pr u s).toEnv (GetSeed.argsList (seedArgs a (area e))))
    (domain : u32At s.mem (area e+32) = 1) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f tr ∧ Ready e i v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Returned (seedEnv e.layout e.pr u s).toEnv ⟨v,f⟩ ∧
      SeedReceipt e a u s v f tr ∧
      (((f.reg 10).toNat = 0 ∧ Digest m f.mem a (area e)) ∨
        ((f.reg 10).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have localSpace := space ha
  have ad := permitSeed ha he c pc args
  obtain ⟨v,f,tr,walk,board,agree,ret,g,res⟩ :=
    callSeed he (room ha he) (before.state localSpace he) (before.epoch localSpace he) domain ad
  have access := (seedAccess a (area e) s.mem)
  have bd : (seedEnv e.layout e.pr u s).toEnv.bound ≤ 736 := by
    exact (by decide : 736 ≤ 736)
  have nested := childStack ha (seedEnv e.layout e.pr u s).toEnv c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (seedEnv e.layout e.pr u s).toEnv p) :
      f.mem p = s.mem p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (seedEnv e.layout e.pr u s).toEnv rfl bd keep
  have next : Before (stack e.env) m f.mem :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = start e + addr i := ret.1.trans back
  have w : Continuation e u s v f tr := by
    apply childCall (by unfold callee;rw [pc];simp)
    unfold Child
    rw [pc]
    rw [ite_eq_left rfl];exact walk
  have ready : Ready e i v f := ⟨⟨(restoreLoaded ha next).count,agree,board⟩,loc⟩
  exact ⟨v,f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res⟩

structure KeyReceipt (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  child : Calling e u s
  admitted : Lantern.RISCV64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr u s) s.mem (keyArgs m a (area e))
  execution : lantern_committee_key.SailWalk ramWindowPred u s v f tr
  guarantees : CommitteeKey.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_committee_key.stepBound
        (stack (keyEnv e.layout e.pr u s)) s.mem (keyArgs m a (area e)) (project (keyEnv e.layout e.pr u s) f tr)

theorem invokeKey (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem) (c : Calling e u s)
    (pc : s.pc = e.layout.key) (back : s.reg 1 = start e + addr i)
    (args : Registers (keyEnv e.layout e.pr u s) (CommitteeKey.argsList (keyArgs m a (area e))))
    (d : Digest m s.mem a (area e)) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f tr ∧ Ready e i v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Returned (keyEnv e.layout e.pr u s) ⟨v,f⟩ ∧
      KeyReceipt e m a u s v f tr ∧
      ((f.reg 10).toNat = 0 ∧ Key m f.mem a (area e)) := by
  have localSpace := space ha
  have ad := permitKey ha he c pc args
  obtain ⟨v,f,tr,walk,board,agree,ret,g,res⟩ :=
    callKey he (room ha he) (before.state localSpace he) (before.epoch localSpace he) d ad
  have access := (keyAccess he (area e))
  have bd : (keyEnv e.layout e.pr u s).bound ≤ 736 := by
    exact (by decide : 0 ≤ 736)
  have nested := childStack ha (keyEnv e.layout e.pr u s) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (keyEnv e.layout e.pr u s) p) :
      f.mem p = s.mem p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (keyEnv e.layout e.pr u s) rfl bd keep
  have next : Before (stack e.env) m f.mem :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = start e + addr i := ret.1.trans back
  have w : Continuation e u s v f tr := by
    apply childCall (by unfold callee;rw [pc];simp)
    unfold Child
    rw [pc]
    rw [ite_eq_right (separateCalls ha).1,ite_eq_left rfl];exact walk
  have ready : Ready e i v f := ⟨⟨(restoreLoaded ha next).count,agree,board⟩,loc⟩
  exact ⟨v,f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res⟩

structure FindReceipt (e : Setup) (a : Args) (u : SailMachine) (s : CPU)
    (v : SailMachine) (f : CPU) (tr : List Event) : Prop where
  child : Calling e u s
  admitted : Lantern.RISCV64.lantern_committee_find.machine.admissible (findEnv e.layout u s) s.mem (probe a (area e+96))
  execution : Lantern.Proofs.RISCV64.CommitteeFind.SailWalk ramWindowPred u s v f tr
  guarantees : CommitteeFind.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_committee_find.stepBound
        (stack (findEnv e.layout u s)) s.mem (probe a (area e+96)) (project (findEnv e.layout u s) f tr)

theorem invokeFind (ha : Admitted e m a) (he : Entry m a)
    (before : Before (stack e.env) m s.mem) (c : Calling e u s)
    (pc : s.pc = e.layout.find) (back : s.reg 1 = start e + addr i)
    (args : Registers (findEnv e.layout u s) (CommitteeFind.argsList (probe a (area e+96))))
    (present : a.cache ≠ 0) (query : Query m s.mem a (area e+96))
    (pointer : u64At s.mem (area e+232) = a.cache+24) :
    ∃ (v : SailMachine) (f : CPU) (tr : List Event),
      Continuation e u s v f tr ∧ Ready e i v f ∧
      Before (stack e.env) m f.mem ∧ Saved e s f ∧ Returned (findEnv e.layout u s) ⟨v,f⟩ ∧
      FindReceipt e a u s v f tr ∧
      ((f.reg 10).toNat = 0 ∧ Selection m f.mem a (area e) (CommitteeFind.ref s.mem (probe a (area e+96)))) := by
  have localSpace := space ha
  have hc := he.cache
  rw [ite_eq_right present] at hc
  have ad := permitFind ha he hc c pc args
  obtain ⟨v,f,tr,walk,board,agree,ret,g,res⟩ :=
    callFind hc (room ha he) query ad
  have access := (findAccess hc (area e))
  have bd : (findEnv e.layout u s).bound ≤ 736 := by
    exact (by decide : 0 ≤ 736)
  have nested := childStack ha (findEnv e.layout u s) c.sp bd
  have keep (p) (np : ¬Within (area e) 240 p) (ns : ¬stack (findEnv e.layout u s) p) :
      f.mem p = s.mem p :=
    g.unchanged p (fun h => np (access.write _ h)) (fun h => h) ns
  have saved : Saved e s f := keepSaved ha c (findEnv e.layout u s) rfl bd keep
  have next : Before (stack e.env) m f.mem :=
    before.trans (access.before localSpace nested (fun p no => g.unchanged p no (fun h => h)))
  have loc : f.pc = start e + addr i := ret.1.trans back
  have w : Continuation e u s v f tr := by
    apply childCall (by unfold callee;rw [pc];simp)
    unfold Child
    rw [pc]
    rw [ite_eq_right (separateCalls ha).2.1,ite_eq_right (separateCalls ha).2.2,ite_eq_left rfl];exact walk
  have ready : Ready e i v f := ⟨⟨(restoreLoaded ha next).count,agree,board⟩,loc⟩
  refine ⟨v,f,tr,w,ready,next,saved,ret,⟨c,ad,walk,g⟩,res.1,?_⟩
  apply selection he present (before.cache localSpace hc) query pointer _ _ res.2.2
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))
  · exact nested.preserved localSpace.fit (by omega) (by omega)
      (write := Within (area e+224) 8) (by unfold Within;intros;omega)
      (fun p no => g.unchanged p no (fun h => h))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
