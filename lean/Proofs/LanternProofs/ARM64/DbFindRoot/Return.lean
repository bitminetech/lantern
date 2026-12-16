import LanternProofs.ARM64.DbFindRoot.Publish

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def suffixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  testTrace e a ++ ((if found m a = missing then [] else calcTrace e a) ++ (writeTrace e a ++ epilogue e a))

theorem complete (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 5)
    (db : s.readReg64 (argReg 6) = addr a.table) (out : s.readReg64 (argReg 7) = addr a.out)
    (held : HoldsU64 s.mem.read8 a.out (found m a)) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (suffixTrace e m a) ∧
      Returned e f ∧ result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 ∧
      ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p := by
  obtain ⟨t,ct,p,d,o,x⟩ := test v ent c db out held
  have select : ∃ u, Cursor e m a u 10 ∧
      Prefix e t u (if found m a = missing then [] else calcTrace e a) ∧
      u.readReg64 (argReg 7) = addr a.out ∧ u.readReg64 (argReg 0) = addr (ref m a) := by
    rw [expected]
    by_cases miss : found m a = missing
    · rw [ite_eq_left miss] at ct
      rw [ite_eq_left miss,ite_eq_left miss]
      exact ⟨t,ct,fun _ _ w => w,o,by rw [x,miss]⟩
    rw [ite_eq_right miss] at ct
    rw [ite_eq_right miss,ite_eq_right miss]
    exact compute v ent ct d o x
  obtain ⟨u,cu,q,ou,xu⟩ := select
  obtain ⟨z,ex,wr,st,unch,mz⟩ := publish v ent cu ou xu
  obtain ⟨f,w,mem,back,ret⟩ := endCall v ex
  refine ⟨f,p _ _ (q _ _ (wr _ _ w)),ret,⟨by rw [back,st];rfl,?_⟩,by rw [mem];exact unch⟩
  rw [mem,mz]
  exact BaseReward.holdsU64_write64 _ _ _ ent.outFits ent.refLt

end Lantern.Proofs.ARM64.DbFindRoot
