import LanternProofs.ARM64.NodeEntryServing.Retry

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  preTrace e a l ++ (body e a l m 72 ++ (testTrace e a ++
    (if NodeServing.ref m (query a 72) = 0 then retryTrace e a l ++ (body e a l m 216 ++ epilogue e a)
     else epilogue e a)))

theorem complete (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :

    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (trace e m a l) ∧ Returned e f ∧
      result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 ∧
      ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p := by
  obtain ⟨s,p⟩ := beginCall h v ent
  obtain ⟨t,c,slots,ok,held,lift⟩ := invoke (back:=8) h v ent (.inl rfl) p.ready p.lr p.rest p.kept p.slots
  obtain ⟨y,cy,py,mem,st,dst⟩ := test v ent c slots held
  have select : ∃ z, Cursor e m a z 16 ∧ result m a (z.readReg64 (argReg 0)).toNat z.mem.read8 ∧
      ∀ f, DWalk e.prog e.mkEvent 0 z f (epilogue e a) → DWalk e.prog e.mkEvent 0 e.state f (trace e m a l) := by
    unfold trace result ref
    by_cases miss : NodeServing.ref m (query a 72) = 0
    · rw [ite_eq_left miss] at cy
      simp only [ite_eq_left miss]
      have sy : Slots e a y := ⟨by rw [mem,slots.table],by rw [mem,slots.layout],by rw [mem,slots.entry],by rw [mem,slots.out]⟩
      obtain ⟨u,cu,lr,rest,kept,slots',go⟩ := retry h v cy sy dst
      obtain ⟨z,cz,_,code,val,post⟩ := invoke (back:=16) h v ent (.inr rfl) cu lr rest kept slots'
      exact ⟨z,cz,⟨code,val⟩,fun _ w => p.lift _ _ (lift _ _ (py _ _ (go _ _ (post _ _ w))))⟩
    · rw [ite_eq_right miss] at cy
      simp only [ite_eq_right miss]
      have hit := (flag m (query a 72)).resolve_left miss
      exact ⟨y,cy,⟨by rw [st,ok],by rw [mem,← hit];exact held⟩,fun _ w => p.lift _ _ (lift _ _ (py _ _ w))⟩
  obtain ⟨z,cz,r,run⟩ := select
  have ex : Exit e a z := ⟨cz.run,cz.pc,cz.sp,cz.preserved,cz.kept 0 (by decide),cz.kept 1 (by decide),
    cz.frame.perm,cz.frame.lazy,cz.frame.loaded⟩
  obtain ⟨f,w,mf,cf,ret⟩ := endCall v ex
  exact ⟨f,run f w,ret,by rw [mf,cf];exact r,fun q nw ns => by rw [mf];exact cz.outside q ns nw⟩

end Lantern.Proofs.ARM64.NodeEntryServing
