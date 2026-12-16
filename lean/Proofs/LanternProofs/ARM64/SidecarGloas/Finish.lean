import LanternProofs.ARM64.SidecarGloas.Steps


namespace Lantern.ARM64.SidecarGloas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 13,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 14, quiet e 15]


theorem cleared {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : Ready e a i s) :
    e.prog.CodeLoaded s.mem := by
  rw [h.mem];exact codeAfterStore ha.1 he.outFit _ ha.2.dataApart ha.2.loaded

theorem publishOne {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 13 b)
    (index : get b 9 = addr 1) :
    Runs e m a b 1 (finishLog e a) := by
  let val := addr 1
  let c := (b.setMem (b.mem.write64 (addr a.out) val)).advancePC
  have loaded := cleared he ha h
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFit val ha.2.dataApart loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 14 :=
    advancePcAt (s := b.setMem (b.mem.write64 (addr a.out) val)) pb
  have out := h.out
  have store : e.prog.evalInst (publish (r 9)) b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,h.mem]
      exact canWrite8_write64_of_within _ _ _ ha.2.writePerm he.outFit
    rw [storeStep _ _ perm,out,index]
  have second : Fragment e b c ⟨pcAt e 13,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨13,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩

  obtain ⟨f,w,post⟩ := finish ha c pc h.running loaded' h.sp h.fp h.saved 1
    ⟨by decide,readLE_write64 b.mem a.out val he.outFit⟩ (by
      intro p hp
      change (b.mem.write64 (addr a.out) val).read8 p = _
      rw [read8_write64_outside _ _ he.outFit _ _ hp,h.mem,read8_write64_outside _ _ he.outFit _ _ hp,
        ha.2.memory])
  exact ⟨f,second _ _ w,post⟩

theorem yes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 12 s) :
    Runs e m a s 1 (quiet e 12 :: finishLog e a) := by
  let b := (put s 9 1).advancePC
  have loaded : e.prog.CodeLoaded s.mem := cleared he ha h
  have step : Fragment e s b (quiet e 12) :=
    one (s := s) (i := ⟨12,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog s 9 1) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have H : Ready e a 13 b := by
    refine ⟨advancePcAt (s := put s 9 1) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),h.saved j lo up]
  obtain ⟨f,w,post⟩ := publishOne he ha b H
    (by simp (config := {decide := true}) only [b,getNext,getPutSame])
  exact ⟨f,step _ _ w,post⟩

end Lantern.ARM64.SidecarGloas
