import LanternProofs.ARM64.SidecarFulu.Start

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


def endTrace (e : Env) (a : Args) :=
  row e 140 :: (restoreTrace e a.preset 5 ++ returnTrace e a.preset)

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (v : Nat) (xs : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f xs ∧ Returned e f ∧ floatingState f = floatingState e.state ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out v ∧
    (∀ q, ¬Within a.out 8 q → ¬stack e q → f.mem.read8 q = m q)

theorem Runs.prepend {v : Nat} {s t : State} {xs ys : List Event}
    (u : Prefix e s t xs) (w : Runs e m a t v ys) : Runs e m a s v (xs ++ ys) := by
  obtain ⟨f,hw,ok⟩ := w
  exact ⟨f,u _ _ hw,ok⟩

theorem finish (ha : Admit e m a) {s35 : State} {v : Nat} (pc35 : s35.pc = wrapperPC e 140)
    (fp : floatingState s35 = floatingState e.state) (platform : get s35 18 = get e.state 18) (sp : s35.sp = addr (frameBase e))
    (run : s35.status = .Running) (buf : Buffer e m a v s35.mem) :
    Runs e m a s35 v (endTrace e a) := by
  let s36 := (put s35 0 0).advancePC
  have got35 : e.prog.evalInst (movZ 0 0) s35 = s36 := movZStep _ _ _ _
  have loaded := buf.frame.loaded
  have f35 : Prefix e s35 s36 [row e 140] := by
    have frag := flatOne (s := s35) (i := (movZ 0 0)) (off := 140) ha.matching loaded run pc35 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got35
    have ev : e.mkEvent (movZ 0 0) s35 = row e 140 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc35,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag

  have pc36 : s36.pc = wrapperPC e 144 := by
    change s35.pc + 4#64 = _
    rw [pc35,advancePc]
  obtain ⟨t,_,pre,_,pc,mem,sp',hr,g,gfp,rfl⟩ :=
    restoreRun (s := s36) ha buf.frame buf.saved sp run pc36 5 (by decide)
  have bt : Buffer e m a v t.mem := by rw [mem];exact buf
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) (hi : r.toNat ≤ 28) :
      t.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    rw [g]
    split
    · rfl
    · have hr : r = 18 := by bv_omega
      rw [hr]
      change get s36 18 = get e.state 18
      simp (config := {decide := true}) only [s36,getNext,getPutOther,platform]
  obtain ⟨f,_,last,_,ret,mm,zero,ffp,rfl⟩ :=
    closeAndReturn (s := t) ha bt.frame bt.saved (sp'.trans sp) hr pc keep
  refine ⟨f,f35 _ _ (pre _ _ last),ret,ffp.trans (gfp.trans fp),?_,by rw [mm];exact bt.value,?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = _
    rw [zero,g,ite_eq_right (by decide)]
    change (get s36 0).toNat = _
    rw [show get s36 0 = 0 by simp [s36,getNext,getPutSame]];rfl
  · intro q hq ns;rw [mm];exact bt.same q ns hq

theorem no (ha : Admit e m a) {s : State} (h : Ready e m a s) (pc : s.pc = wrapperPC e 140) :
    Runs e m a s 0 (endTrace e a) :=
  finish ha pc h.fp h.platform h.sp h.running h.mem

theorem yes (ha : Admit e m a) (he : Entry m a) {s33 : State} (h : Ready e m a s33)
    (pc33 : s33.pc = wrapperPC e 132) : Runs e m a s33 1 ([row e 132,
    row e 136 [⟨true,addr a.out,8⟩]] ++ endTrace e a) := by
  have sp := h.sp
  have run := h.running
  have loaded := h.mem.frame.loaded
  let s34 := (put s33 9 1).advancePC
  have got33 : e.prog.evalInst (movZ 9 1) s33 = s34 := movZStep _ _ _ _
  have f33 : Prefix e s33 s34 [row e 132] := by
    have frag := flatOne (s := s33) (i := (movZ 9 1)) (off := 132) ha.matching loaded run pc33 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got33
    have ev : e.mkEvent (movZ 9 1) s33 = row e 132 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc33,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag

  have pc34 : s34.pc = wrapperPC e 136 := by
    change s33.pc + 4#64 = _
    rw [pc33,advancePc]
  have out : get s34 21 = addr a.out := by
    simp (config := {decide := true}) only [s34,getNext,getPutOther,h.output]
  let s35 := (s34.setMem (s34.mem.write64 (addr a.out) 1)).advancePC
  have got34 : e.prog.evalInst (.str .X64 (r 9) (.Offset (r 21) 0)) s34 = s35 := by
    rw [writeStep _ _ _ (out.symm ▸ canWrite h.mem.frame ha he),out]
    rw [show s34.readReg64 (r 9) = 1 from (show get s34 9 = 1 by simp [s34,getNext,getPutSame])]
  have f34 : Prefix e s34 s35 [row e 136 [⟨true,addr a.out,8⟩]] := by
    have frag := flatOne (s := s34) (i := (.str .X64 (r 9) (.Offset (r 21) 0))) (off := 136) ha.matching loaded run pc34 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got34
    have ev : e.mkEvent (.str .X64 (r 9) (.Offset (r 21) 0)) s34 = row e 136 [⟨true,addr a.out,8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc34,sp,congrArg (fun p => [DataAccess.mk true p 8]) ((BitVec.add_zero (get s34 21)).trans out),rfl⟩
    rw [ev] at frag
    exact frag

  have pc35 : s35.pc = wrapperPC e 140 := by
    change s34.pc + 4#64 = _
    rw [pc34,advancePc]
  have keep : get s35 18 = get e.state 18 := by
    simp (config := {decide := true}) only [s35,s34,getNext,getM,getPutOther,h.platform]
  exact Runs.prepend (f33.append f34) (finish ha pc35 h.fp keep sp run
    (publish (s := s33) ha he h.mem.frame h.mem.saved h.mem.same 1 (by decide)))

end Lantern.Proofs.ARM64.SidecarFulu
