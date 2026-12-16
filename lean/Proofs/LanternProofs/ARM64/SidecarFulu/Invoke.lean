import LanternProofs.ARM64.SidecarFulu.Prepared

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


variable {s : State} {c : BitVec 64}

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  sp : s.sp = addr (frameBase e)
  running : s.status = .Running
  mem : Buffer e m a 0 s.mem
  fp : floatingState s = floatingState e.state
  platform : get s 18 = get e.state 18
  side : get s 19 = addr a.sidecar
  output : get s 21 = addr a.out

structure Observed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (xs : List Event) : Prop where
  bound : xs.length ≤ 201
  silent : ∀ ev ∈ xs, ev.target = none
  low : ∀ ev ∈ xs, ev.low = addr (frameBase e)
  log : ∃ n : Lantern.Reference.Memory, SameSchedule m n a.source ∧ u64At n (tmp e) = epoch m a ∧
    xs.map Event.pc = lantern_get_blob_parameters.pcs c n (inputs e a) ∧
    xs.flatMap Event.accesses = [⟨false,addr (tmp e),8⟩,⟨false,addr (a.source+400),8⟩] ++
      lantern_get_blob_parameters.loopAccesses n (inputs e a) (GetBlobParameters.blobScheduleCount n a.source)

def called (s : State) (c : BitVec 64) :=
  (s.writeReg64 (.gpr 30#5) (s.pc + 4)).setPC c

def jump (e : Env) (c : BitVec 64) := Instr.bl (c - wrapperPC e 88)

theorem fetchCall (l : Layout e a c) (pc : s.pc = wrapperPC e 88) (code : e.prog.CodeLoaded s.mem) :
    e.prog.fetchMem s.mem s.pc = some (jump e c) := by
  have ok : 22 < (linked a.preset e.base c).size := by
    simp only [linked,Array.set!,Array.size_setIfInBounds];cases a.preset <;> decide
  have hw : (linked a.preset e.base c)[22] = blWord (callImm (e.base+88#64) c) := by
    revert ok;cases a.preset <;> intro ok <;> rfl
  rw [l.code] at code ⊢
  rw [pc, show wrapperPC e 88 = e.base + addr (4 * 22) from rfl,
    fetch_word_at _ _ _ code ⟨22,ok⟩,hw,BaseReward.decode_blWord,l.reach]
  rfl

theorem callStep (ha : Admit e m a) (l : Layout e a c)
    (pc : s.pc = wrapperPC e 88) (rd : Ready e m a s) {t : State} {xs : List Event}
    (hw : DWalk (leaf e c (called s c)).prog (leaf e c (called s c)).mkEvent 0 (called s c) t xs) :
    Prefix e s t (row e 88 [] (some c) :: xs) := by
  have dest : wrapperPC e 88 + (c - wrapperPC e 88) = c := by bv_omega
  have step : e.prog.evalInst (jump e c) s = called s c := by
    change (s.writeReg64 (.gpr 30#5) (s.pc + 4)).setPC (s.pc + (c - wrapperPC e 88)) = _
    rw [pc,dest,called,pc]
  have obs : e.mkEvent (jump e c) s = row e 88 [] (some c) := by
    rw [ha.matching.mkEvent]
    change (⟨s.pc,s.sp,[],some (s.pc + (c - wrapperPC e 88))⟩ : Event) = _
    rw [pc,rd.sp,dest]; rfl
  intro f tail after
  rw [List.cons_append,← obs]
  apply DWalk.step rd.running (fetchCall l pc rd.mem.frame.loaded) (fun h => Bool.false_ne_true h.1)
  rw [step]
  rw [l.code] at after ⊢
  rw [ha.matching.mkEvent] at after ⊢
  exact BaseReward.dwalk_compose_call (k := 1) (by decide) hw after

theorem invoke (ha : Admit e m a) (l : Layout e a c) (he : Entry m a) (hf : a.era = .fulu)
    (pc : s.pc = wrapperPC e 88) (rd : Ready e m a s)
    (arg0 : get s 0 = addr (tmp e)) (arg1 : get s 1 = addr a.source) (arg2 : get s 2 = addr (tmp e+8))
    (ep : u64At s.mem.read8 (tmp e) = epoch m a) :
    ∃ t xs, Prefix e s t (row e 88 [] (some c) :: xs) ∧ Ready e m a t ∧
      t.pc = wrapperPC e 92 ∧ t.mem.read64 (addr (frameBase e+112)) = addr (limit m a) ∧
      Observed e m a c xs := by
  let u := called s c
  let child := leaf e c u
  let n := u.mem.read8
  have prep : Prepared e m a u := ⟨rd.sp,rd.running,rd.mem,arg0,arg1,arg2,ep⟩
  have entry := prep.enter ha he hf
  have adm := prep.admissible ha l he hf rfl
  have him : lantern_get_blob_parameters.HasImage child := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨t,xs,walk,ok,retOk,acc,_,silent,pcs,⟨x,y,writes⟩,fp,low⟩ :=
    lantern_get_blob_parameters.eval_fn child n (inputs e a) entry him adm
  have limitVal := (VerifyDataColumnSidecar.returned hf (prep.scheduleEq ha he hf)
    (tmp := tmp e) (st := (t.readReg64 (argReg 0)).toNat) (f := t.mem.read8) prep.ep ok.result).2
  have mem : Buffer e m a 0 t.mem := by
    change t.mem = (s.mem.write64 (addr (frameBase e+104)) x).write64 (addr (frameBase e+112)) y at writes
    rw [writes]
    exact (rd.mem.store ha he (i:=104) (by decide) (by decide) x).store ha he
      (i:=112) (by decide) (by decide) y
  have back : t.pc = wrapperPC e 92 := by
    rw [retOk.1]
    change s.pc + 4#64 = _
    rw [pc,advancePc]
  refine ⟨t,xs,callStep ha l pc rd walk,
    ⟨retOk.2.1.trans rd.sp,?_,mem,fp.trans rd.fp,retOk.2.2.2.trans rd.platform,
      (retOk.2.2.1 19 (by decide) (by decide)).trans rd.side,
      (retOk.2.2.1 21 (by decide) (by decide)).trans rd.output⟩,back,
    BaseReward.read64_of_holdsU64 _ _ _ (slotFits ha (k := 112) (by decide)) (limit_lt m a) limitVal,
    ⟨ok.steps,silent,fun ev h => (low ev h).trans rd.sp,⟨n,prep.scheduleEq ha he hf,ep,pcs,acc⟩⟩⟩
  have alive : ∀ {depth st f es}, DWalk child.prog child.mkEvent depth st f es → f.status = .Running := by
    intro depth st f es h
    induction h with
    | last _ _ _ last => exact last
    | step _ _ _ _ ih => exact ih
  exact alive walk

end Lantern.Proofs.ARM64.SidecarFulu
