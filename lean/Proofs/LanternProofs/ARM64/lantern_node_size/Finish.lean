import LanternProofs.ARM64.lantern_node_size.Advance

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure Completed (e : Env) (a : Args) (path : List Nat) (status : BitVec 64) (mem : Arm64.Memory) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a path)
  memory : final.mem = mem
  statusEq : value final 0 = status
  returnAbi : Returned e final ∧ floatingState final = floatingState e.state

theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {path : List Nat} (p : Point e a 536 path) :
    Nonempty (Completed e a (path ++ [536, 540]) 4 e.state.mem) := by
  let q := (put p.state 0 4).advancePC
  have hcode : e.prog.CodeLoaded p.state.mem := p.frame.mem.symm ▸ ha.2.loaded
  have running := p.frame.status.trans ha.2.running
  have hstep : e.prog.evalInst instrs[134]! p.state = q := moveStep e.prog p.state 0 4
  have hevent : event instrs[134]! p.state = atOffset e a 536 :=
    eventMatches (i := ⟨134, by decide⟩) p _ rfl rfl rfl
  have seg := single ha.1 (i := ⟨134, by decide⟩) hcode p.atPC running rfl rfl hstep hevent
  have hpc : q.pc = e.base + addr 540 := p.pcAfter
  let out := q.setPC (value q 30)
  have hlastEvent : event retInst q = atOffset e a 540 := by
    change Event.mk q.pc p.state.sp [] none = _
    rw [hpc, p.frame.sp]
    rfl
  have hlast := last ha.1 (s := q) (i := ⟨135, by decide⟩) hcode hpc running rfl
    (retStep e.prog q) hlastEvent
  have hw := p.seg.prepend (seg.prepend hlast)
  refine ⟨⟨out, ?_, p.frame.mem, ?_, ?_⟩⟩
  · simpa only [events, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using hw
  · simp only [out, q, value_setPC, value_advancePC, value_put_same p.state 0 (by decide)]
  · refine ⟨⟨?_, p.frame.sp, ?_, ?_⟩, p.frame.fp⟩
    · change value q 30 = _
      simp only [q, value_advancePC, value_put_ne _ _ _ (by decide : 0 < 32)
        (by decide : 30 < 32) (by decide : 30 ≠ 0)]
      exact p.frame.saved 30 (by decide) (by decide)
    · intro j hj hk
      simp only [out, q, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by omega : j < 32) (by omega : j ≠ 0)]
      exact p.frame.saved j (by omega) (by omega)
    · simp only [out, q, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by decide : 18 < 32) (by decide : 18 ≠ 0)]
      exact p.frame.saved 18 (by decide) (by decide)

theorem successAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {path : List Nat} (p : Point e a 524 path)
    (total : Nat) (htotal : value p.state 12 = addr total) :
    Nonempty (Completed e a (path ++ [524, 528, 532]) 0
      (e.state.mem.write64 (addr a.size) (addr total))) := by
  have hout : value p.state 1 = addr a.size :=
    (p.frame.args 1 (by decide)).trans (ha.2.argRegs 1 (by simp [argsList]))
  have permit : p.state.mem.canWrite (value p.state 1) 8 = true := by
    rw [hout, p.frame.mem]
    exact sizePermissions e m a he ha
  let u := (p.state.setMem (p.state.mem.write64 (addr a.size) (addr total))).advancePC
  have step524 : e.prog.evalInst instrs[131]! p.state = u := by
    rw [show instrs[131]! = storeSize from rfl, storeStep _ _ permit, hout, htotal]
  have ev524 : event instrs[131]! p.state = atOffset e a 524 := by
    change Event.mk p.state.pc p.state.sp [⟨true, value p.state 1 + 0#64, 8⟩] none = _
    rw [p.atPC, p.frame.sp, BitVec.add_zero, hout]
    change _ = Event.mk (e.base + addr 524) e.state.sp [⟨true, addr a.size + 0#64, 8⟩] none
    rw [BitVec.add_zero]
  have hcode : e.prog.CodeLoaded p.state.mem := p.frame.mem.symm ▸ ha.2.loaded
  have hlive := p.frame.status.trans ha.2.running
  have ss := single ha.1 (i := ⟨131, by decide⟩) hcode p.atPC hlive rfl rfl step524 ev524
  have hu : u.pc = e.base + addr 528 := p.pcAfter
  have umem : u.mem = e.state.mem.write64 (addr a.size) (addr total) := by
    change p.state.mem.write64 (addr a.size) (addr total) = _
    rw [p.frame.mem]
  have hcode' : e.prog.CodeLoaded u.mem := by
    rw [umem]
    exact imagePreserved e m a he ha _
  let v := (put u 0 0).advancePC
  have ev528 : event instrs[132]! u = atOffset e a 528 := by
    change Event.mk u.pc p.state.sp [] none = _
    rw [hu, p.frame.sp]
    rfl
  have sm := single ha.1 (s := u) (i := ⟨132, by decide⟩) hcode' hu hlive rfl rfl
    (moveStep e.prog u 0 0) ev528
  have hv : v.pc = e.base + addr 532 := by
    change u.pc + 4#64 = _
    rw [hu, BitVec.add_assoc]
    rfl
  let out := v.setPC (value v 30)
  have ev532 : event retInst v = atOffset e a 532 := by
    change Event.mk v.pc p.state.sp [] none = _
    rw [hv, p.frame.sp]
    rfl
  have sr := last ha.1 (s := v) (i := ⟨133, by decide⟩) hcode' hv hlive rfl (retStep e.prog v) ev532
  have full := p.seg.prepend (ss.prepend (sm.prepend sr))
  refine ⟨⟨out, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [events, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using full
  · exact umem
  · exact value_put_same u 0 (by decide) 0
  · refine ⟨⟨?_, p.frame.sp, ?_, ?_⟩, p.frame.fp⟩
    · change value v 30 = _
      simp only [v, value_advancePC, value_put_ne _ _ _ (by decide : 0 < 32)
        (by decide : 30 < 32) (by decide : 30 ≠ 0)]
      exact p.frame.saved 30 (by decide) (by decide)
    · intro j hj hk
      simp only [out, v, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by omega : j < 32) (by omega : j ≠ 0)]
      exact p.frame.saved j (by omega) (by omega)
    · simp only [out, v, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by decide : 18 < 32) (by decide : 18 ≠ 0)]
      exact p.frame.saved 18 (by decide) (by decide)

end Lantern.Proofs.ARM64.lantern_node_size
