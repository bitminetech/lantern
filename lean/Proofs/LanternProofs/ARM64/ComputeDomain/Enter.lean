import LanternProofs.ARM64.ComputeDomain.Steps

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

def savedRegs (e : Env) (b : Reference.Memory) :=
  u64At b (low e) = (get e.state 29).toNat ∧
  u64At b (low e+8) = (get e.state 30).toNat

structure Saved (e : Env) (a : Args) (b : Reference.Memory) : Prop where
  regs : savedRegs e b
  kind : u64At b (low e+16) = a.kind
  out : u64At b (low e+24) = a.out

theorem enterStep (ha : admitted e m a) :
    ∃ s, Ready e 1 s ∧ Segment e e.state s [startEvent e] ∧
      savedRegs e s.mem.read8 ∧ (∀ q, ¬Within (low e) 16 q → s.mem.read8 q = m q) ∧
      ∀ j, get s j = get e.state j := by
  have st : Stable e e.state.mem := ⟨fun _ _ => rfl,fun _ => rfl,fun _ h => h⟩
  have pc : e.state.pc = atPC e 0 := by
    rw [ha.2.pc,ha.1.offset];exact (BitVec.add_zero _).symm
  let b := pairStore e.state.mem (low e) (get e.state 29) (get e.state 30)
  let t := ((e.state.setMem b).writeReg64 .sp (addr (low e))).advancePC
  have ptr : e.state.sp + (-64#64) + 8#64 = addr (low e+8) := by
    rw [lowAddr ha]; exact (BitVec.ofNat_add _ _).symm
  have cpu : e.prog.evalInst enter e.state = t := by
    have z := exec_stp_pre_29_30 (Arm64.evalSvc e.prog.svc) e.state (-64#64) (aligned ha.2.spAligned)
      (by rw [lowAddr ha]; exact canPut ha st (i := 0) (by decide))
      (by rw [ptr]; exact canPut ha st (i := 8) (by decide))
    rw [ptr, lowAddr ha] at z
    exact z
  have stable : Stable e b := pairStable ha st (i := 0) (by decide) _ _
  have path : Segment e e.state t [startEvent e] := by
    intro f l w
    have hf : e.prog.fetchMem e.state.mem e.state.pc = some enter :=
      fetch ha.1 ha.1.loaded ⟨0,by decide⟩ pc
    have walk := dwalk_flat_step (mkEv := e.mkEvent) ha.2.running hf rfl rfl (cpu.symm ▸ w)
    have obs : mkEvent enter e.state = startEvent e := by
      change Event.mk e.state.pc e.state.sp
        [⟨true,e.state.sp+(-64#64),8⟩,⟨true,e.state.sp+(-64#64)+8#64,8⟩] none = _
      rw [pc,ptr,lowAddr ha];rfl
    rw [ha.1.mkEvent,obs] at walk
    rw [ha.1.mkEvent]
    exact walk
  obtain ⟨x,y,out⟩ := pairResult e.state.mem (get e.state 29) (get e.state 30)
    (localFit ha (i := 0) (n := 16) (by decide))
  exact ⟨t,⟨forward (s := (e.state.setMem b).writeReg64 .sp (addr (low e))) pc,
    ha.2.running,rfl,rfl,fun _ _ _ => rfl,stable⟩,path,⟨x,y⟩,fun q hq => (out q hq).trans (ha.2.memory q),fun _ => rfl⟩

theorem saveCPU (prog : Program) (s : State) (hsp : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16#64) 8 = true) (h2 : s.mem.canWrite (s.sp+16#64+8#64) 8 = true) :
    prog.evalInst save s =
      (s.setMem ((s.mem.write64 (s.sp+16#64) (get s 0)).write64 (s.sp+16#64+8#64) (get s 4))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp 16) = true := hsp
  have hev : evalAddrMode s (.Offset .sp 16) = (s.sp+16#64, none) := rfl
  simp only [Program.evalInst,save,execInstWithSvc,execStp,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,h1,h2,Bool.and_self,Arm64.Memory.writeSized]

theorem saveStep (ha : admitted e m a) (h : Ready e 2 s)
    (regs : savedRegs e s.mem.read8) (mem : ∀ q, ¬Within (low e) 16 q → s.mem.read8 q = m q)
    (x : get s 0 = addr a.kind) (y : get s 4 = addr a.out) :
    ∃ t, Ready e 3 t ∧ Segment e s t [ev e 2 (slots e true 16)] ∧ Saved e a t.mem.read8 ∧
      (∀ q, ¬stack e q → t.mem.read8 q = m q) ∧ ∀ j, get t j = get s j := by
  let b := pairStore s.mem (low e+16) (addr a.kind) (addr a.out)
  let t := (s.setMem b).advancePC
  have p1 : s.sp+16#64 = addr (low e+16) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have p2 : s.sp+16#64+8#64 = addr (low e+24) := by rw [p1];exact (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst save s = t := by
    rw [saveCPU _ _ (h.alignedSP ha)
      (by rw [p1];exact canPut ha h.stable (i := 16) (by decide))
      (by rw [p2];exact canPut ha h.stable (i := 24) (by decide)),p2,p1,x,y]
    rfl
  have obs : mkEvent save s = ev e 2 (slots e true 16) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+16#64,8⟩,⟨true,s.sp+16#64+8#64,8⟩] none = _
    rw [p2,p1,h.sp,h.pc];rfl
  have stable : Stable e b := pairStable ha h.stable (i := 16) (by decide) _ _
  obtain ⟨k,o,out⟩ := pairResult s.mem (addr a.kind) (addr a.out)
    (localFit ha (i := 16) (n := 16) (by decide))
  have tmp (j : Nat) (hj : j+8 ≤ 16) : u64At b.read8 (low e+j) = u64At s.mem.read8 (low e+j) :=
    wordEq (localFit ha (by omega)) (fun q hq => out q (by unfold Within at *;omega))
  refine ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h (by decide) rfl rfl rfl cpu _ obs,
    ⟨⟨(tmp 0 (by decide)).trans regs.1,(tmp 8 (by decide)).trans regs.2⟩,?_,?_⟩,?_,fun _ => rfl⟩
  · exact k.trans (Nat.mod_eq_of_lt (ha.2.argFit a.kind (by simp [argsList])))
  · exact o.trans (Nat.mod_eq_of_lt (ha.2.argFit a.out (by simp [argsList])))
  · intro q ns
    have hh : ¬Within (low e) 64 q := mt (localStack ha) ns
    exact (out q (by unfold Within at *;omega)).trans (mem q (by unfold Within at *;omega))

end Lantern.ARM64.ComputeDomain
