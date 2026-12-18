import LanternProofs.ARM64.ConsolidationUpdate.Steps

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def savedRegs (e : Env) (b : Reference.Memory) :=
  u64At b (low e) = (get e.state 29).toNat ∧
  u64At b (low e+8) = (get e.state 30).toNat

theorem enterStep (ha : admitted e m a) :
    ∃ s, Ready e 1 s ∧ Segment e e.state s [startEvent e] ∧
      savedRegs e s.mem.read8 ∧ (∀ q, ¬Within (low e) 16 q → s.mem.read8 q = m q) ∧
      ∀ j, get s j = get e.state j := by
  have st : Stable e e.state.mem := ⟨fun _ _ => rfl,fun _ => rfl,fun _ h => h⟩
  have pc : e.state.pc = atPC e 0 := by
    rw [ha.2.pc,ha.1.offset]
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
    ha.2.running,rfl,fun _ _ _ => rfl,stable⟩,path,⟨x,y⟩,fun q hq => (out q hq).trans (ha.2.memory q),fun _ => rfl⟩


def Original (e : Env) (m b : Reference.Memory) :=
  ∀ q, ¬stack e q → b q = m q

theorem saveCPU (prog : Program) (s : State) (j : Nat) (o : BitVec 64) (hsp : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+o) 8 = true) (h2 : s.mem.canWrite (s.sp+o+8#64) 8 = true) :
    prog.evalInst (save j o) s =
      (s.setMem ((s.mem.write64 (s.sp+o) (get s j)).write64 (s.sp+o+8#64) (get s (j+1)))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp o) = true := hsp
  have hev : evalAddrMode s (.Offset .sp o) = (s.sp+o, none) := rfl
  simp only [Program.evalInst,save,execInstWithSvc,execStp,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,h1,h2,Bool.and_self,Arm64.Memory.writeSized]

def Initial (e : Env) (s : State) :=
  ∀ j, j ≠ 29 → j < 31 → get s j = get e.state j


end Lantern.Proofs.ARM64.ConsolidationUpdate
