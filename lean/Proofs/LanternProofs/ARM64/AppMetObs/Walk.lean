import LanternProofs.ARM64.AppMetObs.Call
namespace Lantern.ARM64.AppMetObs

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

def epilogue (e : Env) : List Event :=
  [frameEvent e 3 (pairAccess e false 0),⟨e.base + addr 16,e.state.sp,[],none⟩]

def beforeCall (e : Env) : List Event :=
  [⟨e.base + addr 0,e.state.sp,pairAccess e true 0,none⟩,frameEvent e 1 []]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  beforeCall e ++ (callEvent e a :: (nestedLog e m a ++ epilogue e))

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    spec.result m a (value f 0).toNat f.mem.read8 ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q)

theorem finish (ha : admitted e m a) {s : State} (h : After e m a s) :
    Runs e m a s (epilogue e) := by
  let mid := s.writeReg64 .sp e.state.sp
  let mid' := mid.writeReg64 (r 29) (value e.state 29)
  let pre := (mid'.writeReg64 (r 30) (value e.state 30)).advancePC
  let t := pre.setPC (ret e)
  have initialSP : s.sp + 16 = e.state.sp := by rw [h.sp, lowEq ha]; bv_omega
  have a₀ : s.sp = slot e 0 := by rw [h.sp, ← slotLow, show addr 0 = 0#64 from rfl, BitVec.add_zero]
  have a₁ : s.sp + 8#64 = slot e 8 := by rw [h.sp]; exact slotLow e 8
  have read₀ : s.mem.canRead s.sp 8 = true := by rw [a₀]; exact h.read 0 (by decide)
  have read₁ : s.mem.canRead (s.sp+8#64) 8 = true := by rw [a₁]; exact h.read 8 (by decide)
  have aligned : s.spAligned = true := armSpAligned _ (h.sp ▸ lowAligned ha)
  have pc : pre.pc = e.base + addr (4*(4)) := pcNext h.pc
  have preLive : pre.status = .Running := h.live
  have preSp : pre.sp = e.state.sp := rfl
  have preLink : value pre 30 = ret e := writeRegSame _ _ (by decide) _
  have preFP : floatingState pre = floatingState e.state := h.fp
  have regMid (j : Nat) : value mid j = value s j := rfl
  have regAfter (j : Nat) (hj : j < 32) (h29 : j ≠ 29) (h30 : j ≠ 30) :
      value pre j = value s j := by
    exact (writeRegOther _ _ _ _ (by decide) hj h30).trans
      ((writeRegOther _ _ _ _ (by decide) hj h29).trans (regMid j))
  have reg29 : value pre 29 = value e.state 29 :=
    (writeRegOther mid' 30 29 _ (by decide) (by decide) (by decide)).trans (writeRegSame mid 29 (by decide) _)
  have step : e.prog.evalInst loadFirst s = pre := by
    unfold Program.evalInst
    change execInstWithSvc _ (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16)) s = _
    rw [step_ldp_sp_post _ _ _ _ aligned read₀ read₁, initialSP, a₁, a₀,
      h.saved 0 29 .first, h.saved 8 30 .link]
    rfl
  have hf : e.prog.fetchMem pre.mem pre.pc = some iRet := (fetch ha.1 (s := pre) h.loaded ⟨4,by decide⟩ pc)
  have retEval : e.prog.evalInst iRet pre = t := by rw [retStep]; change pre.setPC (value pre 30) = t; rw [preLink]
  have retWalk : DWalk e.prog e.mkEvent 0 pre t
      [⟨e.base + addr (4*(4)), e.state.sp, [], none⟩] := by
    have last := DWalk.last (mkEv := e.mkEvent) preLive hf (by decide) (by rw [retEval]; exact preLive)
    rw [retEval, ha.1.event] at last
    rw [ha.1.event]
    simpa [event, dataAccesses, pc, preSp] using last
  have w : Prefix e s pre [frameEvent e (3) (pairAccess e false 0)] := by
    refine stepAt (i:=3) ha.1 h.live h.loaded h.pc (by decide) (ins:=loadFirst) rfl rfl rfl ?_ step
    change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [a₁, h.sp, h.pc]
    rfl
  have returned : Returned e t := by
    refine ⟨rfl, preSp, ?_, (regAfter 18 (by decide) (by decide) (by decide)).trans (h.kept 18 (by decide) (by decide))⟩
    intro j lo hi
    by_cases eq : j = 29
    · subst j; exact reg29
    · exact (regAfter j (by omega) eq (by omega)).trans (h.kept _ (by omega) (by omega))
  refine ⟨t,?_,⟨returned,preFP⟩,?_,h.frame⟩
  · unfold Prefix at w
    exact w retWalk
  · change spec.result m a (value pre 0).toNat s.mem.read8
    rw [regAfter 0 (by decide) (by decide) (by decide)]
    exact h.result

theorem execution (ha : admitted e m a) (he : Entry m a) : Runs e m a e.state (footprint e m a) := by
  obtain ⟨v,hv,w₀⟩ := pushFirst ha
  obtain ⟨s,hs,w₁⟩ := setFramePointer ha hv
  have w := w₀.append w₁
  obtain ⟨t,ht,call⟩ := invoke ha he hs
  obtain ⟨f,last,retOk,res,frame⟩ := finish ha ht
  unfold Prefix at w call
  exact ⟨f,w (call last),retOk,res,frame⟩

end Lantern.ARM64.AppMetObs
