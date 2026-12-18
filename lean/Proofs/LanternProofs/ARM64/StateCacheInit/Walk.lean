import LanternProofs.ARM64.StateCacheInit.Fill
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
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

def epilogue (e : Env) (i : Nat) : List Event :=
  [frameEvent e i (pairAccess e false 0),⟨e.base + addr (4*(i+1)),e.state.sp,[],none⟩]

def footprint (e : Env) (a : Args) : List Event :=
  beforeCall e ++ (callEvent e false :: nestedLog e a false) ++ checkLog e a ++
    if a.room < a.need then frameEvent e 23 [] :: epilogue e 24
    else writes e a ++ (callEvent e true :: nestedLog e a true) ++ epilogue e 21

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    spec.result m a (value f 0).toNat f.mem.read8 ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q)

theorem finish (ha : admitted e m a) {s : State} {i : Nat} (atExit : i = 21 ∨ i = 24)
    (h : At e a s i) (res : result m a (value s 0).toNat s.mem.read8) :
    Runs e m a s (epilogue e i) := by
  have bound : i+1 < 26 := by omega
  have one : (ops e a)[i]! = loadFirst := by rcases atExit with rfl | rfl <;> rfl
  have two : (ops e a)[i+1]! = iRet := by rcases atExit with rfl | rfl <;> rfl
  let mid := s.writeReg64 .sp e.state.sp
  let mid' := mid.writeReg64 (r 29) (value e.state 29)
  let pre := (mid'.writeReg64 (r 30) (value e.state 30)).advancePC
  let t := pre.setPC (ret e)
  have initialSP : s.sp + 48 = e.state.sp := by rw [h.sp, lowEq ha]; bv_omega
  have a₀ : s.sp = slot e 0 := by rw [h.sp, ← slotLow, show addr 0 = 0#64 from rfl, BitVec.add_zero]
  have a₁ : s.sp + 8#64 = slot e 8 := by rw [h.sp]; exact slotLow e 8
  have read₀ : s.mem.canRead s.sp 8 = true := by rw [a₀]; exact h.memory.permissions.stackCanRead ha 0 (by decide)
  have read₁ : s.mem.canRead (s.sp+8#64) 8 = true := by rw [a₁]; exact h.memory.permissions.stackCanRead ha 8 (by decide)
  have aligned : s.spAligned = true := armSpAligned _ (h.sp ▸ lowAligned ha)
  have pc : pre.pc = e.base + addr (4*(i+1)) := pcNext h.pc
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
    change execInstWithSvc _ (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48)) s = _
    rw [step_ldp_sp_post _ _ _ _ aligned read₀ read₁, initialSP, a₁, a₀,
      h.memory.saved 0 29 .first, h.memory.saved 8 30 .link]
    rfl
  have hf : e.prog.fetchMem pre.mem pre.pc = some iRet := (fetch ha.1 (s := pre) h.memory.permissions.loaded ⟨i+1,bound⟩ pc).trans (congrArg some two)
  have retEval : e.prog.evalInst iRet pre = t := by rw [retStep]; change pre.setPC (value pre 30) = t; rw [preLink]
  have retWalk : DWalk e.prog e.mkEvent 0 pre t
      [⟨e.base + addr (4*(i+1)), e.state.sp, [], none⟩] := by
    have last := DWalk.last (mkEv := e.mkEvent) preLive hf (by decide) (by rw [retEval]; exact preLive)
    rw [retEval, ha.1.event] at last
    rw [ha.1.event]
    simpa [event, dataAccesses, pc, preSp] using last
  have w : Prefix e s pre [frameEvent e i (pairAccess e false 0)] := by
    refine stepAt (i:=i) ha.1 h.live h.memory.permissions.loaded h.pc (by omega) (ins:=loadFirst) one rfl rfl ?_ step
    change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [a₁, h.sp, h.pc]
    rfl
  have returned : Returned e t := by
    refine ⟨rfl, preSp, ?_, (regAfter 18 (by decide) (by decide) (by decide)).trans (h.regs 18 (by decide) (by decide))⟩
    intro j lo hi
    by_cases eq : j = 29
    · subst j; exact reg29
    · exact (regAfter j (by omega) eq (by omega)).trans (h.regs _ (by omega) (by omega))
  refine ⟨t,?_,⟨returned,preFP⟩,?_,fun q w g => (h.memory.outside q w g).trans (ha.2.memory q)⟩
  · unfold Prefix at w
    exact w retWalk
  · change spec.result m a (value pre 0).toNat s.mem.read8
    rw [regAfter 0 (by decide) (by decide) (by decide)]
    exact res

theorem execution (ha : admitted e m a) (he : Entry m a) : Runs e m a e.state (footprint e a) := by
  obtain ⟨s,hs,w,i,p,o,z,cache⟩ := enter ha
  obtain ⟨t,ht,res,call⟩ := invoke ha he false (by simp [Ready]) hs i p o z
  have cache' (q) (g : Writable a q) := (res.2 q g).trans (cache q g)
  obtain ⟨b,hb,chk,idx,ptr,mb⟩ := check ha he ht res.1 cache'
  have pre := (w.append call).append chk
  have left (q) (g : Writable a q) : b.mem.read8 q = m q := by rw [mb,cache' q g]
  unfold Prefix at pre
  unfold footprint
  by_cases small : a.room < a.need
  · rw [ite_eq_left small] at hb ⊢
    obtain ⟨d,hd,w23,md,val,_⟩ := reg ha hb (by decide) _ rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩) 0 (by decide) _ (moveZero _ _ 0 1)
    have post : result m a (value d 0).toNat d.mem.read8 := by
      rw [md,val];exact failure he small left
    obtain ⟨f,last,retOk,result,frame⟩ := finish ha (Or.inr rfl) hd post
    unfold Prefix at w23
    exact ⟨f,pre (w23 last),retOk,result,frame⟩
  · rw [ite_eq_right small] at hb ⊢
    have ok := Nat.le_of_not_lt small
    obtain ⟨d,hd,writes,prep,r₀,r₁,r₂,r₃⟩ := fill ha he hb ok idx ptr left
    obtain ⟨v,hv,good,inner⟩ := invoke ha he true (fun _ => ok) hd r₀ r₁ r₂ r₃
    obtain ⟨f,last,retOk,result,frame⟩ := finish ha (Or.inl rfl) hv (good prep)
    have second := writes.append inner
    unfold Prefix at second
    exact ⟨f,pre (second last),retOk,result,frame⟩

end Lantern.ARM64.StateCacheInit
