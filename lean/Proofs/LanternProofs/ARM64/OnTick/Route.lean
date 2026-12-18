import LanternProofs.ARM64.OnTick.Start
import LanternProofs.ARM64.OnTick.Before
import LanternProofs.ARM64.OnTick.Divide
import LanternProofs.ARM64.OnTick.Clear
import LanternProofs.ARM64.OnTick.Just
import LanternProofs.ARM64.OnTick.JustCopy
import LanternProofs.ARM64.OnTick.Final
import LanternProofs.ARM64.OnTick.FinalCopy
import LanternProofs.ARM64.OnTick.Good
import LanternProofs.ARM64.OnTick.Bad
import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Basic

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

def pullJLog (e : Env) (a : Args) (w : Words) :=
  justLog e a ++ if w 13 ≤ w 3 then [] else justcopyLog e a

theorem pullJ (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 24 s)
    (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (pullJLog e a w) ∧
      Bank m a t.mem.read8 (raised w 3) ∧
      get t 0 = addr a.store := by
  obtain ⟨s4,h4,p4,b4,g4_0,g4_4⟩ := runJust ha he (w) h bank g0
  by_cases ge : w 13 ≤ w 3
  · rw [ite_eq_left ge] at h4
    simp only [pullJLog,ge,↓reduceIte,List.append_nil]
    have same : raised w 3 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,h4,p4,b4,g4_0⟩
  · rw [ite_eq_right ge] at h4
    obtain ⟨s5,h5,p5,b5,g5_0⟩ := runJustCopy ha he (w) h4 b4 g4_0 g4_4
    simp only [pullJLog,ge,↓reduceIte]
    have same : raised w 3 = copy w 3 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,h5,p4.join p5,b5,g5_0⟩

def pullFLog (e : Env) (a : Args) (w : Words) :=
  finalLog e a ++ if w 18 ≤ w 8 then [] else finalcopyLog e a

theorem pullF (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 37 s)
    (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (pullFLog e a w) ∧
      Bank m a t.mem.read8 (raised w 8) ∧
      get t 0 = addr a.store := by
  obtain ⟨s6,h6,p6,b6,g6_0,g6_4⟩ := runFinal ha he (w) h bank g0
  by_cases ge : w 18 ≤ w 8
  · rw [ite_eq_left ge] at h6
    simp only [pullFLog,ge,↓reduceIte,List.append_nil]
    have same : raised w 8 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,h6,p6,b6,g6_0⟩
  · rw [ite_eq_right ge] at h6
    obtain ⟨s7,h7,p7,b7,g7_0⟩ := runFinalCopy ha he (w) h6 b6 g6_0 g6_4
    simp only [pullFLog,ge,↓reduceIte]
    have same : raised w 8 = copy w 8 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,h7,p6.join p7,b7,g7_0⟩

def returnAt (w : Words) :=
  if w 53 < w 2 then 55 else if w 1 < w 2 then 55 else 51

def routeLog (e : Env) (a : Args) (w : Words) :=
  startLog e a ++
  if w 53 < w 2 then badLog e a else
    beforeLog e a ++
    if w 1 < w 2 then badLog e a else
      divideLog e a ++
      (if curr w ≤ prev w then [] else
        clearLog e a ++
        if crossed a.preset w then
          pullJLog e a (reset (timed w)) ++ pullFLog e a (raised (reset (timed w)) 3)
        else []) ++ goodLog e a

theorem route (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a) (same : s.mem.read8 = m)
    (h : Ready e 0 s)
    (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store)
    (g1 : get s 1 = addr a.time)
    (g2 : get s 2 = addr a.verdict) :
    ∃ t, Ready e (returnAt w) t ∧
      Segment e s t (routeLog e a w) ∧
      result m a 0 t.mem.read8 ∧
      (∀ q, ¬writable a q → t.mem.read8 q = m q) ∧
      get t 0 = addr 0 := by
  obtain ⟨s0,h0,p0,b0,m0,g0_0,g0_2,g0_3,g0_4,g0_5,g0_6⟩ := runStart ha he (w) h bank g0 g1 g2
  by_cases bt : w 53 < w 2
  · rw [ite_eq_left bt] at h0
    obtain ⟨s10,h10,p10,b10,d,g10_0⟩ := runBad ha he (w) h0 b0 g0_2
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt]
    have bad := invalid he (by rw [← orig]; exact Or.inl bt) (congrFun (m0.trans same)) d
    exact ⟨_,h10,p0.join p10,bad,b10.frame,g10_0⟩
  rw [ite_eq_right bt] at h0
  obtain ⟨s1,h1,p1,b1,m1,g1_0,g1_2,g1_3,g1_4,g1_5,g1_6⟩ := runBefore ha he (w) h0 b0 g0_0 g0_2 g0_3 g0_4 g0_5 g0_6
  by_cases bo : w 1 < w 2
  · rw [ite_eq_left bo] at h1
    obtain ⟨s10,h10,p10,b10,d,g10_0⟩ := runBad ha he (w) h1 b1 g1_2
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo]
    have bad := invalid he (by rw [← orig]; exact Or.inr bo) (congrFun (m1.trans (m0.trans same))) d
    exact ⟨_,h10,p0.join (p1.join p10),bad,b10.frame,g10_0⟩
  rw [ite_eq_right bo] at h1
  have newer := Nat.le_of_not_gt bt
  have older := Nat.le_of_not_gt bo
  obtain ⟨s2,h2,p2,b2,g2_0,g2_5,g2_7⟩ := runDivide ha he (w) orig h1 b1 newer older g1_0 g1_2 g1_3 g1_4 g1_5 g1_6
  by_cases stop : curr w ≤ prev w
  · rw [ite_eq_left stop] at h2
    obtain ⟨s8,h8,p8,b8,g8_0⟩ := runGood ha he (timed w) h2 b2
    have done : Bank m a s8.mem.read8 (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,Nat.not_lt.mpr stop,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,Nat.not_lt.mpr stop]
    exact ⟨_,h8,p0.join (p1.join (p2.join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_0⟩
  rw [ite_eq_right stop] at h2
  have forwardSlot := Nat.lt_of_not_ge stop
  obtain ⟨s3,h3,p3,b3,g3_0⟩ := runClear ha he (w) orig h2 b2 g2_0 g2_5 g2_7
  by_cases cross : crossed a.preset w
  · rw [ite_eq_right (Nat.not_le.mpr cross)] at h3
    obtain ⟨s4,h4,p4,b4,g4_0⟩ := pullJ ha he (reset (timed w)) h3 b3 g3_0
    obtain ⟨s6,h6,p6,b6,g6_0⟩ := pullF ha he (raised (reset (timed w)) 3) h4 b4 g4_0
    obtain ⟨s8,h8,p8,b8,g8_0⟩ := runGood ha he (raised (raised (reset (timed w)) 3) 8) h6 b6
    have done : Bank m a s8.mem.read8 (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,h8,p0.join (p1.join ((p2.join (p3.join (p4.join p6))).join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_0⟩
  · rw [ite_eq_left (Nat.le_of_not_gt cross)] at h3
    obtain ⟨s8,h8,p8,b8,g8_0⟩ := runGood ha he (reset (timed w)) h3 b3
    have done : Bank m a s8.mem.read8 (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,h8,p0.join (p1.join ((p2.join p3).join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_0⟩

end Lantern.Proofs.ARM64.OnTick
