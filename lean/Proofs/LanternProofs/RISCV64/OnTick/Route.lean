import LanternProofs.RISCV64.OnTick.Start
import LanternProofs.RISCV64.OnTick.Before
import LanternProofs.RISCV64.OnTick.Divide
import LanternProofs.RISCV64.OnTick.Clear
import LanternProofs.RISCV64.OnTick.Just
import LanternProofs.RISCV64.OnTick.JustCopy
import LanternProofs.RISCV64.OnTick.Final
import LanternProofs.RISCV64.OnTick.FinalCopy
import LanternProofs.RISCV64.OnTick.Good
import LanternProofs.RISCV64.OnTick.Bad
import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

def pullJLog (e : Env) (a : Args) (w : Words) :=
  justLog e a ++ if w 13 ≤ w 3 then [] else justcopyLog e a

theorem pullJ (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 80 u s)
    (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store) :
    ∃ v t, Ready e a.preset 128 v t ∧
      Segment e u s v t (pullJLog e a w) ∧
      Held e t ∧
      Bank m a t.mem (raised w 3) ∧
      t.reg 10 = addr a.store := by
  obtain ⟨u4,s4,h4,p4,b4,k4,g4_10,g4_14⟩ := runJust ha he (w) h bank keep g10
  by_cases ge : w 13 ≤ w 3
  · rw [ite_eq_left ge] at h4
    simp only [pullJLog,ge,↓reduceIte,List.append_nil]
    have same : raised w 3 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,_,h4,p4,k4,b4,g4_10⟩
  · rw [ite_eq_right ge] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,g5_10⟩ := runJustCopy ha he (w) h4 b4 k4 g4_10 g4_14
    simp only [pullJLog,ge,↓reduceIte]
    have same : raised w 3 = copy w 3 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,_,h5,p4.join p5,k5,b5,g5_10⟩

def pullFLog (e : Env) (a : Args) (w : Words) :=
  finalLog e a ++ if w 18 ≤ w 8 then [] else finalcopyLog e a

theorem pullF (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 128 u s)
    (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store) :
    ∃ v t, Ready e a.preset 176 v t ∧
      Segment e u s v t (pullFLog e a w) ∧
      Held e t ∧
      Bank m a t.mem (raised w 8) ∧
      t.reg 10 = addr a.store := by
  obtain ⟨u6,s6,h6,p6,b6,k6,g6_10,g6_14⟩ := runFinal ha he (w) h bank keep g10
  by_cases ge : w 18 ≤ w 8
  · rw [ite_eq_left ge] at h6
    simp only [pullFLog,ge,↓reduceIte,List.append_nil]
    have same : raised w 8 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,_,h6,p6,k6,b6,g6_10⟩
  · rw [ite_eq_right ge] at h6
    obtain ⟨u7,s7,h7,p7,b7,k7,g7_10⟩ := runFinalCopy ha he (w) h6 b6 k6 g6_10 g6_14
    simp only [pullFLog,ge,↓reduceIte]
    have same : raised w 8 = copy w 8 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,_,h7,p6.join p7,k7,b7,g7_10⟩

def returnAt (w : Words) :=
  if w 53 < w 2 then 196 else if w 1 < w 2 then 196 else 180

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
    (orig : w = initial m a) (same : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g11 : s.reg 11 = addr a.time)
    (g12 : s.reg 12 = addr a.verdict) :
    ∃ v t, Ready e a.preset (returnAt w) v t ∧
      Segment e u s v t (routeLog e a w) ∧
      Held e t ∧
      result m a 0 t.mem ∧
      (∀ q, ¬writable a q → t.mem q = m q) ∧
      t.reg 10 = addr 0 := by
  obtain ⟨u0,s0,h0,p0,b0,k0,m0,g0_10,g0_12,g0_13,g0_14,g0_15,g0_16⟩ := runStart ha he (w) h bank keep g10 g11 g12
  by_cases bt : w 53 < w 2
  · rw [ite_eq_left bt] at h0
    obtain ⟨u10,s10,h10,p10,b10,k10,d,g10_10⟩ := runBad ha he (w) h0 b0 k0 g0_12
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt]
    have bad := invalid he (by rw [← orig]; exact Or.inl bt) (congrFun (m0.trans same)) d
    exact ⟨_,_,h10,p0.join p10,k10,bad,b10.frame,g10_10⟩
  rw [ite_eq_right bt] at h0
  obtain ⟨u1,s1,h1,p1,b1,k1,m1,g1_10,g1_12,g1_13,g1_14,g1_15,g1_16⟩ := runBefore ha he (w) h0 b0 k0 g0_10 g0_12 g0_13 g0_14 g0_15 g0_16
  by_cases bo : w 1 < w 2
  · rw [ite_eq_left bo] at h1
    obtain ⟨u10,s10,h10,p10,b10,k10,d,g10_10⟩ := runBad ha he (w) h1 b1 k1 g1_12
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo]
    have bad := invalid he (by rw [← orig]; exact Or.inr bo) (congrFun (m1.trans (m0.trans same))) d
    exact ⟨_,_,h10,p0.join (p1.join p10),k10,bad,b10.frame,g10_10⟩
  rw [ite_eq_right bo] at h1
  have newer := Nat.le_of_not_gt bt
  have older := Nat.le_of_not_gt bo
  obtain ⟨u2,s2,h2,p2,b2,k2,g2_10,g2_15,g2_17⟩ := runDivide ha he (w) orig h1 b1 k1 newer older g1_10 g1_12 g1_13 g1_14 g1_15 g1_16
  by_cases stop : curr w ≤ prev w
  · rw [ite_eq_left stop] at h2
    obtain ⟨u8,s8,h8,p8,b8,k8,g8_10⟩ := runGood ha he (timed w) h2 b2 k2
    have done : Bank m a s8.mem (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,Nat.not_lt.mpr stop,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,Nat.not_lt.mpr stop]
    exact ⟨_,_,h8,p0.join (p1.join (p2.join p8)),k8,success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_10⟩
  rw [ite_eq_right stop] at h2
  have forwardSlot := Nat.lt_of_not_ge stop
  obtain ⟨u3,s3,h3,p3,b3,k3,g3_10⟩ := runClear ha he (w) orig h2 b2 k2 g2_10 g2_15 g2_17
  by_cases cross : crossed a.preset w
  · rw [ite_eq_right (Nat.not_le.mpr cross)] at h3
    obtain ⟨u4,s4,h4,p4,k4,b4,g4_10⟩ := pullJ ha he (reset (timed w)) h3 b3 k3 g3_10
    obtain ⟨u6,s6,h6,p6,k6,b6,g6_10⟩ := pullF ha he (raised (reset (timed w)) 3) h4 b4 k4 g4_10
    obtain ⟨u8,s8,h8,p8,b8,k8,g8_10⟩ := runGood ha he (raised (raised (reset (timed w)) 3) 8) h6 b6 k6
    have done : Bank m a s8.mem (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,_,h8,p0.join (p1.join ((p2.join (p3.join (p4.join p6))).join p8)),k8,success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_10⟩
  · rw [ite_eq_left (Nat.le_of_not_gt cross)] at h3
    obtain ⟨u8,s8,h8,p8,b8,k8,g8_10⟩ := runGood ha he (reset (timed w)) h3 b3 k3
    have done : Bank m a s8.mem (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,_,h8,p0.join (p1.join ((p2.join p3).join p8)),k8,success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_10⟩

end Lantern.Proofs.RISCV64.OnTick
