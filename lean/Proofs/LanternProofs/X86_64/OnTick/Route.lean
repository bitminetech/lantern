import LanternProofs.X86_64.OnTick.Start
import LanternProofs.X86_64.OnTick.Before
import LanternProofs.X86_64.OnTick.Divide
import LanternProofs.X86_64.OnTick.Clear
import LanternProofs.X86_64.OnTick.Just
import LanternProofs.X86_64.OnTick.JustCopy
import LanternProofs.X86_64.OnTick.Final
import LanternProofs.X86_64.OnTick.FinalCopy
import LanternProofs.X86_64.OnTick.Good
import LanternProofs.X86_64.OnTick.Bad
import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

def pullJLog (e : Env) (a : Args) (w : Words) :=
  justLog e a ++ if w 13 ≤ w 3 then [] else justcopyLog e a

def pullJData (e : Env) (a : Args) (w : Words) :=
  justData e a ++ if w 13 ≤ w 3 then [] else justcopyData e a

theorem pullJ (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 135)
    (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store) :
    ∃ t, Ready e a t 190 ∧
      Segment e s t (pullJLog e a w) (pullJData e a w) ∧
      Bank m a t.mem.read (raised w 3) ∧
      t.regs.get .rdi = addr a.store := by
  obtain ⟨s4,h4,p4,b4,g4_rdi,g4_rax⟩ := runJust ha he (w) h bank grdi
  by_cases ge : w 13 ≤ w 3
  · rw [ite_eq_left ge] at h4
    simp only [pullJLog,pullJData,ge,↓reduceIte,List.append_nil]
    have same : raised w 3 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,h4,p4,b4,g4_rdi⟩
  · rw [ite_eq_right ge] at h4
    obtain ⟨s5,h5,p5,b5,g5_rdi⟩ := runJustCopy ha he (w) h4 b4 g4_rdi g4_rax
    simp only [pullJLog,pullJData,ge,↓reduceIte]
    have same : raised w 3 = copy w 3 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,h5,p4.join p5,b5,g5_rdi⟩

def pullFLog (e : Env) (a : Args) (w : Words) :=
  finalLog e a ++ if w 18 ≤ w 8 then [] else finalcopyLog e a

def pullFData (e : Env) (a : Args) (w : Words) :=
  finalData e a ++ if w 18 ≤ w 8 then [] else finalcopyData e a

theorem pullF (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 190)
    (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store) :
    ∃ t, Ready e a t 254 ∧
      Segment e s t (pullFLog e a w) (pullFData e a w) ∧
      Bank m a t.mem.read (raised w 8) ∧
      t.regs.get .rdi = addr a.store := by
  obtain ⟨s6,h6,p6,b6,g6_rdi,g6_rax⟩ := runFinal ha he (w) h bank grdi
  by_cases ge : w 18 ≤ w 8
  · rw [ite_eq_left ge] at h6
    simp only [pullFLog,pullFData,ge,↓reduceIte,List.append_nil]
    have same : raised w 8 = w := ite_eq_right (Nat.not_lt.mpr ge)
    rw [same]
    exact ⟨_,h6,p6,b6,g6_rdi⟩
  · rw [ite_eq_right ge] at h6
    obtain ⟨s7,h7,p7,b7,g7_rdi⟩ := runFinalCopy ha he (w) h6 b6 g6_rdi g6_rax
    simp only [pullFLog,pullFData,ge,↓reduceIte]
    have same : raised w 8 = copy w 8 := ite_eq_left (Nat.lt_of_not_ge ge)
    rw [same]
    exact ⟨_,h7,p6.join p7,b7,g7_rdi⟩

def returnAt (w : Words) :=
  if w 53 < w 2 then 266 else if w 1 < w 2 then 266 else 256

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

def routeData (e : Env) (a : Args) (w : Words) :=
  startData e a ++
  if w 53 < w 2 then badData e a else
    beforeData e a ++
    if w 1 < w 2 then badData e a else
      divideData e a ++
      (if curr w ≤ prev w then [] else
        clearData e a ++
        if crossed a.preset w then
          pullJData e a (reset (timed w)) ++ pullFData e a (raised (reset (timed w)) 3)
        else []) ++ goodData e a

theorem route (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a) (same : s.mem.read = m)
    (h : Ready e a s 0)
    (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store)
    (grsi : s.regs.get .rsi = addr a.time)
    (grdx : s.regs.get .rdx = addr a.verdict) :
    ∃ t, Ready e a t (returnAt w) ∧
      Segment e s t (routeLog e a w) (routeData e a w) ∧
      result m a 0 t.mem.read ∧
      (∀ q, ¬writable a q → t.mem.read q = m q) ∧
      t.regs.get .rax = addr 0 := by
  obtain ⟨s0,h0,p0,b0,m0,g0_rdi,g0_rdx,g0_r8,g0_rcx,g0_rax,g0_r10⟩ := runStart ha he (w) h bank grdi grsi grdx
  by_cases bt : w 53 < w 2
  · rw [ite_eq_left bt] at h0
    obtain ⟨s10,h10,p10,b10,d,g10_rax⟩ := runBad ha he (w) h0 b0 g0_rdx
    simp only [routeLog,routeData,returnAt,↓reduceIte,List.append_nil,bt]
    have bad := invalid he (by rw [← orig]; exact Or.inl bt) (congrFun (m0.trans same)) d
    exact ⟨_,h10,p0.join p10,bad,b10.frame,g10_rax⟩
  rw [ite_eq_right bt] at h0
  obtain ⟨s1,h1,p1,b1,m1,g1_rdi,g1_rdx,g1_r8,g1_rcx,g1_rax,g1_r10⟩ := runBefore ha he (w) h0 b0 g0_rdi g0_rdx g0_r8 g0_rcx g0_rax g0_r10
  by_cases bo : w 1 < w 2
  · rw [ite_eq_left bo] at h1
    obtain ⟨s10,h10,p10,b10,d,g10_rax⟩ := runBad ha he (w) h1 b1 g1_rdx
    simp only [routeLog,routeData,returnAt,↓reduceIte,List.append_nil,bt,bo]
    have bad := invalid he (by rw [← orig]; exact Or.inr bo) (congrFun (m1.trans (m0.trans same))) d
    exact ⟨_,h10,p0.join (p1.join p10),bad,b10.frame,g10_rax⟩
  rw [ite_eq_right bo] at h1
  have newer := Nat.le_of_not_gt bt
  have older := Nat.le_of_not_gt bo
  obtain ⟨s2,h2,p2,b2,g2_rdi,g2_r9,g2_rax⟩ := runDivide ha he (w) orig h1 b1 newer older g1_rdi g1_rdx g1_r8 g1_rcx g1_rax g1_r10
  by_cases stop : curr w ≤ prev w
  · rw [ite_eq_left stop] at h2
    obtain ⟨s8,h8,p8,b8,g8_rax⟩ := runGood ha he (timed w) h2 b2
    have done : Bank m a s8.mem.read (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,Nat.not_lt.mpr stop,↓reduceIte]
      exact b8
    simp only [routeLog,routeData,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,Nat.not_lt.mpr stop]
    exact ⟨_,h8,p0.join (p1.join (p2.join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_rax⟩
  rw [ite_eq_right stop] at h2
  have forwardSlot := Nat.lt_of_not_ge stop
  obtain ⟨s3,h3,p3,b3,g3_rdi⟩ := runClear ha he (w) orig h2 b2 g2_rdi g2_r9 g2_rax
  by_cases cross : crossed a.preset w
  · rw [ite_eq_right (Nat.not_le.mpr cross)] at h3
    obtain ⟨s4,h4,p4,b4,g4_rdi⟩ := pullJ ha he (reset (timed w)) h3 b3 g3_rdi
    obtain ⟨s6,h6,p6,b6,g6_rdi⟩ := pullF ha he (raised (reset (timed w)) 3) h4 b4 g4_rdi
    obtain ⟨s8,h8,p8,b8,g8_rax⟩ := runGood ha he (raised (raised (reset (timed w)) 3) 8) h6 b6
    have done : Bank m a s8.mem.read (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,routeData,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,h8,p0.join (p1.join ((p2.join (p3.join (p4.join p6))).join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_rax⟩
  · rw [ite_eq_left (Nat.le_of_not_gt cross)] at h3
    obtain ⟨s8,h8,p8,b8,g8_rax⟩ := runGood ha he (reset (timed w)) h3 b3
    have done : Bank m a s8.mem.read (changed a.preset (initial m a)) := by
      rw [← orig]
      simp only [changed,stop,forwardSlot,cross,↓reduceIte]
      exact b8
    simp only [routeLog,routeData,returnAt,↓reduceIte,List.append_nil,bt,bo,stop,forwardSlot,cross]
    exact ⟨_,h8,p0.join (p1.join ((p2.join p3).join p8)),success he (orig ▸ older) (orig ▸ newer) done,b8.frame,g8_rax⟩

end Lantern.Proofs.X86_64.OnTick
