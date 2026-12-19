import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Loop

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


theorem checked (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e a s 38) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grdx : s.regs.get .rdx = addr (count a)) :
    ∃ t, Ready e a t (returnAt a) ∧
      Segment e s t (checkedLog e a) (checkedData e a) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rcx,v1_rdx⟩ := runCheck ha he h orig grdi grsi grcx grdx
  unfold checkedLog checkedData
  by_cases bad : room a < count a
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad,ite_eq_left bad]
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runOverflow ha h1 b1
    rw [returnAt,ite_eq_right valid,ite_eq_left bad]
    refine ⟨s2,h2,p1.join p2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_rax]
    unfold room at bad
    have ov : ¬a.first+count a < 2^64 := by omega
    refine ⟨by rw [mark,ite_eq_left (Nat.le_of_not_gt valid),ite_eq_right ov];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad,ite_eq_right bad]
    have ok : good a := by have := he.firstLt;unfold good;unfold room at bad;omega
    have bank : Bank m a 0 s1.mem.read := by rw [b1];exact initial ok m
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r9⟩ := runStart ha he h1 bank v1_rdi v1_rsi v1_rcx v1_rdx
    rw [returnAt,ite_eq_right valid,ite_eq_right bad]
    obtain ⟨t,ht,pw,res,frame⟩ := sweep ha he 0 (count a) (Nat.zero_add _) h2 b2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r9
    exact ⟨t,ht,p1.join (p2.join pw),res,frame⟩

theorem selected (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e a s 20) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (limit a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.used)) :
    ∃ t, Ready e a t (returnAt a) ∧
      Segment e s t (selectedLog e a) (selectedData e a) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runQueue ha he valid h orig grdi grsi grdx grcx gr8
  unfold selectedLog selectedData
  by_cases bad : space a < a.queued
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad,ite_eq_left bad]
    rw [show space a = count a from (Nat.min_eq_left (Nat.le_of_lt bad)).symm] at v1_rdx
    obtain ⟨t,ht,pw,res,frame⟩ := checked ha he valid h1 b1 v1_rdi v1_rsi v1_rcx v1_rdx
    exact ⟨t,ht,p1.join pw,res,frame⟩
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad,ite_eq_right bad]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_rdx⟩ := runTrim ha h1 b1 v1_rdi v1_rsi v1_rcx v1_r8
    have held : s2.regs.get .rdx = addr (count a) := v2_rdx.trans (congrArg addr (Nat.min_eq_right (Nat.le_of_not_gt bad)).symm)
    obtain ⟨t,ht,pw,res,frame⟩ := checked ha he valid h2 b2 v2_rdi v2_rsi v2_rcx held
    exact ⟨t,ht,p1.join (p2.join pw),res,frame⟩

theorem route (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (returnAt a) ∧
      Segment e s t (routeLog e a) (routeData e a) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runGate ha he h orig grdi grsi grdx grcx
  unfold routeLog routeData
  by_cases invalid : limit a < a.used
  · rw [ite_eq_left invalid] at h1
    rw [ite_eq_left invalid,ite_eq_left invalid]
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runInvalid ha h1 b1
    rw [returnAt,ite_eq_left invalid]
    refine ⟨s2,h2,p1.join p2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_rax]
    refine ⟨by rw [mark,ite_eq_right (Nat.not_le_of_gt invalid)];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right invalid] at h1
    rw [ite_eq_right invalid,ite_eq_right invalid]
    obtain ⟨t,ht,pw,res,frame⟩ := selected ha he invalid h1 b1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    exact ⟨t,ht,p1.join pw,res,frame⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
