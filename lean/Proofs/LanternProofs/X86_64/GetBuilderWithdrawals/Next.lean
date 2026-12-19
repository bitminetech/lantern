import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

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

def nextLog (e : Env) (_a : Args) : Log := [
    entry e 164 i164,
    entry e 168 i168,
    entry e 172 i172,
    entry e 176 i176,
    entry e 180 i180]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a)
    (h : Ready e a s 164) (orig : Bank m a (5 + idx*6+6) s.mem.read)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (a.first + idx))
    (grdx : s.regs.get .rdx = addr (n+1))
    (grcx : s.regs.get .rcx = addr (dest a idx))
    (gr9 : s.regs.get .r9 = addr (2^40)) :
    ∃ t, Ready e a t 113 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      Bank m a (5 + idx*6+6) t.mem.read ∧
      t.regs.get .rdi = addr (source a (idx+1)) ∧
      t.regs.get .rsi = addr (a.first+(idx+1)) ∧
      t.regs.get .rdx = addr (n) ∧
      t.regs.get .rcx = addr (dest a (idx+1)) ∧
      t.regs.get .r9 = addr (2^40) := by
  let s164 := s
  have h164 : Ready e a s164 164 := h
  have b164 : Bank m a (5 + idx*6+6) s164.mem.read := orig
  generalize st164 : step i164 s164 = s168
  obtain ⟨pc164,l164,df164,m164,d164,r164⟩ := exec164 h164.live st164.symm
  have p164 := single ha h164 i164 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st164.symm (xs:=[]) rfl
  have h168 : Ready e a s168 168 := h164.move pc164 l164 df164 m164 .rdi (by simp [sysvCalleeSaved])
    r164 (by rw [r164 _ (by decide)];exact h164.slot)
  have x164 : s168.regs.get .rdi = addr (source a (idx+1)) := by rw [d164,grdi];exact nextSource a idx
  have b168 : Bank m a (5 + idx*6+6) s168.mem.read := by rw [m164];exact b164
  generalize st168 : step i168 s168 = s172
  obtain ⟨pc168,l168,df168,m168,d168,r168⟩ := exec168 h168.live st168.symm
  have p168 := single ha h168 i168 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st168.symm (xs:=[]) rfl
  have h172 : Ready e a s172 172 := h168.move pc168 l168 df168 m168 .rcx (by simp [sysvCalleeSaved])
    r168 (by rw [r168 _ (by decide)];exact h168.slot)
  have x168 : s172.regs.get .rcx = addr (dest a (idx+1)) := by rw [d168,r164 .rcx (by decide),grcx];exact nextDest a idx
  have b172 : Bank m a (5 + idx*6+6) s172.mem.read := by rw [m168];exact b168
  generalize st172 : step i172 s172 = s176
  obtain ⟨pc172,l172,df172,m172,d172,r172⟩ := exec172 h172.live st172.symm
  have p172 := single ha h172 i172 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st172.symm (xs:=[]) rfl
  have h176 : Ready e a s176 176 := h172.move pc172 l172 df172 m172 .rsi (by simp [sysvCalleeSaved])
    r172 (by rw [r172 _ (by decide)];exact h172.slot)
  have x172 : s176.regs.get .rsi = addr (a.first+(idx+1)) := by rw [d172,r168 .rsi (by decide),r164 .rsi (by decide),grsi];exact nextNumber a idx
  have b176 : Bank m a (5 + idx*6+6) s176.mem.read := by rw [m172];exact b172
  generalize st176 : step i176 s176 = s180
  obtain ⟨pc176,l176,df176,m176,d176,r176⟩ := exec176 h176.live st176.symm
  have p176 := single ha h176 i176 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st176.symm (xs:=[]) rfl
  have h180 : Ready e a s180 180 := h176.move pc176 l176 df176 m176 .rdx (by simp [sysvCalleeSaved])
    r176 (by rw [r176 _ (by decide)];exact h176.slot)
  have x176 : s180.regs.get .rdx = addr (n) := by rw [d176,r172 .rdx (by decide),r168 .rdx (by decide),r164 .rdx (by decide),grdx,AddBuilderToRegistry.decOne]
  have b180 : Bank m a (5 + idx*6+6) s180.mem.read := by rw [m176];exact b176
  obtain ⟨s182,h182,p180,m180,r180⟩ := back ha h180
  have b182 : Bank m a (5 + idx*6+6) s182.mem.read := by rw [m180];exact b180
  exact ⟨_,
    h182,
    ((((p164.join p168).join p172).join p176).join p180),
    b182,
    (by rw [r180, r176 .rdi (by decide), r172 .rdi (by decide), r168 .rdi (by decide), x164]),
    (by rw [r180, r176 .rsi (by decide), x172]),
    (by rw [r180, x176]),
    (by rw [r180, r176 .rcx (by decide), r172 .rcx (by decide), x168]),
    (by rw [r180, r176 .r9 (by decide), r172 .r9 (by decide), r168 .r9 (by decide), r164 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
