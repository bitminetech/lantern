import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def mask2Log (e : Env) (_a : Args) : Log := [
    entry e 280 i280,
    entry e 283 i283,
    entry e 287 i287,
    entry e 291 i291]

def mask2Data (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMask2 (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 280)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if (bits a &&& 7) ≠ 7 then 319 else 293) ∧
      Segment e s t (mask2Log e a) (mask2Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s280 := s
  have h280 : Ready e a s280 280 := h
  have b280 : s280.mem.read = s.mem.read := rfl
  generalize st280 : step i280 s280 = s283
  obtain ⟨pc280,l280,df280,m280,d280,r280⟩ := exec280 h280.live st280.symm
  have p280 := single ha h280 i280 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st280.symm (xs:=[]) rfl
  have h283 : Ready e a s283 283 := h280.move pc280 l280 df280 m280 .rax (by simp [sysvCalleeSaved])
    r280 (by rw [r280 _ (by decide)];exact h280.slot)
  have x280 : s283.regs.get .rax = addr (bits a) := by rw [d280,gr10]
  have b283 : s283.mem.read = s.mem.read := by rw [m280]
  generalize st283 : step i283 s283 = s287
  obtain ⟨pc283,l283,df283,m283,d283,r283⟩ := exec283 h283.live st283.symm
  have p283 := single ha h283 i283 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st283.symm (xs:=[]) rfl
  have h287 : Ready e a s287 287 := h283.move pc283 l283 df283 m283 .rax (by simp [sysvCalleeSaved])
    r283 (by rw [r283 _ (by decide)];exact h283.slot)
  have x283 : s287.regs.get .rax = addr (bits a &&& 7) := by rw [d283,x280];exact andAddr (bits a) 7
  have b287 : s287.mem.read = s.mem.read := by rw [m283];exact b283
  generalize st287 : step i287 s287 = s291
  obtain ⟨pc287,l287,df287,m287,cf287,zf287,r287⟩ := exec287 h287.live st287.symm
  have p287 := single ha h287 i287 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st287.symm (xs:=[]) rfl
  have h291 : Ready e a s291 291 := h287.store pc287 l287 df287 r287 (by unfold Frame;rw [m287];exact h287.frame) rfl
  have b291 : s291.mem.read = s.mem.read := by rw [m287];exact b287
  obtain ⟨s293,h293,p291,m291,r291⟩ := branch291 ha h291 ((bits a &&& 7) ≠ 7) (by
      simp only [Cc.eval,zf287];rw [x283];exact notEq (show (bits a &&& 7) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 7 < 2^64 by decide))
  have b293 : s293.mem.read = s.mem.read := by rw [m291];exact b291
  exact ⟨_,
    h293,
    (((p280.join p283).join p287).join p291),
    b293,
    (by rw [r291, r287, r283 .rdi (by decide), r280 .rdi (by decide), grdi]),
    (by rw [r291, r287, r283 .rsi (by decide), r280 .rsi (by decide), grsi]),
    (by rw [r291, r287, r283 .rdx (by decide), r280 .rdx (by decide), grdx]),
    (by rw [r291, r287, r283 .r8 (by decide), r280 .r8 (by decide), gr8]),
    (by rw [r291, r287, r283 .r9 (by decide), r280 .r9 (by decide), gr9]),
    (by rw [r291, r287, r283 .r10 (by decide), r280 .r10 (by decide), gr10]),
    (by rw [r291, r287, r283 .r11 (by decide), r280 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
