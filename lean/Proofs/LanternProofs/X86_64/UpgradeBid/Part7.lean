import LanternProofs.UpgradeBid
import LanternProofs.X86_64.UpgradeBid.Basic

namespace Lantern.Proofs.X86_64.UpgradeBid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.UpgradeBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.UpgradeBid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def log7 (e : Env) (_a : Args) := [
    entry e 285 i285,
    entry e 295 i295]
def data7 (_e : Env) (a : Args) : List DataAccess := [
    wr (a.bid+27*8) 8]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 285) (bank : Copied m a 27 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 302 ∧
      Segment e s t (log7 e a) (data7 e a) ∧
      Copied m a 28 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s285 := s
  have h285 : Ready e a s285 285 := h
  have b285 : Copied m a 27 s285.mem.read := bank
  generalize st285 : step i285 s285 = s295
  obtain ⟨pc285,l285,df285,m285,d285,r285⟩ := exec285 h285.live st285.symm
  have p285 := single ha h285 i285 rfl (by decide) (by decide) st285.symm (xs:=[]) rfl
  have h295 : Ready e a s295 295 := h285.move pc285 l285 df285 m285 .rax (by simp [sysvCalleeSaved])
    r285 (by rw [r285 _ (by decide)];exact h285.slot)
  have x285 : s295.regs.get .rax = addr (955764141255734919) := by exact d285
  have b295 : Copied m a 27 s295.mem.read := by rw [m285]; exact b285
  generalize st295 : step i295 s295 = s302
  obtain ⟨pc295,l295,df295,m295,r295⟩ := exec295 h295.live st295.symm
  have loc295 : s295.regs.get .rdx + 216 = addr (a.bid+27*8) := by rw [r285 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (216)).symm
  rw [loc295] at m295
  have p295 := single ha h295 i295 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st295.symm
    (xs:=[wr (a.bid+27*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i295,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc295)
  obtain ⟨fr295,data295,same295⟩ := publish (t:=s302) h295.frame (he.wordFits (d:=27*8) (by decide))
    (output (a:=a) (j:=27) (by decide)) (n:=955764141255734919) (by decide) (by rw [m295,x285])
  have wr295 : Wrote s295.mem.read s302.mem.read (a.bid+27*8) 8 (955764141255734919) := ⟨data295.2,same295⟩
  have h302 : Ready e a s302 302 := h295.store pc295 l295 df295 r295 fr295 rfl
  have b302 := record b295 he (by decide) (by decide) wr295 (by rfl)
  exact ⟨_,
    h302,
    (p285.join p295),
    b302,
    (by rw [r295, r285 .rdi (by decide), grdi]),
    (by rw [r295, r285 .rdx (by decide), grdx]),
    (by rw [r295, r285 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
