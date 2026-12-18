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
def log9 (e : Env) (_a : Args) := [
    entry e 319 i319,
    entry e 329 i329]
def data9 (_e : Env) (a : Args) : List DataAccess := [
    wr (a.bid+29*8) 8]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 319) (bank : Copied m a 29 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 336 ∧
      Segment e s t (log9 e a) (data9 e a) ∧
      Copied m a 30 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s319 := s
  have h319 : Ready e a s319 319 := h
  have b319 : Copied m a 29 s319.mem.read := bank
  generalize st319 : step i319 s319 = s329
  obtain ⟨pc319,l319,df319,m319,d319,r319⟩ := exec319 h319.live st319.symm
  have p319 := single ha h319 i319 rfl (by decide) (by decide) st319.symm (xs:=[]) rfl
  have h329 : Ready e a s329 329 := h319.move pc319 l319 df319 m319 .rax (by simp [sysvCalleeSaved])
    r319 (by rw [r319 _ (by decide)];exact h319.slot)
  have x319 : s329.regs.get .rax = addr (6714370975822117583) := by exact d319
  have b329 : Copied m a 29 s329.mem.read := by rw [m319]; exact b319
  generalize st329 : step i329 s329 = s336
  obtain ⟨pc329,l329,df329,m329,r329⟩ := exec329 h329.live st329.symm
  have loc329 : s329.regs.get .rdx + 232 = addr (a.bid+29*8) := by rw [r319 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (232)).symm
  rw [loc329] at m329
  have p329 := single ha h329 i329 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st329.symm
    (xs:=[wr (a.bid+29*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i329,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc329)
  obtain ⟨fr329,data329,same329⟩ := publish (t:=s336) h329.frame (he.wordFits (d:=29*8) (by decide))
    (output (a:=a) (j:=29) (by decide)) (n:=6714370975822117583) (by decide) (by rw [m329,x319])
  have wr329 : Wrote s329.mem.read s336.mem.read (a.bid+29*8) 8 (6714370975822117583) := ⟨data329.2,same329⟩
  have h336 : Ready e a s336 336 := h329.store pc329 l329 df329 r329 fr329 rfl
  have b336 := record b329 he (by decide) (by decide) wr329 (by rfl)
  exact ⟨_,
    h336,
    (p319.join p329),
    b336,
    (by rw [r329, r319 .rdi (by decide), grdi]),
    (by rw [r329, r319 .rdx (by decide), grdx]),
    (by rw [r329, r319 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
