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
def log8 (e : Env) (_a : Args) := [
    entry e 302 i302,
    entry e 312 i312]
def data8 (_e : Env) (a : Args) : List DataAccess := [
    wr (a.bid+28*8) 8]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 302) (bank : Copied m a 28 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 319 ∧
      Segment e s t (log8 e a) (data8 e a) ∧
      Copied m a 29 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s302 := s
  have h302 : Ready e a s302 302 := h
  have b302 : Copied m a 28 s302.mem.read := bank
  generalize st302 : step i302 s302 = s312
  obtain ⟨pc302,l302,df302,m302,d302,r302⟩ := exec302 h302.live st302.symm
  have p302 := single ha h302 i302 rfl (by decide) (by decide) st302.symm (xs:=[]) rfl
  have h312 : Ready e a s312 312 := h302.move pc302 l302 df302 m302 .rax (by simp [sysvCalleeSaved])
    r302 (by rw [r302 _ (by decide)];exact h302.slot)
  have x302 : s312.regs.get .rax = addr (14854945992036800264) := by exact d302
  have b312 : Copied m a 28 s312.mem.read := by rw [m302]; exact b302
  generalize st312 : step i312 s312 = s319
  obtain ⟨pc312,l312,df312,m312,r312⟩ := exec312 h312.live st312.symm
  have loc312 : s312.regs.get .rdx + 224 = addr (a.bid+28*8) := by rw [r302 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (224)).symm
  rw [loc312] at m312
  have p312 := single ha h312 i312 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st312.symm
    (xs:=[wr (a.bid+28*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i312,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc312)
  obtain ⟨fr312,data312,same312⟩ := publish (t:=s319) h312.frame (he.wordFits (d:=28*8) (by decide))
    (output (a:=a) (j:=28) (by decide)) (n:=14854945992036800264) (by decide) (by rw [m312,x302])
  have wr312 : Wrote s312.mem.read s319.mem.read (a.bid+28*8) 8 (14854945992036800264) := ⟨data312.2,same312⟩
  have h319 : Ready e a s319 319 := h312.store pc312 l312 df312 r312 fr312 rfl
  have b319 := record b312 he (by decide) (by decide) wr312 (by rfl)
  exact ⟨_,
    h319,
    (p302.join p312),
    b319,
    (by rw [r312, r302 .rdi (by decide), grdi]),
    (by rw [r312, r302 .rdx (by decide), grdx]),
    (by rw [r312, r302 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
