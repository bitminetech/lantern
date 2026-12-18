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
def log10 (e : Env) (_a : Args) := [
    entry e 336 i336,
    entry e 346 i346,
    entry e 353 i353]
def data10 (_e : Env) (a : Args) : List DataAccess := [
    wr (a.bid+30*8) 8]

theorem run10 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 336) (bank : Copied m a 30 s.mem.read)
    (grdx : s.regs.get .rdx = addr (a.bid)) :
    ∃ t, Ready e a t 355 ∧
      Segment e s t (log10 e a) (data10 e a) ∧
      Copied m a 31 t.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s336 := s
  have h336 : Ready e a s336 336 := h
  have b336 : Copied m a 30 s336.mem.read := bank
  generalize st336 : step i336 s336 = s346
  obtain ⟨pc336,l336,df336,m336,d336,r336⟩ := exec336 h336.live st336.symm
  have p336 := single ha h336 i336 rfl (by decide) (by decide) st336.symm (xs:=[]) rfl
  have h346 : Ready e a s346 346 := h336.move pc336 l336 df336 m336 .rax (by simp [sysvCalleeSaved])
    r336 (by rw [r336 _ (by decide)];exact h336.slot)
  have x336 : s346.regs.get .rax = addr (2568362398322800887) := by exact d336
  have b346 : Copied m a 30 s346.mem.read := by rw [m336]; exact b336
  generalize st346 : step i346 s346 = s353
  obtain ⟨pc346,l346,df346,m346,r346⟩ := exec346 h346.live st346.symm
  have loc346 : s346.regs.get .rdx + 240 = addr (a.bid+30*8) := by rw [r336 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (240)).symm
  rw [loc346] at m346
  have p346 := single ha h346 i346 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st346.symm
    (xs:=[wr (a.bid+30*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i346,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc346)
  obtain ⟨fr346,data346,same346⟩ := publish (t:=s353) h346.frame (he.wordFits (d:=30*8) (by decide))
    (output (a:=a) (j:=30) (by decide)) (n:=2568362398322800887) (by decide) (by rw [m346,x336])
  have wr346 : Wrote s346.mem.read s353.mem.read (a.bid+30*8) 8 (2568362398322800887) := ⟨data346.2,same346⟩
  have h353 : Ready e a s353 353 := h346.store pc346 l346 df346 r346 fr346 rfl
  have b353 := record b346 he (by decide) (by decide) wr346 (by rfl)
  generalize st353 : step i353 s353 = s355
  obtain ⟨pc353,l353,df353,m353,d353,r353⟩ := exec353 h353.live st353.symm
  have p353 := single ha h353 i353 rfl (by decide) (by decide) st353.symm (xs:=[]) rfl
  have h355 : Ready e a s355 355 := h353.move pc353 l353 df353 m353 .rax (by simp [sysvCalleeSaved])
    r353 (by rw [r353 _ (by decide)];exact h353.slot)
  have x353 : s355.regs.get .rax = addr (0) := by exact d353
  have b355 : Copied m a 31 s355.mem.read := by rw [m353]; exact b353
  exact ⟨_,
    h355,
    ((p336.join p346).join p353),
    b355,
    x353⟩

end Lantern.Proofs.X86_64.UpgradeBid
