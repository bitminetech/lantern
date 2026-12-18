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
def log0 (e : Env) (a : Args) := [
    entry e 0 (i0 a.preset),
    entry e 7 i7,
    entry e 10 i10]
def data0 (_e : Env) (a : Args) : List DataAccess := [
    rd (a.pre + descriptor a.preset) 8,
    wr (a.bid+0*8) 8]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0) (bank : Copied m a 0 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid)) :
    ∃ t, Ready e a t 17 ∧
      Segment e s t (log0 e a) (data0 e a) ∧
      Copied m a 1 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : Copied m a 0 s0.mem.read := bank
  have span0 : Input a (a.pre + descriptor a.preset) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st0 : step (i0 a.preset) s0 = s7
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 a.preset h0.live st0.symm
  have loc0 : s0.regs.get .rdi + addr (descriptor a.preset) = addr (a.pre + descriptor a.preset) := by rw [grdi];exact (BitVec.ofNat_add _ (descriptor a.preset)).symm
  rw [loc0] at d0
  have p0 := single ha h0 (i0 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.pre + descriptor a.preset) 8]) (by generalize a.preset = pr at loc0 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,Size.bytes,descriptor] at loc0 ⊢ <;> exact loc0)
  have h7 : Ready e a s7 7 := h0.move pc0 l0 df0 m0 .rsi (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s7.regs.get .rsi = addr (a.offset) := by exact d0.trans (readWord (s:=s0) (span0.fit he) (show u64At s0.mem.read (a.pre + descriptor a.preset) = a.offset from (fromPre he span0 b0) |>.trans he.payload))
  have b7 : Copied m a 0 s7.mem.read := by rw [m0]; exact b0
  generalize st7 : step i7 s7 = s10
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec7 h7.live st7.symm
  have p7 := single ha h7 i7 rfl (by decide) (by decide) st7.symm (xs:=[]) rfl
  have h10 : Ready e a s10 10 := h7.move pc7 l7 df7 m7 .rsi (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s10.regs.get .rsi = addr (header a) := by rw [d7,x0,r0 .rdi (by decide),grdi,BitVec.add_comm];exact (BitVec.ofNat_add _ _).symm
  have b10 : Copied m a 0 s10.mem.read := by rw [m7]; exact b7
  generalize st10 : step i10 s10 = s17
  obtain ⟨pc10,l10,df10,m10,r10⟩ := exec10 h10.live st10.symm
  have loc10 : s10.regs.get .rdx = addr (a.bid+0*8) := by rw [r7 .rdx (by decide),r0 .rdx (by decide),grdx];rfl
  rw [loc10] at m10
  have p10 := single ha h10 i10 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st10.symm
    (xs:=[wr (a.bid+0*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc10)
  obtain ⟨fr10,data10,same10⟩ := publish (t:=s17) h10.frame (he.wordFits (d:=0*8) (by decide))
    (output (a:=a) (j:=0) (by decide)) (n:=248) (by decide) m10
  have wr10 : Wrote s10.mem.read s17.mem.read (a.bid+0*8) 8 (248) := ⟨data10.2,same10⟩
  have h17 : Ready e a s17 17 := h10.store pc10 l10 df10 r10 fr10 rfl
  have b17 := record b10 he (by decide) (by decide) wr10 (by rfl)
  exact ⟨_,
    h17,
    ((p0.join p7).join p10),
    b17,
    (by rw [r10, r7 .rdi (by decide), r0 .rdi (by decide), grdi]),
    (by rw [r10, r7 .rdx (by decide), r0 .rdx (by decide), grdx]),
    (by rw [r10, x7])⟩

end Lantern.Proofs.X86_64.UpgradeBid
