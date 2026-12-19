import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def payLog (e : Env) (_a : Args) (_pos : Nat) : Log := [
    entry e 323 i323,
    entry e 327 i327,
    entry e 331 i331,
    entry e 334 i334,
    entry e 338 i338]

def payData (_e : Env) (a : Args) (pos : Nat) : List DataAccess := [
    wr (dest a pos+40) 8,
    wr (a.out+0) 8,
    wr (dest a pos+48) 8,
    wr (dest a pos+80) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a s 323)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos))
    (grax : s.regs.get .rax = addr (next.toNat)) :
    ∃ t, Ready e a t 342 ∧
      Segment e s t (payLog e a pos) (payData e a pos) ∧
      Change s.mem.read t.mem.read (opened a pos idx next amount false) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s323 := s
  have h323 : Ready e a s323 323 := h
  have b323 : s323.mem.read = s.mem.read := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  generalize st323 : step i323 s323 = s327
  obtain ⟨pc323,l323,df323,m323,r323⟩ := exec323 h323.live st323.symm
  have loc323 : s323.regs.get .r10 + 40 = addr (dest a pos+40) := by rw [gr10];exact (BitVec.ofNat_add (dest a pos) 40).symm
  rw [loc323] at m323
  have p323 := single ha h323 i323 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st323.symm
    (xs:=[wr (dest a pos+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i323,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc323)
  obtain ⟨fr323,data323,same323⟩ := publish (t:=s327) h323.frame (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (n:=next.toNat) (UInt64.toNat_lt _) (by rw [m323,grax])
  have wr323 : Wrote s323.mem.read s327.mem.read (dest a pos+40) 8 (next.toNat) := ⟨data323.2,same323⟩
  have h327 : Ready e a s327 327 := h323.store pc323 l323 df323 r323 fr323 rfl
  rw [b323] at wr323
  have b327 := (beginChange s.mem.read).push wr323 (by simp) (by simp)
  generalize st327 : step i327 s327 = s331
  obtain ⟨pc327,l327,df327,m327,d327,r327⟩ := exec327 h327.live st327.symm
  have p327 := single ha h327 i327 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st327.symm (xs:=[]) rfl
  have h331 : Ready e a s331 331 := h327.move pc327 l327 df327 m327 .rax (by simp [sysvCalleeSaved])
    r327 (by rw [r327 _ (by decide)];exact h327.slot)
  have x327 : s331.regs.get .rax = addr (next.toNat+1) := by rw [d327,r323,grax];exact (BitVec.ofNat_add next.toNat 1).symm
  have b331 := b327
  rw [← show s331.mem.read = s327.mem.read by rw [m327]] at b331
  generalize st331 : step i331 s331 = s334
  obtain ⟨pc331,l331,df331,m331,r331⟩ := exec331 h331.live st331.symm
  have loc331 : s331.regs.get .r8 = addr (a.out+0) := by rw [r327 .r8 (by decide),r323,gr8];rfl
  rw [loc331] at m331
  have p331 := single ha h331 i331 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st331.symm
    (xs:=[wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i331,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc331)
  obtain ⟨fr331,data331,same331⟩ := publish (t:=s334) h331.frame (outSpan he (off:=0) (by decide) (by decide)).fit
    (outSpan he (off:=0) (by decide) (by decide)).wr (n:=next.toNat+1) succ (by rw [m331,x327])
  have wr331 : Wrote s331.mem.read s334.mem.read (a.out+0) 8 (next.toNat+1) := ⟨data331.2,same331⟩
  have h334 : Ready e a s334 334 := h331.store pc331 l331 df331 r331 fr331 rfl
  have b334 := b331.push wr331 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st334 : step i334 s334 = s338
  obtain ⟨pc334,l334,df334,m334,r334⟩ := exec334 h334.live st334.symm
  have loc334 : s334.regs.get .r10 + 48 = addr (dest a pos+48) := by rw [r331,r327 .r10 (by decide),r323,gr10];exact (BitVec.ofNat_add (dest a pos) 48).symm
  rw [loc334] at m334
  have p334 := single ha h334 i334 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st334.symm
    (xs:=[wr (dest a pos+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i334,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc334)
  obtain ⟨fr334,data334,same334⟩ := publish (t:=s338) h334.frame (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (n:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [m334,r331,r327 .r11 (by decide),r323,gr11])
  have wr334 : Wrote s334.mem.read s338.mem.read (dest a pos+48) 8 ((named idx).toNat) := ⟨data334.2,same334⟩
  have h338 : Ready e a s338 338 := h334.store pc334 l334 df334 r334 fr334 rfl
  have b338 := b334.push wr334 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st338 : step i338 s338 = s342
  obtain ⟨pc338,l338,df338,m338,r338⟩ := exec338 h338.live st338.symm
  have loc338 : s338.regs.get .r10 + 80 = addr (dest a pos+80) := by rw [r334,r331,r327 .r10 (by decide),r323,gr10];exact (BitVec.ofNat_add (dest a pos) 80).symm
  rw [loc338] at m338
  have p338 := single ha h338 i338 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st338.symm
    (xs:=[wr (dest a pos+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i338,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc338)
  obtain ⟨fr338,data338,same338⟩ := publish (t:=s342) h338.frame (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (n:=amount.toNat) (UInt64.toNat_lt _) (by rw [m338,r334,r331,r327 .rsi (by decide),r323,grsi])
  have wr338 : Wrote s338.mem.read s342.mem.read (dest a pos+80) 8 (amount.toNat) := ⟨data338.2,same338⟩
  have h342 : Ready e a s342 342 := h338.store pc338 l338 df338 r338 fr338 rfl
  have b342 := b338.push wr338 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h342,
    ((((p323.join p327).join p331).join p334).join p338),
    b342,
    (by rw [r338, r334, r331, r327 .rdi (by decide), r323, grdi]),
    (by rw [r338, r334, r331, r327 .rdx (by decide), r323, grdx]),
    (by rw [r338, r334, r331, r327 .r8 (by decide), r323, gr8]),
    (by rw [r338, r334, r331, r327 .r9 (by decide), r323, gr9]),
    (by rw [r338, r334, r331, r327 .rcx (by decide), r323, grcx]),
    (by rw [r338, r334, r331, r327 .r10 (by decide), r323, gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
