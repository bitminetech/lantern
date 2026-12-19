import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def payLog (e : Env) (_a : Args) (_pos : Nat) : Log := [
    entry e 395 i395,
    entry e 399 i399,
    entry e 403 i403,
    entry e 406 i406,
    entry e 410 i410]

def payData (_e : Env) (a : Args) (pos : Nat) : List DataAccess := [
    wr (dest a pos+40) 8,
    wr (a.out+0) 8,
    wr (dest a pos+48) 8,
    wr (dest a pos+80) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a s 395)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos))
    (grax : s.regs.get .rax = addr (next.toNat)) :
    ∃ t, Ready e a t 414 ∧
      Segment e s t (payLog e a pos) (payData e a pos) ∧
      Change s.mem.read t.mem.read (opened a pos idx next amount false) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s395 := s
  have h395 : Ready e a s395 395 := h
  have b395 : s395.mem.read = s.mem.read := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  generalize st395 : step i395 s395 = s399
  obtain ⟨pc395,l395,df395,m395,r395⟩ := exec395 h395.live st395.symm
  have loc395 : s395.regs.get .r10 + 40 = addr (dest a pos+40) := by rw [gr10];exact (BitVec.ofNat_add (dest a pos) 40).symm
  rw [loc395] at m395
  have p395 := single ha h395 i395 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st395.symm
    (xs:=[wr (dest a pos+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i395,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc395)
  obtain ⟨fr395,data395,same395⟩ := publish (t:=s399) h395.frame (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (n:=next.toNat) (UInt64.toNat_lt _) (by rw [m395,grax])
  have wr395 : Wrote s395.mem.read s399.mem.read (dest a pos+40) 8 (next.toNat) := ⟨data395.2,same395⟩
  have h399 : Ready e a s399 399 := h395.store pc395 l395 df395 r395 fr395 rfl
  rw [b395] at wr395
  have b399 := (beginChange s.mem.read).push wr395 (by simp) (by simp)
  generalize st399 : step i399 s399 = s403
  obtain ⟨pc399,l399,df399,m399,d399,r399⟩ := exec399 h399.live st399.symm
  have p399 := single ha h399 i399 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st399.symm (xs:=[]) rfl
  have h403 : Ready e a s403 403 := h399.move pc399 l399 df399 m399 .rax (by simp [sysvCalleeSaved])
    r399 (by rw [r399 _ (by decide)];exact h399.slot)
  have x399 : s403.regs.get .rax = addr (next.toNat+1) := by rw [d399,r395,grax];exact (BitVec.ofNat_add next.toNat 1).symm
  have b403 := b399
  rw [← show s403.mem.read = s399.mem.read by rw [m399]] at b403
  generalize st403 : step i403 s403 = s406
  obtain ⟨pc403,l403,df403,m403,r403⟩ := exec403 h403.live st403.symm
  have loc403 : s403.regs.get .r8 = addr (a.out+0) := by rw [r399 .r8 (by decide),r395,gr8];rfl
  rw [loc403] at m403
  have p403 := single ha h403 i403 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st403.symm
    (xs:=[wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i403,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc403)
  obtain ⟨fr403,data403,same403⟩ := publish (t:=s406) h403.frame (outSpan he (off:=0) (by decide) (by decide)).fit
    (outSpan he (off:=0) (by decide) (by decide)).wr (n:=next.toNat+1) succ (by rw [m403,x399])
  have wr403 : Wrote s403.mem.read s406.mem.read (a.out+0) 8 (next.toNat+1) := ⟨data403.2,same403⟩
  have h406 : Ready e a s406 406 := h403.store pc403 l403 df403 r403 fr403 rfl
  have b406 := b403.push wr403 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st406 : step i406 s406 = s410
  obtain ⟨pc406,l406,df406,m406,r406⟩ := exec406 h406.live st406.symm
  have loc406 : s406.regs.get .r10 + 48 = addr (dest a pos+48) := by rw [r403,r399 .r10 (by decide),r395,gr10];exact (BitVec.ofNat_add (dest a pos) 48).symm
  rw [loc406] at m406
  have p406 := single ha h406 i406 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st406.symm
    (xs:=[wr (dest a pos+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i406,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc406)
  obtain ⟨fr406,data406,same406⟩ := publish (t:=s410) h406.frame (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (n:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [m406,r403,r399 .r11 (by decide),r395,gr11])
  have wr406 : Wrote s406.mem.read s410.mem.read (dest a pos+48) 8 ((named idx).toNat) := ⟨data406.2,same406⟩
  have h410 : Ready e a s410 410 := h406.store pc406 l406 df406 r406 fr406 rfl
  have b410 := b406.push wr406 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st410 : step i410 s410 = s414
  obtain ⟨pc410,l410,df410,m410,r410⟩ := exec410 h410.live st410.symm
  have loc410 : s410.regs.get .r10 + 80 = addr (dest a pos+80) := by rw [r406,r403,r399 .r10 (by decide),r395,gr10];exact (BitVec.ofNat_add (dest a pos) 80).symm
  rw [loc410] at m410
  have p410 := single ha h410 i410 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st410.symm
    (xs:=[wr (dest a pos+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i410,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc410)
  obtain ⟨fr410,data410,same410⟩ := publish (t:=s414) h410.frame (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (n:=amount.toNat) (UInt64.toNat_lt _) (by rw [m410,r406,r403,r399 .rsi (by decide),r395,grsi])
  have wr410 : Wrote s410.mem.read s414.mem.read (dest a pos+80) 8 (amount.toNat) := ⟨data410.2,same410⟩
  have h414 : Ready e a s414 414 := h410.store pc410 l410 df410 r410 fr410 rfl
  have b414 := b410.push wr410 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h414,
    ((((p395.join p399).join p403).join p406).join p410),
    b414,
    (by rw [r410, r406, r403, r399 .rdi (by decide), r395, grdi]),
    (by rw [r410, r406, r403, r399 .rdx (by decide), r395, grdx]),
    (by rw [r410, r406, r403, r399 .r8 (by decide), r395, gr8]),
    (by rw [r410, r406, r403, r399 .r9 (by decide), r395, gr9]),
    (by rw [r410, r406, r403, r399 .rcx (by decide), r395, grcx]),
    (by rw [r410, r406, r403, r399 .r10 (by decide), r395, gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
