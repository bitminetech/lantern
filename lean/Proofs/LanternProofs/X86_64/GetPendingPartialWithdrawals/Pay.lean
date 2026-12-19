import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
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
    entry e 381 i381,
    entry e 385 i385,
    entry e 389 i389,
    entry e 392 i392,
    entry e 396 i396]

def payData (_e : Env) (a : Args) (pos : Nat) : List DataAccess := [
    wr (dest a pos+40) 8,
    wr (a.out+0) 8,
    wr (dest a pos+48) 8,
    wr (dest a pos+80) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a s 381)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (dest a pos))
    (grax : s.regs.get .rax = addr (next.toNat)) :
    ∃ t, Ready e a t 400 ∧
      Segment e s t (payLog e a pos) (payData e a pos) ∧
      Change s.mem.read t.mem.read (opened a pos idx next amount false) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a pos) := by
  let s381 := s
  have h381 : Ready e a s381 381 := h
  have b381 : s381.mem.read = s.mem.read := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  generalize st381 : step i381 s381 = s385
  obtain ⟨pc381,l381,df381,m381,r381⟩ := exec381 h381.live st381.symm
  have loc381 : s381.regs.get .r10 + 40 = addr (dest a pos+40) := by rw [gr10];exact (BitVec.ofNat_add (dest a pos) 40).symm
  rw [loc381] at m381
  have p381 := single ha h381 i381 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st381.symm
    (xs:=[wr (dest a pos+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i381,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc381)
  obtain ⟨fr381,data381,same381⟩ := publish (t:=s385) h381.frame (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (n:=next.toNat) (UInt64.toNat_lt _) (by rw [m381,grax])
  have wr381 : Wrote s381.mem.read s385.mem.read (dest a pos+40) 8 (next.toNat) := ⟨data381.2,same381⟩
  have h385 : Ready e a s385 385 := h381.store pc381 l381 df381 r381 fr381 rfl
  rw [b381] at wr381
  have b385 := (beginChange s.mem.read).push wr381 (by simp) (by simp)
  generalize st385 : step i385 s385 = s389
  obtain ⟨pc385,l385,df385,m385,d385,r385⟩ := exec385 h385.live st385.symm
  have p385 := single ha h385 i385 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st385.symm (xs:=[]) rfl
  have h389 : Ready e a s389 389 := h385.move pc385 l385 df385 m385 .rax (by simp [sysvCalleeSaved])
    r385 (by rw [r385 _ (by decide)];exact h385.slot)
  have x385 : s389.regs.get .rax = addr (next.toNat+1) := by rw [d385,r381,grax];exact (BitVec.ofNat_add next.toNat 1).symm
  have b389 := b385
  rw [← show s389.mem.read = s385.mem.read by rw [m385]] at b389
  generalize st389 : step i389 s389 = s392
  obtain ⟨pc389,l389,df389,m389,r389⟩ := exec389 h389.live st389.symm
  have loc389 : s389.regs.get .r8 = addr (a.out+0) := by rw [r385 .r8 (by decide),r381,gr8];rfl
  rw [loc389] at m389
  have p389 := single ha h389 i389 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st389.symm
    (xs:=[wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i389,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc389)
  obtain ⟨fr389,data389,same389⟩ := publish (t:=s392) h389.frame (outSpan he (off:=0) (by decide) (by decide)).fit
    (outSpan he (off:=0) (by decide) (by decide)).wr (n:=next.toNat+1) succ (by rw [m389,x385])
  have wr389 : Wrote s389.mem.read s392.mem.read (a.out+0) 8 (next.toNat+1) := ⟨data389.2,same389⟩
  have h392 : Ready e a s392 392 := h389.store pc389 l389 df389 r389 fr389 rfl
  have b392 := b389.push wr389 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st392 : step i392 s392 = s396
  obtain ⟨pc392,l392,df392,m392,r392⟩ := exec392 h392.live st392.symm
  have loc392 : s392.regs.get .r10 + 48 = addr (dest a pos+48) := by rw [r389,r385 .r10 (by decide),r381,gr10];exact (BitVec.ofNat_add (dest a pos) 48).symm
  rw [loc392] at m392
  have p392 := single ha h392 i392 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st392.symm
    (xs:=[wr (dest a pos+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i392,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc392)
  obtain ⟨fr392,data392,same392⟩ := publish (t:=s396) h392.frame (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (n:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [m392,r389,r385 .r11 (by decide),r381,gr11])
  have wr392 : Wrote s392.mem.read s396.mem.read (dest a pos+48) 8 ((named idx).toNat) := ⟨data392.2,same392⟩
  have h396 : Ready e a s396 396 := h392.store pc392 l392 df392 r392 fr392 rfl
  have b396 := b392.push wr392 (by simp [dest];omega) (by simp [Fits,dest];omega)
  generalize st396 : step i396 s396 = s400
  obtain ⟨pc396,l396,df396,m396,r396⟩ := exec396 h396.live st396.symm
  have loc396 : s396.regs.get .r10 + 80 = addr (dest a pos+80) := by rw [r392,r389,r385 .r10 (by decide),r381,gr10];exact (BitVec.ofNat_add (dest a pos) 80).symm
  rw [loc396] at m396
  have p396 := single ha h396 i396 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st396.symm
    (xs:=[wr (dest a pos+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i396,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc396)
  obtain ⟨fr396,data396,same396⟩ := publish (t:=s400) h396.frame (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (n:=amount.toNat) (UInt64.toNat_lt _) (by rw [m396,r392,r389,r385 .rsi (by decide),r381,grsi])
  have wr396 : Wrote s396.mem.read s400.mem.read (dest a pos+80) 8 (amount.toNat) := ⟨data396.2,same396⟩
  have h400 : Ready e a s400 400 := h396.store pc396 l396 df396 r396 fr396 rfl
  have b400 := b396.push wr396 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h400,
    ((((p381.join p385).join p389).join p392).join p396),
    b400,
    (by rw [r396, r392, r389, r385 .rdi (by decide), r381, grdi]),
    (by rw [r396, r392, r389, r385 .rdx (by decide), r381, grdx]),
    (by rw [r396, r392, r389, r385 .r8 (by decide), r381, gr8]),
    (by rw [r396, r392, r389, r385 .r9 (by decide), r381, gr9]),
    (by rw [r396, r392, r389, r385 .rcx (by decide), r381, grcx]),
    (by rw [r396, r392, r389, r385 .r10 (by decide), r381, gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
