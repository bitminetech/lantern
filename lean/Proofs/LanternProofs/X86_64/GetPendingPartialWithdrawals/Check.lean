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

def checkLog (e : Env) (_a : Args) : Log := [
    entry e 352 i352,
    entry e 356 i356,
    entry e 360 i360,
    entry e 363 i363,
    entry e 366 i366,
    entry e 369 i369,
    entry e 372 i372,
    entry e 375 i375,
    entry e 379 i379]

def checkData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    rd (a.out+0) 8]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 352)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if next.toNat = 2^64-1 then 477 else 381) ∧
      Segment e s t (checkLog e a) (checkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a ws.size) ∧
      t.regs.get .rax = addr (next.toNat) := by
  let s352 := s
  have h352 : Ready e a s352 352 := h
  have b352 : s352.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st352 : step i352 s352 = s356
  obtain ⟨pc352,l352,df352,m352,d352,r352⟩ := exec352 h352.live st352.symm
  have loc352 : s352.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc352] at d352
  have p352 := single ha h352 i352 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st352.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i352,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc352)
  have h356 : Ready e a s356 356 := h352.move pc352 l352 df352 m352 .rax (by simp [sysvCalleeSaved])
    r352 (by rw [r352 _ (by decide)];exact h352.slot)
  have x352 : s356.regs.get .rax = addr (ws.size) := by exact d352.trans (readWord (s:=s352) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s352.mem.read (a.out+32) = ws.size from by rw [b352];exact pub.count.2))
  have b356 : s356.mem.read = s.mem.read := by rw [m352]
  generalize st356 : step i356 s356 = s360
  obtain ⟨pc356,l356,df356,m356,d356,r356⟩ := exec356 h356.live st356.symm
  have p356 := single ha h356 i356 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st356.symm (xs:=[]) rfl
  have h360 : Ready e a s360 360 := h356.move pc356 l356 df356 m356 .rax (by simp [sysvCalleeSaved])
    r356 (by rw [r356 _ (by decide)];exact h356.slot)
  have x356 : s360.regs.get .rax = addr (ws.size*16) := by rw [d356,x352,leftShift]
  have b360 : s360.mem.read = s.mem.read := by rw [m356];exact b356
  generalize st360 : step i360 s360 = s363
  obtain ⟨pc360,l360,df360,m360,d360,r360⟩ := exec360 h360.live st360.symm
  have p360 := single ha h360 i360 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st360.symm (xs:=[]) rfl
  have h363 : Ready e a s363 363 := h360.move pc360 l360 df360 m360 .r10 (by simp [sysvCalleeSaved])
    r360 (by rw [r360 _ (by decide)];exact h360.slot)
  have x360 : s363.regs.get .r10 = addr (a.out) := by rw [d360,r356 .r8 (by decide),r352 .r8 (by decide),gr8]
  have b363 : s363.mem.read = s.mem.read := by rw [m360];exact b360
  generalize st363 : step i363 s363 = s366
  obtain ⟨pc363,l363,df363,m363,d363,r363⟩ := exec363 h363.live st363.symm
  have p363 := single ha h363 i363 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st363.symm (xs:=[]) rfl
  have h366 : Ready e a s366 366 := h363.move pc363 l363 df363 m363 .r10 (by simp [sysvCalleeSaved])
    r363 (by rw [r363 _ (by decide)];exact h363.slot)
  have x363 : s366.regs.get .r10 = addr (a.out+ws.size*16) := by rw [d363,x360,r360 .rax (by decide),x356];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have b366 : s366.mem.read = s.mem.read := by rw [m363];exact b363
  generalize st366 : step i366 s366 = s369
  obtain ⟨pc366,l366,df366,m366,d366,r366⟩ := exec366 h366.live st366.symm
  have p366 := single ha h366 i366 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st366.symm (xs:=[]) rfl
  have h369 : Ready e a s369 369 := h366.move pc366 l366 df366 m366 .rax (by simp [sysvCalleeSaved])
    r366 (by rw [r366 _ (by decide)];exact h366.slot)
  have x366 : s369.regs.get .rax = addr (ws.size*16+ws.size*16) := by rw [d366,r363 .rax (by decide),r360 .rax (by decide),x356];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have b369 : s369.mem.read = s.mem.read := by rw [m366];exact b366
  generalize st369 : step i369 s369 = s372
  obtain ⟨pc369,l369,df369,m369,d369,r369⟩ := exec369 h369.live st369.symm
  have p369 := single ha h369 i369 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st369.symm (xs:=[]) rfl
  have h372 : Ready e a s372 372 := h369.move pc369 l369 df369 m369 .r10 (by simp [sysvCalleeSaved])
    r369 (by rw [r369 _ (by decide)];exact h369.slot)
  have x369 : s372.regs.get .r10 = addr (dest a ws.size) := by rw [d369,r366 .r10 (by decide),x363,x366];exact rowEnd a.out ws.size 16
  have b372 : s372.mem.read = s.mem.read := by rw [m369];exact b369
  generalize st372 : step i372 s372 = s375
  obtain ⟨pc372,l372,df372,m372,d372,r372⟩ := exec372 h372.live st372.symm
  have loc372 : s372.regs.get .r8 = addr (a.out+0) := by rw [r369 .r8 (by decide),r366 .r8 (by decide),r363 .r8 (by decide),r360 .r8 (by decide),r356 .r8 (by decide),r352 .r8 (by decide),gr8];rfl
  erw [loc372] at d372
  have p372 := single ha h372 i372 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st372.symm
    (xs:=[rd (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i372,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc372)
  have h375 : Ready e a s375 375 := h372.move pc372 l372 df372 m372 .rax (by simp [sysvCalleeSaved])
    r372 (by rw [r372 _ (by decide)];exact h372.slot)
  have x372 : s375.regs.get .rax = addr (next.toNat) := by exact d372.trans (readWord (s:=s372) (outSpan he (off:=0) (by decide) (by decide)).fit (show u64At s372.mem.read (a.out+0) = next.toNat from by rw [b372];exact pub.index.2))
  have b375 : s375.mem.read = s.mem.read := by rw [m372];exact b372
  generalize st375 : step i375 s375 = s379
  obtain ⟨pc375,l375,df375,m375,cf375,zf375,r375⟩ := exec375 h375.live st375.symm
  have p375 := single ha h375 i375 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st375.symm (xs:=[]) rfl
  have h379 : Ready e a s379 379 := h375.store pc375 l375 df375 r375 (by unfold Frame;rw [m375];exact h375.frame) rfl
  have b379 : s379.mem.read = s.mem.read := by rw [m375];exact b375
  obtain ⟨s381,h381,p379,m379,r379⟩ := branch379 ha h379 (next.toNat = 2^64-1) (by
      simp only [Cc.eval,zf375,x372];exact last next)
  have b381 : s381.mem.read = s.mem.read := by rw [m379];exact b379
  exact ⟨_,
    h381,
    ((((((((p352.join p356).join p360).join p363).join p366).join p369).join p372).join p375).join p379),
    b381,
    (by rw [r379, r375, r372 .rdi (by decide), r369 .rdi (by decide), r366 .rdi (by decide), r363 .rdi (by decide), r360 .rdi (by decide), r356 .rdi (by decide), r352 .rdi (by decide), grdi]),
    (by rw [r379, r375, r372 .rdx (by decide), r369 .rdx (by decide), r366 .rdx (by decide), r363 .rdx (by decide), r360 .rdx (by decide), r356 .rdx (by decide), r352 .rdx (by decide), grdx]),
    (by rw [r379, r375, r372 .r8 (by decide), r369 .r8 (by decide), r366 .r8 (by decide), r363 .r8 (by decide), r360 .r8 (by decide), r356 .r8 (by decide), r352 .r8 (by decide), gr8]),
    (by rw [r379, r375, r372 .r9 (by decide), r369 .r9 (by decide), r366 .r9 (by decide), r363 .r9 (by decide), r360 .r9 (by decide), r356 .r9 (by decide), r352 .r9 (by decide), gr9]),
    (by rw [r379, r375, r372 .r11 (by decide), r369 .r11 (by decide), r366 .r11 (by decide), r363 .r11 (by decide), r360 .r11 (by decide), r356 .r11 (by decide), r352 .r11 (by decide), gr11]),
    (by rw [r379, r375, r372 .rsi (by decide), r369 .rsi (by decide), r366 .rsi (by decide), r363 .rsi (by decide), r360 .rsi (by decide), r356 .rsi (by decide), r352 .rsi (by decide), grsi]),
    (by rw [r379, r375, r372 .rcx (by decide), r369 .rcx (by decide), r366 .rcx (by decide), r363 .rcx (by decide), r360 .rcx (by decide), r356 .rcx (by decide), r352 .rcx (by decide), grcx]),
    (by rw [r379, r375, r372 .r10 (by decide), x369]),
    (by rw [r379, r375, x372])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
