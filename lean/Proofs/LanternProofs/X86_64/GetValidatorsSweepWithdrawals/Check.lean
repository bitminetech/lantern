import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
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

def checkLog (e : Env) (_a : Args) : Log := [
    entry e 366 i366,
    entry e 370 i370,
    entry e 374 i374,
    entry e 377 i377,
    entry e 380 i380,
    entry e 383 i383,
    entry e 386 i386,
    entry e 389 i389,
    entry e 393 i393]

def checkData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    rd (a.out+0) 8]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 366)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if next.toNat = 2^64-1 then 503 else 395) ∧
      Segment e s t (checkLog e a) (checkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a ws.size) ∧
      t.regs.get .rax = addr (next.toNat) := by
  let s366 := s
  have h366 : Ready e a s366 366 := h
  have b366 : s366.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st366 : step i366 s366 = s370
  obtain ⟨pc366,l366,df366,m366,d366,r366⟩ := exec366 h366.live st366.symm
  have loc366 : s366.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc366] at d366
  have p366 := single ha h366 i366 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st366.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i366,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc366)
  have h370 : Ready e a s370 370 := h366.move pc366 l366 df366 m366 .rax (by simp [sysvCalleeSaved])
    r366 (by rw [r366 _ (by decide)];exact h366.slot)
  have x366 : s370.regs.get .rax = addr (ws.size) := by exact d366.trans (readWord (s:=s366) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s366.mem.read (a.out+32) = ws.size from by rw [b366];exact pub.count.2))
  have b370 : s370.mem.read = s.mem.read := by rw [m366]
  generalize st370 : step i370 s370 = s374
  obtain ⟨pc370,l370,df370,m370,d370,r370⟩ := exec370 h370.live st370.symm
  have p370 := single ha h370 i370 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st370.symm (xs:=[]) rfl
  have h374 : Ready e a s374 374 := h370.move pc370 l370 df370 m370 .rax (by simp [sysvCalleeSaved])
    r370 (by rw [r370 _ (by decide)];exact h370.slot)
  have x370 : s374.regs.get .rax = addr (ws.size*16) := by rw [d370,x366,leftShift]
  have b374 : s374.mem.read = s.mem.read := by rw [m370];exact b370
  generalize st374 : step i374 s374 = s377
  obtain ⟨pc374,l374,df374,m374,d374,r374⟩ := exec374 h374.live st374.symm
  have p374 := single ha h374 i374 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st374.symm (xs:=[]) rfl
  have h377 : Ready e a s377 377 := h374.move pc374 l374 df374 m374 .r10 (by simp [sysvCalleeSaved])
    r374 (by rw [r374 _ (by decide)];exact h374.slot)
  have x374 : s377.regs.get .r10 = addr (a.out) := by rw [d374,r370 .r8 (by decide),r366 .r8 (by decide),gr8]
  have b377 : s377.mem.read = s.mem.read := by rw [m374];exact b374
  generalize st377 : step i377 s377 = s380
  obtain ⟨pc377,l377,df377,m377,d377,r377⟩ := exec377 h377.live st377.symm
  have p377 := single ha h377 i377 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st377.symm (xs:=[]) rfl
  have h380 : Ready e a s380 380 := h377.move pc377 l377 df377 m377 .r10 (by simp [sysvCalleeSaved])
    r377 (by rw [r377 _ (by decide)];exact h377.slot)
  have x377 : s380.regs.get .r10 = addr (a.out+ws.size*16) := by rw [d377,x374,r374 .rax (by decide),x370];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have b380 : s380.mem.read = s.mem.read := by rw [m377];exact b377
  generalize st380 : step i380 s380 = s383
  obtain ⟨pc380,l380,df380,m380,d380,r380⟩ := exec380 h380.live st380.symm
  have p380 := single ha h380 i380 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st380.symm (xs:=[]) rfl
  have h383 : Ready e a s383 383 := h380.move pc380 l380 df380 m380 .rax (by simp [sysvCalleeSaved])
    r380 (by rw [r380 _ (by decide)];exact h380.slot)
  have x380 : s383.regs.get .rax = addr (ws.size*16+ws.size*16) := by rw [d380,r377 .rax (by decide),r374 .rax (by decide),x370];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have b383 : s383.mem.read = s.mem.read := by rw [m380];exact b380
  generalize st383 : step i383 s383 = s386
  obtain ⟨pc383,l383,df383,m383,d383,r383⟩ := exec383 h383.live st383.symm
  have p383 := single ha h383 i383 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st383.symm (xs:=[]) rfl
  have h386 : Ready e a s386 386 := h383.move pc383 l383 df383 m383 .r10 (by simp [sysvCalleeSaved])
    r383 (by rw [r383 _ (by decide)];exact h383.slot)
  have x383 : s386.regs.get .r10 = addr (dest a ws.size) := by rw [d383,r380 .r10 (by decide),x377,x380];exact rowEnd a.out ws.size 16
  have b386 : s386.mem.read = s.mem.read := by rw [m383];exact b383
  generalize st386 : step i386 s386 = s389
  obtain ⟨pc386,l386,df386,m386,d386,r386⟩ := exec386 h386.live st386.symm
  have loc386 : s386.regs.get .r8 = addr (a.out+0) := by rw [r383 .r8 (by decide),r380 .r8 (by decide),r377 .r8 (by decide),r374 .r8 (by decide),r370 .r8 (by decide),r366 .r8 (by decide),gr8];rfl
  erw [loc386] at d386
  have p386 := single ha h386 i386 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st386.symm
    (xs:=[rd (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i386,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc386)
  have h389 : Ready e a s389 389 := h386.move pc386 l386 df386 m386 .rax (by simp [sysvCalleeSaved])
    r386 (by rw [r386 _ (by decide)];exact h386.slot)
  have x386 : s389.regs.get .rax = addr (next.toNat) := by exact d386.trans (readWord (s:=s386) (outSpan he (off:=0) (by decide) (by decide)).fit (show u64At s386.mem.read (a.out+0) = next.toNat from by rw [b386];exact pub.index.2))
  have b389 : s389.mem.read = s.mem.read := by rw [m386];exact b386
  generalize st389 : step i389 s389 = s393
  obtain ⟨pc389,l389,df389,m389,cf389,zf389,r389⟩ := exec389 h389.live st389.symm
  have p389 := single ha h389 i389 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st389.symm (xs:=[]) rfl
  have h393 : Ready e a s393 393 := h389.store pc389 l389 df389 r389 (by unfold Frame;rw [m389];exact h389.frame) rfl
  have b393 : s393.mem.read = s.mem.read := by rw [m389];exact b389
  obtain ⟨s395,h395,p393,m393,r393⟩ := branch393 ha h393 (next.toNat = 2^64-1) (by
      simp only [Cc.eval,zf389,x386];exact last next)
  have b395 : s395.mem.read = s.mem.read := by rw [m393];exact b393
  exact ⟨_,
    h395,
    ((((((((p366.join p370).join p374).join p377).join p380).join p383).join p386).join p389).join p393),
    b395,
    (by rw [r393, r389, r386 .rdi (by decide), r383 .rdi (by decide), r380 .rdi (by decide), r377 .rdi (by decide), r374 .rdi (by decide), r370 .rdi (by decide), r366 .rdi (by decide), grdi]),
    (by rw [r393, r389, r386 .rdx (by decide), r383 .rdx (by decide), r380 .rdx (by decide), r377 .rdx (by decide), r374 .rdx (by decide), r370 .rdx (by decide), r366 .rdx (by decide), grdx]),
    (by rw [r393, r389, r386 .r8 (by decide), r383 .r8 (by decide), r380 .r8 (by decide), r377 .r8 (by decide), r374 .r8 (by decide), r370 .r8 (by decide), r366 .r8 (by decide), gr8]),
    (by rw [r393, r389, r386 .r9 (by decide), r383 .r9 (by decide), r380 .r9 (by decide), r377 .r9 (by decide), r374 .r9 (by decide), r370 .r9 (by decide), r366 .r9 (by decide), gr9]),
    (by rw [r393, r389, r386 .r11 (by decide), r383 .r11 (by decide), r380 .r11 (by decide), r377 .r11 (by decide), r374 .r11 (by decide), r370 .r11 (by decide), r366 .r11 (by decide), gr11]),
    (by rw [r393, r389, r386 .rsi (by decide), r383 .rsi (by decide), r380 .rsi (by decide), r377 .rsi (by decide), r374 .rsi (by decide), r370 .rsi (by decide), r366 .rsi (by decide), grsi]),
    (by rw [r393, r389, r386 .rcx (by decide), r383 .rcx (by decide), r380 .rcx (by decide), r377 .rcx (by decide), r374 .rcx (by decide), r370 .rcx (by decide), r366 .rcx (by decide), grcx]),
    (by rw [r393, r389, r386 .r10 (by decide), x383]),
    (by rw [r393, r389, x386])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
