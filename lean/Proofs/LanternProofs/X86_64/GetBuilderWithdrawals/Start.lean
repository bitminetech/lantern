import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def startLog (e : Env) (a : Args) : Log := [
    entry e 60 (i60 a.preset),
    entry e 67 i67,
    entry e 70 i70,
    entry e 73 i73,
    entry e 76 i76,
    entry e 79 i79,
    entry e 83 (i83 a.preset),
    entry e 91 i91,
    entry e 99 i99,
    entry e 103 i103]

def startData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+0) 8,
    wr (a.out+0) 8,
    wr (a.out+8) 8,
    wr (a.out+16) 8,
    wr (a.out+24) 8,
    wr (a.out+32) 8]


theorem runStart (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 60) (orig : Bank m a (0) s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.first))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grdx : s.regs.get .rdx = addr (count a)) :
    ∃ t, Ready e a t 113 ∧
      Segment e s t (startLog e a) (startData e a) ∧
      Bank m a (5) t.mem.read ∧
      t.regs.get .rdi = addr (source a 0) ∧
      t.regs.get .rsi = addr (a.first) ∧
      t.regs.get .rdx = addr (count a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (2^40) := by
  let s60 := s
  have h60 : Ready e a s60 60 := h
  have b60 : Bank m a (0) s60.mem.read := orig
  generalize st60 : step (i60 a.preset) s60 = s67
  obtain ⟨pc60,l60,df60,m60,d60,r60⟩ := exec60 a.preset h60.live st60.symm
  have loc60 : s60.regs.get .rdi + addr (AddBuilderToRegistry.lastField a.preset) = addr (field a+0) := by rw [grdi];exact (BitVec.ofNat_add a.state (AddBuilderToRegistry.lastField a.preset)).symm
  rw [loc60] at d60
  have p60 := single ha h60 (i60 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st60.symm
    (xs:=[rd (field a+0) 8]) (by generalize a.preset = pr at loc60 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc60 ⊢ <;> exact loc60)
  have h67 : Ready e a s67 67 := h60.move pc60 l60 df60 m60 .r8 (by simp [sysvCalleeSaved])
    r60 (by rw [r60 _ (by decide)];exact h60.slot)
  have x60 : s67.regs.get .r8 = addr (a.offset) := by exact d60.trans (readWord (s:=s60) (fieldSpan he 0 (.inl rfl)).fit (show u64At s60.mem.read (field a+0) = a.offset from (b60.read he (fieldSpan he 0 (.inl rfl))).trans he.start))
  have b67 : Bank m a (0) s67.mem.read := by rw [m60];exact b60
  generalize st67 : step i67 s67 = s70
  obtain ⟨pc67,l67,df67,m67,d67,r67⟩ := exec67 h67.live st67.symm
  have p67 := single ha h67 i67 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st67.symm (xs:=[]) rfl
  have h70 : Ready e a s70 70 := h67.move pc67 l67 df67 m67 .rdi (by simp [sysvCalleeSaved])
    r67 (by rw [r67 _ (by decide)];exact h67.slot)
  have x67 : s70.regs.get .rdi = addr (source a 0) := by rw [d67,r60 .rdi (by decide),grdi,x60];exact (BitVec.ofNat_add a.state a.offset).symm
  have b70 : Bank m a (0) s70.mem.read := by rw [m67];exact b67
  generalize st70 : step i70 s70 = s73
  obtain ⟨pc70,l70,df70,m70,d70,r70⟩ := exec70 h70.live st70.symm
  have p70 := single ha h70 i70 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st70.symm (xs:=[]) rfl
  have h73 : Ready e a s73 73 := h70.move pc70 l70 df70 m70 .r8 (by simp [sysvCalleeSaved])
    r70 (by rw [r70 _ (by decide)];exact h70.slot)
  have x70 : s73.regs.get .r8 = addr (a.first) := by rw [d70,r67 .rsi (by decide),r60 .rsi (by decide),grsi]
  have b73 : Bank m a (0) s73.mem.read := by rw [m70];exact b70
  generalize st73 : step i73 s73 = s76
  obtain ⟨pc73,l73,df73,m73,d73,r73⟩ := exec73 h73.live st73.symm
  have p73 := single ha h73 i73 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st73.symm (xs:=[]) rfl
  have h76 : Ready e a s76 76 := h73.move pc73 l73 df73 m73 .r8 (by simp [sysvCalleeSaved])
    r73 (by rw [r73 _ (by decide)];exact h73.slot)
  have x73 : s76.regs.get .r8 = addr (a.first+count a) := by rw [d73,x70,r70 .rdx (by decide),r67 .rdx (by decide),r60 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ _).symm
  have b76 : Bank m a (0) s76.mem.read := by rw [m73];exact b73
  generalize st76 : step i76 s76 = s79
  obtain ⟨pc76,l76,df76,m76,r76⟩ := exec76 h76.live st76.symm
  have loc76 : s76.regs.get .rcx = addr (a.out+0) := by rw [r73 .rcx (by decide),r70 .rcx (by decide),r67 .rcx (by decide),r60 .rcx (by decide),grcx];rfl
  rw [loc76] at m76
  have p76 := single ha h76 i76 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st76.symm
    (xs:=[wr (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc76)
  obtain ⟨fr76,data76,same76⟩ := publish (t:=s79) h76.frame (outSpan he (off:=0) (by decide) (by decide)).fit
    (outSpan he (off:=0) (by decide) (by decide)).wr (n:=a.first+count a) (headerLt b76.ok 0) (by rw [m76,x73])
  have wr76 : Wrote s76.mem.read s79.mem.read (a.out+0) 8 (a.first+count a) := ⟨data76.2,same76⟩
  have h79 : Ready e a s79 79 := h76.store pc76 l76 df76 r76 fr76 rfl
  have b79 := b76.head he (by decide) wr76
  generalize st79 : step i79 s79 = s83
  obtain ⟨pc79,l79,df79,m79,r79⟩ := exec79 h79.live st79.symm
  have loc79 : s79.regs.get .rcx + 8 = addr (a.out+8) := by rw [r76,r73 .rcx (by decide),r70 .rcx (by decide),r67 .rcx (by decide),r60 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc79] at m79
  have p79 := single ha h79 i79 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st79.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i79,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc79)
  obtain ⟨fr79,data79,same79⟩ := publish (t:=s83) h79.frame (outSpan he (off:=8) (by decide) (by decide)).fit
    (outSpan he (off:=8) (by decide) (by decide)).wr (n:=count a) (headerLt b79.ok 1) (by rw [m79,r76,r73 .rdx (by decide),r70 .rdx (by decide),r67 .rdx (by decide),r60 .rdx (by decide),grdx])
  have wr79 : Wrote s79.mem.read s83.mem.read (a.out+8) 8 (count a) := ⟨data79.2,same79⟩
  have h83 : Ready e a s83 83 := h79.store pc79 l79 df79 r79 fr79 rfl
  have b83 := b79.head he (by decide) wr79
  generalize st83 : step (i83 a.preset) s83 = s91
  obtain ⟨pc83,l83,df83,m83,r83⟩ := exec83 a.preset h83.live st83.symm
  have loc83 : s83.regs.get .rcx + 16 = addr (a.out+16) := by rw [r79,r76,r73 .rcx (by decide),r70 .rcx (by decide),r67 .rcx (by decide),r60 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.out) 16).symm
  rw [loc83] at m83
  have p83 := single ha h83 (i83 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st83.symm
    (xs:=[wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc83)
  obtain ⟨fr83,data83,same83⟩ := publish (t:=s91) h83.frame (outSpan he (off:=16) (by decide) (by decide)).fit
    (outSpan he (off:=16) (by decide) (by decide)).wr (n:=listBytes a.preset) (headerLt b83.ok 2) (by rw [m83];unfold listBytes maxCount;cases a.preset <;> rfl)
  have wr83 : Wrote s83.mem.read s91.mem.read (a.out+16) 8 (listBytes a.preset) := ⟨data83.2,same83⟩
  have h91 : Ready e a s91 91 := h83.store pc83 l83 df83 r83 fr83 rfl
  have b91 := b83.head he (by decide) wr83
  generalize st91 : step i91 s91 = s99
  obtain ⟨pc91,l91,df91,m91,r91⟩ := exec91 h91.live st91.symm
  have loc91 : s91.regs.get .rcx + 24 = addr (a.out+24) := by rw [r83,r79,r76,r73 .rcx (by decide),r70 .rcx (by decide),r67 .rcx (by decide),r60 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.out) 24).symm
  rw [loc91] at m91
  have p91 := single ha h91 i91 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st91.symm
    (xs:=[wr (a.out+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i91,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc91)
  obtain ⟨fr91,data91,same91⟩ := publish (t:=s99) h91.frame (outSpan he (off:=24) (by decide) (by decide)).fit
    (outSpan he (off:=24) (by decide) (by decide)).wr (n:=24) (headerLt b91.ok 3) m91
  have wr91 : Wrote s91.mem.read s99.mem.read (a.out+24) 8 (24) := ⟨data91.2,same91⟩
  have h99 : Ready e a s99 99 := h91.store pc91 l91 df91 r91 fr91 rfl
  have b99 := b91.head he (by decide) wr91
  generalize st99 : step i99 s99 = s103
  obtain ⟨pc99,l99,df99,m99,r99⟩ := exec99 h99.live st99.symm
  have loc99 : s99.regs.get .rcx + 32 = addr (a.out+32) := by rw [r91,r83,r79,r76,r73 .rcx (by decide),r70 .rcx (by decide),r67 .rcx (by decide),r60 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc99] at m99
  have p99 := single ha h99 i99 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st99.symm
    (xs:=[wr (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i99,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc99)
  obtain ⟨fr99,data99,same99⟩ := publish (t:=s103) h99.frame (outSpan he (off:=32) (by decide) (by decide)).fit
    (outSpan he (off:=32) (by decide) (by decide)).wr (n:=count a) (headerLt b99.ok 4) (by rw [m99,r91,r83,r79,r76,r73 .rdx (by decide),r70 .rdx (by decide),r67 .rdx (by decide),r60 .rdx (by decide),grdx])
  have wr99 : Wrote s99.mem.read s103.mem.read (a.out+32) 8 (count a) := ⟨data99.2,same99⟩
  have h103 : Ready e a s103 103 := h99.store pc99 l99 df99 r99 fr99 rfl
  have b103 := b99.head he (by decide) wr99
  generalize st103 : step i103 s103 = s113
  obtain ⟨pc103,l103,df103,m103,d103,r103⟩ := exec103 h103.live st103.symm
  have p103 := single ha h103 i103 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st103.symm (xs:=[]) rfl
  have h113 : Ready e a s113 113 := h103.move pc103 l103 df103 m103 .r9 (by simp [sysvCalleeSaved])
    r103 (by rw [r103 _ (by decide)];exact h103.slot)
  have x103 : s113.regs.get .r9 = addr (2^40) := by exact d103
  have b113 : Bank m a (5) s113.mem.read := by rw [m103];exact b103
  exact ⟨_,
    h113,
    (((((((((p60.join p67).join p70).join p73).join p76).join p79).join p83).join p91).join p99).join p103),
    b113,
    (by rw [r103 .rdi (by decide), r99, r91, r83, r79, r76, r73 .rdi (by decide), r70 .rdi (by decide), x67]),
    (by rw [r103 .rsi (by decide), r99, r91, r83, r79, r76, r73 .rsi (by decide), r70 .rsi (by decide), r67 .rsi (by decide), r60 .rsi (by decide), grsi]),
    (by rw [r103 .rdx (by decide), r99, r91, r83, r79, r76, r73 .rdx (by decide), r70 .rdx (by decide), r67 .rdx (by decide), r60 .rdx (by decide), grdx]),
    (by rw [r103 .rcx (by decide), r99, r91, r83, r79, r76, r73 .rcx (by decide), r70 .rcx (by decide), r67 .rcx (by decide), r60 .rcx (by decide), grcx]),
    x103⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
