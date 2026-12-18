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
def log3 (e : Env) (_a : Args) := [
    entry e 81 i81,
    entry e 88 i88,
    entry e 92 i92,
    entry e 99 i99,
    entry e 103 i103,
    entry e 110 i110,
    entry e 114 i114,
    entry e 121 i121]
def data3 (_e : Env) (a : Args) : List DataAccess := [
    rd (header a + 496) 8,
    wr (a.bid+9*8) 8,
    rd (header a + 504) 8,
    wr (a.bid+10*8) 8,
    rd (header a + 512) 8,
    wr (a.bid+11*8) 8,
    rd (header a + 520) 8,
    wr (a.bid+12*8) 8]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 81) (bank : Copied m a 9 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 125 ∧
      Segment e s t (log3 e a) (data3 e a) ∧
      Copied m a 13 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s81 := s
  have h81 : Ready e a s81 81 := h
  have b81 : Copied m a 9 s81.mem.read := bank
  have span81 : Input a (header a + 496) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st81 : step i81 s81 = s88
  obtain ⟨pc81,l81,df81,m81,d81,r81⟩ := exec81 h81.live st81.symm
  have loc81 : s81.regs.get .rsi + 496 = addr (header a + 496) := by rw [grsi];exact (BitVec.ofNat_add _ (496)).symm
  rw [loc81] at d81
  have p81 := single ha h81 i81 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st81.symm
    (xs:=[rd (header a + 496) 8]) (by simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc81)
  have h88 : Ready e a s88 88 := h81.move pc81 l81 df81 m81 .rax (by simp [sysvCalleeSaved])
    r81 (by rw [r81 _ (by decide)];exact h81.slot)
  have x81 : s88.regs.get .rax = addr (u64At m (header a + 496)) := by exact d81.trans (readWord (s:=s81) (span81.fit he) (show u64At s81.mem.read (header a + 496) = u64At m (header a + 496) from (fromPre he span81 b81)))
  have b88 : Copied m a 9 s88.mem.read := by rw [m81]; exact b81
  generalize st88 : step i88 s88 = s92
  obtain ⟨pc88,l88,df88,m88,r88⟩ := exec88 h88.live st88.symm
  have loc88 : s88.regs.get .rdx + 72 = addr (a.bid+9*8) := by rw [r81 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (72)).symm
  rw [loc88] at m88
  have p88 := single ha h88 i88 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st88.symm
    (xs:=[wr (a.bid+9*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i88,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc88)
  obtain ⟨fr88,data88,same88⟩ := publish (t:=s92) h88.frame (he.wordFits (d:=9*8) (by decide))
    (output (a:=a) (j:=9) (by decide)) (n:=u64At m (header a + 496)) (ComputeForkVersion.u64At_lt _ _) (by rw [m88,x81])
  have wr88 : Wrote s88.mem.read s92.mem.read (a.bid+9*8) 8 (u64At m (header a + 496)) := ⟨data88.2,same88⟩
  have h92 : Ready e a s92 92 := h88.store pc88 l88 df88 r88 fr88 rfl
  have b92 := record b88 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr88 (by rfl)
  have span92 : Input a (header a + 504) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st92 : step i92 s92 = s99
  obtain ⟨pc92,l92,df92,m92,d92,r92⟩ := exec92 h92.live st92.symm
  have loc92 : s92.regs.get .rsi + 504 = addr (header a + 504) := by rw [r88,r81 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (504)).symm
  rw [loc92] at d92
  have p92 := single ha h92 i92 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st92.symm
    (xs:=[rd (header a + 504) 8]) (by simp [accessOf,dataAccesses,operandAccess,i92,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc92)
  have h99 : Ready e a s99 99 := h92.move pc92 l92 df92 m92 .rax (by simp [sysvCalleeSaved])
    r92 (by rw [r92 _ (by decide)];exact h92.slot)
  have x92 : s99.regs.get .rax = addr (u64At m (header a + 504)) := by exact d92.trans (readWord (s:=s92) (span92.fit he) (show u64At s92.mem.read (header a + 504) = u64At m (header a + 504) from (fromPre he span92 b92)))
  have b99 : Copied m a 10 s99.mem.read := by rw [m92]; exact b92
  generalize st99 : step i99 s99 = s103
  obtain ⟨pc99,l99,df99,m99,r99⟩ := exec99 h99.live st99.symm
  have loc99 : s99.regs.get .rdx + 80 = addr (a.bid+10*8) := by rw [r92 .rdx (by decide),r88,r81 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (80)).symm
  rw [loc99] at m99
  have p99 := single ha h99 i99 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st99.symm
    (xs:=[wr (a.bid+10*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i99,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc99)
  obtain ⟨fr99,data99,same99⟩ := publish (t:=s103) h99.frame (he.wordFits (d:=10*8) (by decide))
    (output (a:=a) (j:=10) (by decide)) (n:=u64At m (header a + 504)) (ComputeForkVersion.u64At_lt _ _) (by rw [m99,x92])
  have wr99 : Wrote s99.mem.read s103.mem.read (a.bid+10*8) 8 (u64At m (header a + 504)) := ⟨data99.2,same99⟩
  have h103 : Ready e a s103 103 := h99.store pc99 l99 df99 r99 fr99 rfl
  have b103 := record b99 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr99 (by rfl)
  have span103 : Input a (header a + 512) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st103 : step i103 s103 = s110
  obtain ⟨pc103,l103,df103,m103,d103,r103⟩ := exec103 h103.live st103.symm
  have loc103 : s103.regs.get .rsi + 512 = addr (header a + 512) := by rw [r99,r92 .rsi (by decide),r88,r81 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (512)).symm
  rw [loc103] at d103
  have p103 := single ha h103 i103 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st103.symm
    (xs:=[rd (header a + 512) 8]) (by simp [accessOf,dataAccesses,operandAccess,i103,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc103)
  have h110 : Ready e a s110 110 := h103.move pc103 l103 df103 m103 .rax (by simp [sysvCalleeSaved])
    r103 (by rw [r103 _ (by decide)];exact h103.slot)
  have x103 : s110.regs.get .rax = addr (u64At m (header a + 512)) := by exact d103.trans (readWord (s:=s103) (span103.fit he) (show u64At s103.mem.read (header a + 512) = u64At m (header a + 512) from (fromPre he span103 b103)))
  have b110 : Copied m a 11 s110.mem.read := by rw [m103]; exact b103
  generalize st110 : step i110 s110 = s114
  obtain ⟨pc110,l110,df110,m110,r110⟩ := exec110 h110.live st110.symm
  have loc110 : s110.regs.get .rdx + 88 = addr (a.bid+11*8) := by rw [r103 .rdx (by decide),r99,r92 .rdx (by decide),r88,r81 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (88)).symm
  rw [loc110] at m110
  have p110 := single ha h110 i110 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm
    (xs:=[wr (a.bid+11*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc110)
  obtain ⟨fr110,data110,same110⟩ := publish (t:=s114) h110.frame (he.wordFits (d:=11*8) (by decide))
    (output (a:=a) (j:=11) (by decide)) (n:=u64At m (header a + 512)) (ComputeForkVersion.u64At_lt _ _) (by rw [m110,x103])
  have wr110 : Wrote s110.mem.read s114.mem.read (a.bid+11*8) 8 (u64At m (header a + 512)) := ⟨data110.2,same110⟩
  have h114 : Ready e a s114 114 := h110.store pc110 l110 df110 r110 fr110 rfl
  have b114 := record b110 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr110 (by rfl)
  have span114 : Input a (header a + 520) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st114 : step i114 s114 = s121
  obtain ⟨pc114,l114,df114,m114,d114,r114⟩ := exec114 h114.live st114.symm
  have loc114 : s114.regs.get .rsi + 520 = addr (header a + 520) := by rw [r110,r103 .rsi (by decide),r99,r92 .rsi (by decide),r88,r81 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (520)).symm
  rw [loc114] at d114
  have p114 := single ha h114 i114 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st114.symm
    (xs:=[rd (header a + 520) 8]) (by simp [accessOf,dataAccesses,operandAccess,i114,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc114)
  have h121 : Ready e a s121 121 := h114.move pc114 l114 df114 m114 .rax (by simp [sysvCalleeSaved])
    r114 (by rw [r114 _ (by decide)];exact h114.slot)
  have x114 : s121.regs.get .rax = addr (u64At m (header a + 520)) := by exact d114.trans (readWord (s:=s114) (span114.fit he) (show u64At s114.mem.read (header a + 520) = u64At m (header a + 520) from (fromPre he span114 b114)))
  have b121 : Copied m a 12 s121.mem.read := by rw [m114]; exact b114
  generalize st121 : step i121 s121 = s125
  obtain ⟨pc121,l121,df121,m121,r121⟩ := exec121 h121.live st121.symm
  have loc121 : s121.regs.get .rdx + 96 = addr (a.bid+12*8) := by rw [r114 .rdx (by decide),r110,r103 .rdx (by decide),r99,r92 .rdx (by decide),r88,r81 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (96)).symm
  rw [loc121] at m121
  have p121 := single ha h121 i121 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st121.symm
    (xs:=[wr (a.bid+12*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc121)
  obtain ⟨fr121,data121,same121⟩ := publish (t:=s125) h121.frame (he.wordFits (d:=12*8) (by decide))
    (output (a:=a) (j:=12) (by decide)) (n:=u64At m (header a + 520)) (ComputeForkVersion.u64At_lt _ _) (by rw [m121,x114])
  have wr121 : Wrote s121.mem.read s125.mem.read (a.bid+12*8) 8 (u64At m (header a + 520)) := ⟨data121.2,same121⟩
  have h125 : Ready e a s125 125 := h121.store pc121 l121 df121 r121 fr121 rfl
  have b125 := record b121 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr121 (by rfl)
  exact ⟨_,
    h125,
    (((((((p81.join p88).join p92).join p99).join p103).join p110).join p114).join p121),
    b125,
    (by rw [r121, r114 .rdi (by decide), r110, r103 .rdi (by decide), r99, r92 .rdi (by decide), r88, r81 .rdi (by decide), grdi]),
    (by rw [r121, r114 .rdx (by decide), r110, r103 .rdx (by decide), r99, r92 .rdx (by decide), r88, r81 .rdx (by decide), grdx]),
    (by rw [r121, r114 .rsi (by decide), r110, r103 .rsi (by decide), r99, r92 .rsi (by decide), r88, r81 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
