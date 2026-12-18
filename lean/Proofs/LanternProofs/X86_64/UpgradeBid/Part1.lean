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
def log1 (e : Env) (_a : Args) := [
    entry e 17 i17,
    entry e 21 i21,
    entry e 25 i25,
    entry e 29 i29,
    entry e 33 i33,
    entry e 37 i37,
    entry e 41 i41,
    entry e 45 i45]
def data1 (_e : Env) (a : Args) : List DataAccess := [
    rd (header a + 8) 8,
    wr (a.bid+1*8) 8,
    rd (header a + 16) 8,
    wr (a.bid+2*8) 8,
    rd (header a + 24) 8,
    wr (a.bid+3*8) 8,
    rd (header a + 32) 8,
    wr (a.bid+4*8) 8]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 17) (bank : Copied m a 1 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 49 ∧
      Segment e s t (log1 e a) (data1 e a) ∧
      Copied m a 5 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s17 := s
  have h17 : Ready e a s17 17 := h
  have b17 : Copied m a 1 s17.mem.read := bank
  have span17 : Input a (header a + 8) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st17 : step i17 s17 = s21
  obtain ⟨pc17,l17,df17,m17,d17,r17⟩ := exec17 h17.live st17.symm
  have loc17 : s17.regs.get .rsi + 8 = addr (header a + 8) := by rw [grsi];exact (BitVec.ofNat_add _ (8)).symm
  rw [loc17] at d17
  have p17 := single ha h17 i17 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st17.symm
    (xs:=[rd (header a + 8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc17)
  have h21 : Ready e a s21 21 := h17.move pc17 l17 df17 m17 .rax (by simp [sysvCalleeSaved])
    r17 (by rw [r17 _ (by decide)];exact h17.slot)
  have x17 : s21.regs.get .rax = addr (u64At m (header a + 8)) := by exact d17.trans (readWord (s:=s17) (span17.fit he) (show u64At s17.mem.read (header a + 8) = u64At m (header a + 8) from (fromPre he span17 b17)))
  have b21 : Copied m a 1 s21.mem.read := by rw [m17]; exact b17
  generalize st21 : step i21 s21 = s25
  obtain ⟨pc21,l21,df21,m21,r21⟩ := exec21 h21.live st21.symm
  have loc21 : s21.regs.get .rdx + 8 = addr (a.bid+1*8) := by rw [r17 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (8)).symm
  rw [loc21] at m21
  have p21 := single ha h21 i21 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st21.symm
    (xs:=[wr (a.bid+1*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i21,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc21)
  obtain ⟨fr21,data21,same21⟩ := publish (t:=s25) h21.frame (he.wordFits (d:=1*8) (by decide))
    (output (a:=a) (j:=1) (by decide)) (n:=u64At m (header a + 8)) (ComputeForkVersion.u64At_lt _ _) (by rw [m21,x17])
  have wr21 : Wrote s21.mem.read s25.mem.read (a.bid+1*8) 8 (u64At m (header a + 8)) := ⟨data21.2,same21⟩
  have h25 : Ready e a s25 25 := h21.store pc21 l21 df21 r21 fr21 rfl
  have b25 := record b21 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr21 (by rfl)
  have span25 : Input a (header a + 16) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st25 : step i25 s25 = s29
  obtain ⟨pc25,l25,df25,m25,d25,r25⟩ := exec25 h25.live st25.symm
  have loc25 : s25.regs.get .rsi + 16 = addr (header a + 16) := by rw [r21,r17 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (16)).symm
  rw [loc25] at d25
  have p25 := single ha h25 i25 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st25.symm
    (xs:=[rd (header a + 16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc25)
  have h29 : Ready e a s29 29 := h25.move pc25 l25 df25 m25 .rax (by simp [sysvCalleeSaved])
    r25 (by rw [r25 _ (by decide)];exact h25.slot)
  have x25 : s29.regs.get .rax = addr (u64At m (header a + 16)) := by exact d25.trans (readWord (s:=s25) (span25.fit he) (show u64At s25.mem.read (header a + 16) = u64At m (header a + 16) from (fromPre he span25 b25)))
  have b29 : Copied m a 2 s29.mem.read := by rw [m25]; exact b25
  generalize st29 : step i29 s29 = s33
  obtain ⟨pc29,l29,df29,m29,r29⟩ := exec29 h29.live st29.symm
  have loc29 : s29.regs.get .rdx + 16 = addr (a.bid+2*8) := by rw [r25 .rdx (by decide),r21,r17 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (16)).symm
  rw [loc29] at m29
  have p29 := single ha h29 i29 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st29.symm
    (xs:=[wr (a.bid+2*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc29)
  obtain ⟨fr29,data29,same29⟩ := publish (t:=s33) h29.frame (he.wordFits (d:=2*8) (by decide))
    (output (a:=a) (j:=2) (by decide)) (n:=u64At m (header a + 16)) (ComputeForkVersion.u64At_lt _ _) (by rw [m29,x25])
  have wr29 : Wrote s29.mem.read s33.mem.read (a.bid+2*8) 8 (u64At m (header a + 16)) := ⟨data29.2,same29⟩
  have h33 : Ready e a s33 33 := h29.store pc29 l29 df29 r29 fr29 rfl
  have b33 := record b29 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr29 (by rfl)
  have span33 : Input a (header a + 24) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st33 : step i33 s33 = s37
  obtain ⟨pc33,l33,df33,m33,d33,r33⟩ := exec33 h33.live st33.symm
  have loc33 : s33.regs.get .rsi + 24 = addr (header a + 24) := by rw [r29,r25 .rsi (by decide),r21,r17 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (24)).symm
  rw [loc33] at d33
  have p33 := single ha h33 i33 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st33.symm
    (xs:=[rd (header a + 24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i33,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc33)
  have h37 : Ready e a s37 37 := h33.move pc33 l33 df33 m33 .rax (by simp [sysvCalleeSaved])
    r33 (by rw [r33 _ (by decide)];exact h33.slot)
  have x33 : s37.regs.get .rax = addr (u64At m (header a + 24)) := by exact d33.trans (readWord (s:=s33) (span33.fit he) (show u64At s33.mem.read (header a + 24) = u64At m (header a + 24) from (fromPre he span33 b33)))
  have b37 : Copied m a 3 s37.mem.read := by rw [m33]; exact b33
  generalize st37 : step i37 s37 = s41
  obtain ⟨pc37,l37,df37,m37,r37⟩ := exec37 h37.live st37.symm
  have loc37 : s37.regs.get .rdx + 24 = addr (a.bid+3*8) := by rw [r33 .rdx (by decide),r29,r25 .rdx (by decide),r21,r17 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (24)).symm
  rw [loc37] at m37
  have p37 := single ha h37 i37 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st37.symm
    (xs:=[wr (a.bid+3*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i37,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc37)
  obtain ⟨fr37,data37,same37⟩ := publish (t:=s41) h37.frame (he.wordFits (d:=3*8) (by decide))
    (output (a:=a) (j:=3) (by decide)) (n:=u64At m (header a + 24)) (ComputeForkVersion.u64At_lt _ _) (by rw [m37,x33])
  have wr37 : Wrote s37.mem.read s41.mem.read (a.bid+3*8) 8 (u64At m (header a + 24)) := ⟨data37.2,same37⟩
  have h41 : Ready e a s41 41 := h37.store pc37 l37 df37 r37 fr37 rfl
  have b41 := record b37 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr37 (by rfl)
  have span41 : Input a (header a + 32) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st41 : step i41 s41 = s45
  obtain ⟨pc41,l41,df41,m41,d41,r41⟩ := exec41 h41.live st41.symm
  have loc41 : s41.regs.get .rsi + 32 = addr (header a + 32) := by rw [r37,r33 .rsi (by decide),r29,r25 .rsi (by decide),r21,r17 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (32)).symm
  rw [loc41] at d41
  have p41 := single ha h41 i41 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st41.symm
    (xs:=[rd (header a + 32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i41,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc41)
  have h45 : Ready e a s45 45 := h41.move pc41 l41 df41 m41 .rax (by simp [sysvCalleeSaved])
    r41 (by rw [r41 _ (by decide)];exact h41.slot)
  have x41 : s45.regs.get .rax = addr (u64At m (header a + 32)) := by exact d41.trans (readWord (s:=s41) (span41.fit he) (show u64At s41.mem.read (header a + 32) = u64At m (header a + 32) from (fromPre he span41 b41)))
  have b45 : Copied m a 4 s45.mem.read := by rw [m41]; exact b41
  generalize st45 : step i45 s45 = s49
  obtain ⟨pc45,l45,df45,m45,r45⟩ := exec45 h45.live st45.symm
  have loc45 : s45.regs.get .rdx + 32 = addr (a.bid+4*8) := by rw [r41 .rdx (by decide),r37,r33 .rdx (by decide),r29,r25 .rdx (by decide),r21,r17 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (32)).symm
  rw [loc45] at m45
  have p45 := single ha h45 i45 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st45.symm
    (xs:=[wr (a.bid+4*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc45)
  obtain ⟨fr45,data45,same45⟩ := publish (t:=s49) h45.frame (he.wordFits (d:=4*8) (by decide))
    (output (a:=a) (j:=4) (by decide)) (n:=u64At m (header a + 32)) (ComputeForkVersion.u64At_lt _ _) (by rw [m45,x41])
  have wr45 : Wrote s45.mem.read s49.mem.read (a.bid+4*8) 8 (u64At m (header a + 32)) := ⟨data45.2,same45⟩
  have h49 : Ready e a s49 49 := h45.store pc45 l45 df45 r45 fr45 rfl
  have b49 := record b45 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr45 (by rfl)
  exact ⟨_,
    h49,
    (((((((p17.join p21).join p25).join p29).join p33).join p37).join p41).join p45),
    b49,
    (by rw [r45, r41 .rdi (by decide), r37, r33 .rdi (by decide), r29, r25 .rdi (by decide), r21, r17 .rdi (by decide), grdi]),
    (by rw [r45, r41 .rdx (by decide), r37, r33 .rdx (by decide), r29, r25 .rdx (by decide), r21, r17 .rdx (by decide), grdx]),
    (by rw [r45, r41 .rsi (by decide), r37, r33 .rsi (by decide), r29, r25 .rsi (by decide), r21, r17 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
