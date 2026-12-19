import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def amountLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 85 i85,
    entry e 89 (i89 a.mode),
    entry e 96 i96,
    entry e 99 i99,
    entry e 103 i103,
    entry e 106 i106,
    entry e 110 i110,
    entry e 113 i113,
    entry e 116 i116,
    entry e 119 i119]

def amountData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a (src a idx)+80) 8,
    rd (field a+16) 8,
    rd (cell a (src a idx)) 8]


theorem runAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (hi : idx < a.count)
    (h : Ready e a s 85)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (src a idx))
    (grax : s.regs.get .rax = addr (record a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (dst a idx)) :
    ∃ t, Ready e a t (if effective a idx ≤ bal xs (src a idx) then 124 else 121) ∧
      Segment e s t (amountLog e a idx) (amountData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .r10 = addr (bal xs (src a idx)) ∧
      t.regs.get .rax = addr (effective a idx) := by
  let s85 := s
  have h85 : Ready e a s85 85 := h
  have b85 : s85.mem.read = s.mem.read := rfl
  generalize st85 : step i85 s85 = s89
  obtain ⟨pc85,l85,df85,m85,d85,r85⟩ := exec85 h85.live st85.symm
  have loc85 : s85.regs.get .rax + 80 = addr (record a (src a idx)+80) := by rw [grax];exact (BitVec.ofNat_add (record a (src a idx)) 80).symm
  erw [loc85] at d85
  have p85 := single ha h85 i85 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st85.symm
    (xs:=[rd (record a (src a idx)+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc85)
  have h89 : Ready e a s89 89 := h85.move pc85 l85 df85 m85 .rax (by simp [sysvCalleeSaved])
    r85 (by rw [r85 _ (by decide)];exact h85.slot)
  have x85 : s89.regs.get .rax = addr (effective a idx) := by exact d85.trans (readWord (s:=s85) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (show u64At s85.mem.read (record a (src a idx)+80) = effective a idx from by rw [b85];exact (read.read (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans (rows he hi).1))
  have b89 : s89.mem.read = s.mem.read := by rw [m85]
  generalize st89 : step (i89 a.mode) s89 = s96
  obtain ⟨pc89,l89,df89,m89,d89,r89⟩ := exec89 a.mode h89.live st89.symm
  have loc89 : s89.regs.get .rdi + addr (validatorsOffset a.mode + 16) = addr (field a+16) := by rw [r85 .rdi (by decide),grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc89] at d89
  have p89 := single ha h89 (i89 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st89.symm
    (xs:=[rd (field a+16) 8]) (by generalize a.mode = pr at loc89 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc89 ⊢ <;> exact loc89)
  have h96 : Ready e a s96 96 := h89.move pc89 l89 df89 m89 .r10 (by simp [sysvCalleeSaved])
    r89 (by rw [r89 _ (by decide)];exact h89.slot)
  have x89 : s96.regs.get .r10 = addr (a.start) := by exact d89.trans (readWord (s:=s89) (fieldSpan he (off:=16) (by decide)).fit (show u64At s89.mem.read (field a+16) = a.start from by rw [b89];exact (read.read (fieldSpan he (off:=16) (by decide)).toInput).trans he.balanceOffset))
  have b96 : s96.mem.read = s.mem.read := by rw [m89];exact b89
  generalize st96 : step i96 s96 = s99
  obtain ⟨pc96,l96,df96,m96,d96,r96⟩ := exec96 h96.live st96.symm
  have p96 := single ha h96 i96 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st96.symm (xs:=[]) rfl
  have h99 : Ready e a s99 99 := h96.move pc96 l96 df96 m96 .r10 (by simp [sysvCalleeSaved])
    r96 (by rw [r96 _ (by decide)];exact h96.slot)
  have x96 : s99.regs.get .r10 = addr (a.state+a.start) := by rw [d96,r89 .rdi (by decide),r85 .rdi (by decide),grdi,x89,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (a.start)).symm
  have b99 : s99.mem.read = s.mem.read := by rw [m96];exact b96
  generalize st99 : step i99 s99 = s103
  obtain ⟨pc99,l99,df99,m99,d99,r99⟩ := exec99 h99.live st99.symm
  have p99 := single ha h99 i99 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st99.symm (xs:=[]) rfl
  have h103 : Ready e a s103 103 := h99.move pc99 l99 df99 m99 .r11 (by simp [sysvCalleeSaved])
    r99 (by rw [r99 _ (by decide)];exact h99.slot)
  have x99 : s103.regs.get .r11 = addr (8*(src a idx)) := by rw [d99,r96 .r11 (by decide),r89 .r11 (by decide),r85 .r11 (by decide),gr11,leftShift,Nat.mul_comm]
  have b103 : s103.mem.read = s.mem.read := by rw [m99];exact b99
  generalize st103 : step i103 s103 = s106
  obtain ⟨pc103,l103,df103,m103,d103,r103⟩ := exec103 h103.live st103.symm
  have p103 := single ha h103 i103 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st103.symm (xs:=[]) rfl
  have h106 : Ready e a s106 106 := h103.move pc103 l103 df103 m103 .r11 (by simp [sysvCalleeSaved])
    r103 (by rw [r103 _ (by decide)];exact h103.slot)
  have x103 : s106.regs.get .r11 = addr (cell a (src a idx)) := by rw [d103,r99 .r10 (by decide),x96,x99,BitVec.add_comm];exact (BitVec.ofNat_add (a.state+a.start) (8*(src a idx))).symm
  have b106 : s106.mem.read = s.mem.read := by rw [m103];exact b103
  generalize st106 : step i106 s106 = s110
  obtain ⟨pc106,l106,df106,m106,d106,r106⟩ := exec106 h106.live st106.symm
  have p106 := single ha h106 i106 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st106.symm (xs:=[]) rfl
  have h110 : Ready e a s110 110 := h106.move pc106 l106 df106 m106 .r9 (by simp [sysvCalleeSaved])
    r106 (by rw [r106 _ (by decide)];exact h106.slot)
  have x106 : s110.regs.get .r9 = addr (8*(dst a idx)) := by rw [d106,r103 .r9 (by decide),r99 .r9 (by decide),r96 .r9 (by decide),r89 .r9 (by decide),r85 .r9 (by decide),gr9,leftShift,Nat.mul_comm]
  have b110 : s110.mem.read = s.mem.read := by rw [m106];exact b106
  generalize st110 : step i110 s110 = s113
  obtain ⟨pc110,l110,df110,m110,d110,r110⟩ := exec110 h110.live st110.symm
  have p110 := single ha h110 i110 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm (xs:=[]) rfl
  have h113 : Ready e a s113 113 := h110.move pc110 l110 df110 m110 .r9 (by simp [sysvCalleeSaved])
    r110 (by rw [r110 _ (by decide)];exact h110.slot)
  have x110 : s113.regs.get .r9 = addr (cell a (dst a idx)) := by rw [d110,r106 .r10 (by decide),r103 .r10 (by decide),r99 .r10 (by decide),x96,x106,BitVec.add_comm];exact (BitVec.ofNat_add (a.state+a.start) (8*(dst a idx))).symm
  have b113 : s113.mem.read = s.mem.read := by rw [m110];exact b110
  generalize st113 : step i113 s113 = s116
  obtain ⟨pc113,l113,df113,m113,d113,r113⟩ := exec113 h113.live st113.symm
  have loc113 : s113.regs.get .r11 = addr (cell a (src a idx)) := by rw [r110 .r11 (by decide),r106 .r11 (by decide),x103]
  erw [loc113] at d113
  have p113 := single ha h113 i113 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st113.symm
    (xs:=[rd (cell a (src a idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc113)
  have h116 : Ready e a s116 116 := h113.move pc113 l113 df113 m113 .r10 (by simp [sysvCalleeSaved])
    r113 (by rw [r113 _ (by decide)];exact h113.slot)
  have x113 : s116.regs.get .r10 = addr (bal xs (src a idx)) := by exact d113.trans (readWord (s:=s113) (cellSpan he (he.indices idx hi).1).fit (show u64At s113.mem.read (cell a (src a idx)) = bal xs (src a idx) from by rw [b113];exact read.stored.2 _ (he.indices idx hi).1))
  have b116 : s116.mem.read = s.mem.read := by rw [m113];exact b113
  generalize st116 : step i116 s116 = s119
  obtain ⟨pc116,l116,df116,m116,cf116,zf116,r116⟩ := exec116 h116.live st116.symm
  have p116 := single ha h116 i116 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st116.symm (xs:=[]) rfl
  have h119 : Ready e a s119 119 := h116.store pc116 l116 df116 r116 (by unfold Frame;rw [m116];exact h116.frame) rfl
  have b119 : s119.mem.read = s.mem.read := by rw [m116];exact b116
  obtain ⟨s121,h121,p119,m119,r119⟩ := branch119 ha h119 (effective a idx ≤ bal xs (src a idx)) (by
      simp [Cc.eval,cf116];rw [x113,r113 .rax (by decide),r110 .rax (by decide),r106 .rax (by decide),r103 .rax (by decide),r99 .rax (by decide),r96 .rax (by decide),r89 .rax (by decide),x85,addrVal (balLt ..),addrVal (effLt ..)])
  have b121 : s121.mem.read = s.mem.read := by rw [m119];exact b119
  exact ⟨_,
    h121,
    (((((((((p85.join p89).join p96).join p99).join p103).join p106).join p110).join p113).join p116).join p119),
    b121,
    (by rw [r119, r116, r113 .rdi (by decide), r110 .rdi (by decide), r106 .rdi (by decide), r103 .rdi (by decide), r99 .rdi (by decide), r96 .rdi (by decide), r89 .rdi (by decide), r85 .rdi (by decide), grdi]),
    (by rw [r119, r116, r113 .rsi (by decide), r110 .rsi (by decide), r106 .rsi (by decide), r103 .rsi (by decide), r99 .rsi (by decide), r96 .rsi (by decide), r89 .rsi (by decide), r85 .rsi (by decide), grsi]),
    (by rw [r119, r116, r113 .rdx (by decide), r110 .rdx (by decide), r106 .rdx (by decide), r103 .rdx (by decide), r99 .rdx (by decide), r96 .rdx (by decide), r89 .rdx (by decide), r85 .rdx (by decide), grdx]),
    (by rw [r119, r116, r113 .rcx (by decide), r110 .rcx (by decide), r106 .rcx (by decide), r103 .rcx (by decide), r99 .rcx (by decide), r96 .rcx (by decide), r89 .rcx (by decide), r85 .rcx (by decide), grcx]),
    (by rw [r119, r116, r113 .r8 (by decide), r110 .r8 (by decide), r106 .r8 (by decide), r103 .r8 (by decide), r99 .r8 (by decide), r96 .r8 (by decide), r89 .r8 (by decide), r85 .r8 (by decide), gr8]),
    (by rw [r119, r116, r113 .r11 (by decide), r110 .r11 (by decide), r106 .r11 (by decide), x103]),
    (by rw [r119, r116, r113 .r9 (by decide), x110]),
    (by rw [r119, r116, x113]),
    (by rw [r119, r116, r113 .rax (by decide), r110 .rax (by decide), r106 .rax (by decide), r103 .rax (by decide), r99 .rax (by decide), r96 .rax (by decide), r89 .rax (by decide), x85])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
