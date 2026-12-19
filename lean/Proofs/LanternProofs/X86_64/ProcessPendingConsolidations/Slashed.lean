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
def slashedLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 34 i34,
    entry e 37 i37,
    entry e 40 i40,
    entry e 44 (i44 a.mode),
    entry e 51 i51,
    entry e 54 i54,
    entry e 57 i57,
    entry e 62 i62,
    entry e 65 i65]

def slashedData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (ticket a idx) 8,
    rd (field a) 8,
    rd (record a (src a idx)+88) 1]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (hi : idx < a.count)
    (h : Ready e a s 34)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t (if slashed a idx = true then 144 else 67) ∧
      Segment e s t (slashedLog e a idx) (slashedData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (src a idx) ∧
      t.regs.get .rax = addr (record a (src a idx)) := by
  let s34 := s
  have h34 : Ready e a s34 34 := h
  have b34 : s34.mem.read = s.mem.read := rfl
  generalize st34 : step i34 s34 = s37
  obtain ⟨pc34,l34,df34,m34,d34,r34⟩ := exec34 h34.live st34.symm
  have loc34 : s34.regs.get .rsi = addr (ticket a idx) := by rw [grsi]
  erw [loc34] at d34
  have p34 := single ha h34 i34 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st34.symm
    (xs:=[rd (ticket a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i34,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc34)
  have h37 : Ready e a s37 37 := h34.move pc34 l34 df34 m34 .r11 (by simp [sysvCalleeSaved])
    r34 (by rw [r34 _ (by decide)];exact h34.slot)
  have x34 : s37.regs.get .r11 = addr (src a idx) := by exact d34.trans (readWord (s:=s34) (ticketSpan he hi (off:=0) (by decide)).fit (show u64At s34.mem.read (ticket a idx) = src a idx from by rw [b34];exact (read.read (ticketSpan he hi (off:=0) (by decide)).toInput).trans (he.queue idx hi).1))
  have b37 : s37.mem.read = s.mem.read := by rw [m34]
  generalize st37 : step i37 s37 = s40
  obtain ⟨pc37,l37,df37,m37,d37,r37⟩ := exec37 h37.live st37.symm
  have p37 := single ha h37 i37 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st37.symm (xs:=[]) rfl
  have h40 : Ready e a s40 40 := h37.move pc37 l37 df37 m37 .rax (by simp [sysvCalleeSaved])
    r37 (by rw [r37 _ (by decide)];exact h37.slot)
  have x37 : s40.regs.get .rax = addr (src a idx) := by rw [d37,x34]
  have b40 : s40.mem.read = s.mem.read := by rw [m37];exact b37
  generalize st40 : step i40 s40 = s44
  obtain ⟨pc40,l40,df40,m40,d40,r40⟩ := exec40 h40.live st40.symm
  have p40 := single ha h40 i40 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st40.symm (xs:=[]) rfl
  have h44 : Ready e a s44 44 := h40.move pc40 l40 df40 m40 .rax (by simp [sysvCalleeSaved])
    r40 (by rw [r40 _ (by decide)];exact h40.slot)
  have x40 : s44.regs.get .rax = addr (128*(src a idx)) := by rw [d40,x37,leftShift,Nat.mul_comm]
  have b44 : s44.mem.read = s.mem.read := by rw [m40];exact b40
  generalize st44 : step (i44 a.mode) s44 = s51
  obtain ⟨pc44,l44,df44,m44,d44,r44⟩ := exec44 a.mode h44.live st44.symm
  have loc44 : s44.regs.get .rdi + addr (validatorsOffset a.mode) = addr (field a) := by rw [r40 .rdi (by decide),r37 .rdi (by decide),r34 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc44] at d44
  have p44 := single ha h44 (i44 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st44.symm
    (xs:=[rd (field a) 8]) (by generalize a.mode = pr at loc44 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset,rd,wr,Size.bytes,queueOffset,validatorsOffset,GetEligibleValidatorIndices.valRef,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc44 ⊢ <;> exact loc44)
  have h51 : Ready e a s51 51 := h44.move pc44 l44 df44 m44 .r10 (by simp [sysvCalleeSaved])
    r44 (by rw [r44 _ (by decide)];exact h44.slot)
  have x44 : s51.regs.get .r10 = addr (a.offset) := by exact d44.trans (readWord (s:=s44) (fieldSpan he (off:=0) (by decide)).fit (show u64At s44.mem.read (field a) = a.offset from by rw [b44];exact (read.read (fieldSpan he (off:=0) (by decide)).toInput).trans (readOffset he)))
  have b51 : s51.mem.read = s.mem.read := by rw [m44];exact b44
  generalize st51 : step i51 s51 = s54
  obtain ⟨pc51,l51,df51,m51,d51,r51⟩ := exec51 h51.live st51.symm
  have p51 := single ha h51 i51 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st51.symm (xs:=[]) rfl
  have h54 : Ready e a s54 54 := h51.move pc51 l51 df51 m51 .r10 (by simp [sysvCalleeSaved])
    r51 (by rw [r51 _ (by decide)];exact h51.slot)
  have x51 : s54.regs.get .r10 = addr (a.state+a.offset) := by rw [d51,r44 .rdi (by decide),r40 .rdi (by decide),r37 .rdi (by decide),r34 .rdi (by decide),grdi,x44,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have b54 : s54.mem.read = s.mem.read := by rw [m51];exact b51
  generalize st54 : step i54 s54 = s57
  obtain ⟨pc54,l54,df54,m54,d54,r54⟩ := exec54 h54.live st54.symm
  have p54 := single ha h54 i54 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st54.symm (xs:=[]) rfl
  have h57 : Ready e a s57 57 := h54.move pc54 l54 df54 m54 .rax (by simp [sysvCalleeSaved])
    r54 (by rw [r54 _ (by decide)];exact h54.slot)
  have x54 : s57.regs.get .rax = addr (record a (src a idx)) := by rw [d54,x51,r51 .rax (by decide),r44 .rax (by decide),x40,BitVec.add_comm];exact (BitVec.ofNat_add (a.state+a.offset) (128*(src a idx))).symm
  have b57 : s57.mem.read = s.mem.read := by rw [m54];exact b54
  generalize st57 : step i57 s57 = s62
  obtain ⟨pc57,l57,df57,m57,d57,r57⟩ := exec57 h57.live st57.symm
  have loc57 : s57.regs.get .rax + 88 = addr (record a (src a idx)+88) := by rw [x54];exact (BitVec.ofNat_add (record a (src a idx)) 88).symm
  erw [loc57] at d57
  have p57 := single ha h57 i57 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st57.symm
    (xs:=[rd (record a (src a idx)+88) 1]) (by simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc57)
  have h62 : Ready e a s62 62 := h57.move pc57 l57 df57 m57 .r10 (by simp [sysvCalleeSaved])
    r57 (by rw [r57 _ (by decide)];exact h57.slot)
  have x57 : s62.regs.get .r10 = addr (u8At m (record a (src a idx)+88)) := by exact d57.trans (readFlag (s:=s57) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (show readLE s57.mem.read (record a (src a idx)+88) 1 = u8At m (record a (src a idx)+88) from by rw [b57];exact (read.read (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have b62 : s62.mem.read = s.mem.read := by rw [m57];exact b57
  generalize st62 : step i62 s62 = s65
  obtain ⟨pc62,l62,df62,m62,zf62,r62⟩ := exec62 h62.live st62.symm
  have p62 := single ha h62 i62 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st62.symm (xs:=[]) rfl
  have h65 : Ready e a s65 65 := h62.store pc62 l62 df62 r62 (by unfold Frame;rw [m62];exact h62.frame) rfl
  have b65 : s65.mem.read = s.mem.read := by rw [m62];exact b62
  obtain ⟨s67,h67,p65,m65,r65⟩ := branch65 ha h65 (slashed a idx = true) (by
      simp only [Cc.eval,zf62];rw [x57];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact rowNonzero he hi)
  have b67 : s67.mem.read = s.mem.read := by rw [m65];exact b65
  exact ⟨_,
    h67,
    ((((((((p34.join p37).join p40).join p44).join p51).join p54).join p57).join p62).join p65),
    b67,
    (by rw [r65, r62, r57 .rdi (by decide), r54 .rdi (by decide), r51 .rdi (by decide), r44 .rdi (by decide), r40 .rdi (by decide), r37 .rdi (by decide), r34 .rdi (by decide), grdi]),
    (by rw [r65, r62, r57 .rsi (by decide), r54 .rsi (by decide), r51 .rsi (by decide), r44 .rsi (by decide), r40 .rsi (by decide), r37 .rsi (by decide), r34 .rsi (by decide), grsi]),
    (by rw [r65, r62, r57 .rdx (by decide), r54 .rdx (by decide), r51 .rdx (by decide), r44 .rdx (by decide), r40 .rdx (by decide), r37 .rdx (by decide), r34 .rdx (by decide), grdx]),
    (by rw [r65, r62, r57 .rcx (by decide), r54 .rcx (by decide), r51 .rcx (by decide), r44 .rcx (by decide), r40 .rcx (by decide), r37 .rcx (by decide), r34 .rcx (by decide), grcx]),
    (by rw [r65, r62, r57 .r8 (by decide), r54 .r8 (by decide), r51 .r8 (by decide), r44 .r8 (by decide), r40 .r8 (by decide), r37 .r8 (by decide), r34 .r8 (by decide), gr8]),
    (by rw [r65, r62, r57 .r11 (by decide), r54 .r11 (by decide), r51 .r11 (by decide), r44 .r11 (by decide), r40 .r11 (by decide), r37 .r11 (by decide), x34]),
    (by rw [r65, r62, r57 .rax (by decide), x54])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
