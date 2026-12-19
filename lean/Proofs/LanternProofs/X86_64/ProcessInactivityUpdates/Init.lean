import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def initLog (e : Env) (a : Args) : Log := [
    entry e 90 (i90 a.preset),
    entry e 97 i97,
    entry e 100 (i100 a.preset),
    entry e 107 i107,
    entry e 110 (i110 a.preset),
    entry e 117 i117]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (flagsField a) 8,
    rd (flagsField a+160) 8,
    rd (field a) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 90)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a))
    (grdx : s.regs.get .rdx = addr (recovery a)) :
    ∃ t, Ready e a t 120 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a 0) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a 0) ∧
      t.regs.get .r10 = addr (dest a 0) ∧
      t.regs.get .r11 = addr (a.validators) := by
  let s90 := s
  have h90 : Ready e a s90 90 := h
  have b90 : s90.mem.read = s.mem.read := rfl
  generalize st90 : step (i90 a.preset) s90 = s97
  obtain ⟨pc90,l90,df90,m90,d90,r90⟩ := exec90 a.preset h90.live st90.symm
  have loc90 : s90.regs.get .rdi + addr (flagsOffset a.preset) = addr (flagsField a) := by rw [grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc90] at d90
  have p90 := single ha h90 (i90 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st90.symm
    (xs:=[rd (flagsField a) 8]) (by generalize a.preset = pr at loc90 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i90,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc90 ⊢ <;> exact loc90)
  have h97 : Ready e a s97 97 := h90.move pc90 l90 df90 m90 .r9 (by simp [sysvCalleeSaved])
    r90 (by rw [r90 _ (by decide)];exact h90.slot)
  have x90 : s97.regs.get .r9 = addr (a.prev) := by exact d90.trans (readWord (s:=s90) (flagsSpan he (off:=0) (by decide)).fit (show u64At s90.mem.read (flagsField a) = a.prev from by rw [b90];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=0) (by decide)).toInput).trans he.prevRef))
  have b97 : s97.mem.read = s.mem.read := by rw [m90]
  generalize st97 : step i97 s97 = s100
  obtain ⟨pc97,l97,df97,m97,d97,r97⟩ := exec97 h97.live st97.symm
  have p97 := single ha h97 i97 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st97.symm (xs:=[]) rfl
  have h100 : Ready e a s100 100 := h97.move pc97 l97 df97 m97 .r9 (by simp [sysvCalleeSaved])
    r97 (by rw [r97 _ (by decide)];exact h97.slot)
  have x97 : s100.regs.get .r9 = addr (atFlag a 0) := by rw [d97,r90 .rdi (by decide),grdi,x90,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (a.prev)).symm
  have b100 : s100.mem.read = s.mem.read := by rw [m97];exact b97
  generalize st100 : step (i100 a.preset) s100 = s107
  obtain ⟨pc100,l100,df100,m100,d100,r100⟩ := exec100 a.preset h100.live st100.symm
  have loc100 : s100.regs.get .rdi + addr (flagsOffset a.preset + 160) = addr (flagsField a+160) := by rw [r97 .rdi (by decide),r90 .rdi (by decide),grdi];unfold flagsField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc100] at d100
  have p100 := single ha h100 (i100 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st100.symm
    (xs:=[rd (flagsField a+160) 8]) (by generalize a.preset = pr at loc100 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc100 ⊢ <;> exact loc100)
  have h107 : Ready e a s107 107 := h100.move pc100 l100 df100 m100 .r10 (by simp [sysvCalleeSaved])
    r100 (by rw [r100 _ (by decide)];exact h100.slot)
  have x100 : s107.regs.get .r10 = addr (a.start) := by exact d100.trans (readWord (s:=s100) (flagsSpan he (off:=160) (by decide)).fit (show u64At s100.mem.read (flagsField a+160) = a.start from by rw [b100];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=160) (by decide)).toInput).trans he.scoresRef))
  have b107 : s107.mem.read = s.mem.read := by rw [m100];exact b100
  generalize st107 : step i107 s107 = s110
  obtain ⟨pc107,l107,df107,m107,d107,r107⟩ := exec107 h107.live st107.symm
  have p107 := single ha h107 i107 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st107.symm (xs:=[]) rfl
  have h110 : Ready e a s110 110 := h107.move pc107 l107 df107 m107 .r10 (by simp [sysvCalleeSaved])
    r107 (by rw [r107 _ (by decide)];exact h107.slot)
  have x107 : s110.regs.get .r10 = addr (dest a 0) := by rw [d107,r100 .rdi (by decide),r97 .rdi (by decide),r90 .rdi (by decide),grdi,x100,BitVec.add_comm];exact (BitVec.ofNat_add (a.state) (a.start)).symm
  have b110 : s110.mem.read = s.mem.read := by rw [m107];exact b107
  generalize st110 : step (i110 a.preset) s110 = s117
  obtain ⟨pc110,l110,df110,m110,d110,r110⟩ := exec110 a.preset h110.live st110.symm
  have loc110 : s110.regs.get .rdi + addr (validatorsOffset a.preset) = addr (field a) := by rw [r107 .rdi (by decide),r100 .rdi (by decide),r97 .rdi (by decide),r90 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ _).symm
  erw [loc110] at d110
  have p110 := single ha h110 (i110 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm
    (xs:=[rd (field a) 8]) (by generalize a.preset = pr at loc110 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc110 ⊢ <;> exact loc110)
  have h117 : Ready e a s117 117 := h110.move pc110 l110 df110 m110 .rax (by simp [sysvCalleeSaved])
    r110 (by rw [r110 _ (by decide)];exact h110.slot)
  have x110 : s117.regs.get .rax = addr (a.offset) := by exact d110.trans (readWord (s:=s110) (fieldSpan he (off:=0) (by decide)).fit (show u64At s110.mem.read (field a) = a.offset from by rw [b110];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=0) (by decide)).toInput).trans he.validators.offsetEq))
  have b117 : s117.mem.read = s.mem.read := by rw [m110];exact b110
  generalize st117 : step i117 s117 = s120
  obtain ⟨pc117,l117,df117,m117,d117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st117.symm (xs:=[]) rfl
  have h120 : Ready e a s120 120 := h117.move pc117 l117 df117 m117 .rdi (by simp [sysvCalleeSaved])
    r117 (by rw [r117 _ (by decide)];exact h117.slot)
  have x117 : s120.regs.get .rdi = addr (source a 0) := by rw [d117,r110 .rdi (by decide),r107 .rdi (by decide),r100 .rdi (by decide),r97 .rdi (by decide),r90 .rdi (by decide),grdi,x110];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have b120 : s120.mem.read = s.mem.read := by rw [m117];exact b117
  exact ⟨_,
    h120,
    (((((p90.join p97).join p100).join p107).join p110).join p117),
    b120,
    x117,
    (by rw [r117 .rsi (by decide), r110 .rsi (by decide), r107 .rsi (by decide), r100 .rsi (by decide), r97 .rsi (by decide), r90 .rsi (by decide), grsi]),
    (by rw [r117 .rdx (by decide), r110 .rdx (by decide), r107 .rdx (by decide), r100 .rdx (by decide), r97 .rdx (by decide), r90 .rdx (by decide), grdx]),
    (by rw [r117 .rcx (by decide), r110 .rcx (by decide), r107 .rcx (by decide), r100 .rcx (by decide), r97 .rcx (by decide), r90 .rcx (by decide), grcx]),
    (by rw [r117 .r8 (by decide), r110 .r8 (by decide), r107 .r8 (by decide), r100 .r8 (by decide), r97 .r8 (by decide), r90 .r8 (by decide), gr8]),
    (by rw [r117 .r9 (by decide), r110 .r9 (by decide), r107 .r9 (by decide), r100 .r9 (by decide), x97]),
    (by rw [r117 .r10 (by decide), r110 .r10 (by decide), x107]),
    (by rw [r117 .r11 (by decide), r110 .r11 (by decide), r107 .r11 (by decide), r100 .r11 (by decide), r97 .r11 (by decide), r90 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
