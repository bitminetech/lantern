import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def votesetupLog (e : Env) (_a : Args) : Log := [
    entry e 173 i173,
    entry e 176 i176,
    entry e 179 i179,
    entry e 186 i186,
    entry e 189 i189,
    entry e 196 i196,
    entry e 199 i199]

def votesetupData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.store+280) 8,
    rd (a.store+288) 8]


theorem runVoteSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read)
    (en : sufficient a)
    (h : Ready e a s 173)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a)) :
    ∃ t, Ready e a t 203 ∧
      Segment e s t (votesetupLog e a) (votesetupData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rsi = addr (votesAt a) ∧
      t.regs.get .rdi = addr (a.out+offsetOf a) ∧
      t.regs.get .rcx = addr (used a) ∧
      t.regs.get .r10 = addr (a.validators-a.count) := by
  let s173 := s
  have h173 : Ready e a s173 173 := h
  have b173 : s173.mem.read = s.mem.read := rfl
  generalize st173 : step i173 s173 = s176
  obtain ⟨pc173,l173,df173,m173,d173,r173⟩ := exec173 h173.live st173.symm
  have p173 := single ha h173 i173 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st173.symm (xs:=[]) rfl
  have h176 : Ready e a s176 176 := h173.move pc173 l173 df173 m173 .rdi (by simp [sysvCalleeSaved])
    r173 (by rw [r173 _ (by decide)];exact h173.slot)
  have x173 : s176.regs.get .rdi = addr (a.out) := by rw [d173,gr8]
  have b176 : s176.mem.read = s.mem.read := by rw [m173]
  generalize st176 : step i176 s176 = s179
  obtain ⟨pc176,l176,df176,m176,d176,r176⟩ := exec176 h176.live st176.symm
  have p176 := single ha h176 i176 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st176.symm (xs:=[]) rfl
  have h179 : Ready e a s179 179 := h176.move pc176 l176 df176 m176 .rdi (by simp [sysvCalleeSaved])
    r176 (by rw [r176 _ (by decide)];exact h176.slot)
  have x176 : s179.regs.get .rdi = addr (a.out+offsetOf a) := by rw [d176,x173,r173 .r11 (by decide),gr11];exact plusAddr _ _ _ rfl
  have b179 : s179.mem.read = s.mem.read := by rw [m176];exact b176
  generalize st179 : step i179 s179 = s186
  obtain ⟨pc179,l179,df179,m179,d179,r179⟩ := exec179 h179.live st179.symm
  have loc179 : s179.regs.get .r9 + 280 = addr (a.store+280) := by rw [r176 .r9 (by decide),r173 .r9 (by decide),gr9];apply plusAddr (y:=280);omega
  erw [loc179] at d179
  have p179 := single ha h179 i179 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st179.symm
    (xs:=[rd (a.store+280) 8]) (by simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc179)
  have h186 : Ready e a s186 186 := h179.move pc179 l179 df179 m179 .rsi (by simp [sysvCalleeSaved])
    r179 (by rw [r179 _ (by decide)];exact h179.slot)
  have x179 : s186.regs.get .rsi = addr (a.validatorOffset) := by exact d179.trans (readWord (s:=s179) (storeSpan he (off:=280) (by decide) (by decide)).fit (show u64At s179.mem.read (a.store+280) = a.validatorOffset from by rw [b179];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.validatorOffset))
  have b186 : s186.mem.read = s.mem.read := by rw [m179];exact b179
  generalize st186 : step i186 s186 = s189
  obtain ⟨pc186,l186,df186,m186,d186,r186⟩ := exec186 h186.live st186.symm
  have p186 := single ha h186 i186 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st186.symm (xs:=[]) rfl
  have h189 : Ready e a s189 189 := h186.move pc186 l186 df186 m186 .rsi (by simp [sysvCalleeSaved])
    r186 (by rw [r186 _ (by decide)];exact h186.slot)
  have x186 : s189.regs.get .rsi = addr (votesAt a) := by rw [d186,x179,r179 .r9 (by decide),r176 .r9 (by decide),r173 .r9 (by decide),gr9];exact plusAddr _ _ _ (Nat.add_comm _ _)
  have b189 : s189.mem.read = s.mem.read := by rw [m186];exact b186
  generalize st189 : step i189 s189 = s196
  obtain ⟨pc189,l189,df189,m189,d189,r189⟩ := exec189 h189.live st189.symm
  have loc189 : s189.regs.get .r9 + 288 = addr (a.store+288) := by rw [r186 .r9 (by decide),r179 .r9 (by decide),r176 .r9 (by decide),r173 .r9 (by decide),gr9];apply plusAddr (y:=288);omega
  erw [loc189] at d189
  have p189 := single ha h189 i189 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st189.symm
    (xs:=[rd (a.store+288) 8]) (by simp [accessOf,dataAccesses,operandAccess,i189,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc189)
  have h196 : Ready e a s196 196 := h189.move pc189 l189 df189 m189 .rcx (by simp [sysvCalleeSaved])
    r189 (by rw [r189 _ (by decide)];exact h189.slot)
  have x189 : s196.regs.get .rcx = addr (a.count) := by exact d189.trans (readWord (s:=s189) (storeSpan he (off:=288) (by decide) (by decide)).fit (show u64At s189.mem.read (a.store+288) = a.count from by rw [b189];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.count))
  have b196 : s196.mem.read = s.mem.read := by rw [m189];exact b189
  generalize st196 : step i196 s196 = s199
  obtain ⟨pc196,l196,df196,m196,zf196,d196,r196⟩ := exec196 h196.live st196.symm
  have p196 := single ha h196 i196 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st196.symm (xs:=[]) rfl
  have h199 : Ready e a s199 199 := h196.move pc196 l196 df196 m196 .r10 (by simp [sysvCalleeSaved])
    r196 (by rw [r196 _ (by decide)];exact h196.slot)
  have x196 : s199.regs.get .r10 = addr (a.validators-a.count) := by rw [d196,r189 .r10 (by decide),r186 .r10 (by decide),r179 .r10 (by decide),r176 .r10 (by decide),r173 .r10 (by decide),gr10,x189,addrDiff en.2.1]
  have b199 : s199.mem.read = s.mem.read := by rw [m196];exact b196
  generalize st199 : step i199 s199 = s203
  obtain ⟨pc199,l199,df199,m199,d199,r199⟩ := exec199 h199.live st199.symm
  have p199 := single ha h199 i199 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st199.symm (xs:=[]) rfl
  have h203 : Ready e a s203 203 := h199.move pc199 l199 df199 m199 .rcx (by simp [sysvCalleeSaved])
    r199 (by rw [r199 _ (by decide)];exact h199.slot)
  have x199 : s203.regs.get .rcx = addr (used a) := by rw [d199,r196 .rcx (by decide),x189];exact leftShift a.count 5
  have b203 : s203.mem.read = s.mem.read := by rw [m199];exact b199
  exact ⟨_,
    h203,
    ((((((p173.join p176).join p179).join p186).join p189).join p196).join p199),
    b203,
    (by rw [r199 .rsi (by decide), r196 .rsi (by decide), r189 .rsi (by decide), x186]),
    (by rw [r199 .rdi (by decide), r196 .rdi (by decide), r189 .rdi (by decide), r186 .rdi (by decide), r179 .rdi (by decide), x176]),
    x199,
    (by rw [r199 .r10 (by decide), x196])⟩

end Lantern.Proofs.X86_64.StoreCopy
