import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def initLog (e : Env) (a : Args) : Log := [
    entry e 30 (i30 a.mode),
    entry e 37 i37,
    entry e 40 i40,
    entry e 44 (i44 a.mode),
    entry e 48 i48]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a) 8,
    rd (a.state+48) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 30)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators)) :
    ∃ t, Ready e a t 51 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators-0) ∧
      t.regs.get .rsi = addr (record a 0) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (0) := by
  let s30 := s
  have h30 : Ready e a s30 30 := h
  have b30 : s30.mem.read = s.mem.read := rfl
  generalize st30 : step (i30 a.mode) s30 = s37
  obtain ⟨pc30,l30,df30,m30,d30,r30⟩ := exec30 a.mode h30.live st30.symm
  have loc30 : s30.regs.get .rdi + addr (GetEligibleValidatorIndices.valRef a.mode.preset + 0) = addr (field a) := by rw [grdi];rw [modePreset];apply plusAddr;unfold field;omega
  erw [loc30] at d30
  have p30 := single ha h30 (i30 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st30.symm
    (xs:=[rd (field a) 8]) (by generalize a.mode = pr at loc30 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset,rd,wr,Size.bytes,Mode.preset,GetEligibleValidatorIndices.valRef,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc30 ⊢ <;> exact loc30)
  have h37 : Ready e a s37 37 := h30.move pc30 l30 df30 m30 .rsi (by simp [sysvCalleeSaved])
    r30 (by rw [r30 _ (by decide)];exact h30.slot)
  have x30 : s37.regs.get .rsi = addr (a.offset) := by exact d30.trans (readWord (s:=s30) (fieldSpan he (off:=0) (by decide)).fit (show u64At s30.mem.read (field a) = a.offset from by rw [b30,orig];exact he.validators.offsetEq))
  have b37 : s37.mem.read = s.mem.read := by rw [m30]
  generalize st37 : step i37 s37 = s40
  obtain ⟨pc37,l37,df37,m37,cf37,d37,r37⟩ := exec37 h37.live st37.symm
  have p37 := single ha h37 i37 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st37.symm (xs:=[]) rfl
  have h40 : Ready e a s40 40 := h37.move pc37 l37 df37 m37 .rsi (by simp [sysvCalleeSaved])
    r37 (by rw [r37 _ (by decide)];exact h37.slot)
  have x37 : s40.regs.get .rsi = addr (record a 0) := by rw [d37,x30,r30 .rdi (by decide),grdi];exact plusAddr (a.offset) (a.state) (record a 0) (by unfold record;omega)
  have b40 : s40.mem.read = s.mem.read := by rw [m37];exact b37
  generalize st40 : step i40 s40 = s44
  obtain ⟨pc40,l40,df40,m40,d40,r40⟩ := exec40 h40.live st40.symm
  have loc40 : s40.regs.get .rdi + 48 = addr (a.state+48) := by rw [r37 .rdi (by decide),r30 .rdi (by decide),grdi];apply plusAddr (y:=48);omega
  erw [loc40] at d40
  have p40 := single ha h40 i40 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st40.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc40)
  have h44 : Ready e a s44 44 := h40.move pc40 l40 df40 m40 .rdx (by simp [sysvCalleeSaved])
    r40 (by rw [r40 _ (by decide)];exact h40.slot)
  have x40 : s44.regs.get .rdx = addr (a.slot.toNat) := by exact d40.trans (readWord (s:=s40) (slotSpan he).fit (show u64At s40.mem.read (a.state+48) = a.slot.toNat from by rw [b40,orig];exact he.validators.slotEq))
  have b44 : s44.mem.read = s.mem.read := by rw [m40];exact b40
  generalize st44 : step (i44 a.mode) s44 = s48
  obtain ⟨pc44,l44,df44,m44,d44,r44⟩ := exec44 a.mode h44.live st44.symm
  have p44 := single ha h44 (i44 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st44.symm (xs:=[]) rfl
  have h48 : Ready e a s48 48 := h44.move pc44 l44 df44 m44 .rdx (by simp [sysvCalleeSaved])
    r44 (by rw [r44 _ (by decide)];exact h44.slot)
  have x44 : s48.regs.get .rdx = addr (current a) := by rw [d44,x40,modePreset,unitShift a a.slot.toNat_lt];rfl
  have b48 : s48.mem.read = s.mem.read := by rw [m44];exact b44
  generalize st48 : step i48 s48 = s51
  obtain ⟨pc48,l48,df48,m48,d48,r48⟩ := exec48 h48.live st48.symm
  have p48 := single ha h48 i48 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st48.symm (xs:=[]) rfl
  have h51 : Ready e a s51 51 := h48.move pc48 l48 df48 m48 .r11 (by simp [sysvCalleeSaved])
    r48 (by rw [r48 _ (by decide)];exact h48.slot)
  have x48 : s51.regs.get .r11 = addr (0) := by exact d48
  have b51 : s51.mem.read = s.mem.read := by rw [m48];exact b48
  exact ⟨_,
    h51,
    ((((p30.join p37).join p40).join p44).join p48),
    b51,
    (by rw [r48 .rdi (by decide), r44 .rdi (by decide), r40 .rdi (by decide), r37 .rdi (by decide), r30 .rdi (by decide), grdi]),
    (by rw [r48 .rcx (by decide), r44 .rcx (by decide), r40 .rcx (by decide), r37 .rcx (by decide), r30 .rcx (by decide), grcx]),
    (by rw [r48 .r8 (by decide),r44 .r8 (by decide),r40 .r8 (by decide),r37 .r8 (by decide),r30 .r8 (by decide),gr8] <;> rfl),
    (by rw [r48 .rsi (by decide), r44 .rsi (by decide), r40 .rsi (by decide), x37]),
    (by rw [r48 .rdx (by decide), x44]),
    x48⟩

end Lantern.Proofs.X86_64.ProcessSlashings
