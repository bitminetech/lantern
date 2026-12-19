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
def finalLog (e : Env) (a : Args) : Log := [
    entry e 52 (i52 a.preset),
    entry e 59 i59,
    entry e 61 i61,
    entry e 64 i64]

def finalData (_e : Env) (a : Args) : List DataAccess := [
    rd (flagsField a+120) 8]


theorem runFinal (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 52)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a)) :
    ∃ t, Ready e a t (if a.finalized.toNat < current a then 70 else 66) ∧
      Segment e s t (finalLog e a) (finalData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.config) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .rdx = addr (0) ∧
      t.regs.get .rax = addr (a.finalized.toNat) := by
  let s52 := s
  have h52 : Ready e a s52 52 := h
  have b52 : s52.mem.read = s.mem.read := rfl
  generalize st52 : step (i52 a.preset) s52 = s59
  obtain ⟨pc52,l52,df52,m52,d52,r52⟩ := exec52 a.preset h52.live st52.symm
  have loc52 : s52.regs.get .rdi + addr (flagsOffset a.preset + 120) = addr (flagsField a+120) := by rw [grdi];unfold flagsField;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc52] at d52
  have p52 := single ha h52 (i52 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st52.symm
    (xs:=[rd (flagsField a+120) 8]) (by generalize a.preset = pr at loc52 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset,rd,wr,Size.bytes,flagsOffset,validatorsOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc52 ⊢ <;> exact loc52)
  have h59 : Ready e a s59 59 := h52.move pc52 l52 df52 m52 .rax (by simp [sysvCalleeSaved])
    r52 (by rw [r52 _ (by decide)];exact h52.slot)
  have x52 : s59.regs.get .rax = addr (a.finalized.toNat) := by exact d52.trans (readWord (s:=s52) (flagsSpan he (off:=120) (by decide)).fit (show u64At s52.mem.read (flagsField a+120) = a.finalized.toNat from by rw [b52];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=120) (by decide)).toInput).trans he.final))
  have b59 : s59.mem.read = s.mem.read := by rw [m52]
  generalize st59 : step i59 s59 = s61
  obtain ⟨pc59,l59,df59,m59,d59,r59⟩ := exec59 h59.live st59.symm
  have p59 := single ha h59 i59 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st59.symm (xs:=[]) rfl
  have h61 : Ready e a s61 61 := h59.move pc59 l59 df59 m59 .rdx (by simp [sysvCalleeSaved])
    r59 (by rw [r59 _ (by decide)];exact h59.slot)
  have x59 : s61.regs.get .rdx = addr (0) := by exact d59
  have b61 : s61.mem.read = s.mem.read := by rw [m59];exact b59
  generalize st61 : step i61 s61 = s64
  obtain ⟨pc61,l61,df61,m61,cf61,zf61,r61⟩ := exec61 h61.live st61.symm
  have p61 := single ha h61 i61 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st61.symm (xs:=[]) rfl
  have h64 : Ready e a s64 64 := h61.store pc61 l61 df61 r61 (by unfold Frame;rw [m61];exact h61.frame) rfl
  have b64 : s64.mem.read = s.mem.read := by rw [m61];exact b61
  obtain ⟨s66,h66,p64,m64,r64⟩ := branch64 ha h64 (a.finalized.toNat < current a) (by
      simp only [Cc.eval,cf61,decide_eq_true_eq];erw [r59 .rax (by decide),x52,r59 .r8 (by decide),r52 .r8 (by decide),gr8,addrVal a.finalized.toNat_lt,addrVal (currentLt a)])
  have b66 : s66.mem.read = s.mem.read := by rw [m64];exact b64
  exact ⟨_,
    h66,
    (((p52.join p59).join p61).join p64),
    b66,
    (by rw [r64, r61, r59 .rdi (by decide), r52 .rdi (by decide), grdi]),
    (by rw [r64, r61, r59 .rsi (by decide), r52 .rsi (by decide), grsi]),
    (by rw [r64, r61, r59 .rcx (by decide), r52 .rcx (by decide), grcx]),
    (by rw [r64, r61, r59 .r11 (by decide), r52 .r11 (by decide), gr11]),
    (by rw [r64, r61, r59 .r8 (by decide), r52 .r8 (by decide), gr8]),
    (by rw [r64, r61, x59]),
    (by rw [r64, r61, r59 .rax (by decide), x52])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
