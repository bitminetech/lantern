import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def paycreditLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 187 i187,
    entry e 191 i191]

def paycreditData (_e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List DataAccess := [
    rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) 8]


theorem runPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc))
    (orig : s.mem.read = m)
    (h : Ready e a s 187)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (payBase a+56*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (length a-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(item a true pos).amount.toNat then 235 else 193) ∧
      Segment e s t (paycreditLog e a idx pos acc) (paycreditData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (payBase a+56*pos) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (length a-pos) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc+(item a true pos).amount.toNat) := by
  let s187 := s
  have h187 : Ready e a s187 187 := h
  have b187 : s187.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  generalize st187 : step i187 s187 = s191
  obtain ⟨pc187,l187,df187,m187,cf187,d187,r187⟩ := exec187 h187.live st187.symm
  have loc187 : s187.regs.get .rsi + 32 = addr (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) := by rw [grsi];exact plusAddr _ 32 _ rfl
  erw [loc187] at d187
  have p187 := single ha h187 i187 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st187.symm
    (xs:=[rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i187,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc187)
  have h191 : Ready e a s191 191 := h187.move pc187 l187 df187 m187 .r11 (by simp [sysvCalleeSaved])
    r187 (by rw [r187 _ (by decide)];exact h187.slot)
  have load187 := readWord (s:=s187) (amountSpan he (pay:=true) hj).fit (show u64At s187.mem.read (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) = (item a true pos).amount.toNat from by rw [b187,orig];exact (he.queued true pos hj).1)
  have x187 : s191.regs.get .r11 = addr (acc+(item a true pos).amount.toNat) := by rw [d187,gr11,load187];exact plusAddr _ _ _ rfl
  have b191 : s191.mem.read = s.mem.read := by rw [m187]
  obtain ⟨s193,h193,p191,m191,r191⟩ := branch191 ha h191 (2^64 ≤ acc+(item a true pos).amount.toNat) (by
      simp only [Cc.eval,cf187,decide_eq_true_eq];erw [loc187,load187,gr11,addrVal small,addrVal (UInt64.toNat_lt _)])
  have b193 : s193.mem.read = s.mem.read := by rw [m191];exact b191
  exact ⟨_,
    h193,
    (p187.join p191),
    b193,
    (by rw [r191, r187 .rdi (by decide), grdi]),
    (by rw [r191, r187 .rsi (by decide), grsi]),
    (by rw [r191, r187 .rdx (by decide), grdx]),
    (by rw [r191, r187 .rcx (by decide), grcx]),
    (by rw [r191, r187 .r8 (by decide), gr8]),
    (by rw [r191, r187 .r9 (by decide), gr9]),
    (by rw [r191, r187 .r10 (by decide), gr10]),
    (by rw [r191, x187])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
