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

def creditLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 153 i153,
    entry e 157 i157]

def creditData (_e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List DataAccess := [
    rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) 8]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc))
    (orig : s.mem.read = m)
    (h : Ready e a s 153)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.state+a.start+40*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.count-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(item a false pos).amount.toNat then 235 else 159) ∧
      Segment e s t (creditLog e a idx pos acc) (creditData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.count-pos) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc+(item a false pos).amount.toNat) := by
  let s153 := s
  have h153 : Ready e a s153 153 := h
  have b153 : s153.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  generalize st153 : step i153 s153 = s157
  obtain ⟨pc153,l153,df153,m153,cf153,d153,r153⟩ := exec153 h153.live st153.symm
  have loc153 : s153.regs.get .rsi + 24 = addr (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) := by rw [grsi];exact plusAddr _ 24 _ rfl
  erw [loc153] at d153
  have p153 := single ha h153 i153 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st153.symm
    (xs:=[rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i153,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc153)
  have h157 : Ready e a s157 157 := h153.move pc153 l153 df153 m153 .r11 (by simp [sysvCalleeSaved])
    r153 (by rw [r153 _ (by decide)];exact h153.slot)
  have load153 := readWord (s:=s153) (amountSpan he (pay:=false) hj).fit (show u64At s153.mem.read (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) = (item a false pos).amount.toNat from by rw [b153,orig];exact (he.queued false pos hj).1)
  have x153 : s157.regs.get .r11 = addr (acc+(item a false pos).amount.toNat) := by rw [d153,gr11,load153];exact plusAddr _ _ _ rfl
  have b157 : s157.mem.read = s.mem.read := by rw [m153]
  obtain ⟨s159,h159,p157,m157,r157⟩ := branch157 ha h157 (2^64 ≤ acc+(item a false pos).amount.toNat) (by
      simp only [Cc.eval,cf153,decide_eq_true_eq];erw [loc153,load153,gr11,addrVal small,addrVal (UInt64.toNat_lt _)])
  have b159 : s159.mem.read = s.mem.read := by rw [m157];exact b157
  exact ⟨_,
    h159,
    (p153.join p157),
    b159,
    (by rw [r157, r153 .rdi (by decide), grdi]),
    (by rw [r157, r153 .rsi (by decide), grsi]),
    (by rw [r157, r153 .rdx (by decide), grdx]),
    (by rw [r157, r153 .rcx (by decide), grcx]),
    (by rw [r157, r153 .r8 (by decide), gr8]),
    (by rw [r157, r153 .r9 (by decide), gr9]),
    (by rw [r157, r153 .r10 (by decide), gr10]),
    (by rw [r157, x153])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
