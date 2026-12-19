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

def payownerLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 181 i181,
    entry e 185 i185]

def payownerData (_e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List DataAccess := [
    rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8]


theorem runPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc))
    (orig : s.mem.read = m)
    (h : Ready e a s 181)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (payBase a+56*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (length a-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if idx ≠ (item a true pos).builderIndex.toNat then 193 else 187) ∧
      Segment e s t (payownerLog e a idx pos acc) (payownerData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (payBase a+56*pos) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (length a-pos) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s181 := s
  have h181 : Ready e a s181 181 := h
  have b181 : s181.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  generalize st181 : step i181 s181 = s185
  obtain ⟨pc181,l181,df181,m181,zf181,r181⟩ := exec181 h181.live st181.symm
  have loc181 : s181.regs.get .rsi + 40 = addr (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) := by rw [grsi];exact plusAddr _ 40 _ rfl

  have p181 := single ha h181 i181 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st181.symm
    (xs:=[rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i181,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc181)
  have load181 := readWord (s:=s181) (indexSpan he (pay:=true) hj).fit (show readLE s181.mem.read (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8 = (item a true pos).builderIndex.toNat from by rw [b181,orig];exact (he.queued true pos hj).2)
  have h185 : Ready e a s185 185 := h181.store pc181 l181 df181 r181 (by unfold Frame;rw [m181];exact h181.frame) rfl
  have b185 : s185.mem.read = s.mem.read := by rw [m181]
  obtain ⟨s187,h187,p185,m185,r185⟩ := branch185 ha h185 (idx ≠ (item a true pos).builderIndex.toNat) (by
      simp only [Cc.eval,zf181];erw [loc181,load181,gr10];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := bounds he;omega) (UInt64.toNat_lt _))
  have b187 : s187.mem.read = s.mem.read := by rw [m185];exact b185
  exact ⟨_,
    h187,
    (p181.join p185),
    b187,
    (by rw [r185, r181, grdi]),
    (by rw [r185, r181, grsi]),
    (by rw [r185, r181, grdx]),
    (by rw [r185, r181, grcx]),
    (by rw [r185, r181, gr8]),
    (by rw [r185, r181, gr9]),
    (by rw [r185, r181, gr10]),
    (by rw [r185, r181, gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
