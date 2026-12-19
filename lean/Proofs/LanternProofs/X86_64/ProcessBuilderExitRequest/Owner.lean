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

def ownerLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 147 i147,
    entry e 151 i151]

def ownerData (_e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List DataAccess := [
    rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8]


theorem runOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc))
    (orig : s.mem.read = m)
    (h : Ready e a s 147)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.state+a.start+40*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.count-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if idx ≠ (item a false pos).builderIndex.toNat then 159 else 153) ∧
      Segment e s t (ownerLog e a idx pos acc) (ownerData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.count-pos) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s147 := s
  have h147 : Ready e a s147 147 := h
  have b147 : s147.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  generalize st147 : step i147 s147 = s151
  obtain ⟨pc147,l147,df147,m147,zf147,r147⟩ := exec147 h147.live st147.symm
  have loc147 : s147.regs.get .rsi + 32 = addr (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) := by rw [grsi];exact plusAddr _ 32 _ rfl

  have p147 := single ha h147 i147 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st147.symm
    (xs:=[rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc147)
  have load147 := readWord (s:=s147) (indexSpan he (pay:=false) hj).fit (show readLE s147.mem.read (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8 = (item a false pos).builderIndex.toNat from by rw [b147,orig];exact (he.queued false pos hj).2)
  have h151 : Ready e a s151 151 := h147.store pc147 l147 df147 r147 (by unfold Frame;rw [m147];exact h147.frame) rfl
  have b151 : s151.mem.read = s.mem.read := by rw [m147]
  obtain ⟨s153,h153,p151,m151,r151⟩ := branch151 ha h151 (idx ≠ (item a false pos).builderIndex.toNat) (by
      simp only [Cc.eval,zf147];erw [loc147,load147,gr10];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := bounds he;omega) (UInt64.toNat_lt _))
  have b153 : s153.mem.read = s.mem.read := by rw [m151];exact b151
  exact ⟨_,
    h153,
    (p147.join p151),
    b153,
    (by rw [r151, r147, grdi]),
    (by rw [r151, r147, grsi]),
    (by rw [r151, r147, grdx]),
    (by rw [r151, r147, grcx]),
    (by rw [r151, r147, gr8]),
    (by rw [r151, r147, gr9]),
    (by rw [r151, r147, gr10]),
    (by rw [r151, r147, gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
