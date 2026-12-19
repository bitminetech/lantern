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

def bumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 159 i159,
    entry e 163 i163,
    entry e 167 i167]

def bumpData (_e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.bump false idx pos acc))
    (_orig : s.mem.read = m)
    (h : Ready e a s 159)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.state+a.start+40*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.count-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t 142 ∧
      Segment e s t (bumpLog e a idx pos acc) (bumpData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.state+a.start+40*(pos+1)) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.count-(pos+1)) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s159 := s
  have h159 : Ready e a s159 159 := h
  have b159 : s159.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  generalize st159 : step i159 s159 = s163
  obtain ⟨pc159,l159,df159,m159,d159,r159⟩ := exec159 h159.live st159.symm
  have p159 := single ha h159 i159 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st159.symm (xs:=[]) rfl
  have h163 : Ready e a s163 163 := h159.move pc159 l159 df159 m159 .rsi (by simp [sysvCalleeSaved])
    r159 (by rw [r159 _ (by decide)];exact h159.slot)
  have x159 : s163.regs.get .rsi = addr (a.state+a.start+40*pos+40) := by rw [d159,grsi];exact (plusAddr _ 40 _ rfl)
  have b163 : s163.mem.read = s.mem.read := by rw [m159]
  generalize st163 : step i163 s163 = s167
  obtain ⟨pc163,l163,df163,m163,d163,r163⟩ := exec163 h163.live st163.symm
  have p163 := single ha h163 i163 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st163.symm (xs:=[]) rfl
  have h167 : Ready e a s167 167 := h163.move pc163 l163 df163 m163 .rcx (by simp [sysvCalleeSaved])
    r163 (by rw [r163 _ (by decide)];exact h163.slot)
  have x163 : s167.regs.get .rcx = addr (a.count-(pos+1)) := by rw [d163,r159 .rcx (by decide),grcx,decLeft hj]
  have b167 : s167.mem.read = s.mem.read := by rw [m163];exact b163
  obtain ⟨s169,h169,p167,m167,r167⟩ := back167 ha h167
  have b169 : s169.mem.read = s.mem.read := by rw [m167];exact b167
  exact ⟨_,
    h169,
    ((p159.join p163).join p167),
    b169,
    (by rw [r167, r163 .rdi (by decide), r159 .rdi (by decide), grdi]),
    (by rw [r167,r163 .rsi (by decide),x159];apply congrArg addr;omega),
    (by rw [r167, r163 .rdx (by decide), r159 .rdx (by decide), grdx]),
    (by rw [r167, x163]),
    (by rw [r167, r163 .r8 (by decide), r159 .r8 (by decide), gr8]),
    (by rw [r167, r163 .r9 (by decide), r159 .r9 (by decide), gr9]),
    (by rw [r167, r163 .r10 (by decide), r159 .r10 (by decide), gr10]),
    (by rw [r167, r163 .r11 (by decide), r159 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
