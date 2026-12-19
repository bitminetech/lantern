import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def testLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : Log := [
    entry e 117 i117,
    entry e 120 i120,
    entry e 124 i124,
    entry e 127 i127]

def testData (_e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e a s 117)
    (grdi : s.regs.get .rdi = addr (seat a (pos a j k)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j k)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j))
    (gr8 : s.regs.get .r8 = addr (mask a j k))
    (gr9 : s.regs.get .r9 = addr (bits a.preset - k)) :
    ∃ t, Ready e a t (if chosen a (pos a j k) ≠ true then 139 else 129) ∧
      Segment e s t (testLog e a j k) (testData e a j k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (seat a (pos a j k)) ∧
      t.regs.get .rsi = addr (maskAddr a j) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a j k)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset - j) ∧
      t.regs.get .r8 = addr (mask a j k) ∧
      t.regs.get .r9 = addr (bits a.preset - k) := by
  let s117 := s
  have h117 : Ready e a s117 117 := h
  have b117 : s117.mem.read = s.mem.read := rfl
  generalize st117 : step i117 s117 = s120
  obtain ⟨pc117,l117,df117,m117,d117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st117.symm (xs:=[]) rfl
  have h120 : Ready e a s120 120 := h117.move pc117 l117 df117 m117 .r11 (by simp [sysvCalleeSaved])
    r117 (by rw [r117 _ (by decide)];exact h117.slot)
  have x117 : s120.regs.get .r11 = addr (mask a j k) := by rw [d117,gr8]
  have b120 : s120.mem.read = s.mem.read := by rw [m117]
  generalize st120 : step i120 s120 = s124
  obtain ⟨pc120,l120,df120,m120,d120,r120⟩ := exec120 h120.live st120.symm
  have p120 := single ha h120 i120 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st120.symm (xs:=[]) rfl
  have h124 : Ready e a s124 124 := h120.move pc120 l120 df120 m120 .r11 (by simp [sysvCalleeSaved])
    r120 (by rw [r120 _ (by decide)];exact h120.slot)
  have x120 : s124.regs.get .r11 = addr (mask a j k % 2) := by rw [d120,x117];exact bitEq he hj k
  have b124 : s124.mem.read = s.mem.read := by rw [m120];exact b120
  generalize st124 : step i124 s124 = s127
  obtain ⟨pc124,l124,df124,m124,zf124,r124⟩ := exec124 h124.live st124.symm
  have p124 := single ha h124 i124 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st124.symm (xs:=[]) rfl
  have h127 : Ready e a s127 127 := h124.store pc124 l124 df124 r124 (by unfold Frame;rw [m124];exact h124.frame) rfl
  have b127 : s127.mem.read = s.mem.read := by rw [m124];exact b124
  obtain ⟨s129,h129,p127,m127,r127⟩ := branch127 ha h127 (chosen a (pos a j k) ≠ true) (by
      simp only [Cc.eval,zf124];rw [x120];rw [beq_iff_eq];exact zeroBit hk)
  have b129 : s129.mem.read = s.mem.read := by rw [m127];exact b127
  exact ⟨_,
    h129,
    (((p117.join p120).join p124).join p127),
    b129,
    (by rw [r127, r124, r120 .rdi (by decide), r117 .rdi (by decide), grdi]),
    (by rw [r127, r124, r120 .rsi (by decide), r117 .rsi (by decide), grsi]),
    (by rw [r127, r124, r120 .rdx (by decide), r117 .rdx (by decide), grdx]),
    (by rw [r127, r124, r120 .rcx (by decide), r117 .rcx (by decide), grcx]),
    (by rw [r127, r124, r120 .r10 (by decide), r117 .r10 (by decide), gr10]),
    (by rw [r127, r124, r120 .r8 (by decide), r117 .r8 (by decide), gr8]),
    (by rw [r127, r124, r120 .r9 (by decide), r117 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
