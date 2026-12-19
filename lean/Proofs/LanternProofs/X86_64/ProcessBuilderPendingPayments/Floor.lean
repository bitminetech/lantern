import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def floorLog (e : Env) (_a : Args) : Log := [
    entry e 161 i161,
    entry e 166 i166,
    entry e 169 i169]

def floorData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runFloor (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a s 161)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 1000000000 ≤ acc then 174 else 171) ∧
      Segment e s t (floorLog e a) (floorData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r11 = addr (acc) ∧
      t.regs.get .rax = addr (1000000000) := by
  let s161 := s
  have h161 : Ready e a s161 161 := h
  have b161 : s161.mem.read = s.mem.read := rfl
  generalize st161 : step i161 s161 = s166
  obtain ⟨pc161,l161,df161,m161,d161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st161.symm (xs:=[]) rfl
  have h166 : Ready e a s166 166 := h161.move pc161 l161 df161 m161 .rax (by simp [sysvCalleeSaved])
    r161 (by rw [r161 _ (by decide)];exact h161.slot)
  have x161 : s166.regs.get .rax = addr (1000000000) := by exact d161
  have b166 : s166.mem.read = s.mem.read := by rw [m161]
  generalize st166 : step i166 s166 = s169
  obtain ⟨pc166,l166,df166,m166,cf166,zf166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st166.symm (xs:=[]) rfl
  have h169 : Ready e a s169 169 := h166.store pc166 l166 df166 r166 (by unfold Frame;rw [m166];exact h166.frame) rfl
  have b169 : s169.mem.read = s.mem.read := by rw [m166];exact b166
  obtain ⟨s171,h171,p169,m169,r169⟩ := branch169 ha h169 (1000000000 ≤ acc) (by
      simp [Cc.eval,cf166];rw [r161 .r11 (by decide),gr11,x161,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have b171 : s171.mem.read = s.mem.read := by rw [m169];exact b169
  exact ⟨_,
    h171,
    ((p161.join p166).join p169),
    b171,
    (by rw [r169, r166, r161 .rdi (by decide), grdi]),
    (by rw [r169, r166, r161 .rcx (by decide), grcx]),
    (by rw [r169, r166, r161 .r9 (by decide), gr9]),
    (by rw [r169, r166, r161 .r10 (by decide), gr10]),
    (by rw [r169, r166, r161 .r11 (by decide), gr11]),
    (by rw [r169, r166, x161])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
