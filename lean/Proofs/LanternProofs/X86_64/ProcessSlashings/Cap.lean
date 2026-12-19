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
def capLog (e : Env) (_a : Args) : Log := [
    entry e 211 i211,
    entry e 214 i214]

def capData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCap (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e a s 211)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (grax : s.regs.get .rax = addr (scaled a)) :
    ∃ t, Ready e a t (if scaled a < stake a then 219 else 216) ∧
      Segment e s t (capLog e a) (capData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .rax = addr (scaled a) := by
  let s211 := s
  have h211 : Ready e a s211 211 := h
  have b211 : s211.mem.read = s.mem.read := rfl
  generalize st211 : step i211 s211 = s214
  obtain ⟨pc211,l211,df211,m211,cf211,zf211,r211⟩ := exec211 h211.live st211.symm
  have p211 := single ha h211 i211 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st211.symm (xs:=[]) rfl
  have h214 : Ready e a s214 214 := h211.store pc211 l211 df211 r211 (by unfold Frame;rw [m211];exact h211.frame) rfl
  have b214 : s214.mem.read = s.mem.read := by rw [m211]
  obtain ⟨s216,h216,p214,m214,r214⟩ := branch214 ha h214 (scaled a < stake a) (by
      simp only [Cc.eval,cf211,decide_eq_true_eq];erw [grax,gr11,addrVal ok.2,addrVal (stakeLt ok)])
  have b216 : s216.mem.read = s.mem.read := by rw [m214];exact b214
  exact ⟨_,
    h216,
    (p211.join p214),
    b216,
    (by rw [r214, r211, grdi]),
    (by rw [r214, r211, grcx]),
    (by rw [r214, r211, gr11]),
    (by rw [r214, r211, grax])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
