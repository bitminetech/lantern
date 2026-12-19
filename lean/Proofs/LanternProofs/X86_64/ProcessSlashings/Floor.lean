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
def floorLog (e : Env) (_a : Args) : Log := [
    entry e 100 i100,
    entry e 105 i105,
    entry e 108 i108]

def floorData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runFloor (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a s 100)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 1000000000 ≤ acc then 113 else 110) ∧
      Segment e s t (floorLog e a) (floorData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (acc) ∧
      t.regs.get .rax = addr (1000000000) := by
  let s100 := s
  have h100 : Ready e a s100 100 := h
  have b100 : s100.mem.read = s.mem.read := rfl
  generalize st100 : step i100 s100 = s105
  obtain ⟨pc100,l100,df100,m100,d100,r100⟩ := exec100 h100.live st100.symm
  have p100 := single ha h100 i100 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st100.symm (xs:=[]) rfl
  have h105 : Ready e a s105 105 := h100.move pc100 l100 df100 m100 .rax (by simp [sysvCalleeSaved])
    r100 (by rw [r100 _ (by decide)];exact h100.slot)
  have x100 : s105.regs.get .rax = addr (1000000000) := by rw [d100];rfl
  have b105 : s105.mem.read = s.mem.read := by rw [m100]
  generalize st105 : step i105 s105 = s108
  obtain ⟨pc105,l105,df105,m105,cf105,zf105,r105⟩ := exec105 h105.live st105.symm
  have p105 := single ha h105 i105 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st105.symm (xs:=[]) rfl
  have h108 : Ready e a s108 108 := h105.store pc105 l105 df105 r105 (by unfold Frame;rw [m105];exact h105.frame) rfl
  have b108 : s108.mem.read = s.mem.read := by rw [m105];exact b105
  obtain ⟨s110,h110,p108,m108,r108⟩ := branch108 ha h108 (1000000000 ≤ acc) (by
      simp [Cc.eval,cf105];rw [r100 .r11 (by decide),gr11,x100,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have b110 : s110.mem.read = s.mem.read := by rw [m108];exact b108
  exact ⟨_,
    h110,
    ((p100.join p105).join p108),
    b110,
    (by rw [r108, r105, r100 .rdi (by decide), grdi]),
    (by rw [r108, r105, r100 .rcx (by decide), grcx]),
    (by rw [r108, r105, r100 .r11 (by decide), gr11]),
    (by rw [r108, r105, x100])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
