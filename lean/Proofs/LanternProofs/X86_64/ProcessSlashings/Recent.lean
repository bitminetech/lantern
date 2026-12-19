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
def recentLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 129 i129,
    entry e 132 i132,
    entry e 135 i135]

def recentData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (slash a idx) 8]


theorem runRecent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (_hi : idx+4 ≤ window a.preset)
    (small : acc < 2^64)
    (h : Ready e a s 129)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.slashes idx).toNat then 432 else 141) ∧
      Segment e s t (recentLog e a idx) (recentData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset - idx) ∧
      t.regs.get .rsi = addr (slash a idx) ∧
      t.regs.get .rax = addr (acc+(a.slashes idx).toNat) := by
  let s129 := s
  have h129 : Ready e a s129 129 := h
  have b129 : s129.mem.read = s.mem.read := rfl
  generalize st129 : step i129 s129 = s132
  obtain ⟨pc129,l129,df129,m129,d129,r129⟩ := exec129 h129.live st129.symm
  have loc129 : s129.regs.get .rsi = addr (slash a idx) := by rw [grsi]
  erw [loc129] at d129
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm
    (xs:=[rd (slash a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc129)
  have h132 : Ready e a s132 132 := h129.move pc129 l129 df129 m129 .r9 (by simp [sysvCalleeSaved])
    r129 (by rw [r129 _ (by decide)];exact h129.slot)
  have x129 : s132.regs.get .r9 = addr ((a.slashes idx).toNat) := by exact d129.trans (readWord (s:=s129) (slashSpan he (i:=idx) (by omega)).fit (show u64At s129.mem.read (slash a idx) = (a.slashes idx).toNat from by rw [b129,orig];exact he.slashes idx (by omega)))
  have b132 : s132.mem.read = s.mem.read := by rw [m129]
  generalize st132 : step i132 s132 = s135
  obtain ⟨pc132,l132,df132,m132,cf132,d132,r132⟩ := exec132 h132.live st132.symm
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm (xs:=[]) rfl
  have h135 : Ready e a s135 135 := h132.move pc132 l132 df132 m132 .rax (by simp [sysvCalleeSaved])
    r132 (by rw [r132 _ (by decide)];exact h132.slot)
  have x132 : s135.regs.get .rax = addr (acc+(a.slashes idx).toNat) := by rw [d132,r129 .rax (by decide),grax,x129];exact plusAddr (acc) ((a.slashes idx).toNat) (acc+(a.slashes idx).toNat) (by omega)
  have b135 : s135.mem.read = s.mem.read := by rw [m132];exact b132
  obtain ⟨s141,h141,p135,m135,r135⟩ := branch135 ha h135 (2^64 ≤ acc+(a.slashes idx).toNat) (by
      simp only [Cc.eval,cf132,decide_eq_true_eq];erw [r129 .rax (by decide),grax,x129,addrVal small,addrVal (a.slashes _).toNat_lt])
  have b141 : s141.mem.read = s.mem.read := by rw [m135];exact b135
  exact ⟨_,
    h141,
    ((p129.join p132).join p135),
    b141,
    (by rw [r135, r132 .rdi (by decide), r129 .rdi (by decide), grdi]),
    (by rw [r135, r132 .rcx (by decide), r129 .rcx (by decide), grcx]),
    (by rw [r135, r132 .r11 (by decide), r129 .r11 (by decide), gr11]),
    (by rw [r135, r132 .r8 (by decide), r129 .r8 (by decide), gr8]),
    (by rw [r135, r132 .rsi (by decide), r129 .rsi (by decide), grsi]),
    (by rw [r135, x132])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
