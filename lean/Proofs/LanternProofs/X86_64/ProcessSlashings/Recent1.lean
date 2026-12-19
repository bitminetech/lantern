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
def recent1Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 141 i141,
    entry e 145 i145,
    entry e 148 i148]

def recent1Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (slash a (idx+1)) 8]


theorem runRecent1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (_hi : idx+4 ≤ window a.preset)
    (small : acc < 2^64)
    (h : Ready e a s 141)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.slashes (idx+1)).toNat then 432 else 154) ∧
      Segment e s t (recent1Log e a idx) (recent1Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset - idx) ∧
      t.regs.get .rsi = addr (slash a idx) ∧
      t.regs.get .rax = addr (acc+(a.slashes (idx+1)).toNat) := by
  let s141 := s
  have h141 : Ready e a s141 141 := h
  have b141 : s141.mem.read = s.mem.read := rfl
  generalize st141 : step i141 s141 = s145
  obtain ⟨pc141,l141,df141,m141,d141,r141⟩ := exec141 h141.live st141.symm
  have loc141 : s141.regs.get .rsi + 8 = addr (slash a (idx+1)) := by rw [grsi];apply plusAddr (y:=8);unfold slash;omega
  erw [loc141] at d141
  have p141 := single ha h141 i141 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st141.symm
    (xs:=[rd (slash a (idx+1)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i141,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc141)
  have h145 : Ready e a s145 145 := h141.move pc141 l141 df141 m141 .r9 (by simp [sysvCalleeSaved])
    r141 (by rw [r141 _ (by decide)];exact h141.slot)
  have x141 : s145.regs.get .r9 = addr ((a.slashes (idx+1)).toNat) := by exact d141.trans (readWord (s:=s141) (slashSpan he (i:=(idx+1)) (by omega)).fit (show u64At s141.mem.read (slash a (idx+1)) = (a.slashes (idx+1)).toNat from by rw [b141,orig];exact he.slashes (idx+1) (by omega)))
  have b145 : s145.mem.read = s.mem.read := by rw [m141]
  generalize st145 : step i145 s145 = s148
  obtain ⟨pc145,l145,df145,m145,cf145,d145,r145⟩ := exec145 h145.live st145.symm
  have p145 := single ha h145 i145 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st145.symm (xs:=[]) rfl
  have h148 : Ready e a s148 148 := h145.move pc145 l145 df145 m145 .rax (by simp [sysvCalleeSaved])
    r145 (by rw [r145 _ (by decide)];exact h145.slot)
  have x145 : s148.regs.get .rax = addr (acc+(a.slashes (idx+1)).toNat) := by rw [d145,r141 .rax (by decide),grax,x141];exact plusAddr (acc) ((a.slashes (idx+1)).toNat) (acc+(a.slashes (idx+1)).toNat) (by omega)
  have b148 : s148.mem.read = s.mem.read := by rw [m145];exact b145
  obtain ⟨s154,h154,p148,m148,r148⟩ := branch148 ha h148 (2^64 ≤ acc+(a.slashes (idx+1)).toNat) (by
      simp only [Cc.eval,cf145,decide_eq_true_eq];erw [r141 .rax (by decide),grax,x141,addrVal small,addrVal (a.slashes _).toNat_lt])
  have b154 : s154.mem.read = s.mem.read := by rw [m148];exact b148
  exact ⟨_,
    h154,
    ((p141.join p145).join p148),
    b154,
    (by rw [r148, r145 .rdi (by decide), r141 .rdi (by decide), grdi]),
    (by rw [r148, r145 .rcx (by decide), r141 .rcx (by decide), grcx]),
    (by rw [r148, r145 .r11 (by decide), r141 .r11 (by decide), gr11]),
    (by rw [r148, r145 .r8 (by decide), r141 .r8 (by decide), gr8]),
    (by rw [r148, r145 .rsi (by decide), r141 .rsi (by decide), grsi]),
    (by rw [r148, x145])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
