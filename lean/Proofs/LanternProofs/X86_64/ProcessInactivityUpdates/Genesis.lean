import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def genesisLog (e : Env) (a : Args) : Log := [
    entry e 35 i35,
    entry e 39 (i39 a.preset),
    entry e 43 i43,
    entry e 46 i46]

def genesisData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8]


theorem runGenesis (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 35)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators)) :
    ∃ t, Ready e a t (if current a = 0 then 259 else 52) ∧
      Segment e s t (genesisLog e a) (genesisData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.config) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) := by
  let s35 := s
  have h35 : Ready e a s35 35 := h
  have b35 : s35.mem.read = s.mem.read := rfl
  generalize st35 : step i35 s35 = s39
  obtain ⟨pc35,l35,df35,m35,d35,r35⟩ := exec35 h35.live st35.symm
  have loc35 : s35.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  erw [loc35] at d35
  have p35 := single ha h35 i35 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st35.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc35)
  have h39 : Ready e a s39 39 := h35.move pc35 l35 df35 m35 .r8 (by simp [sysvCalleeSaved])
    r35 (by rw [r35 _ (by decide)];exact h35.slot)
  have x35 : s39.regs.get .r8 = addr (a.slot.toNat) := by exact d35.trans (readWord (s:=s35) (slotSpan he).fit (show u64At s35.mem.read (a.state+48) = a.slot.toNat from by rw [b35];exact (read.read (Nat.zero_le _) (slotSpan he).toInput).trans he.validators.slotEq))
  have b39 : s39.mem.read = s.mem.read := by rw [m35]
  generalize st39 : step (i39 a.preset) s39 = s43
  obtain ⟨pc39,l39,df39,m39,d39,r39⟩ := exec39 a.preset h39.live st39.symm
  have p39 := single ha h39 (i39 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st39.symm (xs:=[]) rfl
  have h43 : Ready e a s43 43 := h39.move pc39 l39 df39 m39 .r8 (by simp [sysvCalleeSaved])
    r39 (by rw [r39 _ (by decide)];exact h39.slot)
  have x39 : s43.regs.get .r8 = addr (current a) := by rw [d39,x35,slotShift]
  have b43 : s43.mem.read = s.mem.read := by rw [m39];exact b39
  generalize st43 : step i43 s43 = s46
  obtain ⟨pc43,l43,df43,m43,zf43,r43⟩ := exec43 h43.live st43.symm
  have p43 := single ha h43 i43 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st43.symm (xs:=[]) rfl
  have h46 : Ready e a s46 46 := h43.store pc43 l43 df43 r43 (by unfold Frame;rw [m43];exact h43.frame) rfl
  have b46 : s46.mem.read = s.mem.read := by rw [m43];exact b43
  obtain ⟨s52,h52,p46,m46,r46⟩ := branch46 ha h46 (current a = 0) (by
      simp only [Cc.eval,zf43];rw [x39];rw [beq_iff_eq];exact addrZero (currentLt a))
  have b52 : s52.mem.read = s.mem.read := by rw [m46];exact b46
  exact ⟨_,
    h52,
    (((p35.join p39).join p43).join p46),
    b52,
    (by rw [r46, r43, r39 .rdi (by decide), r35 .rdi (by decide), grdi]),
    (by rw [r46, r43, r39 .rsi (by decide), r35 .rsi (by decide), grsi]),
    (by rw [r46, r43, r39 .rcx (by decide), r35 .rcx (by decide), grcx]),
    (by rw [r46, r43, r39 .r11 (by decide), r35 .r11 (by decide), gr11]),
    (by rw [r46, r43, x39])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
