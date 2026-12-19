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

def epochatLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 208 i208,
    entry e 212 (i212 a.preset),
    entry e 216 i216,
    entry e 223 i223]

def epochatData (_e : Env) (a : Args) (_idx : Nat) : List DataAccess := [
    rd (a.state+48) 8,
    rd (a.config+1312) 8]


theorem runEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx))
    (orig : s.mem.read = m)
    (h : Ready e a s 208)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx)) :
    ∃ t, Ready e a t (if 2^64 ≤ deadline a then 235 else 225) ∧
      Segment e s t (epochatLog e a idx) (epochatData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .rax = addr (deadline a) := by
  let s208 := s
  have h208 : Ready e a s208 208 := h
  have b208 : s208.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st208 : step i208 s208 = s212
  obtain ⟨pc208,l208,df208,m208,d208,r208⟩ := exec208 h208.live st208.symm
  have loc208 : s208.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact plusAddr _ 48 _ rfl
  erw [loc208] at d208
  have p208 := single ha h208 i208 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st208.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i208,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc208)
  have h212 : Ready e a s212 212 := h208.move pc208 l208 df208 m208 .rax (by simp [sysvCalleeSaved])
    r208 (by rw [r208 _ (by decide)];exact h208.slot)
  have x208 : s212.regs.get .rax = addr (a.slot.toNat) := by exact d208.trans (readWord (s:=s208) (slotSpan he).fit (show u64At s208.mem.read (a.state+48) = a.slot.toNat from by rw [b208,orig];exact he.slot))
  have b212 : s212.mem.read = s.mem.read := by rw [m208]
  generalize st212 : step (i212 a.preset) s212 = s216
  obtain ⟨pc212,l212,df212,m212,d212,r212⟩ := exec212 a.preset h212.live st212.symm
  have p212 := single ha h212 (i212 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st212.symm (xs:=[]) rfl
  have h216 : Ready e a s216 216 := h212.move pc212 l212 df212 m212 .rax (by simp [sysvCalleeSaved])
    r212 (by rw [r212 _ (by decide)];exact h212.slot)
  have x212 : s216.regs.get .rax = addr (epoch a) := by rw [d212,x208,shiftEpoch]
  have b216 : s216.mem.read = s.mem.read := by rw [m212];exact b212
  generalize st216 : step i216 s216 = s223
  obtain ⟨pc216,l216,df216,m216,cf216,d216,r216⟩ := exec216 h216.live st216.symm
  have loc216 : s216.regs.get .rdx + 1312 = addr (a.config+1312) := by rw [r212 .rdx (by decide),r208 .rdx (by decide),grdx];exact plusAddr _ 1312 _ rfl
  erw [loc216] at d216
  have p216 := single ha h216 i216 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st216.symm
    (xs:=[rd (a.config+1312) 8]) (by simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc216)
  have h223 : Ready e a s223 223 := h216.move pc216 l216 df216 m216 .rax (by simp [sysvCalleeSaved])
    r216 (by rw [r216 _ (by decide)];exact h216.slot)
  have load216 := readWord (s:=s216) (delaySpan he).fit (show u64At s216.mem.read (a.config+1312) = a.delay.toNat from by rw [b216,orig];exact he.delay)
  have x216 : s223.regs.get .rax = addr (epoch a+a.delay.toNat) := by rw [d216,x212,load216];exact plusAddr _ _ _ rfl
  have b223 : s223.mem.read = s.mem.read := by rw [m216];exact b216
  obtain ⟨s225,h225,p223,m223,r223⟩ := branch223 ha h223 (2^64 ≤ deadline a) (by
      simp only [Cc.eval,cf216,decide_eq_true_eq];erw [loc216,load216,x212,addrVal (epochLt a),addrVal (UInt64.toNat_lt _)];rfl)
  have b225 : s225.mem.read = s.mem.read := by rw [m223];exact b223
  exact ⟨_,
    h225,
    (((p208.join p212).join p216).join p223),
    b225,
    (by rw [r223, r216 .r8 (by decide), r212 .r8 (by decide), r208 .r8 (by decide), gr8]),
    (by rw [r223, r216 .r9 (by decide), r212 .r9 (by decide), r208 .r9 (by decide), gr9]),
    (by rw [r223,x216];rfl)⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
