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
def firstLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 205 i205,
    entry e 208 i208,
    entry e 212 i212,
    entry e 216 i216]

def firstData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (payloadAddr a (3 * idx)) 8,
    rd (payloadAddr a (3 * idx+1)) 8,
    rd (payloadAddr a (3 * idx+2)) 8,
    wr (dest a (3 * idx)) 8]


theorem runFirst (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a s 205)
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grsi : s.regs.get .rsi = addr (payloadAddr a (3 * idx)))
    (grdx : s.regs.get .rdx = addr (dest a (3 * idx)))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (6 - idx)) :
    ∃ t, Ready e a t 219 ∧
      Segment e s t (firstLog e a idx) (firstData e a idx) ∧
      Wrote s.mem.read t.mem.read (dest a (3 * idx)) 8 (a.payload (3 * idx)) ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3 * idx)) ∧
      t.regs.get .rdx = addr (dest a (3 * idx)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6 - idx) ∧
      t.regs.get .r9 = addr (a.payload (3 * idx+1)) ∧
      t.regs.get .r11 = addr (a.payload (3 * idx+2)) := by
  let s205 := s
  have h205 : Ready e a s205 205 := h
  have b205 : s205.mem.read = s.mem.read := rfl
  generalize st205 : step i205 s205 = s208
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 h205.live st205.symm
  have loc205 : s205.regs.get .rsi = addr (payloadAddr a (3 * idx)) := by rw [grsi]
  erw [loc205] at d205
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm
    (xs:=[rd (payloadAddr a (3 * idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc205)
  have h208 : Ready e a s208 208 := h205.move pc205 l205 df205 m205 .r8 (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s208.regs.get .r8 = addr (a.payload (3 * idx)) := by exact d205.trans (readWord (s:=s205) (payloadSpan he (i:=(3 * idx)) (by omega)).fit (show u64At s205.mem.read (payloadAddr a (3 * idx)) = a.payload (3 * idx) from by rw [b205];exact read.readPayload he (by omega)))
  have b208 : s208.mem.read = s.mem.read := by rw [m205]
  generalize st208 : step i208 s208 = s212
  obtain ⟨pc208,l208,df208,m208,d208,r208⟩ := exec208 h208.live st208.symm
  have loc208 : s208.regs.get .rsi + 8 = addr (payloadAddr a (3 * idx+1)) := by rw [r205 .rsi (by decide),grsi];apply plusAddr (y:=8);unfold payloadAddr;omega
  erw [loc208] at d208
  have p208 := single ha h208 i208 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st208.symm
    (xs:=[rd (payloadAddr a (3 * idx+1)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i208,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc208)
  have h212 : Ready e a s212 212 := h208.move pc208 l208 df208 m208 .r9 (by simp [sysvCalleeSaved])
    r208 (by rw [r208 _ (by decide)];exact h208.slot)
  have x208 : s212.regs.get .r9 = addr (a.payload (3 * idx+1)) := by exact d208.trans (readWord (s:=s208) (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (show u64At s208.mem.read (payloadAddr a (3 * idx+1)) = a.payload (3 * idx+1) from by rw [b208];exact read.readPayload he (by omega)))
  have b212 : s212.mem.read = s.mem.read := by rw [m208];exact b208
  generalize st212 : step i212 s212 = s216
  obtain ⟨pc212,l212,df212,m212,d212,r212⟩ := exec212 h212.live st212.symm
  have loc212 : s212.regs.get .rsi + 16 = addr (payloadAddr a (3 * idx+2)) := by rw [r208 .rsi (by decide),r205 .rsi (by decide),grsi];apply plusAddr (y:=16);unfold payloadAddr;omega
  erw [loc212] at d212
  have p212 := single ha h212 i212 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st212.symm
    (xs:=[rd (payloadAddr a (3 * idx+2)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i212,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc212)
  have h216 : Ready e a s216 216 := h212.move pc212 l212 df212 m212 .r11 (by simp [sysvCalleeSaved])
    r212 (by rw [r212 _ (by decide)];exact h212.slot)
  have x212 : s216.regs.get .r11 = addr (a.payload (3 * idx+2)) := by exact d212.trans (readWord (s:=s212) (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (show u64At s212.mem.read (payloadAddr a (3 * idx+2)) = a.payload (3 * idx+2) from by rw [b212];exact read.readPayload he (by omega)))
  have b216 : s216.mem.read = s.mem.read := by rw [m212];exact b212
  generalize st216 : step i216 s216 = s219
  obtain ⟨pc216,l216,df216,m216,r216⟩ := exec216 h216.live st216.symm
  have loc216 : s216.regs.get .rdx = addr (dest a (3 * idx)) := by rw [r212 .rdx (by decide),r208 .rdx (by decide),r205 .rdx (by decide),grdx]
  erw [loc216] at m216
  have p216 := single ha h216 i216 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st216.symm
    (xs:=[wr (dest a (3 * idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc216)
  obtain ⟨fr216,data216,same216⟩ := publish (t:=s219) h216.frame (destSpan he en hit (i:=(3 * idx)) (by omega)).fit
    (destSpan he en hit (i:=(3 * idx)) (by omega)).wr (n:=a.payload (3 * idx)) (by rw [← he.payload (3 * idx) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [m216,r212 .r8 (by decide),r208 .r8 (by decide),x205])
  have wr216 : Wrote s216.mem.read s219.mem.read (dest a (3 * idx)) 8 (a.payload (3 * idx)) := ⟨data216.2,same216⟩
  have h219 : Ready e a s219 219 := h216.store pc216 l216 df216 r216 fr216 rfl
  rw [b216] at wr216
  have b219 := wr216
  exact ⟨_,
    h219,
    (((p205.join p208).join p212).join p216),
    b219,
    (by rw [r216, r212 .rdi (by decide), r208 .rdi (by decide), r205 .rdi (by decide), grdi]),
    (by rw [r216, r212 .rsi (by decide), r208 .rsi (by decide), r205 .rsi (by decide), grsi]),
    (by rw [r216, r212 .rdx (by decide), r208 .rdx (by decide), r205 .rdx (by decide), grdx]),
    (by rw [r216, r212 .rcx (by decide), r208 .rcx (by decide), r205 .rcx (by decide), grcx]),
    (by rw [r216, r212 .r10 (by decide), r208 .r10 (by decide), r205 .r10 (by decide), gr10]),
    (by rw [r216, r212 .r9 (by decide), x208]),
    (by rw [r216, x212])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
