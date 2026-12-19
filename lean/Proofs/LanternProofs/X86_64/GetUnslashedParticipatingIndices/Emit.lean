import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def emitLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 171 i171,
    entry e 174 i174,
    entry e 178 i178,
    entry e 181 i181]

def emitData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    wr (dest a j+24) 8]


theorem runEmit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (room : extent a ≤ a.room)
    (hj : j < a.validators)
    (h : Ready e a s 171)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t 185 ∧
      Segment e s t (emitLog e a j) (emitData e a j) ∧
      Wrote s.mem.read t.mem.read (dest a j+24) 8 (idx) ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s171 := s
  have h171 : Ready e a s171 171 := h
  have b171 : s171.mem.read = s.mem.read := rfl
  generalize st171 : step i171 s171 = s174
  obtain ⟨pc171,l171,df171,m171,d171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st171.symm (xs:=[]) rfl
  have h174 : Ready e a s174 174 := h171.move pc171 l171 df171 m171 .rax (by simp [sysvCalleeSaved])
    r171 (by rw [r171 _ (by decide)];exact h171.slot)
  have x171 : s174.regs.get .rax = addr (j) := by rw [d171,gr11]
  have b174 : s174.mem.read = s.mem.read := by rw [m171]
  generalize st174 : step i174 s174 = s178
  obtain ⟨pc174,l174,df174,m174,d174,r174⟩ := exec174 h174.live st174.symm
  have p174 := single ha h174 i174 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st174.symm (xs:=[]) rfl
  have h178 : Ready e a s178 178 := h174.move pc174 l174 df174 m174 .rax (by simp [sysvCalleeSaved])
    r174 (by rw [r174 _ (by decide)];exact h174.slot)
  have x174 : s178.regs.get .rax = addr (j*8) := by rw [d174,x171,leftShift]
  have b178 : s178.mem.read = s.mem.read := by rw [m174];exact b174
  generalize st178 : step i178 s178 = s181
  obtain ⟨pc178,l178,df178,m178,d178,r178⟩ := exec178 h178.live st178.symm
  have p178 := single ha h178 i178 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st178.symm (xs:=[]) rfl
  have h181 : Ready e a s181 181 := h178.move pc178 l178 df178 m178 .rax (by simp [sysvCalleeSaved])
    r178 (by rw [r178 _ (by decide)];exact h178.slot)
  have x178 : s181.regs.get .rax = addr (dest a j) := by rw [d178,r174 .r8 (by decide),r171 .r8 (by decide),gr8,x174,BitVec.add_comm];exact (BitVec.ofNat_add (a.out) (j*8)).symm
  have b181 : s181.mem.read = s.mem.read := by rw [m178];exact b178
  generalize st181 : step i181 s181 = s185
  obtain ⟨pc181,l181,df181,m181,r181⟩ := exec181 h181.live st181.symm
  have loc181 : s181.regs.get .rax + 24 = addr (dest a j+24) := by rw [x178];exact (BitVec.ofNat_add (dest a j) 24).symm
  erw [loc181] at m181
  have p181 := single ha h181 i181 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st181.symm
    (xs:=[wr (dest a j+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i181,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc181)
  obtain ⟨fr181,data181,same181⟩ := publish (t:=s185) h181.frame (destSpan he room hj).fit
    (destSpan he room hj).wr (n:=idx) (Nat.lt_trans hi he.validatorsLt) (by rw [m181,r178 .r10 (by decide),r174 .r10 (by decide),r171 .r10 (by decide),gr10])
  have wr181 : Wrote s181.mem.read s185.mem.read (dest a j+24) 8 (idx) := ⟨data181.2,same181⟩
  have h185 : Ready e a s185 185 := h181.store pc181 l181 df181 r181 fr181 rfl
  rw [b181] at wr181
  have b185 := wr181
  exact ⟨_,
    h185,
    (((p171.join p174).join p178).join p181),
    b185,
    (by rw [r181, r178 .rdi (by decide), r174 .rdi (by decide), r171 .rdi (by decide), grdi]),
    (by rw [r181, r178 .rsi (by decide), r174 .rsi (by decide), r171 .rsi (by decide), grsi]),
    (by rw [r181, r178 .rdx (by decide), r174 .rdx (by decide), r171 .rdx (by decide), grdx]),
    (by rw [r181, r178 .rcx (by decide), r174 .rcx (by decide), r171 .rcx (by decide), grcx]),
    (by rw [r181, r178 .r8 (by decide), r174 .r8 (by decide), r171 .r8 (by decide), gr8]),
    (by rw [r181, r178 .r9 (by decide), r174 .r9 (by decide), r171 .r9 (by decide), gr9]),
    (by rw [r181, r178 .r10 (by decide), r174 .r10 (by decide), r171 .r10 (by decide), gr10]),
    (by rw [r181, r178 .r11 (by decide), r174 .r11 (by decide), r171 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
