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
def lengthLog (e : Env) (_a : Args) : Log := [
    entry e 171 i171,
    entry e 174 i174,
    entry e 181 i181,
    entry e 184 i184,
    entry e 188 i188,
    entry e 192 i192,
    entry e 195 i195,
    entry e 199 i199]

def lengthData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+16) 8]


theorem runLength (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e a s 171)
    (grsi : s.regs.get .rsi = addr (body a))
    (grdx : s.regs.get .rdx = addr (cell a (signers a).length))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 205 ∧
      Segment e s t (lengthLog e a) (lengthData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+16) 8 ((signers a).length) ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3*0)) ∧
      t.regs.get .rdx = addr (dest a (3*0)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6-0) := by
  let s171 := s
  have h171 : Ready e a s171 171 := h
  have b171 : s171.mem.read = s.mem.read := rfl
  generalize st171 : step i171 s171 = s174
  obtain ⟨pc171,l171,df171,m171,d171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st171.symm (xs:=[]) rfl
  have h174 : Ready e a s174 174 := h171.move pc171 l171 df171 m171 .rdi (by simp [sysvCalleeSaved])
    r171 (by rw [r171 _ (by decide)];exact h171.slot)
  have x171 : s174.regs.get .rdi = addr (a.out) := by rw [d171,grcx]
  have b174 : s174.mem.read = s.mem.read := by rw [m171]
  generalize st174 : step i174 s174 = s181
  obtain ⟨pc174,l174,df174,m174,d174,r174⟩ := exec174 h174.live st174.symm
  have p174 := single ha h174 i174 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st174.symm (xs:=[]) rfl
  have h181 : Ready e a s181 181 := h174.move pc174 l174 df174 m174 .rdi (by simp [sysvCalleeSaved])
    r174 (by rw [r174 _ (by decide)];exact h174.slot)
  have x174 : s181.regs.get .rdi = addr (a.out+168) := by rw [d174,x171];exact plusAddr _ 168 _ rfl
  have b181 : s181.mem.read = s.mem.read := by rw [m174];exact b174
  generalize st181 : step i181 s181 = s184
  obtain ⟨pc181,l181,df181,m181,zf181,d181,r181⟩ := exec181 h181.live st181.symm
  have p181 := single ha h181 i181 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st181.symm (xs:=[]) rfl
  have h184 : Ready e a s184 184 := h181.move pc181 l181 df181 m181 .rdx (by simp [sysvCalleeSaved])
    r181 (by rw [r181 _ (by decide)];exact h181.slot)
  have x181 : s184.regs.get .rdx = addr (8*(signers a).length) := by rw [d181,r174 .rdx (by decide),r171 .rdx (by decide),grdx,x174,lengthDiff]
  have b184 : s184.mem.read = s.mem.read := by rw [m181];exact b181
  generalize st184 : step i184 s184 = s188
  obtain ⟨pc184,l184,df184,m184,d184,r184⟩ := exec184 h184.live st184.symm
  have p184 := single ha h184 i184 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st184.symm (xs:=[]) rfl
  have h188 : Ready e a s188 188 := h184.move pc184 l184 df184 m184 .rdx (by simp [sysvCalleeSaved])
    r184 (by rw [r184 _ (by decide)];exact h184.slot)
  have x184 : s188.regs.get .rdx = addr ((signers a).length) := by rw [d184,x181];exact shiftCount a
  have b188 : s188.mem.read = s.mem.read := by rw [m184];exact b184
  generalize st188 : step i188 s188 = s192
  obtain ⟨pc188,l188,df188,m188,r188⟩ := exec188 h188.live st188.symm
  have loc188 : s188.regs.get .rcx + 16 = addr (a.out+16) := by rw [r184 .rcx (by decide),r181 .rcx (by decide),r174 .rcx (by decide),r171 .rcx (by decide),grcx];apply plusAddr (y:=16);omega
  erw [loc188] at m188
  have p188 := single ha h188 i188 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st188.symm
    (xs:=[wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i188,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc188)
  obtain ⟨fr188,data188,same188⟩ := publish (t:=s192) h188.frame (fixedSpan he en hit (off:=16) (by decide)).fit
    (fixedSpan he en hit (off:=16) (by decide)).wr (n:=(signers a).length) (by have := lengthBound a;have := sizes a;omega) (by rw [m188,x184])
  have wr188 : Wrote s188.mem.read s192.mem.read (a.out+16) 8 ((signers a).length) := ⟨data188.2,same188⟩
  have h192 : Ready e a s192 192 := h188.store pc188 l188 df188 r188 fr188 rfl
  rw [b188] at wr188
  have b192 := wr188
  generalize st192 : step i192 s192 = s195
  obtain ⟨pc192,l192,df192,m192,d192,r192⟩ := exec192 h192.live st192.symm
  have p192 := single ha h192 i192 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st192.symm (xs:=[]) rfl
  have h195 : Ready e a s195 195 := h192.move pc192 l192 df192 m192 .rdx (by simp [sysvCalleeSaved])
    r192 (by rw [r192 _ (by decide)];exact h192.slot)
  have x192 : s195.regs.get .rdx = addr (a.out) := by rw [d192,r188,r184 .rcx (by decide),r181 .rcx (by decide),r174 .rcx (by decide),r171 .rcx (by decide),grcx]
  have b195 : Wrote s.mem.read s195.mem.read (a.out+16) 8 ((signers a).length) := by rw [m192];exact b192
  generalize st195 : step i195 s195 = s199
  obtain ⟨pc195,l195,df195,m195,d195,r195⟩ := exec195 h195.live st195.symm
  have p195 := single ha h195 i195 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st195.symm (xs:=[]) rfl
  have h199 : Ready e a s199 199 := h195.move pc195 l195 df195 m195 .rdx (by simp [sysvCalleeSaved])
    r195 (by rw [r195 _ (by decide)];exact h195.slot)
  have x195 : s199.regs.get .rdx = addr (dest a (3*0)) := by rw [d195,x192];exact plusAddr _ 24 _ rfl
  have b199 : Wrote s.mem.read s199.mem.read (a.out+16) 8 ((signers a).length) := by rw [m195];exact b195
  generalize st199 : step i199 s199 = s205
  obtain ⟨pc199,l199,df199,m199,d199,r199⟩ := exec199 h199.live st199.symm
  have p199 := single ha h199 i199 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st199.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h199.move pc199 l199 df199 m199 .r10 (by simp [sysvCalleeSaved])
    r199 (by rw [r199 _ (by decide)];exact h199.slot)
  have x199 : s205.regs.get .r10 = addr (6) := by exact d199
  have b205 : Wrote s.mem.read s205.mem.read (a.out+16) 8 ((signers a).length) := by rw [m199];exact b199
  exact ⟨_,
    h205,
    (((((((p171.join p174).join p181).join p184).join p188).join p192).join p195).join p199),
    b205,
    (by rw [r199 .rdi (by decide), r195 .rdi (by decide), r192 .rdi (by decide), r188, r184 .rdi (by decide), r181 .rdi (by decide), x174]),
    (by rw [r199 .rsi (by decide),r195 .rsi (by decide),r192 .rsi (by decide),r188,r184 .rsi (by decide),r181 .rsi (by decide),r174 .rsi (by decide),r171 .rsi (by decide),grsi];rfl),
    (by rw [r199 .rdx (by decide), x195]),
    (by rw [r199 .rcx (by decide), r195 .rcx (by decide), r192 .rcx (by decide), r188, r184 .rcx (by decide), r181 .rcx (by decide), r174 .rcx (by decide), r171 .rcx (by decide), grcx]),
    (by rw [x199])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
