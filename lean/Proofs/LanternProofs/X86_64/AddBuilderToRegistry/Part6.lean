import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def log6 (e : Env) (_a : Args) := [
    entry e 263 i263,
    entry e 268 i268,
    entry e 272 i272,
    entry e 277 i277,
    entry e 281 i281,
    entry e 286 i286,
    entry e 290 i290,
    entry e 295 i295]
def data6 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.recipient+12) 1,
    wr (target m a+61) 1,
    rd (a.recipient+13) 1,
    wr (target m a+62) 1,
    rd (a.recipient+14) 1,
    wr (target m a+63) 1,
    rd (a.recipient+15) 1,
    wr (target m a+64) 1]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 263) (bank : Bank m a 20 s.mem.read)
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 299 ∧
      Segment e s t (log6 e a) (data6 e m a) ∧
      Bank m a 24 t.mem.read ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s263 := s
  have h263 : Ready e a s263 263 := h
  have b263 : Bank m a 20 s263.mem.read := bank
  have fit263 : Fits (a.recipient+12) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span263 (q : Reference.Address) (hq : Within (a.recipient+12) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st263 : step i263 s263 = s268
  obtain ⟨pc263,l263,df263,m263,d263,r263⟩ := exec263 h263.live st263.symm
  have loc263 : s263.regs.get .rcx + 12 = addr (a.recipient+12) := by rw [grcx];exact (BitVec.ofNat_add (a.recipient) 12).symm
  rw [loc263] at d263
  have p263 := single ha h263 i263 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st263.symm
    (xs:=[rd (a.recipient+12) 1]) (by simp [accessOf,dataAccesses,operandAccess,i263,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc263)
  have h268 : Ready e a s268 268 := h263.move pc263 l263 df263 m263 .r10 (by simp [sysvCalleeSaved])
    r263 (by rw [r263 _ (by decide)];exact h263.slot)
  have x263 : s268.regs.get .r10 = addr (u8At m (a.recipient+12)) := by exact d263.trans ((byte64 _ _).trans (congrArg addr (b263.input he fit263 span263)))
  have b268 : Bank m a 20 s268.mem.read := by rw [m263]; exact b263
  generalize st268 : step i268 s268 = s272
  obtain ⟨pc268,l268,df268,m268,r268⟩ := exec268 h268.live st268.symm
  have loc268 : s268.regs.get .rax + 61 = addr (target m a+61) := by rw [r263 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 61).symm
  rw [loc268] at m268
  have p268 := single ha h268 i268 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st268.symm
    (xs:=[wr (target m a+61) 1]) (by simp [accessOf,dataAccesses,operandAccess,i268,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc268)
  obtain ⟨fr268,wr268⟩ := publishByte (t:=s272) h268.frame (fit he b268.ready (off:=61) (n:=1) (by decide))
    (output he b268.ready (by decide)) (n:=u8At m (a.recipient+12)) (byteBound _ _) (by rw [m268,x263])
  have h272 : Ready e a s272 272 := h268.store pc268 l268 df268 r268 fr268 rfl
  have b272 := record b268 he (by decide) wr268
  have fit272 : Fits (a.recipient+13) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span272 (q : Reference.Address) (hq : Within (a.recipient+13) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st272 : step i272 s272 = s277
  obtain ⟨pc272,l272,df272,m272,d272,r272⟩ := exec272 h272.live st272.symm
  have loc272 : s272.regs.get .rcx + 13 = addr (a.recipient+13) := by rw [r268,r263 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 13).symm
  rw [loc272] at d272
  have p272 := single ha h272 i272 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st272.symm
    (xs:=[rd (a.recipient+13) 1]) (by simp [accessOf,dataAccesses,operandAccess,i272,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc272)
  have h277 : Ready e a s277 277 := h272.move pc272 l272 df272 m272 .r10 (by simp [sysvCalleeSaved])
    r272 (by rw [r272 _ (by decide)];exact h272.slot)
  have x272 : s277.regs.get .r10 = addr (u8At m (a.recipient+13)) := by exact d272.trans ((byte64 _ _).trans (congrArg addr (b272.input he fit272 span272)))
  have b277 : Bank m a 21 s277.mem.read := by rw [m272]; exact b272
  generalize st277 : step i277 s277 = s281
  obtain ⟨pc277,l277,df277,m277,r277⟩ := exec277 h277.live st277.symm
  have loc277 : s277.regs.get .rax + 62 = addr (target m a+62) := by rw [r272 .rax (by decide),r268,r263 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 62).symm
  rw [loc277] at m277
  have p277 := single ha h277 i277 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st277.symm
    (xs:=[wr (target m a+62) 1]) (by simp [accessOf,dataAccesses,operandAccess,i277,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc277)
  obtain ⟨fr277,wr277⟩ := publishByte (t:=s281) h277.frame (fit he b277.ready (off:=62) (n:=1) (by decide))
    (output he b277.ready (by decide)) (n:=u8At m (a.recipient+13)) (byteBound _ _) (by rw [m277,x272])
  have h281 : Ready e a s281 281 := h277.store pc277 l277 df277 r277 fr277 rfl
  have b281 := record b277 he (by decide) wr277
  have fit281 : Fits (a.recipient+14) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span281 (q : Reference.Address) (hq : Within (a.recipient+14) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st281 : step i281 s281 = s286
  obtain ⟨pc281,l281,df281,m281,d281,r281⟩ := exec281 h281.live st281.symm
  have loc281 : s281.regs.get .rcx + 14 = addr (a.recipient+14) := by rw [r277,r272 .rcx (by decide),r268,r263 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 14).symm
  rw [loc281] at d281
  have p281 := single ha h281 i281 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st281.symm
    (xs:=[rd (a.recipient+14) 1]) (by simp [accessOf,dataAccesses,operandAccess,i281,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc281)
  have h286 : Ready e a s286 286 := h281.move pc281 l281 df281 m281 .r10 (by simp [sysvCalleeSaved])
    r281 (by rw [r281 _ (by decide)];exact h281.slot)
  have x281 : s286.regs.get .r10 = addr (u8At m (a.recipient+14)) := by exact d281.trans ((byte64 _ _).trans (congrArg addr (b281.input he fit281 span281)))
  have b286 : Bank m a 22 s286.mem.read := by rw [m281]; exact b281
  generalize st286 : step i286 s286 = s290
  obtain ⟨pc286,l286,df286,m286,r286⟩ := exec286 h286.live st286.symm
  have loc286 : s286.regs.get .rax + 63 = addr (target m a+63) := by rw [r281 .rax (by decide),r277,r272 .rax (by decide),r268,r263 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 63).symm
  rw [loc286] at m286
  have p286 := single ha h286 i286 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st286.symm
    (xs:=[wr (target m a+63) 1]) (by simp [accessOf,dataAccesses,operandAccess,i286,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc286)
  obtain ⟨fr286,wr286⟩ := publishByte (t:=s290) h286.frame (fit he b286.ready (off:=63) (n:=1) (by decide))
    (output he b286.ready (by decide)) (n:=u8At m (a.recipient+14)) (byteBound _ _) (by rw [m286,x281])
  have h290 : Ready e a s290 290 := h286.store pc286 l286 df286 r286 fr286 rfl
  have b290 := record b286 he (by decide) wr286
  have fit290 : Fits (a.recipient+15) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span290 (q : Reference.Address) (hq : Within (a.recipient+15) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st290 : step i290 s290 = s295
  obtain ⟨pc290,l290,df290,m290,d290,r290⟩ := exec290 h290.live st290.symm
  have loc290 : s290.regs.get .rcx + 15 = addr (a.recipient+15) := by rw [r286,r281 .rcx (by decide),r277,r272 .rcx (by decide),r268,r263 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 15).symm
  rw [loc290] at d290
  have p290 := single ha h290 i290 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st290.symm
    (xs:=[rd (a.recipient+15) 1]) (by simp [accessOf,dataAccesses,operandAccess,i290,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc290)
  have h295 : Ready e a s295 295 := h290.move pc290 l290 df290 m290 .r10 (by simp [sysvCalleeSaved])
    r290 (by rw [r290 _ (by decide)];exact h290.slot)
  have x290 : s295.regs.get .r10 = addr (u8At m (a.recipient+15)) := by exact d290.trans ((byte64 _ _).trans (congrArg addr (b290.input he fit290 span290)))
  have b295 : Bank m a 23 s295.mem.read := by rw [m290]; exact b290
  generalize st295 : step i295 s295 = s299
  obtain ⟨pc295,l295,df295,m295,r295⟩ := exec295 h295.live st295.symm
  have loc295 : s295.regs.get .rax + 64 = addr (target m a+64) := by rw [r290 .rax (by decide),r286,r281 .rax (by decide),r277,r272 .rax (by decide),r268,r263 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 64).symm
  rw [loc295] at m295
  have p295 := single ha h295 i295 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st295.symm
    (xs:=[wr (target m a+64) 1]) (by simp [accessOf,dataAccesses,operandAccess,i295,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc295)
  obtain ⟨fr295,wr295⟩ := publishByte (t:=s299) h295.frame (fit he b295.ready (off:=64) (n:=1) (by decide))
    (output he b295.ready (by decide)) (n:=u8At m (a.recipient+15)) (byteBound _ _) (by rw [m295,x290])
  have h299 : Ready e a s299 299 := h295.store pc295 l295 df295 r295 fr295 rfl
  have b299 := record b295 he (by decide) wr295
  exact ⟨_,
    h299,
    (((((((p263.join p268).join p272).join p277).join p281).join p286).join p290).join p295),
    b299,
    (by rw [r295, r290 .rcx (by decide), r286, r281 .rcx (by decide), r277, r272 .rcx (by decide), r268, r263 .rcx (by decide), grcx]),
    (by rw [r295, r290 .r8 (by decide), r286, r281 .r8 (by decide), r277, r272 .r8 (by decide), r268, r263 .r8 (by decide), gr8]),
    (by rw [r295, r290 .r9 (by decide), r286, r281 .r9 (by decide), r277, r272 .r9 (by decide), r268, r263 .r9 (by decide), gr9]),
    (by rw [r295, r290 .rax (by decide), r286, r281 .rax (by decide), r277, r272 .rax (by decide), r268, r263 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
