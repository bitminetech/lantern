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
def log7 (e : Env) (_a : Args) := [
    entry e 299 i299,
    entry e 304 i304,
    entry e 308 i308,
    entry e 313 i313,
    entry e 317 i317,
    entry e 322 i322,
    entry e 326 i326,
    entry e 331 i331]
def data7 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.recipient+16) 1,
    wr (target m a+65) 1,
    rd (a.recipient+17) 1,
    wr (target m a+66) 1,
    rd (a.recipient+18) 1,
    wr (target m a+67) 1,
    rd (a.recipient+19) 1,
    wr (target m a+68) 1]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 299) (bank : Bank m a 24 s.mem.read)
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 335 ∧
      Segment e s t (log7 e a) (data7 e m a) ∧
      Bank m a 28 t.mem.read ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s299 := s
  have h299 : Ready e a s299 299 := h
  have b299 : Bank m a 24 s299.mem.read := bank
  have fit299 : Fits (a.recipient+16) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span299 (q : Reference.Address) (hq : Within (a.recipient+16) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st299 : step i299 s299 = s304
  obtain ⟨pc299,l299,df299,m299,d299,r299⟩ := exec299 h299.live st299.symm
  have loc299 : s299.regs.get .rcx + 16 = addr (a.recipient+16) := by rw [grcx];exact (BitVec.ofNat_add (a.recipient) 16).symm
  rw [loc299] at d299
  have p299 := single ha h299 i299 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st299.symm
    (xs:=[rd (a.recipient+16) 1]) (by simp [accessOf,dataAccesses,operandAccess,i299,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc299)
  have h304 : Ready e a s304 304 := h299.move pc299 l299 df299 m299 .r10 (by simp [sysvCalleeSaved])
    r299 (by rw [r299 _ (by decide)];exact h299.slot)
  have x299 : s304.regs.get .r10 = addr (u8At m (a.recipient+16)) := by exact d299.trans ((byte64 _ _).trans (congrArg addr (b299.input he fit299 span299)))
  have b304 : Bank m a 24 s304.mem.read := by rw [m299]; exact b299
  generalize st304 : step i304 s304 = s308
  obtain ⟨pc304,l304,df304,m304,r304⟩ := exec304 h304.live st304.symm
  have loc304 : s304.regs.get .rax + 65 = addr (target m a+65) := by rw [r299 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 65).symm
  rw [loc304] at m304
  have p304 := single ha h304 i304 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st304.symm
    (xs:=[wr (target m a+65) 1]) (by simp [accessOf,dataAccesses,operandAccess,i304,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc304)
  obtain ⟨fr304,wr304⟩ := publishByte (t:=s308) h304.frame (fit he b304.ready (off:=65) (n:=1) (by decide))
    (output he b304.ready (by decide)) (n:=u8At m (a.recipient+16)) (byteBound _ _) (by rw [m304,x299])
  have h308 : Ready e a s308 308 := h304.store pc304 l304 df304 r304 fr304 rfl
  have b308 := record b304 he (by decide) wr304
  have fit308 : Fits (a.recipient+17) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span308 (q : Reference.Address) (hq : Within (a.recipient+17) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st308 : step i308 s308 = s313
  obtain ⟨pc308,l308,df308,m308,d308,r308⟩ := exec308 h308.live st308.symm
  have loc308 : s308.regs.get .rcx + 17 = addr (a.recipient+17) := by rw [r304,r299 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 17).symm
  rw [loc308] at d308
  have p308 := single ha h308 i308 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st308.symm
    (xs:=[rd (a.recipient+17) 1]) (by simp [accessOf,dataAccesses,operandAccess,i308,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc308)
  have h313 : Ready e a s313 313 := h308.move pc308 l308 df308 m308 .r10 (by simp [sysvCalleeSaved])
    r308 (by rw [r308 _ (by decide)];exact h308.slot)
  have x308 : s313.regs.get .r10 = addr (u8At m (a.recipient+17)) := by exact d308.trans ((byte64 _ _).trans (congrArg addr (b308.input he fit308 span308)))
  have b313 : Bank m a 25 s313.mem.read := by rw [m308]; exact b308
  generalize st313 : step i313 s313 = s317
  obtain ⟨pc313,l313,df313,m313,r313⟩ := exec313 h313.live st313.symm
  have loc313 : s313.regs.get .rax + 66 = addr (target m a+66) := by rw [r308 .rax (by decide),r304,r299 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 66).symm
  rw [loc313] at m313
  have p313 := single ha h313 i313 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st313.symm
    (xs:=[wr (target m a+66) 1]) (by simp [accessOf,dataAccesses,operandAccess,i313,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc313)
  obtain ⟨fr313,wr313⟩ := publishByte (t:=s317) h313.frame (fit he b313.ready (off:=66) (n:=1) (by decide))
    (output he b313.ready (by decide)) (n:=u8At m (a.recipient+17)) (byteBound _ _) (by rw [m313,x308])
  have h317 : Ready e a s317 317 := h313.store pc313 l313 df313 r313 fr313 rfl
  have b317 := record b313 he (by decide) wr313
  have fit317 : Fits (a.recipient+18) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span317 (q : Reference.Address) (hq : Within (a.recipient+18) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st317 : step i317 s317 = s322
  obtain ⟨pc317,l317,df317,m317,d317,r317⟩ := exec317 h317.live st317.symm
  have loc317 : s317.regs.get .rcx + 18 = addr (a.recipient+18) := by rw [r313,r308 .rcx (by decide),r304,r299 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 18).symm
  rw [loc317] at d317
  have p317 := single ha h317 i317 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st317.symm
    (xs:=[rd (a.recipient+18) 1]) (by simp [accessOf,dataAccesses,operandAccess,i317,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc317)
  have h322 : Ready e a s322 322 := h317.move pc317 l317 df317 m317 .r10 (by simp [sysvCalleeSaved])
    r317 (by rw [r317 _ (by decide)];exact h317.slot)
  have x317 : s322.regs.get .r10 = addr (u8At m (a.recipient+18)) := by exact d317.trans ((byte64 _ _).trans (congrArg addr (b317.input he fit317 span317)))
  have b322 : Bank m a 26 s322.mem.read := by rw [m317]; exact b317
  generalize st322 : step i322 s322 = s326
  obtain ⟨pc322,l322,df322,m322,r322⟩ := exec322 h322.live st322.symm
  have loc322 : s322.regs.get .rax + 67 = addr (target m a+67) := by rw [r317 .rax (by decide),r313,r308 .rax (by decide),r304,r299 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 67).symm
  rw [loc322] at m322
  have p322 := single ha h322 i322 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st322.symm
    (xs:=[wr (target m a+67) 1]) (by simp [accessOf,dataAccesses,operandAccess,i322,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc322)
  obtain ⟨fr322,wr322⟩ := publishByte (t:=s326) h322.frame (fit he b322.ready (off:=67) (n:=1) (by decide))
    (output he b322.ready (by decide)) (n:=u8At m (a.recipient+18)) (byteBound _ _) (by rw [m322,x317])
  have h326 : Ready e a s326 326 := h322.store pc322 l322 df322 r322 fr322 rfl
  have b326 := record b322 he (by decide) wr322
  have fit326 : Fits (a.recipient+19) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span326 (q : Reference.Address) (hq : Within (a.recipient+19) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st326 : step i326 s326 = s331
  obtain ⟨pc326,l326,df326,m326,d326,r326⟩ := exec326 h326.live st326.symm
  have loc326 : s326.regs.get .rcx + 19 = addr (a.recipient+19) := by rw [r322,r317 .rcx (by decide),r313,r308 .rcx (by decide),r304,r299 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 19).symm
  rw [loc326] at d326
  have p326 := single ha h326 i326 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st326.symm
    (xs:=[rd (a.recipient+19) 1]) (by simp [accessOf,dataAccesses,operandAccess,i326,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc326)
  have h331 : Ready e a s331 331 := h326.move pc326 l326 df326 m326 .r10 (by simp [sysvCalleeSaved])
    r326 (by rw [r326 _ (by decide)];exact h326.slot)
  have x326 : s331.regs.get .r10 = addr (u8At m (a.recipient+19)) := by exact d326.trans ((byte64 _ _).trans (congrArg addr (b326.input he fit326 span326)))
  have b331 : Bank m a 27 s331.mem.read := by rw [m326]; exact b326
  generalize st331 : step i331 s331 = s335
  obtain ⟨pc331,l331,df331,m331,r331⟩ := exec331 h331.live st331.symm
  have loc331 : s331.regs.get .rax + 68 = addr (target m a+68) := by rw [r326 .rax (by decide),r322,r317 .rax (by decide),r313,r308 .rax (by decide),r304,r299 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 68).symm
  rw [loc331] at m331
  have p331 := single ha h331 i331 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st331.symm
    (xs:=[wr (target m a+68) 1]) (by simp [accessOf,dataAccesses,operandAccess,i331,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc331)
  obtain ⟨fr331,wr331⟩ := publishByte (t:=s335) h331.frame (fit he b331.ready (off:=68) (n:=1) (by decide))
    (output he b331.ready (by decide)) (n:=u8At m (a.recipient+19)) (byteBound _ _) (by rw [m331,x326])
  have h335 : Ready e a s335 335 := h331.store pc331 l331 df331 r331 fr331 rfl
  have b335 := record b331 he (by decide) wr331
  exact ⟨_,
    h335,
    (((((((p299.join p304).join p308).join p313).join p317).join p322).join p326).join p331),
    b335,
    (by rw [r331, r326 .r8 (by decide), r322, r317 .r8 (by decide), r313, r308 .r8 (by decide), r304, r299 .r8 (by decide), gr8]),
    (by rw [r331, r326 .r9 (by decide), r322, r317 .r9 (by decide), r313, r308 .r9 (by decide), r304, r299 .r9 (by decide), gr9]),
    (by rw [r331, r326 .rax (by decide), r322, r317 .rax (by decide), r313, r308 .rax (by decide), r304, r299 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
