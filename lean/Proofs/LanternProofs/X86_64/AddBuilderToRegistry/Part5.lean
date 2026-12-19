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
def log5 (e : Env) (_a : Args) := [
    entry e 227 i227,
    entry e 232 i232,
    entry e 236 i236,
    entry e 241 i241,
    entry e 245 i245,
    entry e 250 i250,
    entry e 254 i254,
    entry e 259 i259]
def data5 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.recipient+8) 1,
    wr (target m a+57) 1,
    rd (a.recipient+9) 1,
    wr (target m a+58) 1,
    rd (a.recipient+10) 1,
    wr (target m a+59) 1,
    rd (a.recipient+11) 1,
    wr (target m a+60) 1]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 227) (bank : Bank m a 16 s.mem.read)
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 263 ∧
      Segment e s t (log5 e a) (data5 e m a) ∧
      Bank m a 20 t.mem.read ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s227 := s
  have h227 : Ready e a s227 227 := h
  have b227 : Bank m a 16 s227.mem.read := bank
  have fit227 : Fits (a.recipient+8) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span227 (q : Reference.Address) (hq : Within (a.recipient+8) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st227 : step i227 s227 = s232
  obtain ⟨pc227,l227,df227,m227,d227,r227⟩ := exec227 h227.live st227.symm
  have loc227 : s227.regs.get .rcx + 8 = addr (a.recipient+8) := by rw [grcx];exact (BitVec.ofNat_add (a.recipient) 8).symm
  rw [loc227] at d227
  have p227 := single ha h227 i227 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st227.symm
    (xs:=[rd (a.recipient+8) 1]) (by simp [accessOf,dataAccesses,operandAccess,i227,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc227)
  have h232 : Ready e a s232 232 := h227.move pc227 l227 df227 m227 .r10 (by simp [sysvCalleeSaved])
    r227 (by rw [r227 _ (by decide)];exact h227.slot)
  have x227 : s232.regs.get .r10 = addr (u8At m (a.recipient+8)) := by exact d227.trans ((byte64 _ _).trans (congrArg addr (b227.input he fit227 span227)))
  have b232 : Bank m a 16 s232.mem.read := by rw [m227]; exact b227
  generalize st232 : step i232 s232 = s236
  obtain ⟨pc232,l232,df232,m232,r232⟩ := exec232 h232.live st232.symm
  have loc232 : s232.regs.get .rax + 57 = addr (target m a+57) := by rw [r227 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 57).symm
  rw [loc232] at m232
  have p232 := single ha h232 i232 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st232.symm
    (xs:=[wr (target m a+57) 1]) (by simp [accessOf,dataAccesses,operandAccess,i232,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc232)
  obtain ⟨fr232,wr232⟩ := publishByte (t:=s236) h232.frame (fit he b232.ready (off:=57) (n:=1) (by decide))
    (output he b232.ready (by decide)) (n:=u8At m (a.recipient+8)) (byteBound _ _) (by rw [m232,x227])
  have h236 : Ready e a s236 236 := h232.store pc232 l232 df232 r232 fr232 rfl
  have b236 := record b232 he (by decide) wr232
  have fit236 : Fits (a.recipient+9) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span236 (q : Reference.Address) (hq : Within (a.recipient+9) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st236 : step i236 s236 = s241
  obtain ⟨pc236,l236,df236,m236,d236,r236⟩ := exec236 h236.live st236.symm
  have loc236 : s236.regs.get .rcx + 9 = addr (a.recipient+9) := by rw [r232,r227 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 9).symm
  rw [loc236] at d236
  have p236 := single ha h236 i236 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st236.symm
    (xs:=[rd (a.recipient+9) 1]) (by simp [accessOf,dataAccesses,operandAccess,i236,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc236)
  have h241 : Ready e a s241 241 := h236.move pc236 l236 df236 m236 .r10 (by simp [sysvCalleeSaved])
    r236 (by rw [r236 _ (by decide)];exact h236.slot)
  have x236 : s241.regs.get .r10 = addr (u8At m (a.recipient+9)) := by exact d236.trans ((byte64 _ _).trans (congrArg addr (b236.input he fit236 span236)))
  have b241 : Bank m a 17 s241.mem.read := by rw [m236]; exact b236
  generalize st241 : step i241 s241 = s245
  obtain ⟨pc241,l241,df241,m241,r241⟩ := exec241 h241.live st241.symm
  have loc241 : s241.regs.get .rax + 58 = addr (target m a+58) := by rw [r236 .rax (by decide),r232,r227 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 58).symm
  rw [loc241] at m241
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm
    (xs:=[wr (target m a+58) 1]) (by simp [accessOf,dataAccesses,operandAccess,i241,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc241)
  obtain ⟨fr241,wr241⟩ := publishByte (t:=s245) h241.frame (fit he b241.ready (off:=58) (n:=1) (by decide))
    (output he b241.ready (by decide)) (n:=u8At m (a.recipient+9)) (byteBound _ _) (by rw [m241,x236])
  have h245 : Ready e a s245 245 := h241.store pc241 l241 df241 r241 fr241 rfl
  have b245 := record b241 he (by decide) wr241
  have fit245 : Fits (a.recipient+10) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span245 (q : Reference.Address) (hq : Within (a.recipient+10) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st245 : step i245 s245 = s250
  obtain ⟨pc245,l245,df245,m245,d245,r245⟩ := exec245 h245.live st245.symm
  have loc245 : s245.regs.get .rcx + 10 = addr (a.recipient+10) := by rw [r241,r236 .rcx (by decide),r232,r227 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 10).symm
  rw [loc245] at d245
  have p245 := single ha h245 i245 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st245.symm
    (xs:=[rd (a.recipient+10) 1]) (by simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc245)
  have h250 : Ready e a s250 250 := h245.move pc245 l245 df245 m245 .r10 (by simp [sysvCalleeSaved])
    r245 (by rw [r245 _ (by decide)];exact h245.slot)
  have x245 : s250.regs.get .r10 = addr (u8At m (a.recipient+10)) := by exact d245.trans ((byte64 _ _).trans (congrArg addr (b245.input he fit245 span245)))
  have b250 : Bank m a 18 s250.mem.read := by rw [m245]; exact b245
  generalize st250 : step i250 s250 = s254
  obtain ⟨pc250,l250,df250,m250,r250⟩ := exec250 h250.live st250.symm
  have loc250 : s250.regs.get .rax + 59 = addr (target m a+59) := by rw [r245 .rax (by decide),r241,r236 .rax (by decide),r232,r227 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 59).symm
  rw [loc250] at m250
  have p250 := single ha h250 i250 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st250.symm
    (xs:=[wr (target m a+59) 1]) (by simp [accessOf,dataAccesses,operandAccess,i250,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc250)
  obtain ⟨fr250,wr250⟩ := publishByte (t:=s254) h250.frame (fit he b250.ready (off:=59) (n:=1) (by decide))
    (output he b250.ready (by decide)) (n:=u8At m (a.recipient+10)) (byteBound _ _) (by rw [m250,x245])
  have h254 : Ready e a s254 254 := h250.store pc250 l250 df250 r250 fr250 rfl
  have b254 := record b250 he (by decide) wr250
  have fit254 : Fits (a.recipient+11) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span254 (q : Reference.Address) (hq : Within (a.recipient+11) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st254 : step i254 s254 = s259
  obtain ⟨pc254,l254,df254,m254,d254,r254⟩ := exec254 h254.live st254.symm
  have loc254 : s254.regs.get .rcx + 11 = addr (a.recipient+11) := by rw [r250,r245 .rcx (by decide),r241,r236 .rcx (by decide),r232,r227 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 11).symm
  rw [loc254] at d254
  have p254 := single ha h254 i254 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st254.symm
    (xs:=[rd (a.recipient+11) 1]) (by simp [accessOf,dataAccesses,operandAccess,i254,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc254)
  have h259 : Ready e a s259 259 := h254.move pc254 l254 df254 m254 .r10 (by simp [sysvCalleeSaved])
    r254 (by rw [r254 _ (by decide)];exact h254.slot)
  have x254 : s259.regs.get .r10 = addr (u8At m (a.recipient+11)) := by exact d254.trans ((byte64 _ _).trans (congrArg addr (b254.input he fit254 span254)))
  have b259 : Bank m a 19 s259.mem.read := by rw [m254]; exact b254
  generalize st259 : step i259 s259 = s263
  obtain ⟨pc259,l259,df259,m259,r259⟩ := exec259 h259.live st259.symm
  have loc259 : s259.regs.get .rax + 60 = addr (target m a+60) := by rw [r254 .rax (by decide),r250,r245 .rax (by decide),r241,r236 .rax (by decide),r232,r227 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 60).symm
  rw [loc259] at m259
  have p259 := single ha h259 i259 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st259.symm
    (xs:=[wr (target m a+60) 1]) (by simp [accessOf,dataAccesses,operandAccess,i259,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc259)
  obtain ⟨fr259,wr259⟩ := publishByte (t:=s263) h259.frame (fit he b259.ready (off:=60) (n:=1) (by decide))
    (output he b259.ready (by decide)) (n:=u8At m (a.recipient+11)) (byteBound _ _) (by rw [m259,x254])
  have h263 : Ready e a s263 263 := h259.store pc259 l259 df259 r259 fr259 rfl
  have b263 := record b259 he (by decide) wr259
  exact ⟨_,
    h263,
    (((((((p227.join p232).join p236).join p241).join p245).join p250).join p254).join p259),
    b263,
    (by rw [r259, r254 .rcx (by decide), r250, r245 .rcx (by decide), r241, r236 .rcx (by decide), r232, r227 .rcx (by decide), grcx]),
    (by rw [r259, r254 .r8 (by decide), r250, r245 .r8 (by decide), r241, r236 .r8 (by decide), r232, r227 .r8 (by decide), gr8]),
    (by rw [r259, r254 .r9 (by decide), r250, r245 .r9 (by decide), r241, r236 .r9 (by decide), r232, r227 .r9 (by decide), gr9]),
    (by rw [r259, r254 .rax (by decide), r250, r245 .rax (by decide), r241, r236 .rax (by decide), r232, r227 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
