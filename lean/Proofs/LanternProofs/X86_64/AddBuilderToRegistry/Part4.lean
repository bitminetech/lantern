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
def log4 (e : Env) (_a : Args) := [
    entry e 191 i191,
    entry e 196 i196,
    entry e 200 i200,
    entry e 205 i205,
    entry e 209 i209,
    entry e 214 i214,
    entry e 218 i218,
    entry e 223 i223]
def data4 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.recipient+4) 1,
    wr (target m a+53) 1,
    rd (a.recipient+5) 1,
    wr (target m a+54) 1,
    rd (a.recipient+6) 1,
    wr (target m a+55) 1,
    rd (a.recipient+7) 1,
    wr (target m a+56) 1]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 191) (bank : Bank m a 12 s.mem.read)
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 227 ∧
      Segment e s t (log4 e a) (data4 e m a) ∧
      Bank m a 16 t.mem.read ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h
  have b191 : Bank m a 12 s191.mem.read := bank
  have fit191 : Fits (a.recipient+4) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span191 (q : Reference.Address) (hq : Within (a.recipient+4) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st191 : step i191 s191 = s196
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have loc191 : s191.regs.get .rcx + 4 = addr (a.recipient+4) := by rw [grcx];exact (BitVec.ofNat_add (a.recipient) 4).symm
  rw [loc191] at d191
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm
    (xs:=[rd (a.recipient+4) 1]) (by simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc191)
  have h196 : Ready e a s196 196 := h191.move pc191 l191 df191 m191 .r10 (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s196.regs.get .r10 = addr (u8At m (a.recipient+4)) := by exact d191.trans ((byte64 _ _).trans (congrArg addr (b191.input he fit191 span191)))
  have b196 : Bank m a 12 s196.mem.read := by rw [m191]; exact b191
  generalize st196 : step i196 s196 = s200
  obtain ⟨pc196,l196,df196,m196,r196⟩ := exec196 h196.live st196.symm
  have loc196 : s196.regs.get .rax + 53 = addr (target m a+53) := by rw [r191 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 53).symm
  rw [loc196] at m196
  have p196 := single ha h196 i196 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st196.symm
    (xs:=[wr (target m a+53) 1]) (by simp [accessOf,dataAccesses,operandAccess,i196,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc196)
  obtain ⟨fr196,wr196⟩ := publishByte (t:=s200) h196.frame (fit he b196.ready (off:=53) (n:=1) (by decide))
    (output he b196.ready (by decide)) (n:=u8At m (a.recipient+4)) (byteBound _ _) (by rw [m196,x191])
  have h200 : Ready e a s200 200 := h196.store pc196 l196 df196 r196 fr196 rfl
  have b200 := record b196 he (by decide) wr196
  have fit200 : Fits (a.recipient+5) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span200 (q : Reference.Address) (hq : Within (a.recipient+5) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st200 : step i200 s200 = s205
  obtain ⟨pc200,l200,df200,m200,d200,r200⟩ := exec200 h200.live st200.symm
  have loc200 : s200.regs.get .rcx + 5 = addr (a.recipient+5) := by rw [r196,r191 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 5).symm
  rw [loc200] at d200
  have p200 := single ha h200 i200 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st200.symm
    (xs:=[rd (a.recipient+5) 1]) (by simp [accessOf,dataAccesses,operandAccess,i200,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc200)
  have h205 : Ready e a s205 205 := h200.move pc200 l200 df200 m200 .r10 (by simp [sysvCalleeSaved])
    r200 (by rw [r200 _ (by decide)];exact h200.slot)
  have x200 : s205.regs.get .r10 = addr (u8At m (a.recipient+5)) := by exact d200.trans ((byte64 _ _).trans (congrArg addr (b200.input he fit200 span200)))
  have b205 : Bank m a 13 s205.mem.read := by rw [m200]; exact b200
  generalize st205 : step i205 s205 = s209
  obtain ⟨pc205,l205,df205,m205,r205⟩ := exec205 h205.live st205.symm
  have loc205 : s205.regs.get .rax + 54 = addr (target m a+54) := by rw [r200 .rax (by decide),r196,r191 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 54).symm
  rw [loc205] at m205
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm
    (xs:=[wr (target m a+54) 1]) (by simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc205)
  obtain ⟨fr205,wr205⟩ := publishByte (t:=s209) h205.frame (fit he b205.ready (off:=54) (n:=1) (by decide))
    (output he b205.ready (by decide)) (n:=u8At m (a.recipient+5)) (byteBound _ _) (by rw [m205,x200])
  have h209 : Ready e a s209 209 := h205.store pc205 l205 df205 r205 fr205 rfl
  have b209 := record b205 he (by decide) wr205
  have fit209 : Fits (a.recipient+6) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span209 (q : Reference.Address) (hq : Within (a.recipient+6) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st209 : step i209 s209 = s214
  obtain ⟨pc209,l209,df209,m209,d209,r209⟩ := exec209 h209.live st209.symm
  have loc209 : s209.regs.get .rcx + 6 = addr (a.recipient+6) := by rw [r205,r200 .rcx (by decide),r196,r191 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 6).symm
  rw [loc209] at d209
  have p209 := single ha h209 i209 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st209.symm
    (xs:=[rd (a.recipient+6) 1]) (by simp [accessOf,dataAccesses,operandAccess,i209,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc209)
  have h214 : Ready e a s214 214 := h209.move pc209 l209 df209 m209 .r10 (by simp [sysvCalleeSaved])
    r209 (by rw [r209 _ (by decide)];exact h209.slot)
  have x209 : s214.regs.get .r10 = addr (u8At m (a.recipient+6)) := by exact d209.trans ((byte64 _ _).trans (congrArg addr (b209.input he fit209 span209)))
  have b214 : Bank m a 14 s214.mem.read := by rw [m209]; exact b209
  generalize st214 : step i214 s214 = s218
  obtain ⟨pc214,l214,df214,m214,r214⟩ := exec214 h214.live st214.symm
  have loc214 : s214.regs.get .rax + 55 = addr (target m a+55) := by rw [r209 .rax (by decide),r205,r200 .rax (by decide),r196,r191 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 55).symm
  rw [loc214] at m214
  have p214 := single ha h214 i214 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st214.symm
    (xs:=[wr (target m a+55) 1]) (by simp [accessOf,dataAccesses,operandAccess,i214,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc214)
  obtain ⟨fr214,wr214⟩ := publishByte (t:=s218) h214.frame (fit he b214.ready (off:=55) (n:=1) (by decide))
    (output he b214.ready (by decide)) (n:=u8At m (a.recipient+6)) (byteBound _ _) (by rw [m214,x209])
  have h218 : Ready e a s218 218 := h214.store pc214 l214 df214 r214 fr214 rfl
  have b218 := record b214 he (by decide) wr214
  have fit218 : Fits (a.recipient+7) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span218 (q : Reference.Address) (hq : Within (a.recipient+7) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st218 : step i218 s218 = s223
  obtain ⟨pc218,l218,df218,m218,d218,r218⟩ := exec218 h218.live st218.symm
  have loc218 : s218.regs.get .rcx + 7 = addr (a.recipient+7) := by rw [r214,r209 .rcx (by decide),r205,r200 .rcx (by decide),r196,r191 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 7).symm
  rw [loc218] at d218
  have p218 := single ha h218 i218 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st218.symm
    (xs:=[rd (a.recipient+7) 1]) (by simp [accessOf,dataAccesses,operandAccess,i218,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc218)
  have h223 : Ready e a s223 223 := h218.move pc218 l218 df218 m218 .r10 (by simp [sysvCalleeSaved])
    r218 (by rw [r218 _ (by decide)];exact h218.slot)
  have x218 : s223.regs.get .r10 = addr (u8At m (a.recipient+7)) := by exact d218.trans ((byte64 _ _).trans (congrArg addr (b218.input he fit218 span218)))
  have b223 : Bank m a 15 s223.mem.read := by rw [m218]; exact b218
  generalize st223 : step i223 s223 = s227
  obtain ⟨pc223,l223,df223,m223,r223⟩ := exec223 h223.live st223.symm
  have loc223 : s223.regs.get .rax + 56 = addr (target m a+56) := by rw [r218 .rax (by decide),r214,r209 .rax (by decide),r205,r200 .rax (by decide),r196,r191 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 56).symm
  rw [loc223] at m223
  have p223 := single ha h223 i223 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st223.symm
    (xs:=[wr (target m a+56) 1]) (by simp [accessOf,dataAccesses,operandAccess,i223,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc223)
  obtain ⟨fr223,wr223⟩ := publishByte (t:=s227) h223.frame (fit he b223.ready (off:=56) (n:=1) (by decide))
    (output he b223.ready (by decide)) (n:=u8At m (a.recipient+7)) (byteBound _ _) (by rw [m223,x218])
  have h227 : Ready e a s227 227 := h223.store pc223 l223 df223 r223 fr223 rfl
  have b227 := record b223 he (by decide) wr223
  exact ⟨_,
    h227,
    (((((((p191.join p196).join p200).join p205).join p209).join p214).join p218).join p223),
    b227,
    (by rw [r223, r218 .rcx (by decide), r214, r209 .rcx (by decide), r205, r200 .rcx (by decide), r196, r191 .rcx (by decide), grcx]),
    (by rw [r223, r218 .r8 (by decide), r214, r209 .r8 (by decide), r205, r200 .r8 (by decide), r196, r191 .r8 (by decide), gr8]),
    (by rw [r223, r218 .r9 (by decide), r214, r209 .r9 (by decide), r205, r200 .r9 (by decide), r196, r191 .r9 (by decide), gr9]),
    (by rw [r223, r218 .rax (by decide), r214, r209 .rax (by decide), r205, r200 .rax (by decide), r196, r191 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
