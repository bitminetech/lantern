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
def log0 (e : Env) (_a : Args) := [
    entry e 94 i94,
    entry e 97 i97,
    entry e 100 i100,
    entry e 104 i104,
    entry e 108 i108,
    entry e 112 i112]
def data0 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.key+0) 8,
    wr (target m a+0) 8,
    rd (a.key+8) 8,
    wr (target m a+8) 8,
    rd (a.key+16) 8,
    wr (target m a+16) 8]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 94) (bank : Bank m a 0 s.mem.read)
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 116 ∧
      Segment e s t (log0 e a) (data0 e m a) ∧
      Bank m a 3 t.mem.read ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s94 := s
  have h94 : Ready e a s94 94 := h
  have b94 : Bank m a 0 s94.mem.read := bank
  have fit94 : Fits (a.key+0) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span94 (q : Reference.Address) (hq : Within (a.key+0) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st94 : step i94 s94 = s97
  obtain ⟨pc94,l94,df94,m94,d94,r94⟩ := exec94 h94.live st94.symm
  have loc94 : s94.regs.get .rsi = addr (a.key+0) := by rw [grsi];rfl
  rw [loc94] at d94
  have p94 := single ha h94 i94 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st94.symm
    (xs:=[rd (a.key+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc94)
  have h97 : Ready e a s97 97 := h94.move pc94 l94 df94 m94 .r10 (by simp [sysvCalleeSaved])
    r94 (by rw [r94 _ (by decide)];exact h94.slot)
  have x94 : s97.regs.get .r10 = addr (u64At m (a.key+0)) := by exact d94.trans (readWord (s:=s94) fit94 (show u64At s94.mem.read (a.key+0) = u64At m (a.key+0) from (b94.input he fit94 span94)))
  have b97 : Bank m a 0 s97.mem.read := by rw [m94]; exact b94
  generalize st97 : step i97 s97 = s100
  obtain ⟨pc97,l97,df97,m97,r97⟩ := exec97 h97.live st97.symm
  have loc97 : s97.regs.get .rax = addr (target m a+0) := by rw [r94 .rax (by decide),grax];rfl
  rw [loc97] at m97
  have p97 := single ha h97 i97 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st97.symm
    (xs:=[wr (target m a+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i97,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc97)
  obtain ⟨fr97,data97,same97⟩ := publish (t:=s100) h97.frame (fit he b97.ready (off:=0) (n:=8) (by decide))
    (output he b97.ready (by decide)) (n:=u64At m (a.key+0)) (ComputeForkVersion.u64At_lt _ _) (by rw [m97,x94])
  have wr97 : Wrote s97.mem.read s100.mem.read (target m a+0) 8 (u64At m (a.key+0)) := ⟨data97.2,same97⟩
  have h100 : Ready e a s100 100 := h97.store pc97 l97 df97 r97 fr97 rfl
  have b100 := record b97 he (by decide) wr97
  have fit100 : Fits (a.key+8) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span100 (q : Reference.Address) (hq : Within (a.key+8) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st100 : step i100 s100 = s104
  obtain ⟨pc100,l100,df100,m100,d100,r100⟩ := exec100 h100.live st100.symm
  have loc100 : s100.regs.get .rsi + 8 = addr (a.key+8) := by rw [r97,r94 .rsi (by decide),grsi];exact (BitVec.ofNat_add (a.key) 8).symm
  rw [loc100] at d100
  have p100 := single ha h100 i100 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st100.symm
    (xs:=[rd (a.key+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc100)
  have h104 : Ready e a s104 104 := h100.move pc100 l100 df100 m100 .r10 (by simp [sysvCalleeSaved])
    r100 (by rw [r100 _ (by decide)];exact h100.slot)
  have x100 : s104.regs.get .r10 = addr (u64At m (a.key+8)) := by exact d100.trans (readWord (s:=s100) fit100 (show u64At s100.mem.read (a.key+8) = u64At m (a.key+8) from (b100.input he fit100 span100)))
  have b104 : Bank m a 1 s104.mem.read := by rw [m100]; exact b100
  generalize st104 : step i104 s104 = s108
  obtain ⟨pc104,l104,df104,m104,r104⟩ := exec104 h104.live st104.symm
  have loc104 : s104.regs.get .rax + 8 = addr (target m a+8) := by rw [r100 .rax (by decide),r97,r94 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 8).symm
  rw [loc104] at m104
  have p104 := single ha h104 i104 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st104.symm
    (xs:=[wr (target m a+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc104)
  obtain ⟨fr104,data104,same104⟩ := publish (t:=s108) h104.frame (fit he b104.ready (off:=8) (n:=8) (by decide))
    (output he b104.ready (by decide)) (n:=u64At m (a.key+8)) (ComputeForkVersion.u64At_lt _ _) (by rw [m104,x100])
  have wr104 : Wrote s104.mem.read s108.mem.read (target m a+8) 8 (u64At m (a.key+8)) := ⟨data104.2,same104⟩
  have h108 : Ready e a s108 108 := h104.store pc104 l104 df104 r104 fr104 rfl
  have b108 := record b104 he (by decide) wr104
  have fit108 : Fits (a.key+16) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span108 (q : Reference.Address) (hq : Within (a.key+16) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st108 : step i108 s108 = s112
  obtain ⟨pc108,l108,df108,m108,d108,r108⟩ := exec108 h108.live st108.symm
  have loc108 : s108.regs.get .rsi + 16 = addr (a.key+16) := by rw [r104,r100 .rsi (by decide),r97,r94 .rsi (by decide),grsi];exact (BitVec.ofNat_add (a.key) 16).symm
  rw [loc108] at d108
  have p108 := single ha h108 i108 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st108.symm
    (xs:=[rd (a.key+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc108)
  have h112 : Ready e a s112 112 := h108.move pc108 l108 df108 m108 .r10 (by simp [sysvCalleeSaved])
    r108 (by rw [r108 _ (by decide)];exact h108.slot)
  have x108 : s112.regs.get .r10 = addr (u64At m (a.key+16)) := by exact d108.trans (readWord (s:=s108) fit108 (show u64At s108.mem.read (a.key+16) = u64At m (a.key+16) from (b108.input he fit108 span108)))
  have b112 : Bank m a 2 s112.mem.read := by rw [m108]; exact b108
  generalize st112 : step i112 s112 = s116
  obtain ⟨pc112,l112,df112,m112,r112⟩ := exec112 h112.live st112.symm
  have loc112 : s112.regs.get .rax + 16 = addr (target m a+16) := by rw [r108 .rax (by decide),r104,r100 .rax (by decide),r97,r94 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 16).symm
  rw [loc112] at m112
  have p112 := single ha h112 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st112.symm
    (xs:=[wr (target m a+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i112,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc112)
  obtain ⟨fr112,data112,same112⟩ := publish (t:=s116) h112.frame (fit he b112.ready (off:=16) (n:=8) (by decide))
    (output he b112.ready (by decide)) (n:=u64At m (a.key+16)) (ComputeForkVersion.u64At_lt _ _) (by rw [m112,x108])
  have wr112 : Wrote s112.mem.read s116.mem.read (target m a+16) 8 (u64At m (a.key+16)) := ⟨data112.2,same112⟩
  have h116 : Ready e a s116 116 := h112.store pc112 l112 df112 r112 fr112 rfl
  have b116 := record b112 he (by decide) wr112
  exact ⟨_,
    h116,
    (((((p94.join p97).join p100).join p104).join p108).join p112),
    b116,
    (by rw [r112, r108 .rsi (by decide), r104, r100 .rsi (by decide), r97, r94 .rsi (by decide), grsi]),
    (by rw [r112, r108 .rdx (by decide), r104, r100 .rdx (by decide), r97, r94 .rdx (by decide), grdx]),
    (by rw [r112, r108 .rcx (by decide), r104, r100 .rcx (by decide), r97, r94 .rcx (by decide), grcx]),
    (by rw [r112, r108 .r8 (by decide), r104, r100 .r8 (by decide), r97, r94 .r8 (by decide), gr8]),
    (by rw [r112, r108 .r9 (by decide), r104, r100 .r9 (by decide), r97, r94 .r9 (by decide), gr9]),
    (by rw [r112, r108 .rax (by decide), r104, r100 .rax (by decide), r97, r94 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
