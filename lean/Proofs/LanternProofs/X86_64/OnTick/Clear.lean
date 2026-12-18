import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def clearLog (e : Env) (a : Args) := [entry e 78 i78, entry e 89 i89, entry e 100 i100, entry e 111 i111, entry e 122 (i122 a.preset), entry e 126 (i126 a.preset), entry e 130 i130, entry e 133 i133]
def clearData (_e : Env) (a : Args) : List DataAccess := [wr (loc a 23) 8, wr (loc a 24) 8, wr (loc a 25) 8, wr (loc a 26) 8]

theorem runClear (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e a s 78) (bank : Bank m a s.mem.read (timed w))
    (grdi : s.regs.get .rdi = addr a.store)
    (gr9 : s.regs.get .r9 = addr (prev w))
    (grax : s.regs.get .rax = addr (curr w)) :
    ∃ t, Ready e a t (if curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset then 254 else 135) ∧
      Segment e s t (clearLog e a) (clearData e a) ∧
      Bank m a t.mem.read (reset (timed w)) ∧
      t.regs.get .rdi = addr a.store := by
  let s78 := s
  have h78 : Ready e a s78 78 := h
  have b78 : Bank m a s78.mem.read (timed w) := bank
  generalize st78 : step i78 s78 = s89
  obtain ⟨pc78,l78,df78,m78,r78⟩ := exec78 h78.live st78.symm
  have loc78 : s78.regs.get .rdi + 184 = addr (loc a 23) := by rw [grdi];exact (BitVec.ofNat_add _ 184).symm
  rw [loc78] at m78
  have p78 := single ha h78 i78 rfl (by decide) (by decide) st78.symm
    (xs:=[wr (loc a 23) 8]) (by simp [accessOf,dataAccesses,operandAccess,i78,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc78)
  obtain ⟨fr78,data78,same78⟩ := publish (t:=s89) h78.frame (fit he (i:=23) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=0) (by decide) m78
  have wr78 : Wrote s78.mem.read s89.mem.read (loc a 23) 8 0 := ⟨data78.2,same78⟩
  have h89 : Ready e a s89 89 := h78.store pc78 l78 df78 r78 fr78 rfl
  have b89 := b78.put he (i:=23) (by decide) wr78
  generalize st89 : step i89 s89 = s100
  obtain ⟨pc89,l89,df89,m89,r89⟩ := exec89 h89.live st89.symm
  have loc89 : s89.regs.get .rdi + 192 = addr (loc a 24) := by rw [r78,grdi];exact (BitVec.ofNat_add _ 192).symm
  rw [loc89] at m89
  have p89 := single ha h89 i89 rfl (by decide) (by decide) st89.symm
    (xs:=[wr (loc a 24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc89)
  obtain ⟨fr89,data89,same89⟩ := publish (t:=s100) h89.frame (fit he (i:=24) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=0) (by decide) m89
  have wr89 : Wrote s89.mem.read s100.mem.read (loc a 24) 8 0 := ⟨data89.2,same89⟩
  have h100 : Ready e a s100 100 := h89.store pc89 l89 df89 r89 fr89 rfl
  have b100 := b89.put he (i:=24) (by decide) wr89
  generalize st100 : step i100 s100 = s111
  obtain ⟨pc100,l100,df100,m100,r100⟩ := exec100 h100.live st100.symm
  have loc100 : s100.regs.get .rdi + 200 = addr (loc a 25) := by rw [r89,r78,grdi];exact (BitVec.ofNat_add _ 200).symm
  rw [loc100] at m100
  have p100 := single ha h100 i100 rfl (by decide) (by decide) st100.symm
    (xs:=[wr (loc a 25) 8]) (by simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc100)
  obtain ⟨fr100,data100,same100⟩ := publish (t:=s111) h100.frame (fit he (i:=25) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=0) (by decide) m100
  have wr100 : Wrote s100.mem.read s111.mem.read (loc a 25) 8 0 := ⟨data100.2,same100⟩
  have h111 : Ready e a s111 111 := h100.store pc100 l100 df100 r100 fr100 rfl
  have b111 := b100.put he (i:=25) (by decide) wr100
  generalize st111 : step i111 s111 = s122
  obtain ⟨pc111,l111,df111,m111,r111⟩ := exec111 h111.live st111.symm
  have loc111 : s111.regs.get .rdi + 208 = addr (loc a 26) := by rw [r100,r89,r78,grdi];exact (BitVec.ofNat_add _ 208).symm
  rw [loc111] at m111
  have p111 := single ha h111 i111 rfl (by decide) (by decide) st111.symm
    (xs:=[wr (loc a 26) 8]) (by simp [accessOf,dataAccesses,operandAccess,i111,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc111)
  obtain ⟨fr111,data111,same111⟩ := publish (t:=s122) h111.frame (fit he (i:=26) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=0) (by decide) m111
  have wr111 : Wrote s111.mem.read s122.mem.read (loc a 26) 8 0 := ⟨data111.2,same111⟩
  have h122 : Ready e a s122 122 := h111.store pc111 l111 df111 r111 fr111 rfl
  have b122 := b111.put he (i:=26) (by decide) wr111
  generalize st122 : step (i122 a.preset) s122 = s126
  obtain ⟨pc122,l122,df122,m122,d122,r122⟩ := exec122 a.preset h122.live st122.symm
  have p122 := single ha h122 (i122 a.preset) rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st122.symm (xs:=[]) rfl
  have h126 : Ready e a s126 126 := h122.move pc122 l122 df122 m122 .r9 (by simp [sysvCalleeSaved])
    r122 (by rw [r122 _ (by decide)];exact h122.slot)
  have x122 : s126.regs.get .r9 = addr (prev w / slotsPerEpoch a.preset) := by rw [d122,r111,r100,r89,r78,gr9,shiftAddr a.preset (show prev w < 2^64 by rw [orig]; exact prevSmall m a)]
  have b126 : Bank m a s126.mem.read (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m122]; exact b122
  generalize st126 : step (i126 a.preset) s126 = s130
  obtain ⟨pc126,l126,df126,m126,d126,r126⟩ := exec126 a.preset h126.live st126.symm
  have p126 := single ha h126 (i126 a.preset) rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st126.symm (xs:=[]) rfl
  have h130 : Ready e a s130 130 := h126.move pc126 l126 df126 m126 .rax (by simp [sysvCalleeSaved])
    r126 (by rw [r126 _ (by decide)];exact h126.slot)
  have x126 : s130.regs.get .rax = addr (curr w / slotsPerEpoch a.preset) := by rw [d126,r122 .rax (by decide),r111,r100,r89,r78,grax,shiftAddr a.preset (show curr w < 2^64 by rw [orig]; exact currSmall m a)]
  have b130 : Bank m a s130.mem.read (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m126]; exact b126
  generalize st130 : step i130 s130 = s133
  obtain ⟨pc130,l130,df130,m130,cf130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st130.symm (xs:=[]) rfl
  have h133 : Ready e a s133 133 := h130.store pc130 l130 df130 r130 (by unfold Frame;rw [m130];exact h130.frame) rfl
  have b133 : Bank m a s133.mem.read (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m130]; exact b130
  obtain ⟨s135,h135,p133,m133,r133⟩ := branch133 ha h133 (curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset)
    (by simp only [Cc.eval,cf130,r126 .r9 (by decide),x122,x126,s78,val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show prev w < 2^64 by rw [orig]; exact prevSmall m a)),val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show curr w < 2^64 by rw [orig]; exact currSmall m a)),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b135 : Bank m a s135.mem.read (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m133]; exact b133
  exact ⟨_,
    h135,
    (((((((p78.join p89).join p100).join p111).join p122).join p126).join p130).join p133),
    b135,
    (by rw [r133, r130, r126 .rdi (by decide), r122 .rdi (by decide), r111, r100, r89, r78, grdi])⟩

end Lantern.Proofs.X86_64.OnTick
