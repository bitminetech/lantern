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
def divideLog (e : Env) (_a : Args) := [entry e 36 i36, entry e 43 i43, entry e 47 i47, entry e 50 i50, entry e 52 i52, entry e 55 i55, entry e 58 i58, entry e 61 i61, entry e 64 i64, entry e 66 i66, entry e 69 i69, entry e 72 i72]
def divideData (_e : Env) (a : Args) : List DataAccess := [wr (loc a 0) 8, wr (loc a 1) 8]

theorem runDivide (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e a s 36) (bank : Bank m a s.mem.read (w))
    (newer : w 2 ≤ w 53) (older : w 2 ≤ w 1)
    (grdi : s.regs.get .rdi = addr a.store)
    (grdx : s.regs.get .rdx = addr a.verdict)
    (gr8 : s.regs.get .r8 = addr (w 53))
    (grcx : s.regs.get .rcx = addr (w 2))
    (grax : s.regs.get .rax = addr (w 1))
    (gr10 : s.regs.get .r10 = addr (w 52)) :
    ∃ t, Ready e a t (if curr w ≤ prev w then 254 else 78) ∧
      Segment e s t (divideLog e a) (divideData e a) ∧
      Bank m a t.mem.read (timed w) ∧
      t.regs.get .rdi = addr a.store ∧
      t.regs.get .r9 = addr (prev w) ∧
      t.regs.get .rax = addr (curr w) := by
  let s36 := s
  have h36 : Ready e a s36 36 := h
  have dur : addr (w 52) ≠ 0#64 := by rw [orig]; exact nz he
  have b36 : Bank m a s36.mem.read (w) := bank
  generalize st36 : step i36 s36 = s43
  obtain ⟨pc36,l36,df36,m36,r36⟩ := exec36 h36.live st36.symm
  have loc36 : s36.regs.get .rdx = addr (loc a 0) := by rw [grdx];rfl
  rw [loc36] at m36
  have p36 := single ha h36 i36 rfl (by decide) (by decide) st36.symm
    (xs:=[wr (loc a 0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc36)
  obtain ⟨fr36,data36,same36⟩ := publish (t:=s43) h36.frame (fit he (i:=0) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=0) (by decide) m36
  have wr36 : Wrote s36.mem.read s43.mem.read (loc a 0) 8 0 := ⟨data36.2,same36⟩
  have h43 : Ready e a s43 43 := h36.store pc36 l36 df36 r36 fr36 rfl
  have b43 := b36.put he (i:=0) (by decide) wr36
  generalize st43 : step i43 s43 = s47
  obtain ⟨pc43,l43,df43,m43,r43⟩ := exec43 h43.live st43.symm
  have loc43 : s43.regs.get .rdi + 8 = addr (loc a 1) := by rw [r36,grdi];exact (BitVec.ofNat_add _ 8).symm
  rw [loc43] at m43
  have p43 := single ha h43 i43 rfl (by decide) (by decide) st43.symm
    (xs:=[wr (loc a 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc43)
  obtain ⟨fr43,data43,same43⟩ := publish (t:=s47) h43.frame (fit he (i:=1) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 53) (bound (i:=53) bank (by decide)) (by rw [m43,r36,gr8])
  have wr43 : Wrote s43.mem.read s47.mem.read (loc a 1) 8 (w 53) := ⟨data43.2,same43⟩
  have h47 : Ready e a s47 47 := h43.store pc43 l43 df43 r43 fr43 rfl
  have b47 := b43.put he (i:=1) (by decide) wr43
  generalize st47 : step i47 s47 = s50
  obtain ⟨pc47,l47,df47,m47,d47,r47⟩ := exec47 h47.live st47.symm
  have p47 := single ha h47 i47 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st47.symm (xs:=[]) rfl
  have h50 : Ready e a s50 50 := h47.move pc47 l47 df47 m47 .rax (by simp [sysvCalleeSaved])
    r47 (by rw [r47 _ (by decide)];exact h47.slot)
  have x47 : s50.regs.get .rax = addr (w 1 - w 2) := by rw [d47,r43,r36,grax,grcx,addrDiff older]
  have b50 : Bank m a s50.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m47]; exact b47
  generalize st50 : step i50 s50 = s52
  obtain ⟨pc50,l50,df50,m50,d50,r50⟩ := exec50 h50.live st50.symm
  have p50 := single ha h50 i50 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st50.symm (xs:=[]) rfl
  have h52 : Ready e a s52 52 := h50.move pc50 l50 df50 m50 .rdx (by simp [sysvCalleeSaved])
    r50 (by rw [r50 _ (by decide)];exact h50.slot)
  have x50 : s52.regs.get .rdx = addr 0 := by exact d50
  have b52 : Bank m a s52.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m50]; exact b50
  have div52 := exec52 s52 h52.live (by rw [x50]) (by rw [r50 .r10 (by decide),r47 .r10 (by decide),r43,r36,gr10]; exact dur)
  generalize st52 : step i52 s52 = s55 at div52
  obtain ⟨l52,m52,pc52,df52,d52,_,r52⟩ := div52
  have p52 := single ha h52 i52 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st52.symm (xs:=[]) rfl
  have h55 : Ready e a s55 55 := h52.pair pc52 l52 df52 m52 r52 rfl
  have x52 : s55.regs.get .rax = addr (prev w) := by rw [d52,r50 .rax (by decide),x47,r50 .r10 (by decide),r47 .r10 (by decide),r43,r36,gr10,val (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=1) bank (by decide))),val (bound (i:=52) bank (by decide))];rfl
  have b55 : Bank m a s55.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m52]; exact b52
  generalize st55 : step i55 s55 = s58
  obtain ⟨pc55,l55,df55,m55,d55,r55⟩ := exec55 h55.live st55.symm
  have p55 := single ha h55 i55 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st55.symm (xs:=[]) rfl
  have h58 : Ready e a s58 58 := h55.move pc55 l55 df55 m55 .r9 (by simp [sysvCalleeSaved])
    r55 (by rw [r55 _ (by decide)];exact h55.slot)
  have x55 : s58.regs.get .r9 = addr (prev w) := by rw [d55,x52]
  have b58 : Bank m a s58.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m55]; exact b55
  generalize st58 : step i58 s58 = s61
  obtain ⟨pc58,l58,df58,m58,d58,r58⟩ := exec58 h58.live st58.symm
  have p58 := single ha h58 i58 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st58.symm (xs:=[]) rfl
  have h61 : Ready e a s61 61 := h58.move pc58 l58 df58 m58 .rax (by simp [sysvCalleeSaved])
    r58 (by rw [r58 _ (by decide)];exact h58.slot)
  have x58 : s61.regs.get .rax = addr (w 53) := by rw [d58,r55 .r8 (by decide),r52 .r8 (by decide) (by decide),r50 .r8 (by decide),r47 .r8 (by decide),r43,r36,gr8]
  have b61 : Bank m a s61.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m58]; exact b58
  generalize st61 : step i61 s61 = s64
  obtain ⟨pc61,l61,df61,m61,d61,r61⟩ := exec61 h61.live st61.symm
  have p61 := single ha h61 i61 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st61.symm (xs:=[]) rfl
  have h64 : Ready e a s64 64 := h61.move pc61 l61 df61 m61 .rax (by simp [sysvCalleeSaved])
    r61 (by rw [r61 _ (by decide)];exact h61.slot)
  have x61 : s64.regs.get .rax = addr (w 53 - w 2) := by rw [d61,x58,r58 .rcx (by decide),r55 .rcx (by decide),r52 .rcx (by decide) (by decide),r50 .rcx (by decide),r47 .rcx (by decide),r43,r36,grcx,addrDiff newer]
  have b64 : Bank m a s64.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m61]; exact b61
  generalize st64 : step i64 s64 = s66
  obtain ⟨pc64,l64,df64,m64,d64,r64⟩ := exec64 h64.live st64.symm
  have p64 := single ha h64 i64 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st64.symm (xs:=[]) rfl
  have h66 : Ready e a s66 66 := h64.move pc64 l64 df64 m64 .rdx (by simp [sysvCalleeSaved])
    r64 (by rw [r64 _ (by decide)];exact h64.slot)
  have x64 : s66.regs.get .rdx = addr 0 := by exact d64
  have b66 : Bank m a s66.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m64]; exact b64
  have div66 := exec66 s66 h66.live (by rw [x64]) (by rw [r64 .r10 (by decide),r61 .r10 (by decide),r58 .r10 (by decide),r55 .r10 (by decide),r52 .r10 (by decide) (by decide),r50 .r10 (by decide),r47 .r10 (by decide),r43,r36,gr10]; exact dur)
  generalize st66 : step i66 s66 = s69 at div66
  obtain ⟨l66,m66,pc66,df66,d66,_,r66⟩ := div66
  have p66 := single ha h66 i66 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st66.symm (xs:=[]) rfl
  have h69 : Ready e a s69 69 := h66.pair pc66 l66 df66 m66 r66 rfl
  have x66 : s69.regs.get .rax = addr (curr w) := by rw [d66,r64 .rax (by decide),x61,r64 .r10 (by decide),r61 .r10 (by decide),r58 .r10 (by decide),r55 .r10 (by decide),r52 .r10 (by decide) (by decide),r50 .r10 (by decide),r47 .r10 (by decide),r43,r36,gr10,val (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=53) bank (by decide))),val (bound (i:=52) bank (by decide))];rfl
  have b69 : Bank m a s69.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m66]; exact b66
  generalize st69 : step i69 s69 = s72
  obtain ⟨pc69,l69,df69,m69,cf69,r69⟩ := exec69 h69.live st69.symm
  have p69 := single ha h69 i69 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st69.symm (xs:=[]) rfl
  have h72 : Ready e a s72 72 := h69.store pc69 l69 df69 r69 (by unfold Frame;rw [m69];exact h69.frame) rfl
  have b72 : Bank m a s72.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m69]; exact b69
  obtain ⟨s78,h78,p72,m72,r72⟩ := branch72 ha h72 (curr w ≤ prev w)
    (by simp only [Cc.eval,cf69,r66 .r9 (by decide) (by decide),r64 .r9 (by decide),r61 .r9 (by decide),r58 .r9 (by decide),x55,x66,s36,val (show prev w < 2^64 by rw [orig]; exact prevSmall m a),val (show curr w < 2^64 by rw [orig]; exact currSmall m a),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b78 : Bank m a s78.mem.read (set (set (w) 0 0) 1 (w 53)) := by rw [m72]; exact b72
  exact ⟨_,
    h78,
    (((((((((((p36.join p43).join p47).join p50).join p52).join p55).join p58).join p61).join p64).join p66).join p69).join p72),
    b78,
    (by rw [r72, r69, r66 .rdi (by decide) (by decide), r64 .rdi (by decide), r61 .rdi (by decide), r58 .rdi (by decide), r55 .rdi (by decide), r52 .rdi (by decide) (by decide), r50 .rdi (by decide), r47 .rdi (by decide), r43, r36, grdi]),
    (by rw [r72, r69, r66 .r9 (by decide) (by decide), r64 .r9 (by decide), r61 .r9 (by decide), r58 .r9 (by decide), x55]),
    (by rw [r72, r69, x66])⟩

end Lantern.Proofs.X86_64.OnTick
