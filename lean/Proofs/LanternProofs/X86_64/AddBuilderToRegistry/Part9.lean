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
def log9 (e : Env) (a : Args) := [
    entry e 342 i342,
    entry e 345 (i345 a.preset),
    entry e 349 i349,
    entry e 353 i353,
    entry e 361 i361]
def data9 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.slot+0) 8,
    wr (target m a+80) 8,
    wr (target m a+88) 8]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 342) (bank : Bank m a 29 s.mem.read)
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 363 ∧
      Segment e s t (log9 e a) (data9 e m a) ∧
      Bank m a 31 t.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s342 := s
  have h342 : Ready e a s342 342 := h
  have b342 : Bank m a 29 s342.mem.read := bank
  have fit342 : Fits (a.slot+0) 8 := by
    have := he.slotFit
    unfold Fits at *
    omega
  have span342 (q : Reference.Address) (hq : Within (a.slot+0) 8 q) : Input a q := by
    right; right; right; right; unfold Within at *;omega
  generalize st342 : step i342 s342 = s345
  obtain ⟨pc342,l342,df342,m342,d342,r342⟩ := exec342 h342.live st342.symm
  have loc342 : s342.regs.get .r9 = addr (a.slot+0) := by rw [gr9];rfl
  rw [loc342] at d342
  have p342 := single ha h342 i342 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st342.symm
    (xs:=[rd (a.slot+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i342,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc342)
  have h345 : Ready e a s345 345 := h342.move pc342 l342 df342 m342 .r10 (by simp [sysvCalleeSaved])
    r342 (by rw [r342 _ (by decide)];exact h342.slot)
  have x342 : s345.regs.get .r10 = addr (u64At m (a.slot+0)) := by exact d342.trans (readWord (s:=s342) fit342 (show u64At s342.mem.read (a.slot+0) = u64At m (a.slot+0) from (b342.input he fit342 span342)))
  have b345 : Bank m a 29 s345.mem.read := by rw [m342]; exact b342
  generalize st345 : step (i345 a.preset) s345 = s349
  obtain ⟨pc345,l345,df345,m345,d345,r345⟩ := exec345 a.preset h345.live st345.symm
  have p345 := single ha h345 (i345 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st345.symm (xs:=[]) rfl
  have h349 : Ready e a s349 349 := h345.move pc345 l345 df345 m345 .r10 (by simp [sysvCalleeSaved])
    r345 (by rw [r345 _ (by decide)];exact h345.slot)
  have x345 : s349.regs.get .r10 = addr (u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) := by rw [d345,x342,shiftWord]
  have b349 : Bank m a 29 s349.mem.read := by rw [m345]; exact b345
  generalize st349 : step i349 s349 = s353
  obtain ⟨pc349,l349,df349,m349,r349⟩ := exec349 h349.live st349.symm
  have loc349 : s349.regs.get .rax + 80 = addr (target m a+80) := by rw [r345 .rax (by decide),r342 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 80).symm
  rw [loc349] at m349
  have p349 := single ha h349 i349 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st349.symm
    (xs:=[wr (target m a+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i349,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc349)
  obtain ⟨fr349,data349,same349⟩ := publish (t:=s353) h349.frame (fit he b349.ready (off:=80) (n:=8) (by decide))
    (output he b349.ready (by decide)) (n:=u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) (shBound _ _ _) (by rw [m349,x345])
  have wr349 : Wrote s349.mem.read s353.mem.read (target m a+80) 8 (u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) := ⟨data349.2,same349⟩
  have h353 : Ready e a s353 353 := h349.store pc349 l349 df349 r349 fr349 rfl
  have b353 := record b349 he (by decide) wr349
  generalize st353 : step i353 s353 = s361
  obtain ⟨pc353,l353,df353,m353,r353⟩ := exec353 h353.live st353.symm
  have loc353 : s353.regs.get .rax + 88 = addr (target m a+88) := by rw [r349,r345 .rax (by decide),r342 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 88).symm
  rw [loc353] at m353
  have p353 := single ha h353 i353 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st353.symm
    (xs:=[wr (target m a+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i353,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc353)
  obtain ⟨fr353,data353,same353⟩ := publish (t:=s361) h353.frame (fit he b353.ready (off:=88) (n:=8) (by decide))
    (output he b353.ready (by decide)) (n:=18446744073709551615) (by decide) m353
  have wr353 : Wrote s353.mem.read s361.mem.read (target m a+88) 8 (18446744073709551615) := ⟨data353.2,same353⟩
  have h361 : Ready e a s361 361 := h353.store pc353 l353 df353 r353 fr353 rfl
  have b361 := record b353 he (by decide) wr353
  generalize st361 : step i361 s361 = s363
  obtain ⟨pc361,l361,df361,m361,d361,r361⟩ := exec361 h361.live st361.symm
  have p361 := single ha h361 i361 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st361.symm (xs:=[]) rfl
  have h363 : Ready e a s363 363 := h361.move pc361 l361 df361 m361 .rax (by simp [sysvCalleeSaved])
    r361 (by rw [r361 _ (by decide)];exact h361.slot)
  have x361 : s363.regs.get .rax = addr (0) := by exact d361
  have b363 : Bank m a 31 s363.mem.read := by rw [m361]; exact b361
  exact ⟨_,
    h363,
    ((((p342.join p345).join p349).join p353).join p361),
    b363,
    x361⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
