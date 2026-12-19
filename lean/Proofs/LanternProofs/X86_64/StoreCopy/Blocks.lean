import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def blocksLog (e : Env) (_a : Args) : Log := [
    entry e 0 i0,
    entry e 3 i3,
    entry e 6 i6,
    entry e 9 i9,
    entry e 13 i13,
    entry e 20 i20]

def blocksData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.room) 8,
    rd (a.room+8) 8,
    rd (a.store+272) 8]


theorem runBlocks (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.store))
    (grsi : s.regs.get .rsi = addr (a.room))
    (grdx : s.regs.get .rdx = addr (a.out)) :
    ∃ t, Ready e a t (if a.nodes < a.blocks then 250 else 26) ∧
      Segment e s t (blocksLog e a) (blocksData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .rax = addr (a.nodes) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step i0 s0 = s3
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm (xs:=[]) rfl
  have h3 : Ready e a s3 3 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s3.regs.get .r8 = addr (a.out) := by rw [d0,grdx]
  have b3 : s3.mem.read = s.mem.read := by rw [m0]
  generalize st3 : step i3 s3 = s6
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec3 h3.live st3.symm
  have p3 := single ha h3 i3 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm (xs:=[]) rfl
  have h6 : Ready e a s6 6 := h3.move pc3 l3 df3 m3 .r9 (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s6.regs.get .r9 = addr (a.store) := by rw [d3,r0 .rdi (by decide),grdi]
  have b6 : s6.mem.read = s.mem.read := by rw [m3];exact b3
  generalize st6 : step i6 s6 = s9
  obtain ⟨pc6,l6,df6,m6,d6,r6⟩ := exec6 h6.live st6.symm
  have loc6 : s6.regs.get .rsi = addr (a.room) := by rw [r3 .rsi (by decide),r0 .rsi (by decide),grsi]
  erw [loc6] at d6
  have p6 := single ha h6 i6 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st6.symm
    (xs:=[rd (a.room) 8]) (by simp [accessOf,dataAccesses,operandAccess,i6,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc6)
  have h9 : Ready e a s9 9 := h6.move pc6 l6 df6 m6 .rax (by simp [sysvCalleeSaved])
    r6 (by rw [r6 _ (by decide)];exact h6.slot)
  have x6 : s9.regs.get .rax = addr (a.nodes) := by exact d6.trans (readWord (s:=s6) ((roomSpan he).1).fit (show u64At s6.mem.read (a.room) = a.nodes from by rw [b6,orig];exact he.nodes))
  have b9 : s9.mem.read = s.mem.read := by rw [m6];exact b6
  generalize st9 : step i9 s9 = s13
  obtain ⟨pc9,l9,df9,m9,d9,r9⟩ := exec9 h9.live st9.symm
  have loc9 : s9.regs.get .rsi + 8 = addr (a.room+8) := by rw [r6 .rsi (by decide),r3 .rsi (by decide),r0 .rsi (by decide),grsi];apply plusAddr (y:=8);omega
  erw [loc9] at d9
  have p9 := single ha h9 i9 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st9.symm
    (xs:=[rd (a.room+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc9)
  have h13 : Ready e a s13 13 := h9.move pc9 l9 df9 m9 .r10 (by simp [sysvCalleeSaved])
    r9 (by rw [r9 _ (by decide)];exact h9.slot)
  have x9 : s13.regs.get .r10 = addr (a.validators) := by exact d9.trans (readWord (s:=s9) ((roomSpan he).2).fit (show u64At s9.mem.read (a.room+8) = a.validators from by rw [b9,orig];exact he.validators))
  have b13 : s13.mem.read = s.mem.read := by rw [m9];exact b9
  generalize st13 : step i13 s13 = s20
  obtain ⟨pc13,l13,df13,m13,cf13,zf13,r13⟩ := exec13 h13.live st13.symm
  have loc13 : s13.regs.get .r9 + 272 = addr (a.store+272) := by rw [r9 .r9 (by decide),r6 .r9 (by decide),x3];apply plusAddr (y:=272);omega

  have p13 := single ha h13 i13 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st13.symm
    (xs:=[rd (a.store+272) 8]) (by simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc13)
  have h20 : Ready e a s20 20 := h13.store pc13 l13 df13 r13 (by unfold Frame;rw [m13];exact h13.frame) rfl
  have b20 : s20.mem.read = s.mem.read := by rw [m13];exact b13
  obtain ⟨s26,h26,p20,m20,r20⟩ := branch20 ha h20 (a.nodes < a.blocks) (by
      simp only [Cc.eval,cf13,decide_eq_true_eq];erw [r9 .rax (by decide),x6,loc13,readWord (s:=s13) (storeSpan he (off:=272) (by decide) (by decide)).fit (v:=a.blocks) (by rw [b13,orig];exact he.blocks),addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (by have := bounds he;omega : a.blocks < 2^64)])
  have b26 : s26.mem.read = s.mem.read := by rw [m20];exact b20
  exact ⟨_,
    h26,
    (((((p0.join p3).join p6).join p9).join p13).join p20),
    b26,
    (by rw [r20, r13, r9 .r9 (by decide), r6 .r9 (by decide), x3]),
    (by rw [r20, r13, r9 .r8 (by decide), r6 .r8 (by decide), r3 .r8 (by decide), x0]),
    (by rw [r20, r13, x9]),
    (by rw [r20, r13, r9 .rax (by decide), x6])⟩

end Lantern.Proofs.X86_64.StoreCopy
