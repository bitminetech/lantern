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
def nodesetupLog (e : Env) (a : Args) : Log := [
    entry e 143 i143,
    entry e 150 i150,
    entry e 153 i153,
    entry e 160 (i160 a.preset),
    entry e 165 i165,
    entry e 168 i168]

def nodesetupData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.store+264) 8,
    rd (a.store+272) 8]


theorem runNodeSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read)
    (h : Ready e a s 143)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grdi : s.regs.get .rdi = addr (a.out+2224)) :
    ∃ t, Ready e a t 171 ∧
      Segment e s t (nodesetupLog e a) (nodesetupData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rdi = addr (a.out+2224) ∧
      t.regs.get .rsi = addr (blocksAt a) ∧
      t.regs.get .rcx = addr (live a) := by
  let s143 := s
  have h143 : Ready e a s143 143 := h
  have b143 : s143.mem.read = s.mem.read := rfl
  generalize st143 : step i143 s143 = s150
  obtain ⟨pc143,l143,df143,m143,d143,r143⟩ := exec143 h143.live st143.symm
  have loc143 : s143.regs.get .r9 + 264 = addr (a.store+264) := by rw [gr9];apply plusAddr (y:=264);omega
  erw [loc143] at d143
  have p143 := single ha h143 i143 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st143.symm
    (xs:=[rd (a.store+264) 8]) (by simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc143)
  have h150 : Ready e a s150 150 := h143.move pc143 l143 df143 m143 .rsi (by simp [sysvCalleeSaved])
    r143 (by rw [r143 _ (by decide)];exact h143.slot)
  have x143 : s150.regs.get .rsi = addr (a.blockOffset) := by exact d143.trans (readWord (s:=s143) (storeSpan he (off:=264) (by decide) (by decide)).fit (show u64At s143.mem.read (a.store+264) = a.blockOffset from by rw [b143];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blockOffset))
  have b150 : s150.mem.read = s.mem.read := by rw [m143]
  generalize st150 : step i150 s150 = s153
  obtain ⟨pc150,l150,df150,m150,d150,r150⟩ := exec150 h150.live st150.symm
  have p150 := single ha h150 i150 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st150.symm (xs:=[]) rfl
  have h153 : Ready e a s153 153 := h150.move pc150 l150 df150 m150 .rsi (by simp [sysvCalleeSaved])
    r150 (by rw [r150 _ (by decide)];exact h150.slot)
  have x150 : s153.regs.get .rsi = addr (blocksAt a) := by rw [d150,x143,r143 .r9 (by decide),gr9];exact plusAddr _ _ _ (Nat.add_comm _ _)
  have b153 : s153.mem.read = s.mem.read := by rw [m150];exact b150
  generalize st153 : step i153 s153 = s160
  obtain ⟨pc153,l153,df153,m153,d153,r153⟩ := exec153 h153.live st153.symm
  have loc153 : s153.regs.get .r9 + 272 = addr (a.store+272) := by rw [r150 .r9 (by decide),r143 .r9 (by decide),gr9];apply plusAddr (y:=272);omega
  erw [loc153] at d153
  have p153 := single ha h153 i153 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st153.symm
    (xs:=[rd (a.store+272) 8]) (by simp [accessOf,dataAccesses,operandAccess,i153,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc153)
  have h160 : Ready e a s160 160 := h153.move pc153 l153 df153 m153 .rax (by simp [sysvCalleeSaved])
    r153 (by rw [r153 _ (by decide)];exact h153.slot)
  have x153 : s160.regs.get .rax = addr (a.blocks) := by exact d153.trans (readWord (s:=s153) (storeSpan he (off:=272) (by decide) (by decide)).fit (show u64At s153.mem.read (a.store+272) = a.blocks from by rw [b153];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blocks))
  have b160 : s160.mem.read = s.mem.read := by rw [m153];exact b153
  generalize st160 : step (i160 a.preset) s160 = s165
  obtain ⟨pc160,l160,df160,m160,d160,r160⟩ := exec160 a.preset h160.live st160.symm
  have p160 := single ha h160 (i160 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st160.symm (xs:=[]) rfl
  have h165 : Ready e a s165 165 := h160.move pc160 l160 df160 m160 .rcx (by simp [sysvCalleeSaved])
    r160 (by rw [r160 _ (by decide)];exact h160.slot)
  have x160 : s165.regs.get .rcx = addr (nodeStride a.preset) := by rw [d160];generalize a.preset = pr;cases pr <;> rfl
  have b165 : s165.mem.read = s.mem.read := by rw [m160];exact b160

  have step165 := step_mul_reg .rcx 3 s165 h165.live
  dsimp only at step165
  have shape165 : step (⟨.muldiv .mul .q (.reg .rcx),3⟩) s165 = step i165 s165 := rfl
  rw [shape165] at step165
  generalize st165 : step i165 s165 = s168 at step165
  obtain ⟨l165,m165,pc165,df165,cf165,d165,hi165,r165⟩ := step165
  have p165 := single ha h165 i165 rfl (by decide) (by decide) st165.symm (xs:=[]) rfl
  have h168 : Ready e a s168 168 := by
    refine ⟨?_,l165,(r165 .rsp (by decide) (by decide)).trans h165.slot,?_,df165.trans h165.df,?_⟩
    · rw [pc165,h165.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r165 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h165.kept _ hg)
    · unfold Frame;rw [m165];exact h165.frame
  have x165 : s168.regs.get .rax = addr (live a) := by
    rw [d165,r160 .rax (by decide),x153,x160,Value.mulPair,uval_q,uval_q,addrVal (by have := bounds he;omega : a.blocks < 2^64),addrVal (strideLt a)]
    change BitVec.ofNat 64 ((live a) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high165 : s168.regs.get .rdx = addr ((live a) / 2^64) := by
    rw [hi165,r160 .rax (by decide),x153,x160,Value.mulPair,uval_q,uval_q,addrVal (by have := bounds he;omega : a.blocks < 2^64),addrVal (strideLt a)]
    rfl
  have b168 : s168.mem.read = s.mem.read := by rw [m165];exact b165
  generalize st168 : step i168 s168 = s171
  obtain ⟨pc168,l168,df168,m168,d168,r168⟩ := exec168 h168.live st168.symm
  have p168 := single ha h168 i168 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st168.symm (xs:=[]) rfl
  have h171 : Ready e a s171 171 := h168.move pc168 l168 df168 m168 .rcx (by simp [sysvCalleeSaved])
    r168 (by rw [r168 _ (by decide)];exact h168.slot)
  have x168 : s171.regs.get .rcx = addr (live a) := by rw [d168,x165]
  have b171 : s171.mem.read = s.mem.read := by rw [m168];exact b168
  exact ⟨_,
    h171,
    (((((p143.join p150).join p153).join p160).join p165).join p168),
    b171,
    (by rw [r168 .r9 (by decide), r165 .r9 (by decide) (by decide), r160 .r9 (by decide), r153 .r9 (by decide), r150 .r9 (by decide), r143 .r9 (by decide), gr9]),
    (by rw [r168 .r8 (by decide), r165 .r8 (by decide) (by decide), r160 .r8 (by decide), r153 .r8 (by decide), r150 .r8 (by decide), r143 .r8 (by decide), gr8]),
    (by rw [r168 .r10 (by decide), r165 .r10 (by decide) (by decide), r160 .r10 (by decide), r153 .r10 (by decide), r150 .r10 (by decide), r143 .r10 (by decide), gr10]),
    (by rw [r168 .r11 (by decide), r165 .r11 (by decide) (by decide), r160 .r11 (by decide), r153 .r11 (by decide), r150 .r11 (by decide), r143 .r11 (by decide), gr11]),
    (by rw [r168 .rdi (by decide), r165 .rdi (by decide) (by decide), r160 .rdi (by decide), r153 .rdi (by decide), r150 .rdi (by decide), r143 .rdi (by decide), grdi]),
    (by rw [r168 .rsi (by decide), r165 .rsi (by decide) (by decide), r160 .rsi (by decide), r153 .rsi (by decide), x150]),
    x168⟩

end Lantern.Proofs.X86_64.StoreCopy
