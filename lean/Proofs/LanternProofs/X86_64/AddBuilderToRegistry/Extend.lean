import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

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

variable {idx : Nat}

def extendLog (e : Env) (a : Args) : Log := [
    entry e 76 (i76 a.preset),
    entry e 83 i83,
    entry e 87 (i87 a.preset)]

def extendData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8,
    wr (field a+8) 8]


theorem runExtend (ha : admitted e m a) (he : Entry m a)
    (eq : index m a = a.count) (ok : enough m a)
    (h : Ready e a s 76) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 94 ∧
      Segment e s t (extendLog e a) (extendData e a) ∧
      Bank m a 0 t.mem.read ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s76 := s
  have h76 : Ready e a s76 76 := h
  have b76 : s76.mem.read = m := orig
  generalize st76 : step (i76 a.preset) s76 = s83
  obtain ⟨pc76,l76,df76,m76,d76,r76⟩ := exec76 a.preset h76.live st76.symm
  have loc76 : s76.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  rw [loc76] at d76
  have p76 := single ha h76 (i76 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st76.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc76 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,rd,wr,Size.bytes,lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc76 ⊢ <;> exact loc76)
  have h83 : Ready e a s83 83 := h76.move pc76 l76 df76 m76 .r10 (by simp [sysvCalleeSaved])
    r76 (by rw [r76 _ (by decide)];exact h76.slot)
  have x76 : s83.regs.get .r10 = addr (a.count) := by exact d76.trans (readWord (s:=s76) (countSpan he).fit (show u64At s76.mem.read (field a+8) = a.count from by rw [b76];exact he.length))
  have b83 : s83.mem.read = m := by rw [m76];exact b76
  generalize st83 : step i83 s83 = s87
  obtain ⟨pc83,l83,df83,m83,d83,r83⟩ := exec83 h83.live st83.symm
  have p83 := single ha h83 i83 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st83.symm (xs:=[]) rfl
  have h87 : Ready e a s87 87 := h83.move pc83 l83 df83 m83 .r10 (by simp [sysvCalleeSaved])
    r83 (by rw [r83 _ (by decide)];exact h83.slot)
  have x83 : s87.regs.get .r10 = addr (a.count+1) := by rw [d83,x76];exact (BitVec.ofNat_add a.count 1).symm
  have b87 : s87.mem.read = m := by rw [m83];exact b83
  generalize st87 : step (i87 a.preset) s87 = s94
  obtain ⟨pc87,l87,df87,m87,r87⟩ := exec87 a.preset h87.live st87.symm
  have loc87 : s87.regs.get .rdi + addr (GetIndexForNewBuilder.buildersOffset a.preset + 8) = addr (field a+8) := by rw [r83 .rdi (by decide),r76 .rdi (by decide),grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  rw [loc87] at m87
  have p87 := single ha h87 (i87 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st87.symm
    (xs:=[wr (field a+8) 8]) (by generalize a.preset = pr at loc87 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i87,Ea.addr,Ea.offset,rd,wr,Size.bytes,lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc87 ⊢ <;> exact loc87)
  obtain ⟨fr87,data87,same87⟩ := publish (t:=s94) h87.frame (countSpan he).fit
    (countWrite he) (n:=a.count+1) (incLt he) (by rw [m87,x83])
  have wr87 : Wrote s87.mem.read s94.mem.read (field a+8) 8 (a.count+1) := ⟨data87.2,same87⟩
  have h94 : Ready e a s94 94 := h87.store pc87 l87 df87 r87 fr87 rfl
  rw [b87] at wr87
  have b94 := appendBank he eq ok wr87
  exact ⟨_,
    h94,
    ((p76.join p83).join p87),
    b94,
    (by rw [r87, r83 .rsi (by decide), r76 .rsi (by decide), grsi]),
    (by rw [r87, r83 .rdx (by decide), r76 .rdx (by decide), grdx]),
    (by rw [r87, r83 .rcx (by decide), r76 .rcx (by decide), grcx]),
    (by rw [r87, r83 .r8 (by decide), r76 .r8 (by decide), gr8]),
    (by rw [r87, r83 .r9 (by decide), r76 .r9 (by decide), gr9]),
    (by rw [r87, r83 .rax (by decide), r76 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
