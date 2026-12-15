import LanternProofs.RISCV64.ActivationChurn.Layout

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (apart_of_not_both_within canReadSpan_of read64Mem_congr read64Mem_store64Mem)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


abbrev cell (e : Env) (j : Nat) := frame e + BitVec.ofNat 64 j

theorem frameNat (v : Valid k e m a) : (frame e).toNat = (sp e).toNat - 48 := by
  have lo : 0x80000000 + 224 ≤ (sp e).toNat := v.stackRAM.1
  have := (sp e).isLt
  unfold frame
  rw [BitVec.toNat_sub,show (48#64 : Addr).toNat = 48 from rfl]
  omega

theorem cellNat (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) :
    (cell e j).toNat = (sp e).toNat - 48 + j := by
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  unfold cell
  rw [BitVec.toNat_add,frameNat v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem cellWin (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) : RAMWindow (cell e j) 8 := by
  have lo : 0x80000000 + 224 ≤ (sp e).toNat := v.stackRAM.1
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  unfold RAMWindow
  rw [cellNat v j hj]
  constructor <;> omega

theorem cellFits (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) : Fits (cell e j).toNat 8 :=
  (cellWin v j hj).noWrap

theorem cellAligned (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) (ha : j % 8 = 0) :
    (cell e j).toNat % 8 = 0 := by
  rw [cellNat v j hj]
  have lo : 0x80000000 + 224 ≤ (sp e).toNat := v.stackRAM.1
  have al : (sp e).toNat % 16 = 0 := v.spAligned
  omega

theorem cellIn (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48)
    (p : Addr) (hp : Within (cell e j).toNat 8 p) : stack e p := by
  unfold Within at hp
  rw [cellNat v j hj] at hp
  have lo : 0x80000000 + 224 ≤ (sp e).toNat := v.stackRAM.1
  unfold stack
  rw [v.stackBound]
  change (sp e).toNat - 224 ≤ p.toNat ∧ p.toNat < (sp e).toNat
  omega

theorem cellSpan (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) :
    canReadSpan e.canRead (cell e j) 8 = true :=
  canReadSpan_of fun _ hi => (v.stackPerm _ (cellIn v j hj _ (byteIn (cellWin v j hj) hi))).1

theorem substack (v : Valid k e m a) (sp' : s.reg 2#5 = frame e)
    (l : Site) (u : SailMachine) (p : Addr) (hp : stack (child k e l u s) p) :
    stack e p ∧ p.toNat < (frame e).toNat := by
  change (s.reg 2#5).toNat - 176 ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat at hp
  rw [sp'] at hp
  refine ⟨?_,hp.2⟩
  rw [frameNat v] at hp
  unfold stack
  rw [v.stackBound]
  change (sp e).toNat - 224 ≤ p.toNat ∧ p.toNat < (sp e).toNat
  omega

theorem slot (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    Lantern.Reference.ActivationCall.Slot a (tmp k e) := by
  have ft := cellFits v (bias k + 16) (by cases k <;> decide)
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toBalance ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toBalance) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.toBalance.preset <;> decide
    omega
  refine ⟨⟨cellAligned v (bias k + 16) (by cases k <;> decide) (by cases k <;> decide),ft,?_,?_⟩,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (cellIn v (bias k + 16) (by cases k <;> decide) p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (cellIn v (bias k + 16) (by cases k <;> decide) p t))


  · exact apart_of_not_both_within ft ent.cfg (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (cellIn v (bias k + 16) (by cases k <;> decide) p t))

theorem addrNat (p : Addr) : addr p.toNat = p := by
  simp only [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def Outside (e : Env) (s : CPU) := ∀ p, ¬stack e p → s.mem p = e.cpu.mem p

theorem textOf (h : Layout k e a l) (v : Valid k e m a) (outside : Outside e s) : Loaded k e l s :=
  reloadText h v fun p ip => outside p (fun st => (v.stackApart p st).1 ip)

theorem frameWrite (v : Valid k e m a) (outside : Outside e s)
    (j : Nat) (hj : j + 8 ≤ 48) (val : Addr) (eq : t.mem = store64Mem s.mem (cell e j) val) :
    Outside e t := by
  intro p ns
  have no : ¬Within (cell e j).toNat 8 p := fun hp => ns (cellIn v j hj p hp)
  have kept := store64Mem_outside s.mem _ val (cellFits v j hj) p no
  rw [addrNat] at kept
  rw [eq,kept,outside p ns]

theorem selfRead (v : Valid k e m a) (mem : Lantern.Reference.Memory)
    (j : Nat) (hj : j + 8 ≤ 48) (val : Addr) :
    read64Mem (store64Mem mem (cell e j) val) (cell e j) = val := by
  have same := read64Mem_store64Mem mem _ val (cellFits v j hj)
  rw [addrNat] at same
  exact same

theorem otherRead (v : Valid k e m a) (mem : Lantern.Reference.Memory)
    (j b : Nat) (hj : j + 8 ≤ 48) (hb : b + 8 ≤ 48)
    (apart : j + 8 ≤ b ∨ b + 8 ≤ j) (val : Addr) :
    read64Mem (store64Mem mem (cell e j) val) (cell e b) = read64Mem mem (cell e b) := by
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v b hb) hi
  have no : ¬Within (cell e j).toNat 8 (cell e b + BitVec.ofNat 64 i) := by
    unfold Within at wh ⊢
    rw [cellNat v b hb] at wh
    rw [cellNat v j hj]
    omega
  have kept := store64Mem_outside mem _ val (cellFits v j hj) _ no
  rw [addrNat] at kept
  exact kept

theorem regKept {r : Reg} (skip : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
    r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 2#5)
    (saved : Saved e s) (eq : ∀ x, x ≠ 0#5 → x ≠ r → t.reg x = s.reg x) : Saved e t := by
  intro i hi ne
  have valid : BitVec.ofNat 5 i ≠ 0#5 ∧ BitVec.ofNat 5 i ≠ r := by
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases skip with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      constructor <;> intro bad <;> have := congrArg BitVec.toNat bad <;>
      simp only [BitVec.toNat_ofNat] at this <;> omega
  rw [eq _ valid.1 valid.2,saved i hi ne]

end Lantern.Proofs.RISCV64.ActivationChurn
