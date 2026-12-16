import LanternProofs.RISCV64.ProposerReward.Fetch

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

abbrev cell (e : Env) (a : Args) (j : Nat) := frame e a + BitVec.ofNat 64 j

theorem frameNat (v : Valid e m a) : (frame e a).toNat = (sp e).toNat - own a := by
  have dim := dims a
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  have := (sp e).isLt
  unfold frame
  rw [BitVec.toNat_sub,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64)]
  omega

theorem cellNat (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) :
    (cell e a j).toNat = (sp e).toNat - own a + j := by
  have dim := dims a
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  unfold cell
  rw [BitVec.toNat_add,frameNat v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem cellWin (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) : RAMWindow (cell e a j) 8 := by
  have dim := dims a
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  have dim := dims a
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  unfold RAMWindow
  rw [cellNat v j hj]
  constructor <;> omega

theorem cellFits (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) : Fits (cell e a j).toNat 8 :=
  (cellWin v j hj).noWrap

theorem cellAligned (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) (ha : j % 8 = 0) :
    (cell e a j).toNat % 8 = 0 := by
  rw [cellNat v j hj]
  have dim := dims a
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  have al : (sp e).toNat % 16 = 0 := v.spAligned
  omega

theorem cellIn (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a)
    (p : Addr) (hp : Within (cell e a j).toNat 8 p) : stack e p := by
  unfold Within at hp
  rw [cellNat v j hj] at hp
  have dim := dims a
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  unfold stack
  rw [v.stackBound]
  change (sp e).toNat - depth a ≤ p.toNat ∧ p.toNat < (sp e).toNat
  omega

theorem cellSpan (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) :
    canReadSpan e.canRead (cell e a j) 8 = true :=
  canReadSpan_of fun _ hi => (v.stackPerm _ (cellIn v j hj _ (byteIn (cellWin v j hj) hi))).1

theorem substack (v : Valid e m a) (sp' : s.reg 2#5 = frame e a)
    (l : Site) (u : SailMachine) (p : Addr) (hp : stack (child e l u s) p) :
    stack e p ∧ p.toNat < (frame e a).toNat := by
  change (s.reg 2#5).toNat - 192 ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat at hp
  rw [sp'] at hp
  have dim := dims a
  refine ⟨?_,hp.2⟩
  rw [frameNat v] at hp
  unfold stack
  rw [v.stackBound]
  change (sp e).toNat - depth a ≤ p.toNat ∧ p.toNat < (sp e).toNat
  omega

theorem slot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Room a (tmp e a) := by
  have ft := cellFits v 8 (by have := dims a;omega)
  rcases ent.base.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toArgs ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toArgs) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    omega
  refine ⟨⟨cellAligned v 8 (by have := dims a;omega) (by decide),ft,?_,?_⟩,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (cellIn v 8 (by have := dims a;omega) p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (cellIn v 8 (by have := dims a;omega) p t))

  · exact apart_of_not_both_within ft ent.base.fits (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (cellIn v 8 (by unfold own;decide) p t))

theorem addrNat (p : Addr) : addr p.toNat = p := by
  simp only [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def Outside (e : Env) (s : CPU) := ∀ p, ¬stack e p → s.mem p = e.cpu.mem p

theorem textOf (h : Layout e a l) (v : Valid e m a) (outside : Outside e s) : Loaded e l s :=
  reloadText h v fun p ip => outside p (fun st => (v.stackApart p st).1 ip)

theorem frameWrite (v : Valid e m a) (outside : Outside e s)
    (j : Nat) (hj : j + 8 ≤ own a) (val : Addr) (eq : t.mem = store64Mem s.mem (cell e a j) val) :
    Outside e t := by
  intro p ns
  have no : ¬Within (cell e a j).toNat 8 p := fun hp => ns (cellIn v j hj p hp)
  have kept := store64Mem_outside s.mem _ val (cellFits v j hj) p no
  rw [addrNat] at kept
  rw [eq,kept,outside p ns]

theorem selfRead (v : Valid e m a) (mem : Lantern.Reference.Memory)
    (j : Nat) (hj : j + 8 ≤ own a) (val : Addr) :
    read64Mem (store64Mem mem (cell e a j) val) (cell e a j) = val := by
  have same := read64Mem_store64Mem mem _ val (cellFits v j hj)
  rw [addrNat] at same
  exact same

theorem otherRead (v : Valid e m a) (mem : Lantern.Reference.Memory)
    (j b : Nat) (hj : j + 8 ≤ own a) (hb : b + 8 ≤ own a)
    (apart : j + 8 ≤ b ∨ b + 8 ≤ j) (val : Addr) :
    read64Mem (store64Mem mem (cell e a j) val) (cell e a b) = read64Mem mem (cell e a b) := by
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v b hb) hi
  have no : ¬Within (cell e a j).toNat 8 (cell e a b + BitVec.ofNat 64 i) := by
    unfold Within at wh ⊢
    rw [cellNat v b hb] at wh
    rw [cellNat v j hj]
    omega
  have kept := store64Mem_outside mem _ val (cellFits v j hj) _ no
  rw [addrNat] at kept
  exact kept

theorem regKept {r : Reg} (skip : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
    r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (saved : Saved e s) (eq : ∀ x, x ≠ 0#5 → x ≠ r → t.reg x = s.reg x) : Saved e t := by
  intro i hi ne
  have valid : BitVec.ofNat 5 i ≠ 0#5 ∧ BitVec.ofNat 5 i ≠ r := by
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases skip with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      constructor <;> intro bad <;> have := congrArg BitVec.toNat bad <;>
      simp only [BitVec.toNat_ofNat] at this <;> omega
  rw [eq _ valid.1 valid.2,saved i hi ne]

end Lantern.Proofs.RISCV64.ProposerReward
