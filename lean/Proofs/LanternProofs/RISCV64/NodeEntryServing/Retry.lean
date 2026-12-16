import LanternProofs.RISCV64.NodeEntryServing.Test

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def retryTrace (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base+34#64,frame e a,[⟨false,cell e a 0,8⟩],none⟩,
   ⟨e.base+36#64,frame e a,[⟨false,cell e a 8,8⟩],none⟩,
   ⟨e.base+38#64,frame e a,[⟨false,cell e a 16,8⟩],none⟩,
   ⟨e.base+40#64,frame e a,[],none⟩,⟨e.base+44#64,frame e a,[],none⟩,
   ⟨e.base+48#64,frame e a,[],some l.target⟩]

theorem retry (h : Layout e a l) (v : Valid e m a) (c34 : Cursor e a l u s 34)
    (slots : Slots e a s) (stable : Stable e a s) (arg3 : s.reg 13#5 = addr a.out) :
    ∃ u' s', Ready e a l 216 u' s' ∧ Saved e s' ∧ s'.reg 1 = e.base + addr 52 ∧ Slots e a s' ∧
    ∀ {w t xs z f ys}, NodeServing.SailWalk e.canRead u' s' w t xs → Walk e.canRead w t z f ys →
      Walk e.canRead u s z f (retryTrace e a l ++ (xs ++ ys)) := by
  have dim := dims a
  obtain ⟨u36,s36,c36,p34,m36,v36,r36⟩ := putStep (pc:=36) h v c34 (at34 l)
    (retire_6502 (c34.act h v) (by rw [c34.stack];exact cellWin v 0 (by omega))
      (by rw [c34.stack];exact cellAligned v 0 (by omega) (by decide))
      (by rw [c34.stack];exact cellSpan v 0 (by omega)))
    10#5 (read64Mem s.mem (cell e a 0)) [⟨false,cell e a 0,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← c34.stack];rfl) (by unfold cell;rw [← c34.stack];rfl) rfl
  obtain ⟨u38,s38,c38,p36,m38,v38,r38⟩ := putStep (pc:=38) h v c36 (at36 l)
    (retire_65a2 (c36.act h v) (by rw [c36.stack];exact cellWin v 8 (by omega))
      (by rw [c36.stack];exact cellAligned v 8 (by omega) (by decide))
      (by rw [c36.stack];exact cellSpan v 8 (by omega)))
    11#5 (read64Mem s36.mem (cell e a 8)) [⟨false,cell e a 8,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← c36.stack];rfl) (by unfold cell;rw [← c36.stack];rfl) rfl
  obtain ⟨u40,s40,c40,p38,m40,v40,r40⟩ := putStep (pc:=40) h v c38 (at38 l)
    (retire_6642 (c38.act h v) (by rw [c38.stack];exact cellWin v 16 (by omega))
      (by rw [c38.stack];exact cellAligned v 16 (by omega) (by decide))
      (by rw [c38.stack];exact cellSpan v 16 (by omega)))
    12#5 (read64Mem s38.mem (cell e a 16)) [⟨false,cell e a 16,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← c38.stack];rfl) (by unfold cell;rw [← c38.stack];rfl) rfl

  obtain ⟨u44,s44,c44,p40,m44,v44,r44⟩ := putStep (pc:=44) h v c40 (at40 l)
    (retire_0d860613 (c40.act h v)) 12#5 (s40.reg 12#5 + 216#64) [] (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl
  have set44 : s44.reg 12#5 = addr (a.block+216) := by
    rw [v44,v40,m38,m36,slots.entry];exact (BitVec.ofNat_add ..).symm
  have H44 := c44.act h v
  have pc44 := c44.pc
  have sp44 := c44.stack
  have save44 := c44.saved
  obtain ⟨u48,hs44,b48,a48⟩ := execute H44 pc44 (at44 l) (retireUpper H44 l.high)
  obtain ⟨s48,eq44⟩ : ∃ y, y = cpuStep s44 (iAuipc l.high) := ⟨_,rfl⟩
  rw [← eq44] at a48
  have event44 : mkEvent s44 (iAuipc l.high) = ⟨e.base + 44#64,frame e a,[],none⟩ := by
    change Event.mk s44.pc (s44.reg 2#5) [] none = _
    rw [pc44,sp44]
  have p44 := Segment.one (e:=e) (i:=(iAuipc l.high)) (s:=s44) rfl rfl hs44 eq44 a48
  rw [event44] at p44
  have pc48 : s48.pc = e.base + 48#64 := by
    rw [eq44]
    change s44.pc + BitVec.ofNat 64 4 = _
    rw [pc44,BitVec.add_assoc] <;> rfl
  have reg48 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s48.reg g = s44.reg g := by
    intro g nz ne;rw [eq44]
    exact cpuPut_reg_ne (cpuAdvance s44 4) nz ne (s44.pc + (l.high +++ 0#12).signExtend 64)
  have save48 := regKept (r:=1#5) (by decide) save44 reg48
  have val48 : s48.reg 1#5 = s44.pc + (l.high +++ 0#12).signExtend 64 := by
    rw [eq44]
    exact cpuPut_reg_eq (cpuAdvance s44 4) (r:=1#5) (by decide) (s44.pc + (l.high +++ 0#12).signExtend 64)
  have set48 : s48.reg 1#5 = e.base + 44#64 + (l.high.signExtend 64 <<< 12) := by rw [val48,pc44,signExtend_auipc_shift]
  have mem48 : s48.mem = s44.mem := by rw [eq44] <;> rfl

  have sp48 : s48.reg 2#5 = frame e a := by rw [reg48 _ (by decide) (by decide),sp44]
  have H48 := active h v b48 a48 (by unfold Loaded;rw [mem48];exact c44.code)
  have land : s48.reg 1#5 + (l.low-28#12).signExtend 64 = l.target := by rw [set48];exact h.reachable2
  have even : (s48.reg 1#5 + (l.low-28#12).signExtend 64).toNat % 2 = 0 := by rw [land];have := h.aligned;omega
  obtain ⟨u52,hs48,b52,a52⟩ := execute H48 pc48 (at48 l) (retireLower H48 (l.low-28#12) even)
  obtain ⟨s52,eq48⟩ : ∃ y, y = cpuStep s48 (iJalr (l.low-28#12)) := ⟨_,rfl⟩
  rw [← eq48] at a52
  have event48 : mkEvent s48 (iJalr (l.low-28#12)) = ⟨e.base + 48#64,frame e a,[],some l.target⟩ := by
    change Event.mk s48.pc (s48.reg 2#5) [] (some (Sail.BitVec.update (s48.reg 1#5 + (l.low-28#12).signExtend 64) 0 0#1)) = _
    rw [pc48,sp48,sail_update_even _ even,land]
  have reg52 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s52.reg g = s48.reg g := by
    intro g nz ne;rw [eq48]
    exact cpuPut_reg_ne s48 nz ne ((cpuAdvance s48 4).pc)
  have save52 := regKept (r:=1#5) (by decide) save48 reg52
  have val52 : s52.reg 1#5 = (cpuAdvance s48 4).pc := by
    rw [eq48]
    exact cpuPut_reg_eq s48 (r:=1#5) (by decide) ((cpuAdvance s48 4).pc)
  have set52 : s52.reg 1#5 = e.base + 52#64 := by rw [val52];change s48.pc + 4#64 = _;rw [pc48,BitVec.add_assoc] <;> rfl
  have mem52 : s52.mem = s48.mem := by rw [eq48] <;> rfl

  have sp52 : s52.reg 2#5 = frame e a := by rw [reg52 _ (by decide) (by decide),sp48]
  have mem : s52.mem = s.mem := by rw [mem52,mem48,m44,m40,m38,m36]
  refine ⟨u52,s52,⟨b52,a52,?_,sp52,?_,?_,?_,?_,?_,?_⟩,save52,set52,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eq48];change Sail.BitVec.update (s48.reg 1#5 + (l.low-28#12).signExtend 64) 0 0#1 = _;rw [sail_update_even _ even,land]
  · rw [set52];have := (placed h v).2.1;bv_omega
  · rw [reg52 _ (by decide) (by decide),reg48 _ (by decide) (by decide),r44 _ (by decide) (by decide),r40 _ (by decide) (by decide),r38 _ (by decide) (by decide),v36,slots.table]
  · rw [reg52 _ (by decide) (by decide),reg48 _ (by decide) (by decide),r44 _ (by decide) (by decide),r40 _ (by decide) (by decide),v38,m36,slots.layout]
  · rw [reg52 _ (by decide) (by decide),reg48 _ (by decide) (by decide),set44]
  · rw [reg52 _ (by decide) (by decide),reg48 _ (by decide) (by decide),r44 _ (by decide) (by decide),r40 _ (by decide) (by decide),r38 _ (by decide) (by decide),r36 _ (by decide) (by decide),arg3]
  · rw [mem];exact stable
  · rw [mem];exact slots.table
  · rw [mem];exact slots.layout
  · rw [mem];exact slots.entry
  · rw [mem];exact slots.out
  · rw [mem];exact slots.caller
  · intro w t xs z f ys call tail
    have go : Walk e.canRead u48 s48 z f (mkEvent s48 (iJalr (l.low-28#12)) :: xs ++ ys) :=
      .call rfl hs48 eq48 a52 call tail
    rw [event48] at go
    exact (p34.join (p36.join (p38.join (p40.join p44)))) go

end Lantern.Proofs.RISCV64.NodeEntryServing
