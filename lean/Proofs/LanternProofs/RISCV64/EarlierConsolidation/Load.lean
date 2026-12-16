import LanternProofs.RISCV64.EarlierConsolidation.Read

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.EarlierConsolidation

open Lantern.Proofs.RISCV64.BalanceChurn (cpuPut_reg_eq cpuPut_reg_ne cpuStep mkEvent pc_step)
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

open Lantern.Reference.EarlierConsolidation

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}



def loadEv (e : Env) (a : Args) : List Event :=
  [tmpEv e,⟨e.base + BitVec.ofNat 64 (body + 14),frame e,[⟨false,addr (a.config + capOffset .balance),8⟩],none⟩]

theorem readPair (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) (ok : good m a) (ready : Ready e l u0 s0 (body + 12))
    (mem0 : s0.mem = t.mem) (cfg : s0.reg 11#5 = addr a.config) :
    ∃ u s, Segment e u0 s0 u s (loadEv e a) ∧ Ready e l u s (body + 18) ∧
      s.mem = t.mem ∧ (s.reg 5#5).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a ∧ (s.reg 6#5).toNat = cap .balance m a := by
  obtain ⟨u1,s1,p0,⟨b1,a1,pc1,sp1,save1,ld1⟩,mem1,val1,reg1⟩ := reloadTmp h v ready
  have cfg1 := reg1.trans cfg
  have sum : (s1.reg 5#5).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a := by
    have he := read64Mem_eq_u64At t.mem (tmp e) (cellFits v (bias + 16) (by decide))
    unfold tmp at he
    rw [addrNat] at he
    rw [val1,mem0]
    exact he.trans (r.result ok).2
  obtain ⟨hw,ha,hr,value⟩ := cfgRead h v ent r (capOffset .balance) rfl
  have atCfg : s1.reg 11#5 + (BitVec.ofNat 12 (capOffset .balance)).signExtend 64 =
      addr (a.config + capOffset .balance) := by
    rw [cfg1]
    unfold addr
    rw [BitVec.ofNat_add]
    rfl
  obtain ⟨u2,hs1,b2,a2⟩ := step_cap h v (s := s1) (u := u1) ⟨b1,a1,pc1,sp1,save1,ld1⟩ cfg1 hw ha hr
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (iCap) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (iCap) = ⟨e.base + BitVec.ofNat 64 (body + 14),frame e,[⟨false,addr (a.config + capOffset .balance),8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [iCap,_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,atCfg] <;> rfl
  have p1 := Segment.one (e := e) (i := (iCap)) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne (read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (capOffset .balance)).signExtend 64))
  have save2 := regKept (r := 6#5) (by decide) save1 reg2
  have val2 : s2.reg 6#5 = read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (capOffset .balance)).signExtend 64) := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 6#5) (by decide) (read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (capOffset .balance)).signExtend 64))
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body + 18) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,mem2.trans (mem1.trans mem0),?_,?_⟩
  · rw [reg2 _ (by decide) (by decide),sum]
  · rw [val2,atCfg,mem1,mem0]; exact value

end Lantern.Proofs.RISCV64.EarlierConsolidation
