import LanternProofs.RISCV64.GloasConsolidation.Load

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def quota (k : Kind) (m : Lantern.Reference.Memory) (a : Args) :=
  Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance / divisor k m a

def divEv (k : Kind) (e : Env) (_a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (body k + 6),frame e,[],none⟩]

theorem divide (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (_r : Resume e m a t) (ready : Ready k e l u0 s0 (body k + 6))
    (mem0 : s0.mem = t.mem) (_cfg : s0.reg 11#5 = addr a.config)
    (sum : (s0.reg 5#5).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance)
    (div : (s0.reg 6#5).toNat = divisor k m a) :
    ∃ u s, Segment e u0 s0 u s (divEv k e a) ∧ Ready k e l u s (body k + 10) ∧
      s.mem = t.mem ∧ (s.reg 5#5).toNat = amount k m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  have nz : s0.reg 6#5 ≠ 0#64 := by
    intro eq
    have hn : 0 < divisor k m a := ent.positive
    rw [← div,eq] at hn
    exact (by decide : ¬0 < (0#64 : Addr).toNat) hn
  obtain ⟨u1,hs0,b1,a1⟩ := step_div5 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0 nz
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iDiv5 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iDiv5 = ⟨e.base + BitVec.ofNat 64 (body k + 6),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iDiv5) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 4) nz ne ((if s0.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s0.reg 5#5).toNat / (s0.reg 6#5).toNat)))
  have save1 := regKept (r := 5#5) (by decide) save0 reg1
  have val1 : s1.reg 5#5 = (if s0.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s0.reg 5#5).toNat / (s0.reg 6#5).toNat)) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 4) (r := 5#5) (by decide) ((if s0.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s0.reg 5#5).toNat / (s0.reg 6#5).toNat)))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (body k + 10) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 4 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have q : (s1.reg 5#5).toNat = quota k m a := by
    rw [val1,ite_eq_right nz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s0.reg 5#5).isLt),sum,div]
    rfl
  exact ⟨_,_,p0,⟨b1,a1,pc1,sp1,save1,ld1⟩,mem1.trans mem0,q⟩

end Lantern.Proofs.RISCV64.GloasConsolidation
