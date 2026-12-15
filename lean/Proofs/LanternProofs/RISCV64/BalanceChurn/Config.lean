import LanternProofs.RISCV64.BalanceChurn.Test

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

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

open Lantern.Reference.BalanceChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def cfgEv (e : Env) (k : Kind) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (22),frame e,[⟨false,cell e 0,8⟩],none⟩] ++ if k = .balance then [destEv k e] else []

def Dest (k : Kind) (a : Args) (s : CPU) := k = .balance → s.reg 13#5 = addr a.out

theorem takeConfig (h : Layout k e a l) (v : Valid k e m a)
    (ready : Ready k e l u0 s0 22) (r : Resume e m a s0) :
    ∃ u s, Segment e u0 s0 u s (cfgEv e k) ∧
      Ready k e l u s (body k) ∧ s.mem = s0.mem ∧
      s.reg 11#5 = addr a.config ∧ Dest k a s := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp0_11 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
    (by rw [sp0]; simpa [cell] using cellWin v 0 (by decide))
    (by rw [sp0]; simpa [cell] using cellAligned v 0 (by decide) (by decide))
    (by rw [sp0]; simpa [cell] using cellSpan v 0 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp0_11 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp0_11 = ⟨e.base + BitVec.ofNat 64 (22),frame e,[⟨false,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp0] <;> rfl
  have p0 := Segment.one (e := e) (i := iLdsp0_11) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (read64Mem s0.mem (s0.reg 2#5 + 0#64))
  have save1 := regKept (r := 11#5) (by decide) save0 reg1
  have val1 : s1.reg 11#5 = read64Mem s0.mem (s0.reg 2#5 + 0#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 11#5) (by decide) (read64Mem s0.mem (s0.reg 2#5 + 0#64))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (24) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  rw [sp0] at val1
  have cfg := val1.trans r.cfg
  have fresh : Ready k e l u1 s1 24 := ⟨b1,a1,pc1,sp1,save1,ld1⟩
  cases k with
  | balance =>
    obtain ⟨u,s,p,ready',mem,out,c,_⟩ := reloadDest h v fresh (by rw [mem1]; exact r.out)
    exact ⟨_,_,p0.join p,ready',mem.trans mem1,c.trans cfg,fun _ => out⟩
  | exit => exact ⟨_,_,p0,fresh,mem1,cfg,by intro h; cases h⟩

end Lantern.Proofs.RISCV64.BalanceChurn
