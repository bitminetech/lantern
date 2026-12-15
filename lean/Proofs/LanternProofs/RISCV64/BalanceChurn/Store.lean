import LanternProofs.RISCV64.BalanceChurn.Round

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


def lastEv (e : Env) (k : Kind) : List Event := if k = .exit then [destEv k e] else []

theorem lateDest (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u0 s0 (body k + 36))
    (d0 : Dest k a s0) (ro : read64Mem s0.mem (cell e 8) = addr a.out) :
    ∃ u s, Segment e u0 s0 u s (lastEv e k) ∧ Ready k e l u s 62 ∧
      s.mem = s0.mem ∧ s.reg 13#5 = addr a.out ∧ s.reg 5#5 = s0.reg 5#5 := by
  cases k with
  | balance => exact ⟨u0,s0,by intro _ _ _ tail; exact tail,ready,rfl,d0 rfl,rfl⟩
  | exit =>
    obtain ⟨u,s,p,ready',mem,out,_,amt⟩ := reloadDest h v ready ro
    exact ⟨u,s,p,ready',mem,out,amt⟩

def storeEv (e : Env) (a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (62),frame e,[⟨true,addr a.out,8⟩],none⟩,⟨e.base + BitVec.ofNat 64 (66),frame e,[],none⟩]

set_option linter.constructorNameAsVariable false in
structure Post (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  caller : read64Mem s.mem (cell e 32) = e.cpu.reg 1#5
  outside : ∀ p, ¬Within a.out 8 p → ¬stack e p → s.mem p = m p
  result : result k m a (s.reg 10#5).toNat s.mem

theorem storeResult (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) (r : Resume e m a t)
    (ok : good m a) (ready : Ready k e l u0 s0 62) (mem0 : s0.mem = t.mem)
    (dest : s0.reg 13#5 = addr a.out) (amt : (s0.reg 5#5).toNat = rounded k m a) :
    ∃ u s, Segment e u0 s0 u s (storeEv e a) ∧ Ready k e l u s 68 ∧ Post k e m a s := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨_,_,_,_,_,_,al8,fit,_⟩ := ent.balance
  have winOut : RAMWindow (s0.reg 13#5) 8 := by
    rw [dest]
    apply ramWindow_of_canRead8 e.canRead h.ram fit
    intro j hj
    refine (v.writePerm _ ?_).1
    change Within a.out 8 _
    unfold Within addr
    unfold Fits at fit
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have align : (s0.reg 13#5).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [dest,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact al8
  obtain ⟨u1,hs0,b1,a1⟩ := step_sd u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0 winOut align
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iSd := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iSd = ⟨e.base + BitVec.ofNat 64 (62),frame e,[⟨true,addr a.out,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,dest] <;> rfl
  have p0 := Segment.one (e := e) (i := iSd) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, s1.reg x = s0.reg x := by intro x; rw [eq0]; rfl
  have save1 : Saved e s1 := by intro x hx nx; rw [reg1]; exact save0 x hx nx
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1,sp0]
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (66) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 4 = _
    rw [pc0,pc_step] <;> rfl
  have mem1 : s1.mem = store64Mem t.mem (addr a.out) (s0.reg 5#5) := by
    rw [eq0,← dest,← mem0]; rfl
  have kept (p : Addr) (np : ¬Within a.out 8 p) : s1.mem p = t.mem p := by
    rw [mem1]; exact store64Mem_outside _ _ _ fit _ np
  have ld1 : Loaded k e l s1 := by
    apply reloadText h v
    intro p hp
    rw [kept p (fun hout => v.dataApart _ hout hp)]
    exact r.outside p (fun st => (v.stackApart p st).1 hp)
  obtain ⟨u2,hs1,b2,a2⟩ := step_cli10_0 u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iCli10_0 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iCli10_0 = ⟨e.base + BitVec.ofNat 64 (66),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iCli10_0) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 10#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (0#64)
  have save2 := regKept (r := 10#5) (by decide) save1 reg2
  have val2 : s2.reg 10#5 = 0#64 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 10#5) (by decide) (0#64)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (68) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,?_,?_,?_⟩
  · rw [mem2,← r.caller]
    apply read64Mem_congr
    intro i hi
    exact kept _ (v.stackApart _ (cellIn v 32 (by decide) _ (byteIn (cellWin v 32 (by decide)) hi))).2.2
  · intro p np ns
    rw [mem2,kept p np,r.outside p ns,v.memory]
  · rw [mem2,mem1,val2]
    unfold good at ok
    change result k m a Status.OK _
    with_reducible refine Lantern.Reference.BalanceCall.finish (code := Status.OK) (f := store64Mem t.mem (addr a.out) (s0.reg 5#5)) (Eq.symm ok) ent ?_ ?_
    · exact fun no => (no rfl).elim
    intro _
    exact ⟨amt ▸ (s0.reg 5#5).isLt,(u64At_store64Mem _ _ _ fit).trans amt⟩

end Lantern.Proofs.RISCV64.BalanceChurn
