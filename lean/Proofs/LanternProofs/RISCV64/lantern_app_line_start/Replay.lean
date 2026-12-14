import LanternProofs.RISCV64.lantern_app_line_start.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_line_start

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineStart
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr i
def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.cpu.reg 2, if i = 2 then [⟨true, addr a.out, 8⟩] else [], none⟩
def footprint (e : Env) (a : Args) := [0,2,4,6].map (atStep e a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬spec.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    have hw := hs.window.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 := by decide

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have output : s0.reg 10 = addr a.out := h.argRegs 0 (by simp [argsList])
  let sL := cpuPut (cpuAdvance s0 2) 12 30
  have outL : sL.reg 10 = addr a.out := (putOther s0 2 12 10 30 (by decide)).trans output
  have lenL : sL.reg 12 = 30 := putSelf s0 2 12 30 (by decide)
  let post := store64Mem e.cpu.mem (addr a.out) 30
  let s1 := { cpuAdvance sL 2 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 10).toNat % 8 = 0 := by
    have hf := he.outFits
    unfold Fits at hf
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  obtain ⟨mL, rtL, bdL, agL, sysL⟩ := retireLength m0 s0 ag0 bd0
  have stepL := step16 ag0 bd0 code 0 (by decide) (by decide) pc0 (by decide)
    loadLength (by decide) (decodeLength m0 bd0) rtL
  have cpuL : cpuStep s0 loadLength = sL := rfl
  rw [cpuL] at agL
  have pcL : sL.pc = pcAt e 2 := advanceAt (s := s0) (i := 0) pc0 2
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retirePublish mL sL agL bdL (outL.symm ▸ ha.2.2) align
  have step0 := step16 agL bdL code 2 (by decide) (by decide) pcL (by decide)
    publish (by decide) (decodeStore mL bdL) rt0
  have ptr : sL.reg 10 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 2 with mem := store64Mem sL.mem (sL.reg 10 + (0#12).signExtend 64) (sL.reg 12) } = _
    rw [ptr, lenL]
    rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := sL) (i := 2) pcL 2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 4 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 6 := advanceAt (s := s1) (i := 4) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 12) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (putOther s0 2 12 r 30 hr.2)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 6 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obsL : (⟨s0.pc, s0.reg 2, accesses s0 loadLength, none⟩ : Event) = atStep e a 0 := by
    rw [pc0]; rfl
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 2 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, rfl, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 4 := by
    rw [pc1]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 6 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 6] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have walk := toNext (e := e) stepL agL cpuL rfl obsL
    (toNext (e := e) step0 ag1 cpu0 rfl obs0
      (toNext (e := e) step1 ag2 cpu1 rfl obs1 last))
  refine ⟨⟨final, walk, ⟨⟨?_, ?_⟩, sysL.trans (sys0.trans (sys1.trans sys2))⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · rw [length_prefix]
    exact ⟨by decide, u64At_store64Mem _ _ 30 he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.lantern_app_line_start
