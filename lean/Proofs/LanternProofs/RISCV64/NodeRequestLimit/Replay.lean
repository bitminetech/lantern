import LanternProofs.RISCV64.NodeRequestLimit.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeRequestLimit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeRequestLimit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_initialize_beacon_state_from_eth1_size (cMove retireCMove)

variable (k : Kind)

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
  ⟨pcAt e i, e.cpu.reg 2,
    if i = 0 then [⟨false, addr a.view, 8⟩] else if i = 22 then [⟨true, addr a.out, 8⟩] else [], none⟩

def capped (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  addr (limit k) ≤ (addr (u64At m a.view) - 88) >>> (3 : Nat)

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (capped k m a) := by
  unfold capped
  infer_instance

def tailEvents (e : Env) (a : Args) := [22,24,26].map (atStep e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16].map (atStep e a) ++
    (if capped k m a then [] else [atStep e a 20]) ++ tailEvents e a

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint k e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec k).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec k).writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed k e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬(spec k).writable m a p → mem p = e.cpu.mem p) : Placed k e.canRead e.base mem := by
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 := by decide

private theorem choose {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (code : Placed k e.canRead e.base s.mem) (pc : s.pc = pcAt e 16) (sp : s.reg 2 = e.cpu.reg 2)
    (cap : s.reg 10 = addr (limit k))
    (slots : s.reg 5 = (addr (u64At m a.view) - 88) >>> (3 : Nat)) :
    ∃ v t, ScalarBoard v ∧ StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧
      t.pc = pcAt e 22 ∧ t.mem = s.mem ∧ (∀ r, r ≠ 10 → t.reg r = s.reg r) ∧
      t.reg 10 = (if capped k m a then addr (limit k) else (addr (u64At m a.view) - 88) >>> (3 : Nat)) ∧
      ∀ mf sf, SailWalk e.canRead v t mf sf (tailEvents e a) →
        SailWalk e.canRead u s mf sf (atStep e a 16 ::
          ((if capped k m a then [] else [atStep e a 20]) ++ tailEvents e a)) := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, pcAt, pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bdv,agv,sys⟩ := retireBgeu u s ag bd 5 10 6 (by decide) even
  have step := step32 ag bd code 16 (by decide) (by decide) pc (br 5 10 6 .BGEU)
    (by cases k <;> decide) (decode16 k u bd) rt
  have obs : (⟨s.pc, s.reg 2, accesses s (br 5 10 6 .BGEU), none⟩ : Event) = atStep e a 16 := by
    rw [pc, sp]; rfl
  have cpu : cpuStep s (br 5 10 6 .BGEU) =
      if capped k m a then cpuAdvance s 6 else cpuAdvance s 4 := by
    change (if (s.reg 10).toNat ≤ (s.reg 5).toNat then cpuAdvance s 6 else cpuAdvance s 4) = _
    rw [cap, slots]
    rfl
  by_cases hc : capped k m a
  · rw [ite_eq_left hc] at cpu
    rw [cpu] at agv
    refine ⟨v, cpuAdvance s 6, bdv, agv, sys, advanceAt (i := 16) pc 6, rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · rw [ite_eq_left hc]; exact cap
    · intro mf sf rest
      rw [ite_eq_left hc]
      exact toNext (e := e) step agv cpu rfl obs rest
  · rw [ite_eq_right hc] at cpu
    rw [cpu] at agv
    let q := cpuAdvance s 4
    have pcq : q.pc = pcAt e 20 := advanceAt (i := 16) pc 4
    obtain ⟨w,rtq,bdw,agw,sysq⟩ := retireCMove v q agv bdv 10 5
    have stepq := step16 agv bdv code 20 (by decide) (by decide) pcq (by decide)
      (cMove 10 5) (by cases k <;> decide) (decode20 k v bdv) rtq
    let t := cpuPut (cpuAdvance q 2) 10 (q.reg 5)
    have cpuq : cpuStep q (cMove 10 5) = t := rfl
    change StateAgrees e.canRead w t at agw
    have obsq : (⟨q.pc, q.reg 2, accesses q (cMove 10 5), none⟩ : Event) = atStep e a 20 := by
      rw [pcq, show q.reg 2 = e.cpu.reg 2 from sp]; rfl
    refine ⟨w, t, bdw, agw, sys.trans sysq, advanceAt (s := q) (i := 20) pcq 2, rfl,
      fun r hr => putOther q 2 10 r _ hr, ?_, ?_⟩
    · rw [ite_eq_right hc]
      exact (putSelf q 2 10 (q.reg 5) (by decide)).trans slots
    · intro mf sf rest
      rw [ite_eq_right hc]
      exact toNext (e := e) step agv cpu rfl obs (toNext (e := e) stepq agw cpuq rfl obsq rest)

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted k e m a) (he : Entry m a) : Nonempty (Replay k e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed k e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  have src : s0.reg 10 + (0#12).signExtend 64 = addr a.view := (BitVec.add_zero _).trans input
  have hal : (addr a.view).toNat % 8 = 0 := by
    have hf := he.viewFit
    unfold Fits viewBytes at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.view < 2^64)]
    exact he.viewAligned
  have hr : canReadSpan e.canRead (addr a.view) 8 = true :=
    bytePermissions (fun _ hj => h.readPerm _ (by
      exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 8) hj))
  let stride := addr (u64At m a.view)
  let cap := addr (limit k)
  let slots := (stride - 88) >>> (3 : Nat)
  let val := if capped k m a then cap else slots
  let sA := cpuPut (cpuAdvance s0 4) 5 stride
  let sB := cpuPut (cpuAdvance sA 4) 10 cap
  let sC := cpuPut (cpuAdvance sB 4) 5 (stride - 88)
  let sD := cpuPut (cpuAdvance sC 4) 5 slots
  obtain ⟨mA,rtA,bdA,agA,sysA⟩ := retireLoad m0 s0 ag0 bd0 0 (src.symm ▸ ha.2.2.1)
    (src.symm ▸ hal) (src.symm ▸ hr)
  have cpuA : cpuStep s0 (loadRoom 0) = sA := by
    change cpuPut (cpuAdvance s0 4) 5 (read64Mem s0.mem (s0.reg 10 + (0#12).signExtend 64)) = _
    rw [src, show s0.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ he.viewFit]
  change StateAgrees e.canRead mA (cpuStep s0 (loadRoom 0)) at agA
  rw [cpuA] at agA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (loadRoom 0)
    (by cases k <;> decide) (decode0 k m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  obtain ⟨mB,rtB,bdB,agB,sysB⟩ := retireCap k mA sA agA bdA
  have cpuB : cpuStep sA (capIns k) = sB := capStep k sA
  change StateAgrees e.canRead mB (cpuStep sA (capIns k)) at agB
  rw [cpuB] at agB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (capIns k)
    (by cases k <;> decide) (decode4 k mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireAddi mB sB agB bdB 5 5 0xfa8
  have cpuC : cpuStep sB (addi 5 5 0xfa8) = sC := by
    have sB5 : sB.reg 5 = stride :=
      (putOther sA 4 10 5 cap (by decide)).trans (putSelf s0 4 5 stride (by decide))
    change cpuPut (cpuAdvance sB 4) 5 (sB.reg 5 + (0xfa8#12).signExtend 64) = _
    rw [sB5, show stride + (0xfa8#12).signExtend 64 = stride - 88 by
      rw [show (0xfa8#12).signExtend 64 = -(88#64) by decide, BitVec.sub_eq_add_neg]; rfl]
  change StateAgrees e.canRead mC (cpuStep sB (addi 5 5 0xfa8)) at agC
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB (addi 5 5 0xfa8)
    (by cases k <;> decide) (decode8 k mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  obtain ⟨mD,rtD,bdD,agD,sysD⟩ := retireSrl mC sC agC bdC 5 5 3
  have cpuD : cpuStep sC (shift 5 5 3 .SRLI) = sD := by
    change cpuPut (cpuAdvance sC 4) 5 (sC.reg 5 >>> (3 : Nat)) = _
    rw [show sC.reg 5 = stride - 88 from putSelf sB 4 5 _ (by decide)]
  change StateAgrees e.canRead mD (cpuStep sC (shift 5 5 3 .SRLI)) at agD
  rw [cpuD] at agD
  have stepD := step32 agC bdC code 12 (by decide) (by decide) pcC (shift 5 5 3 .SRLI)
    (by cases k <;> decide) (decode12 k mC bdC) rtD
  have pcD : sD.pc = pcAt e 16 := advanceAt (s := sC) (i := 12) pcC 4
  have savedD (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5) : sD.reg r = e.cpu.reg r := by
    simp only [sD, sC, sB, sA, putOther _ _ _ _ _ hr.1, putOther _ _ _ _ _ hr.2, s0]
  have capD : sD.reg 10 = cap := by
    simp (config := {decide := true}) only [sD, sC, sB, putOther, putSelf]
  have slotsD : sD.reg 5 = slots := putSelf sC 4 5 _ (by decide)
  obtain ⟨mL,sL,bdL,agL,sysL,pcL,memL,savedL,lenL,branch⟩ :=
    choose k (e := e) (a := a) (m := m) agD bdD code pcD (savedD 2 (by decide)) capD slotsD
  change sL.reg 10 = val at lenL
  have outL : sL.reg 11 = addr a.out :=
    (savedL 11 (by decide)).trans ((savedD 11 (by decide)).trans output)
  have spL : sL.reg 2 = e.cpu.reg 2 := (savedL 2 (by decide)).trans (savedD 2 (by decide))
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 2 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬(spec k).writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode k ha code frame
  have align : (sL.reg 11).toNat % 8 = 0 := by
    have hf := he.outFits
    unfold Fits at hf
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retirePublish mL sL agL bdL (outL.symm ▸ ha.2.2.2) align
  have step0 := step16 agL bdL (show Placed k e.canRead e.base sL.mem by rw [memL]; exact code) 22 (by decide) (by decide) pcL (by decide)
    publish (by cases k <;> decide) (decode22 k mL bdL) rt0
  have ptr : sL.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 2 with mem := store64Mem sL.mem (sL.reg 11 + (0#12).signExtend 64) (sL.reg 10) } = _
    rw [ptr, lenL, memL]
    rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 24 := advanceAt (s := sL) (i := 22) pcL 2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 24 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases k <;> decide) (decodeStatus k m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 26 := advanceAt (s := s1) (i := 24) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans ((savedL r hr.1).trans (savedD r hr))
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 26 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases k <;> decide) (decodeRet k m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (loadRoom 0), none⟩ : Event) = atStep e a 0 :=
    Event.mk.injEq .. |>.mpr ⟨pc0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) src, rfl⟩
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (capIns k), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, show sA.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sC, sB, sA, s0, putOther]]
    cases k <;> rfl
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (addi 5 5 0xfa8), none⟩ : Event) = atStep e a 8 := by
    rw [pcB, show sB.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sC, sB, sA, s0, putOther]]
    rfl
  have obsD : (⟨sC.pc, sC.reg 2, accesses sC (shift 5 5 3 .SRLI), none⟩ : Event) = atStep e a 12 := by
    rw [pcC, show sC.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sC, sB, sA, s0, putOther]]
    rfl
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 22 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 24 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 26 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 26] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have walk := toNext (e := e) stepA agA cpuA rfl obsA
    (toNext (e := e) stepB agB cpuB (by cases k <;> rfl) obsB
      (toNext (e := e) stepC agC cpuC rfl obsC
        (toNext (e := e) stepD agD cpuD rfl obsD (branch _ _ tail))))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint k e m a) := by
    unfold footprint
    rw [List.append_assoc]
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysL.trans (sys0.trans (sys1.trans sys2))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, (result_iff k he).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hs : stride.toNat = u64At m a.view := Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.view)
    have hv : val.toNat = room k (u64At m a.view) :=
      (room_bv k stride (by rw [hs]; exact he.header)).trans (congrArg (room k) hs)
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.NodeRequestLimit
