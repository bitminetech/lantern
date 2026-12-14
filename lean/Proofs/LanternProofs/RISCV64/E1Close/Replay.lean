import LanternProofs.RISCV64.E1Close.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.E1Close

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Close
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 5200000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses alu retireAdd)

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
    if i = 0 then [⟨false, addr a.view, 8⟩] else
    if i = 12 then [⟨true, addr a.out, 8⟩] else
    if i = 16 then [⟨true, addr (a.out+8), 8⟩] else [], none⟩

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,22].map (atStep e a)


structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ 8) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.view + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.view + off), 8⟩] := by
  intro imm i dest
  have choices : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 := by
    change off + 8 ≤ 8 at ok
    omega
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases choices with rfl|rfl|rfl|rfl <;> rfl
  have ptr : s.reg 10 + imm.signExtend 64 = addr (a.view + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (a.view + off) 8 := by
    have hf := he.viewFit
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact ha.2.2.1.offset ok
  have hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.view + off < 2^64)]
    have := he.viewAligned
    omega
  have hr : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (addr_within_sub he.viewFit ok hj))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 10 rd imm win hal hr
  have val : read64Mem s.mem (s.reg 10 + imm.signExtend 64) = addr (u64At m (a.view + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  let val := addr (room m a)
  have input0 : s0.reg 10 = addr a.view := by
    simp (config := {decide := true}) only [putOther, input]
  let sA := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.view + 0)))
  obtain ⟨mA,rtA,bdA,agA,sysA,cpuA,accessA⟩ :=
    loadField ha he (s := s0) ag0 bd0 input0 mem0 5 0 (by decide) (by decide)
  change StateAgrees e.canRead mA sA at agA
  change cpuStep s0 (readAt 5 0) = sA at cpuA
  change accesses s0 (readAt 5 0) = _ at accessA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (readAt 5 0)
    (by decide) (decode0 m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have stackA : sA.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans rfl
  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (readAt 5 0), none⟩ : Event) = atStep e a 0 := by
    rw [pc0, accessA]; rfl
  let sB := cpuPut (cpuAdvance sA 4) 5 val
  obtain ⟨mB,rtB,bdB,agB,sysB⟩ := retireAddi mA sA agA bdA 5 5 (-24)
  have cpuB : cpuStep sA (addi 5 5 (-24)) = sB := by
    change cpuPut (cpuAdvance sA 4) 5 (sA.reg 5 + (-24#64)) = _
    rw [show sA.reg 5 = addr (u64At m a.view) from putSelf _ _ _ _ (by decide), lengthEq he]
  change StateAgrees e.canRead mB (cpuStep sA (addi 5 5 (-24))) at agB
  rw [cpuB] at agB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (addi 5 5 (-24))
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  have stackB : sB.reg 2 = e.cpu.reg 2 := (putOther sA 4 5 2 _ (by decide)).trans stackA
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (addi 5 5 (-24)), none⟩ : Event) = atStep e a 4 := by
    rw [pcA,stackA]; rfl
  let sC := cpuPut (cpuAdvance sB 4) 6 24
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireAddi mB sB agB bdB 6 0 24
  have cpuC : cpuStep sB (addi 6 0 24) = sC := rfl
  change StateAgrees e.canRead mC (cpuStep sB (addi 6 0 24)) at agC
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB (addi 6 0 24)
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (addi 6 0 24), none⟩ : Event) = atStep e a 8 := by
    rw [pcB,stackB]; rfl
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sC.reg r = e.cpu.reg r := by
    simp only [sC,sB,sA,s0,putOther _ _ _ _ _ hr.2.1,putOther _ _ _ _ _ hr.2.2.1]
  have spL := keep 2 (by decide)
  have outC := (keep 11 (by decide)).trans output
  let mid := store64Mem e.cpu.mem (addr a.out) 24
  let sL := { cpuAdvance sC 4 with mem := mid }
  let post := store64Mem mid (addr (a.out+8)) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have first (q) (hq : ¬spec.writable m a q) : mid q = e.cpu.mem q :=
    store64Mem_outside e.cpu.mem a.out 24 he.first _ (fun hq' => hq (left (a := a) hq'))
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    (store64Mem_outside mid (a.out+8) val he.second _ (fun hq' => hq (right (a := a) hq'))).trans (first q hq)
  have placed := keepCode ha code first
  have updated := keepCode ha code frame
  have ptrC : sC.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outC
  have winC : RAMWindow (sC.reg 11 + (0#12).signExtend 64) 8 := by
    rw [outC]
    exact ha.2.2.2.offset (k := 0) (by decide)
  have alignC : (sC.reg 11 + (0#12).signExtend 64).toNat % 8 = 0 := by
    rw [ptrC, BitVec.toNat_ofNat,Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := NodeForkLimit.retire_store_8 mC sC agC bdC 4 6 11 0 winC alignC
  have stepL := step32 agC bdC code 12 (by decide) (by decide) pcC (publish 6 0)
    (by decide) (decode12 mC bdC) rtL
  have cpuL : cpuStep sC (publish 6 0) = sL := by
    change {cpuAdvance sC 4 with mem := store64Mem sC.mem (sC.reg 11 + (0#12).signExtend 64) (sC.reg 6)} = _
    rw [ptrC,show sC.reg 6 = 24 from putSelf _ _ _ _ (by decide)]
    <;> rfl
  change StateAgrees e.canRead mL (cpuStep sC (publish 6 0)) at agL
  rw [cpuL] at agL
  have pcL : sL.pc = pcAt e 16 := advanceAt (s := sC) (i := 12) pcC 4
  have obsL : (⟨sC.pc, sC.reg 2, accesses sC (publish 6 0), none⟩ : Event) = atStep e a 12 :=
    Event.mk.injEq .. |>.mpr ⟨pcC, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptrC, rfl⟩
  have outL : sL.reg 11 = addr a.out := outC
  have lenL : sL.reg 5 = val := by
    change sC.reg 5 = val
    exact (putOther sB 4 6 5 24 (by decide)).trans (putSelf sA 4 5 val (by decide))
  have ptr : sL.reg 11 + (8#12).signExtend 64 = addr (a.out+8) := by
    rw [outL]; exact (BitVec.ofNat_add a.out 8 : addr (a.out+8) = addr a.out + addr 8).symm
  have win : RAMWindow (sL.reg 11 + (8#12).signExtend 64) 8 := by
    rw [outL]
    exact ha.2.2.2.offset (k := 8) (by decide)
  have align : (sL.reg 11 + (8#12).signExtend 64).toNat % 8 = 0 := by
    have fits := he.second
    unfold Fits at fits
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+8 < 2^64)]
    exact he.lengthAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := NodeForkLimit.retire_store_8 mL sL agL bdL 4 5 11 8 win align
  have step0 := step32 (s := sL) agL bdL placed 16 (by decide) (by decide) pcL
    (publish 5 8) (by decide) (decode16 mL bdL) rt0
  have cpu0 : cpuStep sL (publish 5 8) = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem mid (sL.reg 11 + (8#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, lenL]
    <;> rfl
  change StateAgrees e.canRead m1 (cpuStep sL (publish 5 8)) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 20 := advanceAt (s := sL) (i := 16) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 (s := s1) ag1 bd1 updated 20 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 22 := advanceAt (s := s1) (i := 20) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans
      ((show s1.reg r = sL.reg r from rfl).trans (keep r hr))
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 (s := s2) ag2 bd2 updated 22 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL (publish 5 8), none⟩ : Event) = atStep e a 16 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 20 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 22 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 22] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have walk := toNext (e := e) stepA agA cpuA rfl obsA
    (toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC
    (toNext (e := e) stepL agL cpuL rfl obsL tail)))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysL.trans (sys0.trans (sys1.trans sys2)))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · rw [ref_eq]
    change HoldsU64 post a.out 24
    exact retained (a := a) (before := mid) (after := post) (v := 24) he.first
      ⟨by change 24 < 2^64; decide,u64At_store64Mem e.cpu.mem a.out 24 he.first⟩
      (store64Mem_outside mid (a.out+8) val he.second)
  · rw [ref_eq]
    change HoldsU64 post (a.out+8) (room m a)
    have hv : val.toNat = room m a := by
      rw [show val = addr (room m a) from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lengthBound m a)]
    rw [← hv]
    exact ⟨val.isLt,u64At_store64Mem mid (a.out+8) val he.second⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.E1Close
