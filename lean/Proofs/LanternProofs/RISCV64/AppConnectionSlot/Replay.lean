import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppConnectionSlot.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppConnectionSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppConnectionSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll multiply mulOp retireMultiply)
open lantern_store_size (cpuStep accesses SailWalk retireBne retireBltu retireAdd alu)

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
theorem retireWrite (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (hal : (s.reg 12).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 12 + (0#12).signExtend 64 = s.reg 12 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 5 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬contract.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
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
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl <;> rfl
  have ptr : s.reg base + imm.signExtend 64 = addr (p + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (read _ (addr_within_sub hf ok hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At m (p + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr


private structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  mem : s.mem = e.cpu.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def finishLog (e : Env) (a : Args) (i : Nat) :=
  [⟨pcAt e i,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+4),quiet e (i+6)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = Status.OK ∧
    HoldsU64 f.cpu.mem a.out n ∧ (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)


private theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 72 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 72) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 72 (by decide) (by decide) pcL
    publish (by decide) (decode72 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 76 := advanceAt (s := sL) (i := 72) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 76 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode76 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 78 := advanceAt (s := s1) (i := 76) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 78 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode78 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 72,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 76 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 78 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 78] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  refine ⟨final,tail,⟨?_,?_⟩,sys0.trans (sys1.trans sys2),?_,?_,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)


private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 24 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 24) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 24 (by decide) (by decide) pcL
    publish (by decide) (decode24 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 28 := advanceAt (s := sL) (i := 24) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 28 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode28 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 30 := advanceAt (s := s1) (i := 28) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 30 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode30 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 24,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 28 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 30 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 30] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  refine ⟨final,tail,⟨?_,?_⟩,sys0.trans (sys1.trans sys2),?_,?_,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private theorem missLoad {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (u : SailMachine) (s : CPU) (init : Ready e 20 u s) :
    Runs e m a u s missing (quiet e 20 :: finishLog e a 24) := by
  have h := ha.2.1
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have inputCode : Placed e.canRead e.base s.mem := by rw [init.mem]; exact code
  let val : Addr := s.reg 0 + (-1#12).signExtend 64
  let sL := cpuPut (cpuAdvance s 4) 5 val
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireAddi u s init.agree init.board 5 0 (-1)
  have cpuL : cpuStep s (addi 5 0 (-1)) = sL := rfl
  rw [cpuL] at agL
  have stepL := step32 init.agree init.board inputCode 20 (by decide) (by decide) init.pc
    (addi 5 0 (-1)) (by decide) (decode20 u init.board) rtL
  have obsL : (⟨s.pc,s.reg 2,accesses s (addi 5 0 (-1)),none⟩ : Event) = quiet e 20 := by
    rw [init.pc,init.sp]; rfl
  have pcL : sL.pc = pcAt e 24 := advanceAt (s := s) (i := 20) init.pc 4
  have len : sL.reg 5 = val := putSelf s 4 5 val (by decide)
  have L : Ready e 24 mL sL := by
    refine ⟨pcL,init.mem,?_,agL,bdL⟩
    intro r r5 r6 r7 r10
    exact (putOther s 4 5 r val r5).trans (init.saved r r5 r6 r7 r10)
  have valueEq : val = addr missing := by
    change (0#64) + (-1#12).signExtend 64 = addr missing
    decide
  obtain ⟨f,walk,ret,sys,post⟩ := miss ha he mL sL L missing (by decide) (len.trans valueEq)
  exact ⟨f,toNext (e := e) stepL agL cpuL rfl obsL walk,ret,sysL.trans sys,post⟩

private theorem freeLoad {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (u : SailMachine) (s : CPU) (init : Ready e 68 u s) :
    Runs e m a u s missing (quiet e 68 :: finishLog e a 72) := by
  have h := ha.2.1
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have inputCode : Placed e.canRead e.base s.mem := by rw [init.mem]; exact code
  let val : Addr := s.reg 0 + (-1#12).signExtend 64
  let sL := cpuPut (cpuAdvance s 4) 5 val
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireAddi u s init.agree init.board 5 0 (-1)
  have cpuL : cpuStep s (addi 5 0 (-1)) = sL := rfl
  rw [cpuL] at agL
  have stepL := step32 init.agree init.board inputCode 68 (by decide) (by decide) init.pc
    (addi 5 0 (-1)) (by decide) (decode68 u init.board) rtL
  have obsL : (⟨s.pc,s.reg 2,accesses s (addi 5 0 (-1)),none⟩ : Event) = quiet e 68 := by
    rw [init.pc,init.sp]; rfl
  have pcL : sL.pc = pcAt e 72 := advanceAt (s := s) (i := 68) init.pc 4
  have len : sL.reg 5 = val := putSelf s 4 5 val (by decide)
  have L : Ready e 72 mL sL := by
    refine ⟨pcL,init.mem,?_,agL,bdL⟩
    intro r r5 r6 r7 r10
    exact (putOther s 4 5 r val r5).trans (init.saved r r5 r6 r7 r10)
  have valueEq : val = addr missing := by
    change (0#64) + (-1#12).signExtend 64 = addr missing
    decide
  obtain ⟨f,walk,ret,sys,post⟩ := found ha he mL sL L missing (by decide) (len.trans valueEq)
  exact ⟨f,toNext (e := e) stepL agL cpuL rfl obsL walk,ret,sysL.trans sys,post⟩


private def stateResult (m : Lantern.Reference.Memory) (a : Args) :=
  if u64At m (slot m a+8) = 0 then missing else offset m a

private def slotResult (m : Lantern.Reference.Memory) (a : Args) :=
  if u64At m (slot m a) = generation m a then stateResult m a else missing

private theorem inTable {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (lt : index m a < a.count) : Fits (slot m a) 16 := by
  have := fitAt he lt
  have hf := he.tableFit
  unfold slot
  unfold Fits at hf ⊢
  omega

private theorem below {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (lt : index m a < a.count) :
    offset m a < 2^64 := Nat.lt_trans (offsetBound he lt) (by decide)


def stateLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 60 (slot m a+8) :: quiet e 64 ::
    (if u64At m (slot m a+8) = 0 then quiet e 68 :: finishLog e a 72 else finishLog e a 72)

def genLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 44 (slot m a) :: readLog e 48 a.query :: quiet e 52 :: quiet e 56 ::
    (if u64At m (slot m a) = generation m a then stateLog e m a else quiet e 20 :: finishLog e a 24)

def entryLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 32 (a.query+16) :: quiet e 36 :: quiet e 40 :: genLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: quiet e 4 :: quiet e 8 :: readLog e 12 (a.query+8) :: quiet e 16 ::
    (if index m a < a.count then entryLog e m a else quiet e 20 :: finishLog e a 24)

private theorem checkState {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (lt : index m a < a.count)
    (u : SailMachine) (s : CPU) (h : Ready e 60 u s)
    (ix : s.reg 5 = addr (offset m a)) (row : s.reg 10 = addr (slot m a)) :
    Runs e m a u s (stateResult m a) (stateLog e m a) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have _query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  have ok := fitAt he lt
  have win : RAMWindow (addr (slot m a)) 16 := by
    rw [slot,show addr (a.table + offset m a) = addr a.table + addr (offset m a) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (slot m a) 16 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold slot at hq
    omega
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (slot m a+8)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 10 (slot m a) 16 row mem (inTable he lt) (alignedSlot he) win allow 6 8 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 10 8) = s1 at cpu1
  change accesses s0 (readAt 6 10 8) = _ at access1
  have step1 := step32 ag0 bd0 code 60 (by decide) (by decide) pc0 (readAt 6 10 8)
    (by decide) (decode60 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 10 8),none⟩ : Event) =
      readLog e 60 (slot m a+8) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 64 := advanceAt (s := s0) (i := 60) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
  have even : s1.pc.toNat % 2 = 0 := by
    rw [pc1,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireBne m1 s1 ag1 bd1 6 0 8 (by decide) even
  let s2 := cpuStep s1 (br 6 0 8 .BNE)
  have step2 := step32 ag1 bd1 code 64 (by decide) (by decide) pc1 (br 6 0 8 .BNE)
    (by decide) (decode64 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (br 6 0 8 .BNE),none⟩ : Event) =
      quiet e 64 := by
    rw [pc1,sp1] <;> rfl

  have x : s1.reg 6 = addr (u64At m (slot m a+8)) := putSelf s0 4 6 _ (by decide)
  have branch : s2 = if u64At m (slot m a+8) = 0 then cpuAdvance s1 4 else cpuAdvance s1 8 := by
    change (if decide (s1.reg 6 ≠ 0) then cpuAdvance s1 8 else cpuAdvance s1 4) = _
    simp only [x,decide_eq_true_eq,ne_eq,free,ite_not]
  have saved (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) (r10 : r ≠ 10) :
      (cpuAdvance s1 j).reg r = e.cpu.reg r := by
    change s1.reg r = _
    exact (putOther s0 4 6 r _ r6).trans (h.saved r r5 r6 r7 r10)
  have tail : Runs e m a m2 s2 (stateResult m a)
      (if u64At m (slot m a+8) = 0 then quiet e 68 :: finishLog e a 72 else finishLog e a 72) := by
    change StateAgrees e.canRead m2 s2 at ag2
    rw [branch] at ag2 ⊢
    unfold stateResult
    by_cases empty : u64At m (slot m a+8) = 0
    · simp only [ite_eq_left empty] at ag2 ⊢
      exact freeLoad ha he m2 _ ⟨advanceAt (i := 64) pc1 4,h.mem,saved 4,ag2,bd2⟩
    · simp only [ite_eq_right empty] at ag2 ⊢
      exact found ha he m2 _ ⟨advanceAt (i := 64) pc1 8,h.mem,saved 8,ag2,bd2⟩
        _ (below he lt) ((putOther s0 4 6 5 (addr (u64At m (slot m a+8))) (by decide)).trans ix)
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 rfl rfl obs2 walk)),abi,
    sys1.trans (sys2.trans (sys)),post⟩

private theorem checkGen {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (lt : index m a < a.count)
    (u : SailMachine) (s : CPU) (h : Ready e 44 u s)
    (ix : s.reg 5 = addr (offset m a)) (row : s.reg 10 = addr (slot m a)) :
    Runs e m a u s (slotResult m a) (genLog e m a) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  have ok := fitAt he lt
  have win : RAMWindow (addr (slot m a)) 16 := by
    rw [slot,show addr (a.table + offset m a) = addr a.table + addr (offset m a) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (slot m a) 16 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold slot at hq
    omega
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (slot m a+0)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 10 (slot m a) 16 row mem (inTable he lt) (alignedSlot he) win allow 6 0 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 10 0) = s1 at cpu1
  change accesses s0 (readAt 6 10 0) = _ at access1
  have step1 := step32 ag0 bd0 code 44 (by decide) (by decide) pc0 (readAt 6 10 0)
    (by decide) (decode44 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 10 0),none⟩ : Event) =
      readLog e 44 (slot m a+0) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 48 := advanceAt (s := s0) (i := 44) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0

  have query1 : s1.reg 11 = addr a.query := (putOther s0 4 6 11 _ (by decide)).trans query
  let s2 := cpuPut (cpuAdvance s1 4) 7 (addr (u64At m (a.query+0)))
  obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
    loadField ha (s := s1) ag1 bd1 11 a.query 24 query1 mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 7 0 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 7 11 0) = s2 at cpu2
  change accesses s1 (readAt 7 11 0) = _ at access2
  have step2 := step32 ag1 bd1 code 48 (by decide) (by decide) pc1 (readAt 7 11 0)
    (by decide) (decode48 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 7 11 0),none⟩ : Event) =
      readLog e 48 (a.query+0) := by
    rw [pc1,sp1,access2] <;> rfl
  have pc2 : s2.pc = pcAt e 52 := advanceAt (s := s1) (i := 48) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 7 2 _ (by decide)).trans sp1

  have raw : s2.reg 7 = addr (u64At m a.query) := putSelf s1 4 7 _ (by decide)
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr (generation m a))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireSrl m2 s2 ag2 bd2 7 7 32
  have cpu3 : cpuStep s2 (shift 7 7 32 .SRLI) = s3 := by
    change cpuPut (cpuAdvance s2 4) 7 (s2.reg 7 >>> (32 : Nat)) = _
    rw [raw,high]
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 52 (by decide) (by decide) pc2 (shift 7 7 32 .SRLI)
    (by decide) (decode52 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (shift 7 7 32 .SRLI),none⟩ : Event) =
      quiet e 52 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 56 := advanceAt (s := s2) (i := 52) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 7 2 _ (by decide)).trans sp2
  have even : s3.pc.toNat % 2 = 0 := by
    rw [pc3,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireBne m3 s3 ag3 bd3 6 7 (-36) (by decide) even
  let s4 := cpuStep s3 (br 6 7 (-36) .BNE)
  have step4 := step32 ag3 bd3 code 56 (by decide) (by decide) pc3 (br 6 7 (-36) .BNE)
    (by decide) (decode56 m3 bd3) rt4
  have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (br 6 7 (-36) .BNE),none⟩ : Event) =
      quiet e 56 := by
    rw [pc3,sp3] <;> rfl

  have x : s3.reg 6 = addr (u64At m (slot m a)) := by
    simp (config := {decide := true}) only [s3,s2,s1,putOther,putSelf,Nat.add_zero]
  have y : s3.reg 7 = addr (generation m a) := putSelf s2 4 7 _ (by decide)
  have target : s3.pc + (-36#13).signExtend 64 = pcAt e 20 := by
    rw [pc3,pcAt,BitVec.add_assoc]; rfl
  have branch : s4 = if u64At m (slot m a) = generation m a then cpuAdvance s3 4
      else {s3 with pc := pcAt e 20} := by
    change (if decide (s3.reg 6 ≠ s3.reg 7) then {s3 with pc := s3.pc + (-36#13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [x,y,decide_eq_true_eq,ne_eq,sameGen,ite_not,target]
  have saved (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) (r10 : r ≠ 10) :
      s3.reg r = e.cpu.reg r := by
    simp only [s3,s2,s1,s0,putOther _ _ _ _ _ r7,putOther _ _ _ _ _ r6,h.saved r r5 r6 r7 r10]
  have off : s3.reg 5 = addr (offset m a) := by
    simp (config := {decide := true}) only [s3,s2,s1,s0,putOther,ix]
  have ptr : s3.reg 10 = addr (slot m a) := by
    simp (config := {decide := true}) only [s3,s2,s1,s0,putOther,row]
  have tail : Runs e m a m4 s4 (slotResult m a)
      (if u64At m (slot m a) = generation m a then stateLog e m a else quiet e 20 :: finishLog e a 24) := by
    change StateAgrees e.canRead m4 s4 at ag4
    rw [branch] at ag4 ⊢
    unfold slotResult
    by_cases same : u64At m (slot m a) = generation m a
    · simp only [ite_eq_left same] at ag4 ⊢
      exact checkState ha he lt m4 _ ⟨advanceAt (i := 56) pc3 4,h.mem,saved,ag4,bd4⟩ off ptr
    · simp only [ite_eq_right same] at ag4 ⊢
      exact missLoad ha he m4 _ ⟨rfl,h.mem,saved,ag4,bd4⟩
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 rfl rfl obs4 walk)))),abi,
    sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys)))),post⟩

private theorem selectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (lt : index m a < a.count)
    (u : SailMachine) (s : CPU) (h : Ready e 32 u s)
    (ix : s.reg 5 = addr (index m a)) (row : s.reg 10 = addr a.table) :
    Runs e m a u s (slotResult m a) (entryLog e m a) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (a.query+16)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 a.query 24 query mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 16 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 11 16) = s1 at cpu1
  change accesses s0 (readAt 6 11 16) = _ at access1
  have step1 := step32 ag0 bd0 code 32 (by decide) (by decide) pc0 (readAt 6 11 16)
    (by decide) (decode32 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 11 16),none⟩ : Event) =
      readLog e 32 (a.query+16) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 36 := advanceAt (s := s0) (i := 32) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
  have ix1 : s1.reg 5 = addr (index m a) := (putOther s0 4 6 5 _ (by decide)).trans ix
  have stride : s1.reg 6 = addr a.stride := by
    rw [← he.strideEq]
    exact putSelf s0 4 6 _ (by decide)
  let s2 := cpuPut (cpuAdvance s1 4) 5 (addr (offset m a))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireMultiply m1 s1 ag1 bd1 5 mulOp
  have cpu2 : cpuStep s1 (multiply 5 mulOp) = s2 := by
    change cpuPut (cpuAdvance s1 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s1.reg 5) (s1.reg 6) .Low) = _
    rw [ix1,stride,lantern_initialize_beacon_state_from_eth1_size.mulLowExact,← BitVec.ofNat_mul]
    rfl
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code 36 (by decide) (by decide) pc1 (multiply 5 mulOp)
    (by decide) (decode36 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (multiply 5 mulOp),none⟩ : Event) =
      quiet e 36 := by
    rw [pc1,sp1] <;> rfl
  have pc2 : s2.pc = pcAt e 40 := advanceAt (s := s1) (i := 36) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 5 2 _ (by decide)).trans sp1

  have row2 : s2.reg 10 = addr a.table := by
    simp (config := {decide := true}) only [s2,s1,s0,putOther,row]
  have off : s2.reg 5 = addr (offset m a) := putSelf s1 4 5 _ (by decide)
  let s3 := cpuPut (cpuAdvance s2 4) 10 (addr (slot m a))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAdd m2 s2 ag2 bd2 10 10 5
  have cpu3 : cpuStep s2 (alu 10 10 5 .ADD) = s3 := by
    change cpuPut (cpuAdvance s2 4) 10 (s2.reg 10 + s2.reg 5) = _
    rw [row2,off,← BitVec.ofNat_add]
    rfl
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 40 (by decide) (by decide) pc2 (alu 10 10 5 .ADD)
    (by decide) (decode40 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (alu 10 10 5 .ADD),none⟩ : Event) =
      quiet e 40 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 44 := advanceAt (s := s2) (i := 40) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 10 2 _ (by decide)).trans sp2

  have ready : Ready e 44 m3 s3 := by
    refine ⟨pc3,h.mem,?_,ag3,bd3⟩
    intro r r5 r6 r7 r10
    simp only [s3,s2,s1,s0,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r10,putOther _ _ _ _ _ r6,
      h.saved r r5 r6 r7 r10]
  have tail := checkGen ha he lt m3 s3 ready ((putOther s2 4 10 5 (addr (slot m a)) (by decide)).trans off)
    (putSelf s2 4 10 _ (by decide))
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3 walk))),abi,
    sys1.trans (sys2.trans (sys3.trans (sys))),post⟩

private theorem checkLimit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (u : SailMachine) (s : CPU) (h : Ready e 12 u s)
    (ix : s.reg 5 = addr (index m a)) (row : s.reg 10 = addr a.table) :
    Runs e m a u s (choose m a)
      (readLog e 12 (a.query+8) :: quiet e 16 ::
       (if index m a < a.count then entryLog e m a else quiet e 20 :: finishLog e a 24)) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (a.query+8)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 a.query 24 query mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 8 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 11 8) = s1 at cpu1
  change accesses s0 (readAt 6 11 8) = _ at access1
  have step1 := step32 ag0 bd0 code 12 (by decide) (by decide) pc0 (readAt 6 11 8)
    (by decide) (decode12 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 11 8),none⟩ : Event) =
      readLog e 12 (a.query+8) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 16 := advanceAt (s := s0) (i := 12) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0

  have limit : s1.reg 6 = addr a.count := by rw [← he.countEq]; exact putSelf s0 4 6 _ (by decide)
  have count : s1.reg 5 = addr (index m a) := (putOther s0 4 6 5 _ (by decide)).trans ix
  have ptr : s1.reg 10 = addr a.table := (putOther s0 4 6 10 _ (by decide)).trans row
  have target : s1.pc + (16#13).signExtend 64 = pcAt e 32 := by
    rw [pc1,pcAt,BitVec.add_assoc]; rfl
  have lowBit : Sail.BitVec.access (s1.pc + (16#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireBltu m1 s1 ag1 bd1 5 6 16 lowBit
  let s2 := cpuStep s1 (br 5 6 16 .BLTU)
  have step2 := step32 ag1 bd1 code 16 (by decide) (by decide) pc1 (br 5 6 16 .BLTU)
    (by decide) (decode16 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (br 5 6 16 .BLTU),none⟩ : Event) =
      quiet e 16 := by
    rw [pc1,sp1] <;> rfl

  have branch : s2 = if index m a < a.count then cpuAdvance s1 16 else cpuAdvance s1 4 := by
    change (if decide ((s1.reg 5).toNat < (s1.reg 6).toNat) then cpuAdvance s1 16 else cpuAdvance s1 4) = _
    simp only [count,limit,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (indexBound m a),Nat.mod_eq_of_lt (countBound he)]
  have saved (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) (r10 : r ≠ 10) :
      (cpuAdvance s1 j).reg r = e.cpu.reg r := by
    exact (putOther s0 4 6 r (addr (u64At m (a.query+8))) r6).trans (h.saved r r5 r6 r7 r10)
  have tail : Runs e m a m2 s2 (choose m a)
      (if index m a < a.count then entryLog e m a else quiet e 20 :: finishLog e a 24) := by
    change StateAgrees e.canRead m2 s2 at ag2
    rw [branch] at ag2 ⊢
    unfold AppConnectionSlot.choose
    by_cases lt : index m a < a.count
    · simp only [ite_eq_left lt] at ag2 ⊢
      exact selectRow ha he lt m2 _ ⟨advanceAt (i := 16) pc1 16,h.mem,saved 16,ag2,bd2⟩ count ptr
    · simp only [ite_eq_right lt] at ag2 ⊢
      exact missLoad ha he m2 _ ⟨advanceAt (i := 16) pc1 4,h.mem,saved 4,ag2,bd2⟩
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 rfl rfl obs2 walk)),abi,
    sys1.trans (sys2.trans (sys)),post⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact ha.2.1.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ ha.2.1.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from ha.2.1.pc, ha.1.entryOffset]; rfl
  have sp0 : s0.reg 2 = e.cpu.reg 2 := rfl
  have mem : s0.mem = m := funext ha.2.1.memory
  have query : s0.reg 11 = addr a.query := ha.2.1.argRegs 1 (by simp [argsList])
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.query+0)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 a.query 24 query mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 5 0 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 5 11 0) = s1 at cpu1
  change accesses s0 (readAt 5 11 0) = _ at access1
  have step1 := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (readAt 5 11 0)
    (by decide) (decode0 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 5 11 0),none⟩ : Event) =
      readLog e 0 (a.query+0) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans sp0
  have raw : s1.reg 5 = addr (u64At m a.query) := putSelf s0 4 5 _ (by decide)
  let s2 := cpuPut (cpuAdvance s1 4) 5 (addr (u64At m a.query) <<< (32 : Nat))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireSll m1 s1 ag1 bd1 5 5 32
  have cpu2 : cpuStep s1 (shift 5 5 32 .SLLI) = s2 := by
    change cpuPut (cpuAdvance s1 4) 5 (s1.reg 5 <<< (32 : Nat)) = _
    rw [raw]
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code 4 (by decide) (by decide) pc1 (shift 5 5 32 .SLLI)
    (by decide) (decode4 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (shift 5 5 32 .SLLI),none⟩ : Event) =
      quiet e 4 := by
    rw [pc1,sp1] <;> rfl
  have pc2 : s2.pc = pcAt e 8 := advanceAt (s := s1) (i := 4) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 5 2 _ (by decide)).trans sp1
  have shifted : s2.reg 5 = addr (u64At m a.query) <<< (32 : Nat) := putSelf s1 4 5 _ (by decide)
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr (index m a))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireSrl m2 s2 ag2 bd2 5 5 32
  have cpu3 : cpuStep s2 (shift 5 5 32 .SRLI) = s3 := by
    change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 >>> (32 : Nat)) = _
    rw [shifted,AppConnectionSlot.low]
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 8 (by decide) (by decide) pc2 (shift 5 5 32 .SRLI)
    (by decide) (decode8 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (shift 5 5 32 .SRLI),none⟩ : Event) =
      quiet e 8 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 12 := advanceAt (s := s2) (i := 8) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 5 2 _ (by decide)).trans sp2

  have ready : Ready e 12 m3 s3 := by
    refine ⟨pc3,rfl,?_,ag3,bd3⟩
    intro r r5 _ _ _
    simp only [s3,s2,s1,s0,putOther _ _ _ _ _ r5]
  have ptr : s3.reg 10 = addr a.table := by
    simp (config := {decide := true}) only [s3,s2,s1,s0,putOther]
    exact ha.2.1.argRegs 0 (by simp [argsList])
  obtain ⟨f,walk,ret,sys,status,val,frame⟩ := checkLimit ha he m3 s3 ready (putSelf s2 4 5 _ (by decide)) ptr
  have trace := toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2 (toNext (e := e) step3 ag3 cpu3 rfl obs3 walk))
  refine ⟨⟨f,trace,⟨ret,sys1.trans (sys2.trans (sys3.trans sys))⟩,⟨status,?_⟩,frame⟩⟩
  rw [ref_eq]
  exact val


end Lantern.Proofs.RISCV64.AppConnectionSlot
