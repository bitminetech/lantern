import LanternProofs.RISCV64.lantern_produce_same_data.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_produce_same_data

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSameData
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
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
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → spec.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩

def finishLog (e : Env) (a : Args) (i : Nat) :=
  [quiet e i,⟨pcAt e (i+4),e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+8),quiet e (i+10)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = Status.OK ∧
    HoldsU64 f.cpu.mem a.out n ∧ (∀ q, ¬spec.writable m a q → f.cpu.mem q = m q)


private theorem matched {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (u : SailMachine) (s : CPU) (init : Ready e 36 u s) :
    Runs e m a u s 1 (finishLog e a 36) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have inputCode : Placed e.canRead e.base s.mem := by rw [init.mem]; exact code
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList,ConsensusEquality.argsList])
  let val : Addr := 1
  let sL := cpuPut (cpuAdvance s 4) 5 val
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireAddi u s init.agree init.board 5 0 1
  have cpuL : cpuStep s (addi 5 0 1) = sL := rfl
  rw [cpuL] at agL
  have stepL := step32 init.agree init.board inputCode 36 (by decide) (by decide) init.pc
    (addi 5 0 1) (by decide) (decode36 u init.board) rtL
  have obsL : (⟨s.pc,s.reg 2,accesses s (addi 5 0 1),none⟩ : Event) = quiet e 36 := by
    rw [init.pc,init.sp]; rfl
  have pcL : sL.pc = pcAt e 40 := advanceAt (s := s) (i := 36) init.pc 4
  have len : sL.reg 5 = val := putSelf s 4 5 val (by decide)
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    (putOther s 4 5 r val hr.2.1).trans (init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1)
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 40 (by decide) (by decide) pcL
    publish (by decide) (decode40 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 44 := advanceAt (s := sL) (i := 40) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 44 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode44 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 46 := advanceAt (s := s1) (i := 44) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 46 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode46 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 40,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 44 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 46 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 46] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have walk := toNext (e := e) stepL agL cpuL rfl obsL tail
  refine ⟨final,walk,⟨?_,?_⟩,sysL.trans (sys0.trans (sys1.trans sys2)),?_,?_,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = 1 := rfl
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)


private theorem mismatch {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (u : SailMachine) (s : CPU) (init : Ready e 48 u s) :
    Runs e m a u s 0 (finishLog e a 48) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have inputCode : Placed e.canRead e.base s.mem := by rw [init.mem]; exact code
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList,ConsensusEquality.argsList])
  let val : Addr := 0
  let sL := cpuPut (cpuAdvance s 4) 5 val
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireAddi u s init.agree init.board 5 0 0
  have cpuL : cpuStep s (addi 5 0 0) = sL := rfl
  rw [cpuL] at agL
  have stepL := step32 init.agree init.board inputCode 48 (by decide) (by decide) init.pc
    (addi 5 0 0) (by decide) (decode48 u init.board) rtL
  have obsL : (⟨s.pc,s.reg 2,accesses s (addi 5 0 0),none⟩ : Event) = quiet e 48 := by
    rw [init.pc,init.sp]; rfl
  have pcL : sL.pc = pcAt e 52 := advanceAt (s := s) (i := 48) init.pc 4
  have len : sL.reg 5 = val := putSelf s 4 5 val (by decide)
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    (putOther s 4 5 r val hr.2.1).trans (init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1)
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 52 (by decide) (by decide) pcL
    publish (by decide) (decode52 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 56 := advanceAt (s := sL) (i := 52) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 56 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode56 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 58 := advanceAt (s := s1) (i := 56) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 58 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode58 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 52,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 56 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 58 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 58] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have walk := toNext (e := e) stepL agL cpuL rfl obsL tail
  refine ⟨final,walk,⟨?_,?_⟩,sysL.trans (sys0.trans (sys1.trans sys2)),?_,?_,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = 0 := rfl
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


def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => finishLog e a 36
  | d,k+1 =>
    quiet e 4 :: ⟨pcAt e 8,e.cpu.reg 2,[⟨false,addr (a.left+d),8⟩],none⟩ ::
    quiet e 12 :: ⟨pcAt e 16,e.cpu.reg 2,[⟨false,addr (a.right+d),8⟩],none⟩ ::
    quiet e 20 :: (if u64At m (a.left+d) = u64At m (a.right+d) then
      quiet e 24 :: quiet e 28 :: quiet e 32 :: scan e m a (d+8) k else finishLog e a 48)

private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (d : Nat) (fit : d+8 ≤ 128)
    (u : SailMachine) (s : CPU) (h : Ready e 24 u s) (ix : s.reg 7 = addr d)
    (q : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if d+8 < 128 then 4 else 36) v t → t.reg 7 = addr (d+8) →
      Runs e m a v t q log) :
    Runs e m a u s q (quiet e 24 :: quiet e 28 :: quiet e 32 :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  let b := cpuPut (cpuAdvance s 4) 7 (addr (d+8))
  obtain ⟨v,rtB,bdB,agB,sysB⟩ := retireAddi u s h.agree h.board 7 7 8
  have cpuB : cpuStep s (addi 7 7 8) = b := by
    change cpuPut (cpuAdvance s 4) 7 (s.reg 7 + (8#12).signExtend 64) = _
    rw [ix,show (8#12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add]
  rw [cpuB] at agB
  have stepB := step32 h.agree h.board code 24 (by decide) (by decide) h.pc (addi 7 7 8)
    (by decide) (decode24 u h.board) rtB
  have obsB : (⟨s.pc,s.reg 2,accesses s (addi 7 7 8),none⟩ : Event) = quiet e 24 := by
    rw [h.pc,h.sp]; rfl
  have pcB : b.pc = pcAt e 28 := advanceAt (s := s) (i := 24) h.pc 4
  have spB : b.reg 2 = e.cpu.reg 2 := (putOther s 4 7 2 _ (by decide)).trans h.sp
  let c := cpuPut (cpuAdvance b 4) 5 128
  obtain ⟨w,rtC,bdC,agC,sysC⟩ := retireAddi v b agB bdB 5 0 128
  have cpuC : cpuStep b (addi 5 0 128) = c := rfl
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 28 (by decide) (by decide) pcB (addi 5 0 128)
    (by decide) (decode28 v bdB) rtC
  have obsC : (⟨b.pc,b.reg 2,accesses b (addi 5 0 128),none⟩ : Event) = quiet e 28 := by
    rw [pcB,spB]; rfl
  have pcC : c.pc = pcAt e 32 := advanceAt (s := b) (i := 28) pcB 4
  have spC : c.reg 2 = e.cpu.reg 2 := (putOther b 4 5 2 _ (by decide)).trans spB
  have count : c.reg 7 = addr (d+8) :=
    (putOther b 4 5 7 _ (by decide)).trans (putSelf s 4 7 _ (by decide))
  have limit : c.reg 5 = 128 := putSelf b 4 5 _ (by decide)
  have target : c.pc + (-28#13).signExtend 64 = pcAt e 4 := by
    rw [pcC,pcAt,BitVec.add_assoc]; rfl
  have low : Sail.BitVec.access (c.pc + (-28#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨z,rtZ,bdZ,agZ,sysZ⟩ := retireBltu w c agC bdC 7 5 (-28) low
  have stepZ := step32 agC bdC code 32 (by decide) (by decide) pcC (br 7 5 (-28) .BLTU)
    (by decide) (decode32 w bdC) rtZ
  have obsZ : (⟨c.pc,c.reg 2,accesses c (br 7 5 (-28) .BLTU),none⟩ : Event) = quiet e 32 := by
    rw [pcC,spC]; rfl
  let t := cpuStep c (br 7 5 (-28) .BLTU)
  have cpuZ : t = if d+8 < 128 then { c with pc := pcAt e 4 } else cpuAdvance c 4 := by
    simp only [t,cpuStep,br,limit,count,target,decide_eq_true_eq,
      show (addr (d+8)).toNat = d+8 from Nat.mod_eq_of_lt (by omega),
      show (128#64).toNat = 128 from rfl]
    change (if d+8 < 128 then { c with pc := c.pc + (-28#13).signExtend 64 } else cpuAdvance c 4) = _
    rw [target]
  have kept (r : Reg) : t.reg r = c.reg r := by rw [cpuZ]; split <;> rfl
  have ready : Ready e (if d+8 < 128 then 4 else 36) z t := by
    refine ⟨?_,?_,?_,agZ,bdZ⟩
    · rw [cpuZ]
      split
      · rfl
      · exact advanceAt (i := 32) pcC 4
    · rw [cpuZ]; split <;> exact h.mem
    · intro r x y z'
      rw [kept,show c.reg r = b.reg r from putOther b 4 5 r _ x,
        show b.reg r = s.reg r from putOther s 4 7 r _ z']
      exact h.saved r x y z'
  obtain ⟨f,walk,abi,sys,post⟩ := next z t ready ((kept 7).trans count)
  exact ⟨f,toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC
    (toNext (e := e) stepZ agZ rfl rfl obsZ walk)),abi,sysB.trans (sysC.trans (sysZ.trans sys)),post⟩


private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (k d : Nat) (fit : d+8*k = 128) (al : d%8 = 0)
    (u : SailMachine) (s : CPU) (h : Ready e (if d < 128 then 4 else 36) u s)
    (ix : s.reg 7 = addr d) :
    Runs e m a u s (if ConsensusEquality.words m (a.left+d) (a.right+d) k then 1 else 0)
      (scan e m a d k) := by
  induction k generalizing u s d with
  | zero =>
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact matched ha he u s h
  | succ k ih =>
    rw [ite_eq_left (by omega : d < 128)] at h
    have ok : d+8 ≤ 128 := by omega
    have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
    have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
    have ag0 := h.agree
    have bd0 := h.board
    have pc0 := h.pc
    have sp0 := h.sp
    let s0 := s
    let m0 := u
    have arg1 : s0.reg 10 = addr a.left := by
      exact (h.saved 10 (by decide) (by decide) (by decide)).trans
        (ha.2.1.argRegs 0 (by simp [argsList,ConsensusEquality.argsList]))
    have idx1 : s0.reg 7 = addr d := by
      exact ix
    let s1 := cpuPut (cpuAdvance s0 4) 5 (addr (a.left+d))
    obtain ⟨m1,rt1,bd1,ag1,sys1⟩ := retireAdd m0 s0 ag0 bd0 5 10 7
    have cpu1 : cpuStep s0 (alu 5 10 7 .ADD) = s1 := by
      change cpuPut (cpuAdvance s0 4) 5 (s0.reg 10 + s0.reg 7) = _
      rw [arg1,idx1,← BitVec.ofNat_add]
    rw [cpu1] at ag1
    have step1 := step32 ag0 bd0 code 4 (by decide) (by decide) pc0 (alu 5 10 7 .ADD)
      (by decide) (decode4 m0 bd0) rt1
    have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (alu 5 10 7 .ADD),none⟩ : Event) =
        quiet e 4 := by
      rw [pc0,sp0]; rfl
    have pc1 : s1.pc = pcAt e 8 := advanceAt (s := s0) (i := 4) pc0 4
    have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans sp0
    have fits1 : Fits (a.left+d) 8 := by
      have := he.leftFit
      unfold Fits at this ⊢
      omega
    have win1 : RAMWindow (addr (a.left+d)) 8 := by
      rw [show addr (a.left+d) = addr a.left+addr d from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset ok
    have allow1 (q) (hq : Within (a.left+d) 8 q) : spec.readable m a q := by
      apply Or.inl
      unfold Within at hq ⊢
      omega
    let s2 := cpuPut (cpuAdvance s1 4) 5 (addr (u64At m (a.left+d)))
    obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
      loadField ha (s := s1) ag1 bd1 5 (a.left+d) 8
        (putSelf s0 4 5 _ (by decide)) mem fits1 (by have := he.leftAligned; omega)
        win1 allow1 5 0 (by decide) (by decide)
    change StateAgrees e.canRead m2 s2 at ag2
    change cpuStep s1 (readAt 5 5 0) = s2 at cpu2
    change accesses s1 (readAt 5 5 0) = _ at access2
    have step2 := step32 ag1 bd1 code 8 (by decide) (by decide) pc1 (readAt 5 5 0)
      (by decide) (decode8 m1 bd1) rt2
    have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 5 5 0),none⟩ : Event) =
        ⟨pcAt e 8,e.cpu.reg 2,[⟨false,addr (a.left+d),8⟩],none⟩ := by
      rw [pc1,sp1,access2,Nat.add_zero]
    have pc2 : s2.pc = pcAt e 12 := advanceAt (s := s1) (i := 8) pc1 4
    have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 5 2 _ (by decide)).trans sp1
    have arg3 : s2.reg 11 = addr a.right := by
      simp (config := {decide := true}) only [s2,s1,putOther]
      exact (h.saved 11 (by decide) (by decide) (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList,ConsensusEquality.argsList]))
    have idx3 : s2.reg 7 = addr d := by
      simp (config := {decide := true}) only [s2,s1,putOther,ix,s0]
    let s3 := cpuPut (cpuAdvance s2 4) 6 (addr (a.right+d))
    obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAdd m2 s2 ag2 bd2 6 11 7
    have cpu3 : cpuStep s2 (alu 6 11 7 .ADD) = s3 := by
      change cpuPut (cpuAdvance s2 4) 6 (s2.reg 11 + s2.reg 7) = _
      rw [arg3,idx3,← BitVec.ofNat_add]
    rw [cpu3] at ag3
    have step3 := step32 ag2 bd2 code 12 (by decide) (by decide) pc2 (alu 6 11 7 .ADD)
      (by decide) (decode12 m2 bd2) rt3
    have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (alu 6 11 7 .ADD),none⟩ : Event) =
        quiet e 12 := by
      rw [pc2,sp2]; rfl
    have pc3 : s3.pc = pcAt e 16 := advanceAt (s := s2) (i := 12) pc2 4
    have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 6 2 _ (by decide)).trans sp2
    have fits3 : Fits (a.right+d) 8 := by
      have := he.rightFit
      unfold Fits at this ⊢
      omega
    have win3 : RAMWindow (addr (a.right+d)) 8 := by
      rw [show addr (a.right+d) = addr a.right+addr d from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset ok
    have allow3 (q) (hq : Within (a.right+d) 8 q) : spec.readable m a q := by
      apply Or.inr
      unfold Within at hq ⊢
      omega
    let s4 := cpuPut (cpuAdvance s3 4) 6 (addr (u64At m (a.right+d)))
    obtain ⟨m4,rt4,bd4,ag4,sys4,cpu4,access4⟩ :=
      loadField ha (s := s3) ag3 bd3 6 (a.right+d) 8
        (putSelf s2 4 6 _ (by decide)) mem fits3 (by have := he.rightAligned; omega)
        win3 allow3 6 0 (by decide) (by decide)
    change StateAgrees e.canRead m4 s4 at ag4
    change cpuStep s3 (readAt 6 6 0) = s4 at cpu4
    change accesses s3 (readAt 6 6 0) = _ at access4
    have step4 := step32 ag3 bd3 code 16 (by decide) (by decide) pc3 (readAt 6 6 0)
      (by decide) (decode16 m3 bd3) rt4
    have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (readAt 6 6 0),none⟩ : Event) =
        ⟨pcAt e 16,e.cpu.reg 2,[⟨false,addr (a.right+d),8⟩],none⟩ := by
      rw [pc3,sp3,access4,Nat.add_zero]
    have pc4 : s4.pc = pcAt e 20 := advanceAt (s := s3) (i := 16) pc3 4
    have sp4 : s4.reg 2 = e.cpu.reg 2 := (putOther s3 4 6 2 _ (by decide)).trans sp3

    have even : s4.pc.toNat % 2 = 0 := by
      rw [pc4,pcAt,pcNat code (by decide)]
      have := code.aligned
      omega
    obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retireBne m4 s4 ag4 bd4 5 6 28 (by decide) even
    have step5 := step32 ag4 bd4 code 20 (by decide) (by decide) pc4 (br 5 6 28 .BNE)
      (by decide) (decode20 m4 bd4) rt5
    have obs5 : (⟨s4.pc,s4.reg 2,accesses s4 (br 5 6 28 .BNE),none⟩ : Event) = quiet e 20 := by
      rw [pc4,sp4]; rfl
    have x : s4.reg 5 = addr (u64At m (a.left+d)) := by
      simp (config := {decide := true}) only [s4,s3,s2,putOther,putSelf]
    have y : s4.reg 6 = addr (u64At m (a.right+d)) := putSelf s3 4 6 _ (by decide)
    have kept (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) : s4.reg r = s.reg r := by
      simp only [s4,s3,s2,s1,s0,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r6]
    have saved (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) : s4.reg r = e.cpu.reg r :=
      (kept r r5 r6).trans (h.saved r r5 r6 r7)
    let t := cpuStep s4 (br 5 6 28 .BNE)
    have cpu5 : t = if u64At m (a.left+d) = u64At m (a.right+d) then
        cpuAdvance s4 4 else cpuAdvance s4 28 := by
      change (if decide (s4.reg 5 ≠ s4.reg 6) then cpuAdvance s4 28 else cpuAdvance s4 4) = _
      have inj (l r : Nat) (hl : l < 2^64) (hr : r < 2^64) : addr l = addr r ↔ l = r := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr]
      simp only [x,y,decide_eq_true_eq,ne_eq,inj _ _ (SeenSize.u64At_lt _ _) (SeenSize.u64At_lt _ _),ite_not]
    have move (r : Reg) (j : Nat) : (cpuAdvance s4 j).reg r = s4.reg r := by
      exact (show ∀ (x : CPU), (cpuAdvance x j).reg r = x.reg r from fun x => rfl) s4
    have savedAt (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) :
        (cpuAdvance s4 j).reg r = e.cpu.reg r := (move r j).trans (saved r r5 r6 r7)
    have tail : Runs e m a m5 t
        (if ConsensusEquality.words m (a.left+d) (a.right+d) (k+1) then 1 else 0)
        (if u64At m (a.left+d) = u64At m (a.right+d) then
          quiet e 24 :: quiet e 28 :: quiet e 32 :: scan e m a (d+8) k else finishLog e a 48) := by
      change StateAgrees e.canRead m5 t at ag5
      rw [cpu5] at ag5 ⊢
      rw [ConsensusEquality.words]
      by_cases same : u64At m (a.left+d) = u64At m (a.right+d)
      · rw [ite_eq_left same] at ag5
        rw [ite_eq_left same,ite_eq_left same,decide_eq_true same,Bool.true_and,Nat.add_assoc,Nat.add_assoc]
        have ready : Ready e 24 m5 (cpuAdvance s4 4) :=
          ⟨advanceAt (i := 20) pc4 4,h.mem,savedAt 4,ag5,bd5⟩
        exact increment ha d ok m5 _ ready ((move 7 4).trans ((kept 7 (by decide) (by decide)).trans ix))
          _ _ (ih (d+8) (by omega) (by omega))
      · rw [ite_eq_right same] at ag5
        rw [ite_eq_right same,ite_eq_right same,decide_eq_false same,Bool.false_and]
        exact mismatch ha he m5 (cpuAdvance s4 28) ⟨advanceAt (i := 20) pc4 28,h.mem,savedAt 28,ag5,bd5⟩
    obtain ⟨f,walk,abi,sys,post⟩ := tail
    rw [scan]
    exact ⟨f,toNext (e := e) step1 ag1 cpu1 rfl obs1
      (toNext (e := e) step2 ag2 cpu2 rfl obs2
      (toNext (e := e) step3 ag3 cpu3 rfl obs3
      (toNext (e := e) step4 ag4 cpu4 rfl obs4
      (toNext (e := e) step5 ag5 rfl rfl obs5 walk)))),abi,
      sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans sys)))),post⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: scan e m a 0 16

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  let s := cpuPut (cpuAdvance s0 4) 7 0
  obtain ⟨u,rt,bd,ag,sys⟩ := retireAddi m0 s0 ag0 bd0 7 0 0
  have cpu : cpuStep s0 (addi 7 0 0) = s := rfl
  rw [cpu] at ag
  have st := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (addi 7 0 0)
    (by decide) (decode0 m0 bd0) rt
  have obs : (⟨s0.pc,s0.reg 2,accesses s0 (addi 7 0 0),none⟩ : Event) = quiet e 0 := by
    rw [pc0]; rfl
  have ready : Ready e 4 u s := ⟨advanceAt (s := s0) (i := 0) pc0 4,rfl,
    fun r _ _ h7 => putOther s0 4 7 r 0 h7,ag,bd⟩
  obtain ⟨f,hw,ret,sys',status,val,frame⟩ := loop ha he 16 0 rfl rfl u s ready
    (putSelf s0 4 7 0 (by decide))
  refine ⟨⟨f,toNext (e := e) st ag cpu rfl obs hw,⟨ret,sys.trans sys'⟩,⟨status,?_⟩,frame⟩⟩
  rw [ref_eq]
  exact val


end Lantern.Proofs.RISCV64.lantern_produce_same_data
