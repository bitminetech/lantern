import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.VerifyAttestationPayloadStatus.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.VerifyAttestationPayloadStatus

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.VerifyAttestationPayloadStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)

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
    (hs : Placed a.preset e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬contract.writable m a p → mem p = e.cpu.mem p) : Placed a.preset e.canRead e.base mem := by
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 64 ∨ off = 208 ∨ off = 272) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 11 → s.reg r = e.cpu.reg r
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


private theorem found60 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 60 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 60) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed a.preset e.canRead e.base sL.mem by rw [memLast]; exact code) 60 (by decide) (by decide) pcL
    publish (by cases a.preset <;> decide) (decode60 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 64 := advanceAt (s := sL) (i := 60) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 64 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode64 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 66 := advanceAt (s := s1) (i := 64) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 66 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode66 a.preset m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 60,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 64 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 66 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 66] := by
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


private theorem found72 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 72 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 72) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed a.preset e.canRead e.base sL.mem by rw [memLast]; exact code) 72 (by decide) (by decide) pcL
    publish (by cases a.preset <;> decide) (decode72 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 76 := advanceAt (s := sL) (i := 72) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 76 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode76 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 78 := advanceAt (s := s1) (i := 76) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 78 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode78 a.preset m2 bd2) rt2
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


private theorem found84 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 84 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 84) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed a.preset e.canRead e.base sL.mem by rw [memLast]; exact code) 84 (by decide) (by decide) pcL
    publish (by cases a.preset <;> decide) (decode84 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 88 := advanceAt (s := sL) (i := 84) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 88 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode88 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 90 := advanceAt (s := s1) (i := 88) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 90 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode90 a.preset m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 84,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 88 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 90 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 90] := by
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


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private theorem branchEq {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 92) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r = s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := NodeStreamList.retireBeq u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BEQ) wide decode rt
  let t := cpuStep s (br r y delta .BEQ)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BEQ),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r = s.reg y then j else i+4)} := by
    change (if decide (s.reg r = s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r = s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e (if s.reg r = s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

private theorem branchNe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 92) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r ≠ s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := retireBne u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BNE) wide decode rt
  let t := cpuStep s (br r y delta .BNE)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r ≠ s.reg y then j else i+4)} := by
    change (if decide (s.reg r ≠ s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r ≠ s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e (if s.reg r ≠ s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (ins : instruction) (room : i+4 ≤ 92) (align : i%2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 11)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (result : Nat) (log : List Event)
    (next : ∀ w t, Ready e (i+4) w t → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t result log) :
    Runs e m a u s result (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e (i+4) w t := by
    refine ⟨?_,?_,?_,ag,bd⟩
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact advanceAt (s:=s) (i:=i) h.pc 4
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact h.mem
    intro r h5 h6 h7 h11
    apply Eq.trans _ (h.saved r h5 h6 h7 h11)
    apply putOther
    rcases dst with rfl|rfl|rfl|rfl <;> assumption
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


def events (e : Env) (a : Args) (route : Path) : List Event :=
  match route with
  | .zero => readLog e 0 (a.slot+8) :: quiet e 4 :: quiet e 56 :: finishLog e a 60
  | .same => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 80 :: finishLog e a 84
  | .other => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 56 :: finishLog e a 60
  | .unseen => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (a.node+272) :: quiet e 32 :: quiet e 68 :: finishLog e a 72
  | .optimistic => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (a.node+272) :: quiet e 32 :: readLog e 36 (a.node+208) :: quiet e 40 :: quiet e 44 :: quiet e 68 :: finishLog e a 72
  | .invalid => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (a.node+272) :: quiet e 32 :: readLog e 36 (a.node+208) :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 80 :: finishLog e a 84
  | .valid => readLog e 0 (a.slot+8) :: quiet e 4 :: readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (a.node+272) :: quiet e 32 :: readLog e 36 (a.node+208) :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: finishLog e a 60

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)

private theorem events_eq (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    footprint e m a =
      readLog e 0 (a.slot+8) :: quiet e 4 ::
      (if index m a = 0 then quiet e 56 :: finishLog e a 60 else
      readLog e 8 (a.node+64) :: readLog e 12 (a.slot+0) :: quiet e 16 ::
      (if blockSlot m a = voteSlot m a then quiet e 80 :: finishLog e a 84 else
      quiet e 20 :: quiet e 24 ::
      (if index m a ≠ 1 then quiet e 56 :: finishLog e a 60 else
      readLog e 28 (a.node+272) :: quiet e 32 ::
      (if verified m a = 0 then quiet e 68 :: finishLog e a 72 else
      readLog e 36 (a.node+208) :: quiet e 40 :: quiet e 44 ::
      (if status m a = 2 then quiet e 68 :: finishLog e a 72 else
      quiet e 48 :: quiet e 52 ::
      (if status m a = 1 then quiet e 80 :: finishLog e a 84 else
      quiet e 56 :: finishLog e a 60)))))) := by
  unfold footprint path Lantern.Reference.VerifyAttestationPayloadStatus.choose
  by_cases b0 : index m a = 0
  · rw [ite_eq_left b0,ite_eq_left b0];rfl
  rw [ite_eq_right b0,ite_eq_right b0]
  by_cases b1 : blockSlot m a = voteSlot m a
  · rw [ite_eq_left b1,ite_eq_left b1];rfl
  rw [ite_eq_right b1,ite_eq_right b1]
  by_cases b2 : index m a ≠ 1
  · rw [ite_eq_left b2,ite_eq_left b2];rfl
  rw [ite_eq_right b2,ite_eq_right b2]
  by_cases b3 : verified m a = 0
  · rw [ite_eq_left b3,ite_eq_left b3];rfl
  rw [ite_eq_right b3,ite_eq_right b3]
  by_cases b4 : status m a = 2
  · rw [ite_eq_left b4,ite_eq_left b4];rfl
  rw [ite_eq_right b4,ite_eq_right b4]
  by_cases b5 : status m a = 1
  · rw [ite_eq_left b5,ite_eq_left b5];rfl
  rw [ite_eq_right b5,ite_eq_right b5]
  rfl

private theorem result56 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {u : SailMachine} {s : CPU} (h : Ready e 56 u s) :
    Runs e m a u s 0 (quiet e 56 :: finishLog e a 60) := by
  refine putStep ha h (addi 5 0 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode56 a.preset _ h.board) rfl 5 (by decide) (addr 0) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 5 0 0
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro w t h' val _
  exact found60 ha he _ _ h' 0 (by decide) val

private theorem result68 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {u : SailMachine} {s : CPU} (h : Ready e 68 u s) :
    Runs e m a u s 44 (quiet e 68 :: finishLog e a 72) := by
  refine putStep ha h (addi 5 0 44) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode68 a.preset _ h.board) rfl 5 (by decide) (addr 44) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 5 0 44
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro w t h' val _
  exact found72 ha he _ _ h' 44 (by decide) val

private theorem result80 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {u : SailMachine} {s : CPU} (h : Ready e 80 u s) :
    Runs e m a u s 45 (quiet e 80 :: finishLog e a 84) := by
  refine putStep ha h (addi 5 0 45) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode80 a.preset _ h.board) rfl 5 (by decide) (addr 45) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 5 0 45
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro w t h' val _
  exact found84 ha he _ _ h' 45 (by decide) val

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q


set_option maxHeartbeats 1800000 in
theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have H0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ => rfl,ag0,bd0⟩
  suffices Runs e m a m0 s0 (ref m a) (footprint e m a) by
    obtain ⟨f,w,ret,sys,status,val,frame⟩ := this
    exact ⟨⟨f,w,⟨ret,sys⟩,⟨status,val⟩,frame⟩⟩
  have peer {i u s} (h : Ready e i u s) : s.reg 10 = addr a.node := by
    exact (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  have dataArg : s0.reg 11 = addr a.slot := h.argRegs 1 (by simp [argsList])
  rw [ref_eq,events_eq]
  unfold path Lantern.Reference.VerifyAttestationPayloadStatus.choose
  refine putStep ha H0 (readAt 5 11 8) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode0 a.preset _ H0.board) rfl 5 (by decide) (index m a) [⟨false,addr (a.slot+8),8⟩] ?_ _ _ ?_
  · exact loadField ha H0.agree H0.board 11 a.slot 16 (by rw [dataArg])
      (H0.mem.trans (funext h.memory)) he.slotFit he.slotAligned ha.2.2.2.1
      (fun _ h => Or.inr h) 5 8 (by decide) (by decide)
  intro u4 s4 H4 val4 keep4
  change Ready e 4 u4 s4 at H4
  refine branchEq ha H4 5 0 52 56 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode4 a.preset _ H4.board) rfl _ _ ?_
  intro u8 s8 H8 keep8
  rw [val4,show s4.reg 0 = 0 from rfl] at H8
  by_cases b4 : index m a = 0
  · simp only [ite_eq_left b4] at H8 ⊢
    exact result56 ha he H8
  simp only [ite_eq_right b4] at H8 ⊢
  change Ready e 8 u8 s8 at H8
  refine putStep ha H8 (readAt 6 10 64) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode8 a.preset _ H8.board) rfl 6 (by decide) (blockSlot m a) [⟨false,addr (a.node+64),8⟩] ?_ _ _ ?_
  · exact loadField ha H8.agree H8.board 10 a.node 280 (peer H8)
      (H8.mem.trans (funext h.memory)) he.nodeFit he.nodeAligned ha.2.2.1
      (fun _ h => Or.inl h) 6 64 (by decide) (by decide)
  intro u12 s12 H12 val12 keep12
  change Ready e 12 u12 s12 at H12
  refine putStep ha H12 (readAt 7 11 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode12 a.preset _ H12.board) rfl 7 (by decide) (voteSlot m a) [⟨false,addr (a.slot+0),8⟩] ?_ _ _ ?_
  · exact loadField ha H12.agree H12.board 11 a.slot 16 (by rw [keep12 11 (by decide),keep8 11,keep4 11 (by decide),dataArg])
      (H12.mem.trans (funext h.memory)) he.slotFit he.slotAligned ha.2.2.2.1
      (fun _ h => Or.inr h) 7 0 (by decide) (by decide)
  intro u16 s16 H16 val16 keep16
  change Ready e 16 u16 s16 at H16
  refine branchEq ha H16 6 7 64 80 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode16 a.preset _ H16.board) rfl _ _ ?_
  intro u20 s20 H20 keep20
  rw [keep16 6 (by decide),val12,val16] at H20
  by_cases b16 : blockSlot m a = voteSlot m a
  · simp only [ite_eq_left b16] at H20 ⊢
    exact result80 ha he H20
  simp only [ite_eq_right b16] at H20 ⊢
  change Ready e 20 u20 s20 at H20
  refine putStep ha H20 (addi 7 0 1) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode20 a.preset _ H20.board) rfl 7 (by decide) 1 [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u20 s20 H20.agree H20.board 7 0 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u24 s24 H24 val24 keep24
  change Ready e 24 u24 s24 at H24
  refine branchNe ha H24 5 7 32 56 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode24 a.preset _ H24.board) rfl _ _ ?_
  intro u28 s28 H28 keep28
  rw [keep24 5 (by decide),keep20 5,keep16 5 (by decide),keep12 5 (by decide),keep8 5,val4,val24] at H28
  by_cases b24 : index m a ≠ 1
  · simp only [ite_eq_left b24] at H28 ⊢
    exact result56 ha he H28
  simp only [ite_eq_right b24] at H28 ⊢
  change Ready e 28 u28 s28 at H28
  refine putStep ha H28 (readAt 6 10 272) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode28 a.preset _ H28.board) rfl 6 (by decide) (verified m a) [⟨false,addr (a.node+272),8⟩] ?_ _ _ ?_
  · exact loadField ha H28.agree H28.board 10 a.node 280 (peer H28)
      (H28.mem.trans (funext h.memory)) he.nodeFit he.nodeAligned ha.2.2.1
      (fun _ h => Or.inl h) 6 272 (by decide) (by decide)
  intro u32 s32 H32 val32 keep32
  change Ready e 32 u32 s32 at H32
  refine branchEq ha H32 6 0 36 68 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode32 a.preset _ H32.board) rfl _ _ ?_
  intro u36 s36 H36 keep36
  rw [val32,show s32.reg 0 = 0 from rfl] at H36
  by_cases b32 : verified m a = 0
  · simp only [ite_eq_left b32] at H36 ⊢
    exact result68 ha he H36
  simp only [ite_eq_right b32] at H36 ⊢
  change Ready e 36 u36 s36 at H36
  refine putStep ha H36 (readAt 6 10 208) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode36 a.preset _ H36.board) rfl 6 (by decide) (status m a) [⟨false,addr (a.node+208),8⟩] ?_ _ _ ?_
  · exact loadField ha H36.agree H36.board 10 a.node 280 (peer H36)
      (H36.mem.trans (funext h.memory)) he.nodeFit he.nodeAligned ha.2.2.1
      (fun _ h => Or.inl h) 6 208 (by decide) (by decide)
  intro u40 s40 H40 val40 keep40
  change Ready e 40 u40 s40 at H40
  refine putStep ha H40 (addi 7 0 2) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode40 a.preset _ H40.board) rfl 7 (by decide) 2 [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u40 s40 H40.agree H40.board 7 0 2
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u44 s44 H44 val44 keep44
  change Ready e 44 u44 s44 at H44
  refine branchEq ha H44 6 7 24 68 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode44 a.preset _ H44.board) rfl _ _ ?_
  intro u48 s48 H48 keep48
  rw [keep44 6 (by decide),val40,val44] at H48
  by_cases b44 : status m a = 2
  · simp only [ite_eq_left b44] at H48 ⊢
    exact result68 ha he H48
  simp only [ite_eq_right b44] at H48 ⊢
  change Ready e 48 u48 s48 at H48
  refine putStep ha H48 (addi 7 0 1) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode48 a.preset _ H48.board) rfl 7 (by decide) 1 [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u48 s48 H48.agree H48.board 7 0 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u52 s52 H52 val52 keep52
  change Ready e 52 u52 s52 at H52
  refine branchEq ha H52 6 7 28 80 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode52 a.preset _ H52.board) rfl _ _ ?_
  intro u56 s56 H56 keep56
  rw [keep52 6 (by decide),keep48 6,keep44 6 (by decide),val40,val52] at H56
  by_cases b52 : status m a = 1
  · simp only [ite_eq_left b52] at H56 ⊢
    exact result80 ha he H56
  simp only [ite_eq_right b52] at H56 ⊢
  change Ready e 56 u56 s56 at H56
  exact result56 ha he H56

end Lantern.Proofs.RISCV64.VerifyAttestationPayloadStatus
