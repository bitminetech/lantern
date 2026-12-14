import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.NodePeerServes.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodePeerServes

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePeerServes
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
  exact NodeForkLimit.retire_store_8 m s h b 4 7 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 16 ∨ off = 104 ∨ off = 112) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl <;> rfl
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


private theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 48 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 7 = addr n) :
    Runs e m a mL sL n (finishLog e a 48) := by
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
  have step0 := step32 agL bdL (show Placed a.preset e.canRead e.base sL.mem by rw [memLast]; exact code) 48 (by decide) (by decide) pcL
    publish (by cases a.preset <;> decide) (decode48 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 7) } = _
    rw [ptr, len, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 52 := advanceAt (s := sL) (i := 48) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 52 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode52 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 54 := advanceAt (s := s1) (i := 52) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 54 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode54 a.preset m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 48,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 52 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 54 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 54] := by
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
    (room : i+4 ≤ 56) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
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

private theorem branchLT {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 56) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BLTU))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r < s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := retireBltu u s h.agree h.board r y delta (by
    apply access0_of_mod2
    rw [BitVec.toNat_add]
    omega)
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BLTU) wide decode rt
  let t := cpuStep s (br r y delta .BLTU)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BLTU),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r < s.reg y then j else i+4)} := by
    change (if decide ((s.reg r).toNat < (s.reg y).toNat) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq, ← BitVec.lt_def]
    by_cases z : s.reg r < s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e (if s.reg r < s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (ins : instruction) (room : i+4 ≤ 56) (align : i%2 = 0)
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


def events (e : Env) (a : Args) (route : Path) :=
  let done := finishLog e a 48
  let yes := quiet e 44 :: done
  let last := quiet e 40 :: (if route = .late then done else yes)
  let check := readLog e 28 (a.peer+104) :: quiet e 32 :: quiet e 36 ::
    (if route = .wrap then yes else last)
  let start := readLog e 16 a.slot :: readLog e 20 (a.peer+112) :: quiet e 24 ::
    (if route = .early then done else check)
  quiet e 0 :: readLog e 4 (a.peer+16) :: quiet e 8 :: quiet e 12 ::
    (if route = .absent then done else start)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)


private theorem yes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {u44 : SailMachine} {s44 : CPU} (H44 : Ready e 44 u44 s44) :
    Runs e m a u44 s44 1 (quiet e 44 :: finishLog e a 48) := by
  refine putStep ha H44 (addi 7 0 1) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode44 a.preset _ H44.board) rfl 7 (by decide) (1) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u44 s44 H44.agree H44.board 7 0 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u48 s48 H48 val48 keep48
  exact found ha he _ _ H48 1 (by decide) val48

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q


private theorem lastCheck {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {u28 : SailMachine} {s28 : CPU} (H28 : Ready e 28 u28 s28)
    (zero28 : s28.reg 7 = 0) (q28 : s28.reg 11 = slot m a) :
    let route : Path := if headSlot m a + addr (epoch a.preset) < headSlot m a then .wrap
      else if headSlot m a + addr (epoch a.preset) < slot m a then .late else .covered
    let done := finishLog e a 48
    let yes := quiet e 44 :: done
    let last := quiet e 40 :: (if route = .late then done else yes)
    Runs e m a u28 s28 route.flag (readLog e 28 (a.peer+104) :: quiet e 32 :: quiet e 36 ::
      (if route = .wrap then yes else last)) := by
  dsimp only
  have peer {i u s} (h : Ready e i u s) : s.reg 10 = addr a.peer := by
    exact (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  refine putStep ha H28 (readAt 5 10 104) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode28 a.preset _ H28.board) rfl 5 (by decide) (addr (u64At m (a.peer+104))) [⟨false,addr (a.peer+104),8⟩] ?_ _ _ ?_
  · exact loadField ha H28.agree H28.board 10 a.peer 240 (peer H28) (H28.mem.trans (funext ha.2.1.memory))
      he.peerFit he.peerAligned ha.2.2.1 (fun _ h => Or.inl h)
      5 104 (by decide) (by decide)
  intro u32 s32 H32 val32 keep32
  refine putStep ha H32 (increment a.preset) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode32 a.preset _ H32.board) rfl 6 (by decide) (headSlot m a + addr (epoch a.preset)) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u32 s32 H32.agree H32.board 6 5 (BitVec.ofNat 12 (epoch a.preset))
    have eq : cpuStep s32 (increment a.preset) =
        cpuPut (cpuAdvance s32 4) 6 (headSlot m a + addr (epoch a.preset)) := by
      change cpuPut (cpuAdvance s32 4) 6 (s32.reg 5 + (BitVec.ofNat 12 (epoch a.preset)).signExtend 64) = _
      rw [val32]
      cases a.preset <;> rfl
    change StateAgrees e.canRead w (cpuStep s32 (increment a.preset)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
  intro u36 s36 H36 val36 keep36
  refine branchLT ha H36 6 5 8 44 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode36 a.preset _ H36.board) rfl _ _ ?_
  intro u40 s40 H40 keep40
  rw [val36,keep36 5 (by decide),val32] at H40
  by_cases c36 : headSlot m a + addr (epoch a.preset) < headSlot m a
  · rw [ite_eq_left c36] at H40 ⊢
    exact yes ha he H40
  rw [ite_eq_right c36] at H40 ⊢
  have skip36 : (if headSlot m a + addr (epoch a.preset) < slot m a then Path.late else Path.covered) ≠ Path.wrap := by
    repeat' first | split | exact (by decide)
  rw [ite_eq_right skip36]
  have zero40 : s40.reg 7 = 0 := by
    rw [keep40,keep36 _ (by decide),keep32 _ (by decide),zero28]
  have q40 : s40.reg 11 = slot m a := by
    rw [keep40,keep36 _ (by decide),keep32 _ (by decide),q28]
  refine branchLT ha H40 6 11 8 48 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode40 a.preset _ H40.board) rfl _ _ ?_
  intro u44 s44 H44 keep44
  rw [q40,keep40 6,val36] at H44
  by_cases c40 : headSlot m a + addr (epoch a.preset) < slot m a
  · rw [ite_eq_left c40] at H44 ⊢
    exact found ha he _ _ H44 0 (by decide) (by rw [keep44];exact zero40)
  rw [ite_eq_right c40] at H44 ⊢
  exact yes ha he H44


private theorem checkSlot {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {u16 : SailMachine} {s16 : CPU} (H16 : Ready e 16 u16 s16)
    (zero16 : s16.reg 7 = 0) (query : s16.reg 11 = addr a.slot) :
    let route : Path := if slot m a < earliest m a then .early else
      if headSlot m a + addr (epoch a.preset) < headSlot m a then .wrap
      else if headSlot m a + addr (epoch a.preset) < slot m a then .late else .covered
    let done := finishLog e a 48
    let yes := quiet e 44 :: done
    let last := quiet e 40 :: (if route = .late then done else yes)
    let check := readLog e 28 (a.peer+104) :: quiet e 32 :: quiet e 36 ::
      (if route = .wrap then yes else last)
    Runs e m a u16 s16 route.flag (readLog e 16 a.slot :: readLog e 20 (a.peer+112) :: quiet e 24 ::
      (if route = .early then done else check)) := by
  dsimp only
  have peer {i u s} (h : Ready e i u s) : s.reg 10 = addr a.peer := by
    exact (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  refine putStep ha H16 (readAt 11 11 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode16 a.preset _ H16.board) rfl 11 (by decide) (addr (u64At m a.slot)) [⟨false,addr a.slot,8⟩] ?_ _ _ ?_
  · exact loadField ha H16.agree H16.board 11 a.slot 8 query (H16.mem.trans (funext ha.2.1.memory))
      he.slotFit he.slotAligned ha.2.2.2.1 (fun _ h => Or.inr h)
      11 0 (by decide) (by decide)
  intro u20 s20 H20 val20 keep20
  refine putStep ha H20 (readAt 5 10 112) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode20 a.preset _ H20.board) rfl 5 (by decide) (addr (u64At m (a.peer+112))) [⟨false,addr (a.peer+112),8⟩] ?_ _ _ ?_
  · exact loadField ha H20.agree H20.board 10 a.peer 240 (peer H20) (H20.mem.trans (funext ha.2.1.memory))
      he.peerFit he.peerAligned ha.2.2.1 (fun _ h => Or.inl h)
      5 112 (by decide) (by decide)
  intro u24 s24 H24 val24 keep24
  have zero24 : s24.reg 7 = 0 := by rw [keep24 _ (by decide),keep20 _ (by decide),zero16]
  have q24 : s24.reg 11 = slot m a := by rw [keep24 _ (by decide),val20]
  refine branchLT ha H24 11 5 24 48 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode24 a.preset _ H24.board) rfl _ _ ?_
  intro u28 s28 H28 keep28
  rw [q24,val24] at H28
  by_cases c24 : slot m a < earliest m a
  · rw [ite_eq_left c24] at H28 ⊢
    exact found ha he _ _ H28 0 (by decide) (by rw [keep28];exact zero24)
  rw [ite_eq_right c24] at H28 ⊢
  have skip24 : (if headSlot m a + addr (epoch a.preset) < headSlot m a then Path.wrap else (if headSlot m a + addr (epoch a.preset) < slot m a then Path.late else Path.covered)) ≠ Path.early := by
    repeat' first | split | exact (by decide)
  rw [ite_eq_right skip24]
  exact lastCheck ha he H28 (by rw [keep28];exact zero24) (by rw [keep28];exact q24)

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
  have peer {i u s} (h : Ready e i u s) : s.reg 10 = addr a.peer := by
    exact (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  rw [ref_eq,footprint,path,pathOf,events]
  refine putStep ha H0 (addi 7 0 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode0 a.preset _ H0.board) rfl 7 (by decide) (0) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m0 s0 H0.agree H0.board 7 0 0
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u4 s4 H4 val4 keep4
  refine putStep ha H4 (readAt 5 10 16) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode4 a.preset _ H4.board) rfl 5 (by decide) (addr (u64At m (a.peer+16))) [⟨false,addr (a.peer+16),8⟩] ?_ _ _ ?_
  · exact loadField ha H4.agree H4.board 10 a.peer 240 (peer H4) (H4.mem.trans (funext ha.2.1.memory))
      he.peerFit he.peerAligned ha.2.2.1 (fun _ h => Or.inl h)
      5 16 (by decide) (by decide)
  intro u8 s8 H8 val8 keep8
  refine putStep ha H8 (mask) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode8 a.preset _ H8.board) rfl 5 (by decide) (s8.reg 5 &&& 1) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := lantern_node_size.retireAndi u8 s8 H8.agree H8.board 5 5 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u12 s12 H12 val12 keep12
  have zero12 : s12.reg 7 = 0 := by rw [keep12 _ (by decide),keep8 _ (by decide),val4]
  refine branchEq ha H12 5 0 36 48 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode12 a.preset _ H12.board) rfl _ _ ?_
  intro u16 s16 H16 keep16
  rw [val12,val8,show s12.reg 0 = 0 from rfl] at H16
  by_cases c12 : flags m a &&& 1 = 0
  · rw [ite_eq_left c12] at H16 ⊢
    exact found ha he _ _ H16 0 (by decide) (by rw [keep16];exact zero12)
  rw [ite_eq_right c12] at H16 ⊢
  have skip12 : (if slot m a < earliest m a then Path.early else (if headSlot m a + addr (epoch a.preset) < headSlot m a then Path.wrap else (if headSlot m a + addr (epoch a.preset) < slot m a then Path.late else Path.covered))) ≠ Path.absent := by
    repeat' first | split | exact (by decide)
  rw [ite_eq_right skip12]
  have query : s16.reg 11 = addr a.slot := by
    rw [keep16,keep12 _ (by decide),keep8 _ (by decide),keep4 _ (by decide)]
    exact h.argRegs 1 (by simp [argsList])
  exact checkSlot ha he H16 (by rw [keep16];exact zero12) query

end Lantern.Proofs.RISCV64.NodePeerServes
