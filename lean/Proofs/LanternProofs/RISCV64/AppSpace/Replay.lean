import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.AppSpace.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppSpace

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppSpace
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 32) :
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 7 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (mL : SailMachine) (sL : CPU) (init : Ready e 64 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 64) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 64 (by decide) (by decide) pcL
    publish (by decide) (decode64 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 68 := advanceAt (s := sL) (i := 64) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 68 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode68 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 70 := advanceAt (s := s1) (i := 68) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 70 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode70 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 64,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 68 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 70 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 70] := by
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

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 10 ∨ r = 11 ∨ r = 7)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem loadByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a)
    (rd base : Reg) (p : Nat) (ptr : s.reg base = addr p) (read : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) rd ((m (addr p)).zeroExtend 64)
    ∃ v, (retireScalar 4 (octet rd base)).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧ cpuStep s (octet rd base) = t ∧
      accesses s (octet rd base) = [⟨false,addr p,1⟩] := by
  intro t
  have loc : s.reg base + (0#12).signExtend 64 = addr p := (BitVec.add_zero _).trans ptr
  have perm := ha.2.1.readPerm _ read
  have win : RAMWindow (s.reg base + (0#12).signExtend 64) 1 := loc.symm ▸ ha.1.readableRAM _ perm
  have allowed : canReadSpan e.canRead (s.reg base + (0#12).signExtend 64) 1 = true := by
    rw [loc];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s base rd 0 true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win allowed
  obtain ⟨v,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 (octet rd base) rd _ run
  have val : s.mem (s.reg base + (0#12).signExtend 64) = m (addr p) := by
    rw [loc,h.mem,ha.2.1.memory]
  refine ⟨v,rt,bd,?_,sys,?_,congrArg (fun q => [DataAccess.mk false q 1]) loc⟩
  · unfold t;rw [← val];exact ag
  · unfold t;rw [← val];rfl

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p + i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private theorem branchEq {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 72) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r = s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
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
    (room : i+4 ≤ 72) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r ≠ s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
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
    (ins : instruction) (room : i+4 ≤ 72) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 11 ∨ rd = 10)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (result : Nat) (log : List Event)
    (next : ∀ w t, Ready e (i+4) w t → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t result log) :
    Runs e m a u s result (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩



def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 12 :: finishLog e a 64
  | n+1 =>
    let more := quiet e 52 :: quiet e 56 :: quiet e 60 :: scan e m a (i+1) n
    quiet e 12 :: byteLog e 16 (a.left + i) ::
      quiet e 20 :: quiet e 24 :: (if tag m a i = 32 then more else
      quiet e 28 :: quiet e 32 :: (if tag m a i = 9 then more else
      quiet e 36 :: quiet e 40 :: (if tag m a i = 10 then more else
      quiet e 44 :: quiet e 48 :: (if tag m a i = 13 then more else finishLog e a 64))))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: readLog e 4 (a.query+8) :: quiet e 8 ::
  scan e m a a.start (a.count-a.start)


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e 12 u s → s.reg 10 = addr (a.left + i) → s.reg 5 = addr i → s.reg 6 = addr a.count →
    Runs e m a u s (skip m a i n) (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i n : Nat} (next : Chain e m a (i+1) n)
    {u52 s52} (H52 : Ready e 52 u52 s52)
    (l : s52.reg 10 = addr (a.left + i)) (idx : s52.reg 5 = addr i) (cnt : s52.reg 6 = addr a.count) :
    Runs e m a u52 s52 (skip m a (i+1) n)
      (quiet e 52 :: quiet e 56 :: quiet e 60 :: scan e m a (i+1) n) := by
  refine putStep ha H52 (addi 10 10 1) (by decide) (by decide) (by decide)
    (decode52 _ H52.board) rfl 10 (by decide) (s52.reg 10 + 1) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u52 s52 H52.agree H52.board 10 10 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u56 s56 H56 val56 keep56
  change Ready e 56 u56 s56 at H56
  refine putStep ha H56 (addi 5 5 1) (by decide) (by decide) (by decide)
    (decode56 _ H56.board) rfl 5 (by decide) (s56.reg 5 + 1) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u56 s56 H56.agree H56.board 5 5 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u60 s60 H60 val60 keep60
  change Ready e 60 u60 s60 at H60
  refine branchEq ha H60 0 0 (-48) 12 (by decide) (by decide)
    (by decide) (by decide) (decode60 _ H60.board) rfl _ _ ?_
  intro u64 s64 H64 keep64
  rw [ite_eq_left rfl] at H64
  refine next _ _ H64 ?_ ?_ ?_
  · rw [keep64,keep60 10 (by decide),val56,l,← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  · rw [keep64,val60,keep56 5 (by decide),idx]
    exact (BitVec.ofNat_add ..).symm
  · rw [keep64,keep60 6 (by decide),keep56 6 (by decide),cnt]

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i : Nat) (fit : i+n = a.count) : Chain e m a i n := by
  have bound := countBound he
  induction n generalizing i with
  | zero =>
    intro u12 s12 H12 l idx cnt
    rw [scan,skip]
    refine branchEq ha H12 5 6 (52) 64 (by decide) (by decide)
      (by decide) (by decide) (decode12 _ H12.board) rfl _ _ ?_
    intro u16 s16 H16 keep16
    rw [idx,cnt,ite_eq_left (congrArg addr (by omega : i = a.count))] at H16
    exact found ha he _ _ H16 i (by omega) ((keep16 5).trans idx)
  | succ n ih =>
    intro u12 s12 H12 l idx cnt
    rw [scan,skip_step]
    simp only [tag_is m a i 32 (by decide),tag_is m a i 9 (by decide),
      tag_is m a i 10 (by decide),tag_is m a i 13 (by decide)]
    have next := ih (i+1) (by omega)
    have ne : addr i ≠ addr a.count := by
      intro e
      have v := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64)] at v
      omega
    refine branchEq ha H12 5 6 (52) 64 (by decide) (by decide)
      (by decide) (by decide) (decode12 _ H12.board) rfl _ _ ?_
    intro u16 s16 H16 keep16
    rw [idx,cnt,ite_eq_right ne] at H16
    refine putStep ha H16 (octet 7 10) (by decide) (by decide) (by decide)
      (decode16 _ H16.board) rfl 7 (by decide) (oct m a i) [⟨false,addr (a.left + i),1⟩] ?_ _ _ ?_
    · exact loadByte H16 ha 7 10 (a.left + i) ((keep16 10).trans l)
        (Or.inl (byteWithin he.leftFit (by omega)))
    intro u20 s20 H20 val20 keep20
    change Ready e 20 u20 s20 at H20
    refine putStep ha H20 (addi 11 0 32) (by decide) (by decide) (by decide)
      (decode20 _ H20.board) rfl 11 (by decide) (32) [] ?_ _ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u20 s20 H20.agree H20.board 11 0 32
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u24 s24 H24 val24 keep24
    change Ready e 24 u24 s24 at H24
    refine branchEq ha H24 7 11 (28) 52 (by decide) (by decide)
      (by decide) (by decide) (decode24 _ H24.board) rfl _ _ ?_
    intro u28 s28 H28 keep28
    have v20 : s24.reg 7 = oct m a i := (by rw [keep24 7 (by decide), val20])
    rw [v20,val24] at H28
    by_cases b32 : oct m a i = 32
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 32 (by decide)).mpr b32];decide
      rw [ite_eq_right nz,ite_eq_left b32]
      rw [ite_eq_left b32] at H28
      exact advance ha next H28
        (by rw [keep28 10, keep24 10 (by decide), keep20 10 (by decide), keep16 10, l])
        (by rw [keep28 5, keep24 5 (by decide), keep20 5 (by decide), keep16 5, idx])
        (by rw [keep28 6, keep24 6 (by decide), keep20 6 (by decide), keep16 6, cnt])
    rw [ite_eq_right b32]
    rw [ite_eq_right b32] at H28
    refine putStep ha H28 (addi 11 0 9) (by decide) (by decide) (by decide)
      (decode28 _ H28.board) rfl 11 (by decide) (9) [] ?_ _ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u28 s28 H28.agree H28.board 11 0 9
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u32 s32 H32 val32 keep32
    change Ready e 32 u32 s32 at H32
    refine branchEq ha H32 7 11 (20) 52 (by decide) (by decide)
      (by decide) (by decide) (decode32 _ H32.board) rfl _ _ ?_
    intro u36 s36 H36 keep36
    have v28 : s32.reg 7 = oct m a i := (by rw [keep32 7 (by decide), keep28 7, keep24 7 (by decide), val20])
    rw [v28,val32] at H36
    by_cases b9 : oct m a i = 9
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 9 (by decide)).mpr b9];decide
      rw [ite_eq_right nz,ite_eq_left b9]
      rw [ite_eq_left b9] at H36
      exact advance ha next H36
        (by rw [keep36 10, keep32 10 (by decide), keep28 10, keep24 10 (by decide), keep20 10 (by decide), keep16 10, l])
        (by rw [keep36 5, keep32 5 (by decide), keep28 5, keep24 5 (by decide), keep20 5 (by decide), keep16 5, idx])
        (by rw [keep36 6, keep32 6 (by decide), keep28 6, keep24 6 (by decide), keep20 6 (by decide), keep16 6, cnt])
    rw [ite_eq_right b9]
    rw [ite_eq_right b9] at H36
    refine putStep ha H36 (addi 11 0 10) (by decide) (by decide) (by decide)
      (decode36 _ H36.board) rfl 11 (by decide) (10) [] ?_ _ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u36 s36 H36.agree H36.board 11 0 10
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u40 s40 H40 val40 keep40
    change Ready e 40 u40 s40 at H40
    refine branchEq ha H40 7 11 (12) 52 (by decide) (by decide)
      (by decide) (by decide) (decode40 _ H40.board) rfl _ _ ?_
    intro u44 s44 H44 keep44
    have v36 : s40.reg 7 = oct m a i := (by rw [keep40 7 (by decide), keep36 7, keep32 7 (by decide), keep28 7, keep24 7 (by decide), val20])
    rw [v36,val40] at H44
    by_cases b10 : oct m a i = 10
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 10 (by decide)).mpr b10];decide
      rw [ite_eq_right nz,ite_eq_left b10]
      rw [ite_eq_left b10] at H44
      exact advance ha next H44
        (by rw [keep44 10, keep40 10 (by decide), keep36 10, keep32 10 (by decide), keep28 10, keep24 10 (by decide), keep20 10 (by decide), keep16 10, l])
        (by rw [keep44 5, keep40 5 (by decide), keep36 5, keep32 5 (by decide), keep28 5, keep24 5 (by decide), keep20 5 (by decide), keep16 5, idx])
        (by rw [keep44 6, keep40 6 (by decide), keep36 6, keep32 6 (by decide), keep28 6, keep24 6 (by decide), keep20 6 (by decide), keep16 6, cnt])
    rw [ite_eq_right b10]
    rw [ite_eq_right b10] at H44
    refine putStep ha H44 (addi 11 0 13) (by decide) (by decide) (by decide)
      (decode44 _ H44.board) rfl 11 (by decide) (13) [] ?_ _ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u44 s44 H44.agree H44.board 11 0 13
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u48 s48 H48 val48 keep48
    change Ready e 48 u48 s48 at H48
    refine branchNe ha H48 7 11 (16) 64 (by decide) (by decide)
      (by decide) (by decide) (decode48 _ H48.board) rfl _ _ ?_
    intro u52 s52 H52 keep52
    have v44 : s48.reg 7 = oct m a i := (by rw [keep48 7 (by decide), keep44 7, keep40 7 (by decide), keep36 7, keep32 7 (by decide), keep28 7, keep24 7 (by decide), val20])
    rw [v44,val48] at H52
    by_cases b13 : oct m a i = 13
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 13 (by decide)).mpr b13];decide
      rw [ite_eq_right nz,ite_eq_left b13]
      rw [ite_eq_right (show ¬ oct m a i ≠ 13 from fun h => h b13)] at H52
      exact advance ha next H52
        (by rw [keep52 10, keep48 10 (by decide), keep44 10, keep40 10 (by decide), keep36 10, keep32 10 (by decide), keep28 10, keep24 10 (by decide), keep20 10 (by decide), keep16 10, l])
        (by rw [keep52 5, keep48 5 (by decide), keep44 5, keep40 5 (by decide), keep36 5, keep32 5 (by decide), keep28 5, keep24 5 (by decide), keep20 5 (by decide), keep16 5, idx])
        (by rw [keep52 6, keep48 6 (by decide), keep44 6, keep40 6 (by decide), keep36 6, keep32 6 (by decide), keep28 6, keep24 6 (by decide), keep20 6 (by decide), keep16 6, cnt])
    rw [ite_eq_right b13]
    rw [ite_eq_left b13] at H52
    rw [ite_eq_left ((tag_zero m a i).mpr ⟨b32,b9,b10,b13⟩)]
    exact found ha he _ _ H52 i (by omega) (by rw [keep52 5, keep48 5 (by decide), keep44 5, keep40 5 (by decide), keep36 5, keep32 5 (by decide), keep28 5, keep24 5 (by decide), keep20 5 (by decide), keep16 5, idx])

private theorem start {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.sail e.cpu (ref m a) (footprint e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let u0 := e.sail
  have ag0 : StateAgrees e.canRead u0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard u0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have H0 : Ready e 0 u0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have q : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have mem : s0.mem = m := funext h.memory
  refine putStep ha H0 (readAt 5 11 0) (by decide) (by decide) (by decide)
    (decode0 _ H0.board) rfl 5 (by decide) (addr (u64At m (a.query+0))) [⟨false,addr (a.query+0),8⟩] ?_ _ _ ?_
  · exact loadField ha H0.agree H0.board 11 a.query 16 q
      (H0.mem.trans (funext h.memory)) he.queryFit he.queryAligned ha.2.2.2.1
      (fun _ hq => Or.inr hq) 5 0 (by decide) (by decide)
  intro u4 s4 H4 val4 keep4
  change Ready e 4 u4 s4 at H4
  refine putStep ha H4 (readAt 6 11 8) (by decide) (by decide) (by decide)
    (decode4 _ H4.board) rfl 6 (by decide) (addr (u64At m (a.query+8))) [⟨false,addr (a.query+8),8⟩] ?_ _ _ ?_
  · exact loadField ha H4.agree H4.board 11 a.query 16 ((keep4 11 (by decide)).trans q)
      (H4.mem.trans (funext h.memory)) he.queryFit he.queryAligned ha.2.2.2.1
      (fun _ hq => Or.inr hq) 6 8 (by decide) (by decide)
  intro u8 s8 H8 val8 keep8
  change Ready e 8 u8 s8 at H8
  refine putStep ha H8 (alu 10 10 5 .ADD) (by decide) (by decide) (by decide)
    (decode8 _ H8.board) rfl 10 (by decide) (s8.reg 10 + s8.reg 5) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd u8 s8 H8.agree H8.board 10 10 5
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u12 s12 H12 val12 keep12
  change Ready e 12 u12 s12 at H12
  have left : s0.reg 10 = addr a.left := h.argRegs 0 (by simp [argsList])
  have le := he.ordered
  refine loop ha he (a.count-a.start) a.start (by omega) _ _ H12 ?_ ?_ ?_
  · rw [val12,keep8 10 (by decide),keep4 10 (by decide),left,
      keep8 5 (by decide),val4,Nat.add_zero,he.startEq,← BitVec.ofNat_add]
  · rw [keep12 5 (by decide),keep8 5 (by decide),val4,Nat.add_zero,he.startEq]
  · rw [keep12 6 (by decide),val8,he.countEq]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨f,walk,abi,sys,status,out,frame⟩ := start ha he
  exact ⟨f,walk,⟨abi,sys⟩,⟨status,out⟩,frame⟩

end Lantern.Proofs.RISCV64.AppSpace
