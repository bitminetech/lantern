import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_queue_excess_active_balance.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_queue_excess_active_balance

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.QueueExcessActiveBalance
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro i dest
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [ptr,show addr (p+off) = addr p + addr off from BitVec.ofNat_add ..]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (read _ (addr_within_sub hf ok hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At s.mem (p + off)) := by
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr

private structure Ready (e : Env) (p : Shape) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post m a (f.cpu.reg 10).toNat f.cpu.mem

def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩

private def Fragment (e : Env) (u : SailMachine) (s : CPU)
    (v : SailMachine) (t : CPU) (ev : Event) :=
  (∀ mf sf es, SailWalk e.canRead v t mf sf es → SailWalk e.canRead u s mf sf (ev :: es)) ∧
    SystemRegistersAgree u v

variable {e : Env} {u v : SailMachine} {s t : CPU} {k : Nat} {ev : Event}
  {m : Lantern.Reference.Memory} {a : Args}

private theorem Fragment.pre (frag : Fragment e u s v t ev) {log : List Event}
    (run : Runs e m a v t log) : Runs e m a u s (ev :: log) := by
  obtain ⟨f,walk,returned,sys,post⟩ := run
  exact ⟨f,frag.1 _ _ _ walk,returned,frag.2.trans sys,post⟩

private theorem Ready.unchanged (h : Ready e p k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ lengthOf p) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11)

private theorem read (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (shape a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e (shape a) (k+4) v dest ∧ Write s.mem p val post := by
  intro post dest
  have aligned : (addr p).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
    exact hal
  have rt : Retired e.canRead u s 4 (publish src base off) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 src base off (ptr.symm ▸ ram) (ptr.symm ▸ aligned)
  have cpu : cpuStep s (publish src base off) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg src) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish src base off),none⟩ : Event) = writeLog e k p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within p 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed (shape a) e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (allow _ w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec rt rfl cpu obs (j := k+4)
    (advanceAt (s := s) (i := k) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved

set_option maxHeartbeats 1800000
private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (wide : isRVC (half p k) = false) (dec : Dec32 p u k wideRet) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireWide u s h.agree h.board even
  have step := step32 h.agree h.board h.code k evenK lim h.pc wideRet wide dec rt
  let final : Final := ⟨v,cpuStep s wideRet⟩
  have obs : (⟨s.pc,s.reg 2,accesses s wideRet,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl

private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : a.state ≤ x) (hi : x+8 ≤ a.state+a.extent) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.1.offset (by omega)

private theorem finish (ha : admitted e m a) (h : Ready e p k u s) {status : Nat} (small : status < 2^64) (ok : Post m a status s.mem)
    (even : k%2 = 0) (lim : k+8 ≤ lengthOf p) (wide : isRVC (half p k) = false)
    (wide' : isRVC (half p (k+4)) = false) {imm : BitVec 12} (val : imm.signExtend 64 = addr status) (zero : Dec32 p u k (addi 10 0 imm))
    (ret : ∀ v, ScalarBoard v → Dec32 p v (k+4) wideRet) :
    Runs e m a u s [quiet e k,quiet e (k+4)] := by
  obtain ⟨v,t,hv⟩ := setReg h even (by omega) _ wide zero
    (retireAddi _ _ h.agree h.board _ _ _) rfl 10 (addr status) (by decide) (by change cpuPut _ 10 ((0 : Addr) + imm.signExtend 64) = _;rw [val];exact congrArg (cpuPut (cpuAdvance s 4) 10) (BitVec.zero_add _))
    (ev := quiet e k) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact t.pre (closeWide ha hv (by rw [putSelf _ _ _ _ (by decide)];rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact ok)
    (by omega) lim wide' (ret v hv.board))
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]
def padLog (e : Env) (a : Args) := writeLog e 228 (dst a+8*10) :: quiet e 232 :: writeLog e 236 (dst a+8*11) :: writeLog e 240 (dst a+8*12) :: writeLog e 244 (dst a+8*13) :: writeLog e 248 (dst a+8*14) :: writeLog e 252 (dst a+8*15) :: writeLog e 256 (dst a+8*16) :: writeLog e 260 (dst a+8*17) :: writeLog e 264 (dst a+8*18) :: writeLog e 268 (dst a+8*19) :: writeLog e 272 (dst a+8*20) :: writeLog e 276 (dst a+8*21) :: writeLog e 280 (dst a+8*22) :: writeLog e 284 (dst a+8*23) :: quiet e 288 :: quiet e 292 :: []
def copyLog (e : Env) (a : Args) := readLog e 148 (src a+8*0) :: writeLog e 152 (dst a+8*0) :: readLog e 156 (src a+8*1) :: writeLog e 160 (dst a+8*1) :: readLog e 164 (src a+8*2) :: writeLog e 168 (dst a+8*2) :: readLog e 172 (src a+8*3) :: writeLog e 176 (dst a+8*3) :: readLog e 180 (src a+8*4) :: writeLog e 184 (dst a+8*4) :: readLog e 188 (src a+8*5) :: writeLog e 192 (dst a+8*5) :: readLog e 196 (src a+8*6) :: writeLog e 200 (dst a+8*6) :: readLog e 204 (src a+8*7) :: writeLog e 208 (dst a+8*7) :: readLog e 212 (src a+8*8) :: writeLog e 216 (dst a+8*8) :: readLog e 220 (src a+8*9) :: writeLog e 224 (dst a+8*9) :: padLog e a
def commitLog (e : Env) (a : Args) := quiet e 112 :: writeLog e 116 (base a+8) :: writeLog e 120 (cell a) :: quiet e 124 :: readLog e 128 (valRef a) :: quiet e 132 :: quiet e 136 :: quiet e 140 :: quiet e 144 :: copyLog e a
def roomLog (e : Env) (a : Args) := quiet e 84 :: quiet e 88 :: quiet e 92 :: quiet e 96 :: quiet e 100 ::
  (if 192 ≤ room a then commitLog e a else [quiet e 104,quiet e 108])
def capLog (e : Env) (a : Args) := quiet e 56 :: quiet e 60 :: readLog e 64 (base a) :: readLog e 68 (base a+8) :: readLog e 72 (base a+16) :: quiet e 76 :: quiet e 80 ::
  (if a.count >>> (shape a).bits = 0 then roomLog e a else [quiet e 104,quiet e 108])
def footprint (e : Env) (_ : Memory) (a : Args) := readLog e 0 (a.index) :: quiet e 4 :: quiet e 8 :: readLog e 12 (header a) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (cell a) :: quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 ::
  (if threshold < a.balance then capLog e a else [quiet e 48,quiet e 52])

private theorem pad (ha : admitted e m a) (he : Entry m a)
    (s228 : CPU) (H228 : Ready e (shape a) 228 u s228)
    (x15 : s228.reg 15 = addr (dst a))
    (x13 : s228.reg 13 = addr (a.balance-threshold))
    (ok : Good a) (pref : Filled m a 10 s228.mem) :
    Runs e m a u s228 (padLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  have space := he.space ok
  have hd : dst a % 8 = 0 := by have := he.startAligned;unfold dst offset;omega
  obtain ⟨u232,f228,H232,w228⟩ := write (s := s228) ha H228 (by decide) (by unfold lengthOf;decide)
    13 15 80 (dst a+8*10) (a.balance-threshold) (by
      have reg228 : s228.reg 15 = addr (dst a) := x15
      change s228.reg 15 + addr 80 = _
      rw [reg228,← BitVec.ofNat_add] <;> rfl) (x13)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by omega)
    (fun _ hq => ok.data (i := 10) (by decide) hq) (by cases (shape a) <;> decide) (decode228 _ _ H228.board)
  let s232 := {cpuAdvance s228 4 with mem := store64Mem s228.mem (addr (dst a+8*10)) (addr (a.balance-threshold))}
  have p11 : Filled m a 11 s232.mem := by
    apply pref.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 10 = a.balance-threshold by simp [QueueExcessActiveBalance.word]]
    exact w228
  obtain ⟨u236,f232,H236⟩ := setReg (s := s232) H232 (by decide) (by unfold lengthOf;decide) (addi 7 0 192)
    (by cases (shape a) <;> decide) (decode232 _ _ H232.board) (retireAddi _ _ H232.agree H232.board _ _ _) rfl
    7 (addr 192) (by decide) (rfl)
    (ev := quiet e 232) (Event.mk.injEq .. |>.mpr ⟨H232.pc,H232.sp,rfl,rfl⟩)
  let s236 := cpuPut (cpuAdvance s232 4) 7 (addr 192)
  obtain ⟨u240,f236,H240,w236⟩ := write (s := s236) ha H236 (by decide) (by unfold lengthOf;decide)
    7 15 88 (dst a+8*11) (192) (by
      have reg236 : s236.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s236.reg 15 + addr 88 = _
      rw [reg236,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 11) (by decide) hq) (by cases (shape a) <;> decide) (decode236 _ _ H236.board)
  let s240 := {cpuAdvance s236 4 with mem := store64Mem s236.mem (addr (dst a+8*11)) (addr (192))}
  have p12 : Filled m a 12 s240.mem := by
    apply p11.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 11 = 192 by simp [QueueExcessActiveBalance.word]]
    exact w236
  obtain ⟨u244,f240,H244,w240⟩ := write (s := s240) ha H240 (by decide) (by unfold lengthOf;decide)
    0 15 96 (dst a+8*12) (0) (by
      have reg240 : s240.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s240.reg 15 + addr 96 = _
      rw [reg240,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 12) (by decide) hq) (by cases (shape a) <;> decide) (decode240 _ _ H240.board)
  let s244 := {cpuAdvance s240 4 with mem := store64Mem s240.mem (addr (dst a+8*12)) (addr (0))}
  have p13 : Filled m a 13 s244.mem := by
    apply p12.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 12 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w240
  obtain ⟨u248,f244,H248,w244⟩ := write (s := s244) ha H244 (by decide) (by unfold lengthOf;decide)
    0 15 104 (dst a+8*13) (0) (by
      have reg244 : s244.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s244.reg 15 + addr 104 = _
      rw [reg244,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 13) (by decide) hq) (by cases (shape a) <;> decide) (decode244 _ _ H244.board)
  let s248 := {cpuAdvance s244 4 with mem := store64Mem s244.mem (addr (dst a+8*13)) (addr (0))}
  have p14 : Filled m a 14 s248.mem := by
    apply p13.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 13 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w244
  obtain ⟨u252,f248,H252,w248⟩ := write (s := s248) ha H248 (by decide) (by unfold lengthOf;decide)
    0 15 112 (dst a+8*14) (0) (by
      have reg248 : s248.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s248.reg 15 + addr 112 = _
      rw [reg248,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 14) (by decide) hq) (by cases (shape a) <;> decide) (decode248 _ _ H248.board)
  let s252 := {cpuAdvance s248 4 with mem := store64Mem s248.mem (addr (dst a+8*14)) (addr (0))}
  have p15 : Filled m a 15 s252.mem := by
    apply p14.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 14 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w248
  obtain ⟨u256,f252,H256,w252⟩ := write (s := s252) ha H252 (by decide) (by unfold lengthOf;decide)
    0 15 120 (dst a+8*15) (0) (by
      have reg252 : s252.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s252.reg 15 + addr 120 = _
      rw [reg252,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 15) (by decide) hq) (by cases (shape a) <;> decide) (decode252 _ _ H252.board)
  let s256 := {cpuAdvance s252 4 with mem := store64Mem s252.mem (addr (dst a+8*15)) (addr (0))}
  have p16 : Filled m a 16 s256.mem := by
    apply p15.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 15 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w252
  obtain ⟨u260,f256,H260,w256⟩ := write (s := s256) ha H256 (by decide) (by unfold lengthOf;decide)
    0 15 128 (dst a+8*16) (0) (by
      have reg256 : s256.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s256.reg 15 + addr 128 = _
      rw [reg256,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 16) (by decide) hq) (by cases (shape a) <;> decide) (decode256 _ _ H256.board)
  let s260 := {cpuAdvance s256 4 with mem := store64Mem s256.mem (addr (dst a+8*16)) (addr (0))}
  have p17 : Filled m a 17 s260.mem := by
    apply p16.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 16 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w256
  obtain ⟨u264,f260,H264,w260⟩ := write (s := s260) ha H260 (by decide) (by unfold lengthOf;decide)
    0 15 136 (dst a+8*17) (0) (by
      have reg260 : s260.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s260.reg 15 + addr 136 = _
      rw [reg260,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 17) (by decide) hq) (by cases (shape a) <;> decide) (decode260 _ _ H260.board)
  let s264 := {cpuAdvance s260 4 with mem := store64Mem s260.mem (addr (dst a+8*17)) (addr (0))}
  have p18 : Filled m a 18 s264.mem := by
    apply p17.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 17 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w260
  obtain ⟨u268,f264,H268,w264⟩ := write (s := s264) ha H264 (by decide) (by unfold lengthOf;decide)
    0 15 144 (dst a+8*18) (0) (by
      have reg264 : s264.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s264.reg 15 + addr 144 = _
      rw [reg264,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 18) (by decide) hq) (by cases (shape a) <;> decide) (decode264 _ _ H264.board)
  let s268 := {cpuAdvance s264 4 with mem := store64Mem s264.mem (addr (dst a+8*18)) (addr (0))}
  have p19 : Filled m a 19 s268.mem := by
    apply p18.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 18 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w264
  obtain ⟨u272,f268,H272,w268⟩ := write (s := s268) ha H268 (by decide) (by unfold lengthOf;decide)
    0 15 152 (dst a+8*19) (0) (by
      have reg268 : s268.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s268.reg 15 + addr 152 = _
      rw [reg268,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 19) (by decide) hq) (by cases (shape a) <;> decide) (decode268 _ _ H268.board)
  let s272 := {cpuAdvance s268 4 with mem := store64Mem s268.mem (addr (dst a+8*19)) (addr (0))}
  have p20 : Filled m a 20 s272.mem := by
    apply p19.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 19 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w268
  obtain ⟨u276,f272,H276,w272⟩ := write (s := s272) ha H272 (by decide) (by unfold lengthOf;decide)
    0 15 160 (dst a+8*20) (0) (by
      have reg272 : s272.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s272.reg 15 + addr 160 = _
      rw [reg272,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 20) (by decide) hq) (by cases (shape a) <;> decide) (decode272 _ _ H272.board)
  let s276 := {cpuAdvance s272 4 with mem := store64Mem s272.mem (addr (dst a+8*20)) (addr (0))}
  have p21 : Filled m a 21 s276.mem := by
    apply p20.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 20 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w272
  obtain ⟨u280,f276,H280,w276⟩ := write (s := s276) ha H276 (by decide) (by unfold lengthOf;decide)
    0 15 168 (dst a+8*21) (0) (by
      have reg276 : s276.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s276.reg 15 + addr 168 = _
      rw [reg276,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 21) (by decide) hq) (by cases (shape a) <;> decide) (decode276 _ _ H276.board)
  let s280 := {cpuAdvance s276 4 with mem := store64Mem s276.mem (addr (dst a+8*21)) (addr (0))}
  have p22 : Filled m a 22 s280.mem := by
    apply p21.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 21 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w276
  obtain ⟨u284,f280,H284,w280⟩ := write (s := s280) ha H280 (by decide) (by unfold lengthOf;decide)
    0 15 176 (dst a+8*22) (0) (by
      have reg280 : s280.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s280.reg 15 + addr 176 = _
      rw [reg280,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 22) (by decide) hq) (by cases (shape a) <;> decide) (decode280 _ _ H280.board)
  let s284 := {cpuAdvance s280 4 with mem := store64Mem s280.mem (addr (dst a+8*22)) (addr (0))}
  have p23 : Filled m a 23 s284.mem := by
    apply p22.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 22 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w280
  obtain ⟨u288,f284,H288,w284⟩ := write (s := s284) ha H284 (by decide) (by unfold lengthOf;decide)
    0 15 184 (dst a+8*23) (0) (by
      have reg284 : s284.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s284.reg 15 + addr 184 = _
      rw [reg284,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.data (i := 23) (by decide) hq) (by cases (shape a) <;> decide) (decode284 _ _ H284.board)
  let s288 := {cpuAdvance s284 4 with mem := store64Mem s284.mem (addr (dst a+8*23)) (addr (0))}
  have p24 : Filled m a 24 s288.mem := by
    apply p23.next he ok (by decide)
    rw [show QueueExcessActiveBalance.word m a 23 = 0 by simp [QueueExcessActiveBalance.word]]
    exact w284
  have rest := finish ha H288 (status := 0) (by decide) (p24.finish he ok) (by decide) (by unfold lengthOf;decide) (by cases (shape a) <;> decide) (by cases (shape a) <;> decide) (imm := 0) rfl (decode288 _ _ H288.board) (decode292 _)
  exact f228.pre (f232.pre (f236.pre (f240.pre (f244.pre (f248.pre (f252.pre (f256.pre (f260.pre (f264.pre (f268.pre (f272.pre (f276.pre (f280.pre (f284.pre (rest)))))))))))))))

private theorem copy (ha : admitted e m a) (he : Entry m a)
    (s148 : CPU) (H148 : Ready e (shape a) 148 u s148)
    (x5 : s148.reg 5 = addr (src a))
    (x15 : s148.reg 15 = addr (dst a))
    (x13 : s148.reg 13 = addr (a.balance-threshold))
    (ok : Good a) (pref : Filled m a 0 s148.mem) :
    Runs e m a u s148 (copyLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  have space := he.space ok
  have hd : dst a % 8 = 0 := by have := he.startAligned;unfold dst offset;omega
  obtain ⟨u152,f148,H152⟩ := read (s := s148) ha H148 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*0) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 0 (by
      have reg148 : s148.reg 5 = addr (src a) := x5
      change s148.reg 5 + addr 0 = _
      rw [reg148,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode148 _ _ H148.board)
  let s152 := cpuPut (cpuAdvance s148 4) 7 (addr (u64At s148.mem (src a+8*0)))
  obtain ⟨u156,f152,H156,w152⟩ := write (s := s152) ha H152 (by decide) (by unfold lengthOf;decide)
    7 15 0 (dst a+8*0) (u64At s148.mem (src a+8*0)) (by
      have reg152 : s152.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s152.reg 15 + addr 0 = _
      rw [reg152,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 0) (by decide) hq) (by cases (shape a) <;> decide) (decode152 _ _ H152.board)
  let s156 := {cpuAdvance s152 4 with mem := store64Mem s152.mem (addr (dst a+8*0)) (addr (u64At s148.mem (src a+8*0)))}
  have c1 : Filled m a 1 s156.mem := pref.copy he ok (by decide) w152
  obtain ⟨u160,f156,H160⟩ := read (s := s156) ha H156 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*1) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 8 (by
      have reg156 : s156.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s156.reg 5 + addr 8 = _
      rw [reg156,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode156 _ _ H156.board)
  let s160 := cpuPut (cpuAdvance s156 4) 7 (addr (u64At s156.mem (src a+8*1)))
  obtain ⟨u164,f160,H164,w160⟩ := write (s := s160) ha H160 (by decide) (by unfold lengthOf;decide)
    7 15 8 (dst a+8*1) (u64At s156.mem (src a+8*1)) (by
      have reg160 : s160.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s160.reg 15 + addr 8 = _
      rw [reg160,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 1) (by decide) hq) (by cases (shape a) <;> decide) (decode160 _ _ H160.board)
  let s164 := {cpuAdvance s160 4 with mem := store64Mem s160.mem (addr (dst a+8*1)) (addr (u64At s156.mem (src a+8*1)))}
  have c2 : Filled m a 2 s164.mem := c1.copy he ok (by decide) w160
  obtain ⟨u168,f164,H168⟩ := read (s := s164) ha H164 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*2) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 16 (by
      have reg164 : s164.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s164.reg 5 + addr 16 = _
      rw [reg164,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode164 _ _ H164.board)
  let s168 := cpuPut (cpuAdvance s164 4) 7 (addr (u64At s164.mem (src a+8*2)))
  obtain ⟨u172,f168,H172,w168⟩ := write (s := s168) ha H168 (by decide) (by unfold lengthOf;decide)
    7 15 16 (dst a+8*2) (u64At s164.mem (src a+8*2)) (by
      have reg168 : s168.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s168.reg 15 + addr 16 = _
      rw [reg168,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 2) (by decide) hq) (by cases (shape a) <;> decide) (decode168 _ _ H168.board)
  let s172 := {cpuAdvance s168 4 with mem := store64Mem s168.mem (addr (dst a+8*2)) (addr (u64At s164.mem (src a+8*2)))}
  have c3 : Filled m a 3 s172.mem := c2.copy he ok (by decide) w168
  obtain ⟨u176,f172,H176⟩ := read (s := s172) ha H172 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*3) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 24 (by
      have reg172 : s172.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s172.reg 5 + addr 24 = _
      rw [reg172,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode172 _ _ H172.board)
  let s176 := cpuPut (cpuAdvance s172 4) 7 (addr (u64At s172.mem (src a+8*3)))
  obtain ⟨u180,f176,H180,w176⟩ := write (s := s176) ha H176 (by decide) (by unfold lengthOf;decide)
    7 15 24 (dst a+8*3) (u64At s172.mem (src a+8*3)) (by
      have reg176 : s176.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s176.reg 15 + addr 24 = _
      rw [reg176,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 3) (by decide) hq) (by cases (shape a) <;> decide) (decode176 _ _ H176.board)
  let s180 := {cpuAdvance s176 4 with mem := store64Mem s176.mem (addr (dst a+8*3)) (addr (u64At s172.mem (src a+8*3)))}
  have c4 : Filled m a 4 s180.mem := c3.copy he ok (by decide) w176
  obtain ⟨u184,f180,H184⟩ := read (s := s180) ha H180 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*4) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 32 (by
      have reg180 : s180.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s180.reg 5 + addr 32 = _
      rw [reg180,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode180 _ _ H180.board)
  let s184 := cpuPut (cpuAdvance s180 4) 7 (addr (u64At s180.mem (src a+8*4)))
  obtain ⟨u188,f184,H188,w184⟩ := write (s := s184) ha H184 (by decide) (by unfold lengthOf;decide)
    7 15 32 (dst a+8*4) (u64At s180.mem (src a+8*4)) (by
      have reg184 : s184.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s184.reg 15 + addr 32 = _
      rw [reg184,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 4) (by decide) hq) (by cases (shape a) <;> decide) (decode184 _ _ H184.board)
  let s188 := {cpuAdvance s184 4 with mem := store64Mem s184.mem (addr (dst a+8*4)) (addr (u64At s180.mem (src a+8*4)))}
  have c5 : Filled m a 5 s188.mem := c4.copy he ok (by decide) w184
  obtain ⟨u192,f188,H192⟩ := read (s := s188) ha H188 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*5) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 40 (by
      have reg188 : s188.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s188.reg 5 + addr 40 = _
      rw [reg188,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode188 _ _ H188.board)
  let s192 := cpuPut (cpuAdvance s188 4) 7 (addr (u64At s188.mem (src a+8*5)))
  obtain ⟨u196,f192,H196,w192⟩ := write (s := s192) ha H192 (by decide) (by unfold lengthOf;decide)
    7 15 40 (dst a+8*5) (u64At s188.mem (src a+8*5)) (by
      have reg192 : s192.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s192.reg 15 + addr 40 = _
      rw [reg192,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 5) (by decide) hq) (by cases (shape a) <;> decide) (decode192 _ _ H192.board)
  let s196 := {cpuAdvance s192 4 with mem := store64Mem s192.mem (addr (dst a+8*5)) (addr (u64At s188.mem (src a+8*5)))}
  have c6 : Filled m a 6 s196.mem := c5.copy he ok (by decide) w192
  obtain ⟨u200,f196,H200⟩ := read (s := s196) ha H196 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*6) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 48 (by
      have reg196 : s196.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s196.reg 5 + addr 48 = _
      rw [reg196,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode196 _ _ H196.board)
  let s200 := cpuPut (cpuAdvance s196 4) 7 (addr (u64At s196.mem (src a+8*6)))
  obtain ⟨u204,f200,H204,w200⟩ := write (s := s200) ha H200 (by decide) (by unfold lengthOf;decide)
    7 15 48 (dst a+8*6) (u64At s196.mem (src a+8*6)) (by
      have reg200 : s200.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s200.reg 15 + addr 48 = _
      rw [reg200,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 6) (by decide) hq) (by cases (shape a) <;> decide) (decode200 _ _ H200.board)
  let s204 := {cpuAdvance s200 4 with mem := store64Mem s200.mem (addr (dst a+8*6)) (addr (u64At s196.mem (src a+8*6)))}
  have c7 : Filled m a 7 s204.mem := c6.copy he ok (by decide) w200
  obtain ⟨u208,f204,H208⟩ := read (s := s204) ha H204 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*7) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 56 (by
      have reg204 : s204.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s204.reg 5 + addr 56 = _
      rw [reg204,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode204 _ _ H204.board)
  let s208 := cpuPut (cpuAdvance s204 4) 7 (addr (u64At s204.mem (src a+8*7)))
  obtain ⟨u212,f208,H212,w208⟩ := write (s := s208) ha H208 (by decide) (by unfold lengthOf;decide)
    7 15 56 (dst a+8*7) (u64At s204.mem (src a+8*7)) (by
      have reg208 : s208.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s208.reg 15 + addr 56 = _
      rw [reg208,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 7) (by decide) hq) (by cases (shape a) <;> decide) (decode208 _ _ H208.board)
  let s212 := {cpuAdvance s208 4 with mem := store64Mem s208.mem (addr (dst a+8*7)) (addr (u64At s204.mem (src a+8*7)))}
  have c8 : Filled m a 8 s212.mem := c7.copy he ok (by decide) w208
  obtain ⟨u216,f212,H216⟩ := read (s := s212) ha H212 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 64 (by
      have reg212 : s212.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s212.reg 5 + addr 64 = _
      rw [reg212,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode212 _ _ H212.board)
  let s216 := cpuPut (cpuAdvance s212 4) 7 (addr (u64At s212.mem (src a+8*8)))
  obtain ⟨u220,f216,H220,w216⟩ := write (s := s216) ha H216 (by decide) (by unfold lengthOf;decide)
    7 15 64 (dst a+8*8) (u64At s212.mem (src a+8*8)) (by
      have reg216 : s216.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s216, s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s216.reg 15 + addr 64 = _
      rw [reg216,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 8) (by decide) hq) (by cases (shape a) <;> decide) (decode216 _ _ H216.board)
  let s220 := {cpuAdvance s216 4 with mem := store64Mem s216.mem (addr (dst a+8*8)) (addr (u64At s212.mem (src a+8*8)))}
  have c9 : Filled m a 9 s220.mem := c8.copy he ok (by decide) w216
  obtain ⟨u224,f220,H224⟩ := read (s := s220) ha H220 (by decide) (by unfold lengthOf;decide)
    5 (src a+8*9) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    7 (by decide) 72 (by
      have reg220 : s220.reg 5 = addr (src a) := by simp (config := {decide := true}) only [s220, s216, s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x5] <;> rfl
      change s220.reg 5 + addr 72 = _
      rw [reg220,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode220 _ _ H220.board)
  let s224 := cpuPut (cpuAdvance s220 4) 7 (addr (u64At s220.mem (src a+8*9)))
  obtain ⟨u228,f224,H228,w224⟩ := write (s := s224) ha H224 (by decide) (by unfold lengthOf;decide)
    7 15 72 (dst a+8*9) (u64At s220.mem (src a+8*9)) (by
      have reg224 : s224.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s224, s220, s216, s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl
      change s224.reg 15 + addr 72 = _
      rw [reg224,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (QueueExcessActiveBalance.u64At_lt ..)
    (fun _ hq => ok.data (i := 9) (by decide) hq) (by cases (shape a) <;> decide) (decode224 _ _ H224.board)
  let s228 := {cpuAdvance s224 4 with mem := store64Mem s224.mem (addr (dst a+8*9)) (addr (u64At s220.mem (src a+8*9)))}
  have c10 : Filled m a 10 s228.mem := c9.copy he ok (by decide) w224
  have rest := pad ha he _ H228 (by simp (config := {decide := true}) only [s228, s224, s220, s216, s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x15] <;> rfl) (by simp (config := {decide := true}) only [s228, s224, s220, s216, s212, s208, s204, s200, s196, s192, s188, s184, s180, s176, s172, s168, s164, s160, s156, s152, regPC, keep, putOther, putSelf, x13] <;> rfl) ok c10
  exact f148.pre (f152.pre (f156.pre (f160.pre (f164.pre (f168.pre (f172.pre (f176.pre (f180.pre (f184.pre (f188.pre (f192.pre (f196.pre (f200.pre (f204.pre (f208.pre (f212.pre (f216.pre (f220.pre (f224.pre (rest))))))))))))))))))))

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (s112 : CPU) (H112 : Ready e (shape a) 112 u s112)
    (x10 : s112.reg 10 = addr (a.state))
    (x11 : s112.reg 11 = addr (a.pos))
    (x29 : s112.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096))
    (x12 : s112.reg 12 = addr (cell a))
    (x13 : s112.reg 13 = addr (a.balance))
    (x14 : s112.reg 14 = addr (threshold))
    (x28 : s112.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096))
    (x6 : s112.reg 6 = addr (a.count))
    (x15 : s112.reg 15 = addr (offset a))
    (mem : s112.mem = m) (ok : Good a) :
    Runs e m a u s112 (commitLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  have space := he.space ok
  have hd : dst a % 8 = 0 := by have := he.startAligned;unfold dst offset;omega
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (addi 6 6 1)
    (by cases (shape a) <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    6 (addr (a.count+1)) (by decide) (by change cpuPut _ 6 (s112.reg 6 + addr 1) = _;rw [x6,← BitVec.ofNat_add])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 6 (addr (a.count+1))
  obtain ⟨u120,f116,H120,w116⟩ := write (s := s116) ha H116 (by decide) (by unfold lengthOf;decide)
    6 28 (lower (head (shape a)+8)) (base a+8) (a.count+1) (by
      have reg116 : s116.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s116, regPC, keep, putOther, putSelf, x28] <;> rfl
      have eq : addr (((head (shape a)+2048)/4096)*4096) + (lower (head (shape a)+8)).signExtend 64 =
          addr (head (shape a)+8) := by cases shape a <;> decide
      rw [reg116,show addr (a.state + ((head (shape a)+2048)/4096)*4096) = addr a.state + addr (((head (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl) rfl
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by omega)
    (fun _ hq => ok.count hq) (by cases (shape a) <;> decide) (decode116 _ _ H116.board)
  let s120 := {cpuAdvance s116 4 with mem := store64Mem s116.mem (addr (base a+8)) (addr (a.count+1))}
  obtain ⟨u124,f120,H124,w120⟩ := write (s := s120) ha H120 (by decide) (by unfold lengthOf;decide)
    14 12 0 (cell a) (threshold) (by
      have reg120 : s120.reg 12 = addr (cell a) := by simp (config := {decide := true}) only [s120, s116, regPC, keep, putOther, putSelf, x12] <;> rfl
      change s120.reg 12 + addr 0 = _
      rw [reg120,← BitVec.ofNat_add] <;> rfl) (by simp (config := {decide := true}) only [s120, s116, regPC, keep, putOther, putSelf, x14] <;> rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.balance hq) (by cases (shape a) <;> decide) (decode120 _ _ H120.board)
  let s124 := {cpuAdvance s120 4 with mem := store64Mem s120.mem (addr (cell a)) (addr (threshold))}
  change Write s112.mem (base a+8) (a.count+1) s120.mem at w116
  rw [mem] at w116
  have pref : Filled m a 0 s124.mem := start he ok w116 w120
  obtain ⟨u128,f124,H128⟩ := setReg (s := s124) H124 (by decide) (by unfold lengthOf;decide) (alu 13 13 14 .SUB)
    (by cases (shape a) <;> decide) (decode124 _ _ H124.board) (retireSub _ _ H124.agree H124.board _ _ _) rfl
    13 (addr (a.balance-threshold)) (by decide) (by
      change cpuPut _ 13 (s124.reg 13 - s124.reg 14) = _
      have lhs : s124.reg 13 = addr a.balance := by simp (config := {decide := true}) only [s124, s120, s116, regPC, keep, putOther, putSelf, x13] <;> rfl
      have rhs : s124.reg 14 = addr threshold := by simp (config := {decide := true}) only [s124, s120, s116, regPC, keep, putOther, putSelf, x14] <;> rfl
      have hz := Nat.sub_add_cancel (Nat.le_of_lt ok.excess)
      rw [lhs,rhs,← hz];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel,Nat.add_sub_cancel])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 13 (addr (a.balance-threshold))
  obtain ⟨u132,f128,H132⟩ := read (s := s128) ha H128 (by decide) (by unfold lengthOf;decide)
    29 (valRef a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    5 (by decide) (lower (balRef (shape a)-16)) (by
      have reg128 : s128.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s128, s124, s120, s116, regPC, keep, putOther, putSelf, x29] <;> rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (lower (balRef (shape a)-16)).signExtend 64 =
          addr (balRef (shape a)-16) := by cases shape a <;> decide
      rw [reg128,show addr (a.state + ((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases (shape a) <;> decide) (decode128 _ _ H128.board)
  have val128 : u64At s128.mem (valRef a+0) = a.vals := by exact pref.valEq he
  rw [val128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 5 (addr (a.vals))
  obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;decide) (alu 5 10 5 .ADD)
    (by cases (shape a) <;> decide) (decode132 _ _ H132.board) (retireAdd _ _ H132.agree H132.board _ _ _) rfl
    5 (addr (a.state+a.vals)) (by decide) (by
      have lhs : s132.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s132.reg 5 = addr (a.vals) := by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 5 (s132.reg 10 + s132.reg 5) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 5 (addr (a.state+a.vals))
  obtain ⟨u140,f136,H140⟩ := setReg (s := s136) H136 (by decide) (by unfold lengthOf;decide) (lantern_store_size.shift 7 11 7 .SLLI)
    (by cases (shape a) <;> decide) (decode136 _ _ H136.board) (retireSll _ _ H136.agree H136.board _ _ _) rfl
    7 (addr (a.pos*128)) (by decide) (by
      change cpuPut _ 7 (s136.reg 11 <<< (7 : Nat)) = _
      have pos : s136.reg 11 = addr a.pos := by simp (config := {decide := true}) only [s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [pos]
      apply congrArg (cpuPut (cpuAdvance s136 4) 7)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.bounds.2.1,Nat.shiftLeft_eq];rfl)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 7 (addr (a.pos*128))
  obtain ⟨u144,f140,H144⟩ := setReg (s := s140) H140 (by decide) (by unfold lengthOf;decide) (alu 5 5 7 .ADD)
    (by cases (shape a) <;> decide) (decode140 _ _ H140.board) (retireAdd _ _ H140.agree H140.board _ _ _) rfl
    5 (addr (src a)) (by decide) (by
      have lhs : s140.reg 5 = addr (a.state+a.vals) := by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s140.reg 7 = addr (a.pos*128) := by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 5 (s140.reg 5 + s140.reg 7) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
  let s144 := cpuPut (cpuAdvance s140 4) 5 (addr (src a))
  obtain ⟨u148,f144,H148⟩ := setReg (s := s144) H144 (by decide) (by unfold lengthOf;decide) (alu 15 10 15 .ADD)
    (by cases (shape a) <;> decide) (decode144 _ _ H144.board) (retireAdd _ _ H144.agree H144.board _ _ _) rfl
    15 (addr (dst a)) (by decide) (by
      have lhs : s144.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s144, s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s144.reg 15 = addr (offset a) := by simp (config := {decide := true}) only [s144, s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x15] <;> rfl
      change cpuPut _ 15 (s144.reg 10 + s144.reg 15) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 15 (addr (dst a))
  have rest := copy ha he _ H148 (by simp (config := {decide := true}) only [s148, s144, s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s148, s144, s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x15] <;> rfl) (by simp (config := {decide := true}) only [s148, s144, s140, s136, s132, s128, s124, s120, s116, regPC, keep, putOther, putSelf, x13] <;> rfl) ok pref
  exact f112.pre (f116.pre (f120.pre (f124.pre (f128.pre (f132.pre (f136.pre (f140.pre (f144.pre (rest)))))))))

private theorem roomCheck (ha : admitted e m a) (he : Entry m a)
    (s84 : CPU) (H84 : Ready e (shape a) 84 u s84)
    (x10 : s84.reg 10 = addr (a.state))
    (x11 : s84.reg 11 = addr (a.pos))
    (x29 : s84.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096))
    (x12 : s84.reg 12 = addr (cell a))
    (x13 : s84.reg 13 = addr (a.balance))
    (x14 : s84.reg 14 = addr (threshold))
    (x28 : s84.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096))
    (x6 : s84.reg 6 = addr (a.count))
    (x15 : s84.reg 15 = addr (a.start))
    (x16 : s84.reg 16 = addr (a.next))
    (mem : s84.mem = m) (nz : threshold < a.balance) (cap : a.count >>> (shape a).bits = 0) :
    Runs e m a u s84 (roomLog e a) := by
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;decide) (addi 17 0 192)
    (by cases (shape a) <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    17 (addr 192) (by decide) (rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 17 (addr 192)
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (product 5 6 17)
    (by cases (shape a) <;> decide) (decode88 _ _ H88.board) (retireProduct _ _ H88.agree H88.board _ _ _) rfl
    5 (addr (a.count*192)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s88.reg 6) (s88.reg 17) .Low) = _
      have lhs : s88.reg 6 = addr a.count := by simp (config := {decide := true}) only [s88, regPC, keep, putOther, putSelf, x6] <;> rfl
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,lhs,
        show s88.reg 17 = addr 192 from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 5 (addr (a.count*192))
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;decide) (alu 15 15 5 .ADD)
    (by cases (shape a) <;> decide) (decode92 _ _ H92.board) (retireAdd _ _ H92.agree H92.board _ _ _) rfl
    15 (addr (offset a)) (by decide) (by
      have lhs : s92.reg 15 = addr (a.start) := by simp (config := {decide := true}) only [s92, s88, regPC, keep, putOther, putSelf, x15] <;> rfl
      have rhs : s92.reg 5 = addr (a.count*192) := by simp (config := {decide := true}) only [s92, s88, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 15 (s92.reg 15 + s92.reg 5) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 15 (addr (offset a))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;decide) (alu 16 16 15 .SUB)
    (by cases (shape a) <;> decide) (decode96 _ _ H96.board) (retireSub _ _ H96.agree H96.board _ _ _) rfl
    16 (addr (room a)) (by decide) (by
      have lhs : s96.reg 16 = addr (a.next) := by simp (config := {decide := true}) only [s96, s92, s88, regPC, keep, putOther, putSelf, x16] <;> rfl
      have rhs : s96.reg 15 = addr (offset a) := by simp (config := {decide := true}) only [s96, s92, s88, regPC, keep, putOther, putSelf, x15] <;> rfl
      change cpuPut _ 16 (s96.reg 16 - s96.reg 15) = _
      rw [lhs,rhs,he.roomEq] <;> rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 16 (addr (room a))
  have small : room a < 2^64 := by have := he.bounds;unfold room;omega
  have taken : s100.pc + (12#13).signExtend 64 = pcAt e 112 := by
    rw [show s100.pc = pcAt e 100 from H100.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s100 (br 16 17 12 .BGEU) = {s100 with pc := pcAt e (if 192 ≤ room a then 112 else 104)} := by
    have lhs : s100.reg 16 = addr (room a) := by simp (config := {decide := true}) only [s100, s96, s92, s88, regPC, keep, putOther, putSelf, x16] <;> rfl
    have rhs : s100.reg 17 = addr (192) := by simp (config := {decide := true}) only [s100, s96, s92, s88, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s100.reg 17).toNat ≤ (s100.reg 16).toNat) then {s100 with pc := s100.pc + (12#13).signExtend 64} else cpuAdvance s100 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by decide : 192 < 2^64)]
    split
    · rfl
    · exact congrArg (fun p => {s100 with pc := p}) (advanceAt (s := s100) H100.pc 4)
  obtain ⟨u104,f100,H104⟩ := branch (s := s100) H100 (by decide) (by unfold lengthOf;decide) (br 16 17 12 .BGEU)
    (by cases (shape a) <;> decide) (decode100 _ _ H100.board)
    (retireBgeu _ s100 H100.agree H100.board 16 17 12 (by decide) (H100.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if 192 ≤ room a then 112 else 104) = pc100 at f100 H104
  let s104 := {s100 with pc := pc100}
  change Ready e (shape a) (if 192 ≤ room a then 112 else 104) u104 s104 at H104
  have rest : Runs e m a u104 s104 (if 192 ≤ room a then commitLog e a else [quiet e 104,quiet e 108]) := by
    by_cases fit : 192 ≤ room a
    · rw [ite_eq_left fit] at H104 ⊢
      exact commit ha he _ H104 (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x29] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x12] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x13] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x28] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x6] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, regPC, keep, putOther, putSelf, x15] <;> rfl) mem ⟨nz,(enough he).mpr ⟨cap,fit⟩⟩
    · rw [ite_eq_right fit] at H104 ⊢
      exact finish ha H104 (status := 1) (by decide) (by change Post m a 1 s84.mem;rw [mem];exact postError nz (fun h => fit h.2)) (by decide) (by unfold lengthOf;decide) (by cases (shape a) <;> decide) (by cases (shape a) <;> decide) (imm := 1) rfl (decode104 _ _ H104.board) (decode108 _)
  exact f84.pre (f88.pre (f92.pre (f96.pre (f100.pre (rest)))))

private theorem checkCap (ha : admitted e m a) (he : Entry m a)
    (s56 : CPU) (H56 : Ready e (shape a) 56 u s56)
    (x10 : s56.reg 10 = addr (a.state))
    (x11 : s56.reg 11 = addr (a.pos))
    (x29 : s56.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096))
    (x12 : s56.reg 12 = addr (cell a))
    (x13 : s56.reg 13 = addr (a.balance))
    (x14 : s56.reg 14 = addr (threshold))
    (mem : s56.mem = m) (nz : threshold < a.balance) :
    Runs e m a u s56 (capLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (high 28 (head (shape a)))
    (by cases (shape a) <;> decide) (decode56 _ _ H56.board) (retireHigh _ _ _ _ H56.agree H56.board) rfl
    28 (addr (((head (shape a)+2048)/4096)*4096)) (by decide)
    (by cases shape a <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 28 (addr (((head (shape a)+2048)/4096)*4096))
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (alu 28 10 28 .ADD)
    (by cases (shape a) <;> decide) (decode60 _ _ H60.board) (retireAdd _ _ H60.agree H60.board _ _ _) rfl
    28 (addr (a.state + ((head (shape a)+2048)/4096)*4096)) (by decide) (by
      have lhs : s60.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s60, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s60.reg 28 = addr (((head (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s60, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 28 (s60.reg 10 + s60.reg 28) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 28 (addr (a.state + ((head (shape a)+2048)/4096)*4096))
  obtain ⟨u68,f64,H68⟩ := read (s := s64) ha H64 (by decide) (by unfold lengthOf;decide)
    28 (base a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    15 (by decide) (lower (head (shape a))) (by
      have reg64 : s64.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s64, s60, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((head (shape a)+2048)/4096)*4096) + (lower (head (shape a))).signExtend 64 =
          addr (head (shape a)) := by cases shape a <;> decide
      rw [reg64,show addr (a.state + ((head (shape a)+2048)/4096)*4096) = addr a.state + addr (((head (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases (shape a) <;> decide) (decode64 _ _ H64.board)
  have val64 : u64At s64.mem (base a+0) = a.start := by change u64At s56.mem _ = _;rw [mem];exact he.startEq
  rw [val64] at f64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 15 (addr (a.start))
  obtain ⟨u72,f68,H72⟩ := read (s := s68) ha H68 (by decide) (by unfold lengthOf;decide)
    28 (base a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    6 (by decide) (lower (head (shape a)+8)) (by
      have reg68 : s68.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((head (shape a)+2048)/4096)*4096) + (lower (head (shape a)+8)).signExtend 64 =
          addr (head (shape a)+8) := by cases shape a <;> decide
      rw [reg68,show addr (a.state + ((head (shape a)+2048)/4096)*4096) = addr a.state + addr (((head (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases (shape a) <;> decide) (decode68 _ _ H68.board)
  have val68 : u64At s68.mem (base a+8+0) = a.count := by change u64At s56.mem _ = _;rw [mem];exact he.countEq
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 6 (addr (a.count))
  obtain ⟨u76,f72,H76⟩ := read (s := s72) ha H72 (by decide) (by unfold lengthOf;decide)
    28 (base a+16) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    16 (by decide) (lower (head (shape a)+16)) (by
      have reg72 : s72.reg 28 = addr (a.state + ((head (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((head (shape a)+2048)/4096)*4096) + (lower (head (shape a)+16)).signExtend 64 =
          addr (head (shape a)+16) := by cases shape a <;> decide
      rw [reg72,show addr (a.state + ((head (shape a)+2048)/4096)*4096) = addr a.state + addr (((head (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases (shape a) <;> decide) (decode72 _ _ H72.board)
  have val72 : u64At s72.mem (base a+16+0) = a.next := by change u64At s56.mem _ = _;rw [mem];exact he.nextEq
  rw [val72] at f72 H76
  let s76 := cpuPut (cpuAdvance s72 4) 16 (addr (a.next))
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (lantern_store_size.shift 5 6 (BitVec.ofNat 6 (shape a).bits) .SRLI)
    (by cases (shape a) <;> decide) (decode76 _ _ H76.board) (retireSrl _ _ H76.agree H76.board _ _ _) rfl
    5 (addr (a.count >>> (shape a).bits)) (by decide) (by
      have count : s76.reg 6 = addr a.count := by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 5 (s76.reg 6 >>> (BitVec.ofNat 6 (shape a).bits).toNat) = _
      rw [count,show (BitVec.ofNat 6 (shape a).bits).toNat = (shape a).bits by cases shape a <;> decide,shiftNat he])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr (a.count >>> (shape a).bits))
  unfold capLog
  have taken : s80.pc + (24#13).signExtend 64 = pcAt e 104 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s80 (br 5 0 24 .BNE) = {s80 with pc := pcAt e (if a.count >>> (shape a).bits ≠ 0 then 104 else 84)} := by
    have lhs : s80.reg 5 = addr (a.count >>> (shape a).bits) := by simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s80.reg 0 = addr (0) := by simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s80.reg 5 ≠ s80.reg 0) then {s80 with pc := s80.pc + (24#13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,show addr 0 = 0 from rfl,ne_eq,shifted he]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;decide) (br 5 0 24 .BNE)
    (by cases (shape a) <;> decide) (decode80 _ _ H80.board)
    (retireBne _ s80 H80.agree H80.board 5 0 24 (by decide) (H80.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.count >>> (shape a).bits ≠ 0 then 104 else 84) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e (shape a) (if a.count >>> (shape a).bits ≠ 0 then 104 else 84) u84 s84 at H84
  have rest : Runs e m a u84 s84 (if a.count >>> (shape a).bits ≠ 0 then [quiet e 104,quiet e 108] else roomLog e a) := by
    by_cases good : a.count >>> (shape a).bits = 0
    · rw [ite_eq_right (fun h => h good)] at H84 ⊢
      exact roomCheck ha he _ H84 (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x29] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x12] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x13] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, regPC, keep, putOther, putSelf] <;> rfl) mem nz good
    · rw [ite_eq_left good] at H84 ⊢
      exact finish ha H84 (status := 1) (by decide) (by change Post m a 1 s56.mem;rw [mem];exact postError nz (fun h => good ((enough he).mp h).1)) (by decide) (by unfold lengthOf;decide) (by cases (shape a) <;> decide) (by cases (shape a) <;> decide) (imm := 1) rfl (decode104 _ _ H84.board) (decode108 _)
  rw [ite_not] at rest
  exact f56.pre (f60.pre (f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (rest)))))))
def compareLog (e : Env) (a : Args) := quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: (if threshold < a.balance then capLog e a else [quiet e 48,quiet e 52])

private theorem compareBalance (ha : admitted e m a) (he : Entry m a)
    (s32 : CPU) (H32 : Ready e (shape a) 32 u s32)
    (x10 : s32.reg 10 = addr (a.state))
    (x11 : s32.reg 11 = addr (a.pos))
    (x29 : s32.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096))
    (x12 : s32.reg 12 = addr (cell a))
    (x13 : s32.reg 13 = addr (a.balance))
    (mem : s32.mem = m) :
    Runs e m a u s32 (compareLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (high 14 1953125)
    (by cases (shape a) <;> decide) (decode32 _ _ H32.board) (retireHigh _ _ _ _ H32.agree H32.board) rfl
    14 (addr (((1953125+2048)/4096)*4096)) (by decide)
    (by rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 14 (addr (((1953125+2048)/4096)*4096))
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (addi 14 14 (lower 1953125))
    (by cases (shape a) <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    14 (addr 1953125) (by decide) (by change cpuPut _ 14 (s36.reg 14 + (lower 1953125).signExtend 64) = _;rw [show s36.reg 14 = addr (((1953125+2048)/4096)*4096) from rfl];rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 14 (addr 1953125)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (lantern_store_size.shift 14 14 14 .SLLI)
    (by cases (shape a) <;> decide) (decode40 _ _ H40.board) (retireSll _ _ H40.agree H40.board _ _ _) rfl
    14 (addr threshold) (by decide) (by change cpuPut _ 14 (s40.reg 14 <<< (14:Nat)) = _;rw [show s40.reg 14 = addr 1953125 from rfl];rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 14 (addr threshold)
  have taken : s44.pc + (12#13).signExtend 64 = pcAt e 56 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s44 (br 14 13 12 .BLTU) = {s44 with pc := pcAt e (if threshold < a.balance then 56 else 48)} := by
    have lhs : s44.reg 14 = addr (threshold) := by simp (config := {decide := true}) only [s44, s40, s36, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s44.reg 13 = addr (a.balance) := by simp (config := {decide := true}) only [s44, s40, s36, regPC, keep, putOther, putSelf, x13] <;> rfl
    change (if decide ((s44.reg 14).toNat < (s44.reg 13).toNat) then {s44 with pc := s44.pc + (12#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb.2.2.1,Nat.mod_eq_of_lt (by decide : threshold < 2^64)]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 14 13 12 .BLTU)
    (by cases (shape a) <;> decide) (decode44 _ _ H44.board)
    (retireBltu _ s44 H44.agree H44.board 14 13 12 (by
      change Sail.BitVec.access (s44.pc + (12#13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H44.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if threshold < a.balance then 56 else 48) = pc44 at f44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (shape a) (if threshold < a.balance then 56 else 48) u48 s48 at H48
  have rest : Runs e m a u48 s48 (if threshold < a.balance then capLog e a else [quiet e 48,quiet e 52]) := by
    by_cases nz : threshold < a.balance
    · rw [ite_eq_left nz] at H48 ⊢
      exact checkCap ha he _ H48 (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf, x29] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf, x12] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf, x13] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, s40, s36, regPC, keep, putOther, putSelf] <;> rfl) mem nz
    · rw [ite_eq_right nz] at H48 ⊢
      exact finish ha H48 (status := 0) (by decide) (by change Post m a 0 s32.mem;rw [mem];exact unchanged he nz) (by decide) (by unfold lengthOf;decide) (by cases (shape a) <;> decide) (by cases (shape a) <;> decide) (imm := 0) rfl (decode48 _ _ H48.board) (decode52 _)
  exact f32.pre (f36.pre (f40.pre (f44.pre (rest))))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0)
    (x10 : s0.reg 10 = addr (a.state))
    (x11 : s0.reg 11 = addr (a.index))
    (mem : s0.mem = m) :
    Runs e m a u s0 (footprint e m a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : head (shape a)%8 = 0 := by cases shape a <;> decide
    omega
  have hv : valRef a % 8 = 0 := by
    unfold valRef
    have : (balRef (shape a)-16)%8 = 0 := by cases shape a <;> decide
    omega
  have hc : cell a % 8 = 0 := by have := he.balAligned;unfold cell;omega
  have hp : src a % 8 = 0 := by have := he.valAligned;unfold src;omega
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;decide)
    11 (a.index) 8 0 he.indexFit he.indexAligned ha.2.2.2 (fun _ hq => .inr hq)
    11 (by decide) 0 (by
      have reg0 : s0.reg 11 = addr (a.index) := x11
      change s0.reg 11 + addr 0 = _
      rw [reg0,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.index) = a.pos := by change u64At s0.mem _ = _;rw [mem];exact he.indexEq
  rw [show u64At s0.mem ((a.index)+0) = a.pos from val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 11 (addr (a.pos))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (high 29 (balRef (shape a)))
    (by cases (shape a) <;> decide) (decode4 _ _ H4.board) (retireHigh _ _ _ _ H4.agree H4.board) rfl
    29 (addr (((balRef (shape a)+2048)/4096)*4096)) (by decide)
    (by cases shape a <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 29 (addr (((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;decide) (alu 29 10 29 .ADD)
    (by cases (shape a) <;> decide) (decode8 _ _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    29 (addr (a.state + ((balRef (shape a)+2048)/4096)*4096)) (by decide) (by
      have lhs : s8.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s8.reg 29 = addr (((balRef (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 29 (s8.reg 10 + s8.reg 29) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 29 (addr (a.state + ((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u16,f12,H16⟩ := read (s := s12) ha H12 (by decide) (by unfold lengthOf;decide)
    29 (header a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    12 (by decide) (lower (balRef (shape a))) (by
      have reg12 : s12.reg 29 = addr (a.state + ((balRef (shape a)+2048)/4096)*4096) := by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (lower (balRef (shape a))).signExtend 64 =
          addr (balRef (shape a)) := by cases shape a <;> decide
      rw [reg12,show addr (a.state + ((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,header,valRef,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases (shape a) <;> decide) (decode12 _ _ H12.board)
  have val12 : u64At s12.mem (header a+0) = a.bals := by change u64At s0.mem _ = _;rw [mem];exact he.balsEq
  rw [val12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 12 (addr (a.bals))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (alu 12 10 12 .ADD)
    (by cases (shape a) <;> decide) (decode16 _ _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    12 (addr (a.state+a.bals)) (by decide) (by
      have lhs : s16.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s16, s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s16.reg 12 = addr (a.bals) := by simp (config := {decide := true}) only [s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 12 (s16.reg 10 + s16.reg 12) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 12 (addr (a.state+a.bals))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (lantern_store_size.shift 5 11 3 .SLLI)
    (by cases (shape a) <;> decide) (decode20 _ _ H20.board) (retireSll _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (a.pos*8)) (by decide) (by
      change cpuPut _ 5 (s20.reg 11 <<< (3 : Nat)) = _
      have pos : s20.reg 11 = addr a.pos := by simp (config := {decide := true}) only [s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [pos]
      apply congrArg (cpuPut (cpuAdvance s20 4) 5)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.bounds.2.1,Nat.shiftLeft_eq];rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (a.pos*8))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;decide) (alu 12 12 5 .ADD)
    (by cases (shape a) <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    12 (addr (cell a)) (by decide) (by
      have lhs : s24.reg 12 = addr (a.state+a.bals) := by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s24.reg 5 = addr (a.pos*8) := by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 12 (s24.reg 12 + s24.reg 5) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 12 (addr (cell a))
  obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold lengthOf;decide)
    12 (cell a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    13 (by decide) 0 (by
      have reg28 : s28.reg 12 = addr (cell a) := by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change s28.reg 12 + addr 0 = _
      rw [reg28,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases (shape a) <;> decide) (decode28 _ _ H28.board)
  have val28 : u64At s28.mem (cell a) = a.balance := by change u64At s0.mem _ = _;rw [mem];exact he.balanceEq
  rw [show u64At s28.mem ((cell a)+0) = a.balance from val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 13 (addr (a.balance))
  have rest := compareBalance ha he _ H32 (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl) mem
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (rest))))))))
structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed (shape a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e (shape a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.index := h.argRegs 1 (by simp [argsList])
  have run := startBody ha he s0 H0 arg0 arg1 mem
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_queue_excess_active_balance
