import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_is_valid_switch_to_compounding_request.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsValidSwitchToCompoundingRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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

set_option maxHeartbeats 1100000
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
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl

private theorem loadShort {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 4 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 4 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := shortAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u32At s.mem (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 4⟩] := by
  intro i dest
  have fit : Fits (p + off) 4 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 4 := by
    rw [ptr,show addr (p+off) = addr p + addr off from BitVec.ofNat_add ..]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 4 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 4 = true := by
    rw [ptr]
    apply bytePermissions
    intro j hj
    apply ha.2.1.readPerm
    apply read
    unfold Within
    unfold Fits at hf
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨v, rt, bv, av, sys⟩ := lantern_node_aggregate.retire_load_4 u s ag bd 4 base rd imm win hal hr
  have val : (read32Mem s.mem (s.reg base + imm.signExtend 64)).zeroExtend 64 = addr (u32At s.mem (p + off)) := by
    rw [ptr,← lantern_node_aggregate.readOffsetNat s.mem _ fit]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 4]) ptr


def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩


private theorem readShort (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 4 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 4 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (shortAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u32At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (shortLog e k (p+off)) ∧ Ready e (shape a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadShort ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (shortAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩



private structure Kept (s t : CPU) : Prop where
  mem : t.mem = s.mem
  reg : ∀ j, j ≠ 6 → j ≠ 7 → t.reg j = s.reg j

private theorem Kept.trans {s t u : CPU} (h : Kept s t) (g : Kept t u) : Kept s u :=
  ⟨g.mem.trans h.mem,fun j a b => (g.reg j a b).trans (h.reg j a b)⟩

def compareLog (e : Env) (m : Lantern.Reference.Memory) (yes no : List Event) :
    Nat → Nat → Nat → Nat → List Event
  | 0, _, _, _ => yes
  | n+1, k, x, y =>
    shortLog e k x :: shortLog e (k+4) y :: quiet e (k+8) ::
      (if u32At m x = u32At m y then compareLog e m yes no n (k+12) (x+4) (y+4) else no)

private structure Area (a : Args) (x n : Nat) : Prop where
  fit : Fits x n
  aligned : x % 4 = 0
  ram : RAMWindow (addr x) n
  read : ∀ q, Within x n q → Readable a q

private theorem Area.tail {n x : Nat} (h : Area a x (4*(n+1))) : Area a (x+4) (4*n) := by
  have hf := h.fit
  have al := h.aligned
  unfold Fits at hf
  refine ⟨by unfold Fits;omega,by omega,?_,?_⟩
  · rw [show addr (x+4) = addr x + addr 4 from BitVec.ofNat_add ..]
    exact h.ram.offset (by omega)
  · intro q hq
    apply h.read
    unfold Within at *
    omega

private def Op (p : Shape) (k : Nat) (inst : instruction) :=
  k%2 = 0 ∧ k+4 ≤ lengthOf p ∧ isRVC (half p k) = false ∧
    ∀ u, ScalarBoard u → Dec32 p u k inst

private def Blocks (p : Shape) (base : Reg) (dst : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => True
  | n+1, k, l, rgt =>
    ∃ (x y : BitVec 12) (jump : BitVec 13),
    x.signExtend 64 = addr l ∧ y.signExtend 64 = addr rgt ∧
    addr (k+8) + jump.signExtend 64 = addr dst ∧ (jump.signExtend 64).toNat % 2 = 0 ∧
    Op p k (shortAt 6 11 x) ∧ Op p (k+4) (shortAt 7 base y) ∧
    Op p (k+8) (br 6 7 jump .BNE) ∧ Blocks p base dst n (k+12) (l+4) (rgt+4)

private theorem compareWords (ha : admitted e m a) {base : Reg} {dst : Nat}
    (rb : base ≠ 6) (rb7 : base ≠ 7) (yes no : List Event) (n k l rgt x y : Nat) (u : SailMachine) (s : CPU)
    (blocks : Blocks (shape a) base dst n k l rgt)
    (h : Ready e (shape a) k u s) (mem : s.mem = m)
    (left : s.reg 11 + addr l = addr x) (right : s.reg base + addr rgt = addr y)
    (px : Area a x (4*n)) (py : Area a y (4*n))
    (ok : ∀ v t, Ready e (shape a) (k+12*n) v t → Kept s t → same m x y (4*n) → Runs e m a v t yes)
    (bad : ∀ v t, Ready e (shape a) dst v t → Kept s t → ¬same m x y (4*n) → Runs e m a v t no) :
    Runs e m a u s (compareLog e m yes no n k x y) := by
  induction n generalizing k l rgt x y u s with
  | zero => exact ok u s h ⟨rfl,fun _ _ _ => rfl⟩ rfl
  | succ n ih =>
    rw [Blocks] at blocks
    obtain ⟨lo,ro,jump,lval,rval,offset,even,op0,op1,op2,tail⟩ := blocks
    obtain ⟨v1,f0,h1⟩ := readShort ha h op0.1 op0.2.1 11 x _ 0 px.fit px.aligned px.ram
      px.read 6 (by omega) lo (by rw [lval,left];rfl) (by decide) op0.2.2.1 (op0.2.2.2 u h.board)
    rw [mem] at f0 h1
    let s1 := cpuPut (cpuAdvance s 4) 6 (addr (u32At m x))
    obtain ⟨v2,f1,h2⟩ := readShort (s := s1) ha h1 op1.1 op1.2.1 base y _ 0 py.fit py.aligned py.ram
      py.read 7 (by omega) ro (by unfold s1;rw [rval,putOther _ _ _ _ _ rb,right];rfl)
      (by decide) op1.2.2.1 (op1.2.2.2 v1 h1.board)
    have mm : s1.mem = m := mem
    rw [mm] at f1 h2
    let s2 := cpuPut (cpuAdvance s1 4) 7 (addr (u32At m y))
    let next := if u32At m x = u32At m y then k+12 else dst
    have taken : s2.pc + jump.signExtend 64 = pcAt e dst := by
      rw [show s2.pc = pcAt e (k+8) from h2.pc,pcAt,BitVec.add_assoc,offset];rfl
    have cpu : cpuStep s2 (br 6 7 jump .BNE) = {s2 with pc := pcAt e next} := by
      have eq : s2.reg 6 ≠ s2.reg 7 ↔ ¬u32At m x = u32At m y := by
        have := small m x
        have := small m y
        unfold s2 s1
        rw [putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),putSelf _ _ _ _ (by decide)]
        exact not_congr (natEq _ _ (by omega) (by omega))
      change (if decide (s2.reg 6 ≠ s2.reg 7) then {s2 with pc := s2.pc + jump.signExtend 64}
        else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not,next]
      split
      · exact congrArg (fun p => {s2 with pc := p}) (advanceAt (s := s2) h2.pc 4)
      · rfl
    obtain ⟨v3,f2,h3⟩ := branch (s := s2) h2 op2.1 op2.2.1 _ op2.2.2.1 (op2.2.2.2 v2 h2.board)
      (retireBne _ s2 h2.agree h2.board 6 7 jump even (h2.even op2.1 op2.2.1)) rfl next cpu rfl
    generalize pcAt e next = pc at f2 h3
    let s3 := {s2 with pc := pc}
    change Ready e (shape a) next v3 s3 at h3
    have kept : Kept s s3 := by
      refine ⟨rfl,fun j a b => ?_⟩
      simp only [s3,s2,s1,regPC,putOther _ _ _ _ _ a,putOther _ _ _ _ _ b]
    have eq : same m x y (4*(n+1)) ↔ u32At m x = u32At m y ∧ same m (x+4) (y+4) (4*n) := by
      rw [show 4*(n+1) = 4+4*n by omega];exact splitBytes m x y 4 (4*n)
    rw [compareLog]
    unfold next at h3
    by_cases hit : u32At m x = u32At m y
    · rw [ite_eq_left hit] at h3 ⊢
      have bump (v : Addr) (u w : Nat) (p : v + addr u = addr w) :
          v + addr (u+4) = addr (w+4) := by
        unfold addr at *
        rw [BitVec.ofNat_add,← BitVec.add_assoc,p,← BitVec.ofNat_add]
      have rest := ih (k+12) (l+4) (rgt+4) (x+4) (y+4) v3 s3 tail h3 mem
        (bump _ _ _ (by rw [kept.reg 11 (by decide) (by decide),left]))
        (bump _ _ _ (by rw [kept.reg base rb (by assumption),right]))
        px.tail py.tail
        (fun v t ht st ht' => ok v t (by rw [show k+12*(n+1) = k+12+12*n by omega];exact ht)
          (kept.trans st) (eq.mpr ⟨hit,ht'⟩))
        (fun v t ht st ht' => bad v t ht (kept.trans st) (fun a => ht' (eq.mp a).2))
      exact f0.pre (f1.pre (f2.pre rest))
    · rw [ite_eq_right hit] at h3 ⊢
      exact f0.pre (f1.pre (f2.pre (bad v3 s3 h3 kept (fun a => hit (eq.mp a).1))))

private theorem gateBlocks (p : Shape) : Blocks p 11 456 12 0 20 68 := by
  rw [Blocks]
  refine ⟨20,68,448,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode0 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode4 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode8 p⟩,?_⟩
  rw [Blocks]
  refine ⟨24,72,436,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode12 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode16 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode20 p⟩,?_⟩
  rw [Blocks]
  refine ⟨28,76,424,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode24 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode28 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode32 p⟩,?_⟩
  rw [Blocks]
  refine ⟨32,80,412,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode36 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode40 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode44 p⟩,?_⟩
  rw [Blocks]
  refine ⟨36,84,400,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode48 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode52 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode56 p⟩,?_⟩
  rw [Blocks]
  refine ⟨40,88,388,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode60 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode64 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode68 p⟩,?_⟩
  rw [Blocks]
  refine ⟨44,92,376,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode72 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode76 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode80 p⟩,?_⟩
  rw [Blocks]
  refine ⟨48,96,364,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode84 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode88 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode92 p⟩,?_⟩
  rw [Blocks]
  refine ⟨52,100,352,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode96 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode100 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode104 p⟩,?_⟩
  rw [Blocks]
  refine ⟨56,104,340,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode108 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode112 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode116 p⟩,?_⟩
  rw [Blocks]
  refine ⟨60,108,328,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode120 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode124 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode128 p⟩,?_⟩
  rw [Blocks]
  refine ⟨64,112,316,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode132 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode136 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode140 p⟩,?_⟩
  trivial

private theorem hitBlocks (p : Shape) : Blocks p 14 444 12 176 20 0 := by
  rw [Blocks]
  refine ⟨20,0,260,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode176 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode180 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode184 p⟩,?_⟩
  rw [Blocks]
  refine ⟨24,4,248,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode188 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode192 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode196 p⟩,?_⟩
  rw [Blocks]
  refine ⟨28,8,236,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode200 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode204 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode208 p⟩,?_⟩
  rw [Blocks]
  refine ⟨32,12,224,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode212 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode216 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode220 p⟩,?_⟩
  rw [Blocks]
  refine ⟨36,16,212,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode224 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode228 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode232 p⟩,?_⟩
  rw [Blocks]
  refine ⟨40,20,200,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode236 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode240 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode244 p⟩,?_⟩
  rw [Blocks]
  refine ⟨44,24,188,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode248 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode252 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode256 p⟩,?_⟩
  rw [Blocks]
  refine ⟨48,28,176,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode260 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode264 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode268 p⟩,?_⟩
  rw [Blocks]
  refine ⟨52,32,164,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode272 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode276 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode280 p⟩,?_⟩
  rw [Blocks]
  refine ⟨56,36,152,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode284 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode288 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode292 p⟩,?_⟩
  rw [Blocks]
  refine ⟨60,40,140,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode296 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode300 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode304 p⟩,?_⟩
  rw [Blocks]
  refine ⟨64,44,128,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode308 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode312 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode316 p⟩,?_⟩
  trivial

private theorem addressBlocks (p : Shape) : Blocks p 14 456 5 340 0 60 := by
  rw [Blocks]
  refine ⟨0,60,108,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode340 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode344 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode348 p⟩,?_⟩
  rw [Blocks]
  refine ⟨4,64,96,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode352 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode356 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode360 p⟩,?_⟩
  rw [Blocks]
  refine ⟨8,68,84,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode364 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode368 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode372 p⟩,?_⟩
  rw [Blocks]
  refine ⟨12,72,72,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode376 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode380 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode384 p⟩,?_⟩
  rw [Blocks]
  refine ⟨16,76,60,rfl,rfl,by decide,by decide,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode388 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode392 p⟩,
    ⟨by decide,by unfold lengthOf;decide,by cases p <;> decide,decode396 p⟩,?_⟩
  trivial


def noLog (e : Env) (a : Args) := quiet e 456 :: writeLog e 460 (a.out) :: quiet e 464 :: quiet e 468 :: []
def yesLog (e : Env) (a : Args) := quiet e 428 :: writeLog e 432 (a.out) :: quiet e 436 :: quiet e 440 :: []
def exitLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 416 (cursor a i+112) :: quiet e 420 :: quiet e 424 ::
  (if u64At m (cursor a i+112) = 2^64-1 then yesLog e a else noLog e a)
def activeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 400 (a.state+48) :: quiet e 404 :: readLog e 408 (cursor a i+104) :: quiet e 412 ::
  (if current a < u64At m (cursor a i+104) then noLog e a else exitLog e m a i)
def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  readLog e 320 (cursor a i+48) :: quiet e 324 :: quiet e 328 :: quiet e 332 :: quiet e 336 ::
  (if u8At m (cursor a i+48) = 1 then
    compareLog e m (activeLog e m a i) (noLog e a) 5 340 a.request (cursor a i+60)
   else noLog e a)
def advanceLog (e : Env) (tail : List Event) := quiet e 444 :: quiet e 448 :: quiet e 452 :: tail
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 172 :: noLog e a
  | n+1 => quiet e 172 :: compareLog e m (checkLog e m a i)
      (advanceLog e (loopLog e m a (i+1) n)) 12 176 (a.request+20) (cursor a i)
def startLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 144 :: quiet e 148 :: quiet e 152 :: readLog e 156 (headAt a) :: quiet e 160 :: readLog e 164 (headAt a+8) :: quiet e 168 :: loopLog e m a 0 a.count
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  compareLog e m (startLog e m a) (noLog e a) 12 0 (a.request+20) (a.request+68)

private theorem reject (he : Entry m a) (ha : admitted e m a) (s456 : CPU)
    (H456 : Ready e (shape a) 456 u s456) (mem : s456.mem = m) (x12 : s456.reg 12 = addr a.out)
    (ok : Answer m a false) : Runs e m a u s456 (noLog e a) := by
  obtain ⟨u460,f456,H460⟩ := setReg (s := s456) H456 (by decide) (by unfold lengthOf;decide) (addi 6 0 0)
    (by cases shape a <;> decide) (decode456 _ _ H456.board) (retireAddi _ _ H456.agree H456.board _ _ _) rfl
    6 (0) (by decide) (rfl)
    (ev := quiet e 456) (Event.mk.injEq .. |>.mpr ⟨H456.pc,H456.sp,rfl,rfl⟩)
  let s460 := cpuPut (cpuAdvance s456 4) 6 (0)
  obtain ⟨u464,f460,H464,w⟩ := write (s := s460) ha H460 (by decide) (by unfold lengthOf;decide) 6 12 0 a.out 0
    (by change s456.reg 12 + 0 = _;rw [x12];exact BitVec.add_zero _) rfl he.outFit he.outAligned ha.2.2.2.1
    (by decide) (fun _ h => h) (by cases shape a <;> decide) (decode460 _ _ H460.board)
  have eq : s460.mem = m := mem
  have w0 : Write m a.out 0 (store64Mem s460.mem (addr a.out) (addr 0)) := by rw [← eq];exact w
  have rest := finish ha H464 (status := 0) (by decide) (Lantern.Reference.IsValidSwitchToCompoundingRequest.finish ok w0) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode464 _ _ H464.board) (decode468 _)
  exact f456.pre (f460.pre (rest))
private theorem accept (he : Entry m a) (ha : admitted e m a) (s428 : CPU)
    (H428 : Ready e (shape a) 428 u s428) (mem : s428.mem = m) (x12 : s428.reg 12 = addr a.out)
    (ok : Answer m a true) : Runs e m a u s428 (yesLog e a) := by
  obtain ⟨u432,f428,H432⟩ := setReg (s := s428) H428 (by decide) (by unfold lengthOf;decide) (addi 6 0 1)
    (by cases shape a <;> decide) (decode428 _ _ H428.board) (retireAddi _ _ H428.agree H428.board _ _ _) rfl
    6 (1) (by decide) (rfl)
    (ev := quiet e 428) (Event.mk.injEq .. |>.mpr ⟨H428.pc,H428.sp,rfl,rfl⟩)
  let s432 := cpuPut (cpuAdvance s428 4) 6 (1)
  obtain ⟨u436,f432,H436,w⟩ := write (s := s432) ha H432 (by decide) (by unfold lengthOf;decide) 6 12 0 a.out 1
    (by change s428.reg 12 + 0 = _;rw [x12];exact BitVec.add_zero _) rfl he.outFit he.outAligned ha.2.2.2.1
    (by decide) (fun _ h => h) (by cases shape a <;> decide) (decode432 _ _ H432.board)
  have eq : s432.mem = m := mem
  have w0 : Write m a.out 1 (store64Mem s432.mem (addr a.out) (addr 1)) := by rw [← eq];exact w
  have rest := finish ha H436 (status := 0) (by decide) (Lantern.Reference.IsValidSwitchToCompoundingRequest.finish ok w0) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode436 _ _ H436.board) (decode440 _)
  exact f428.pre (f432.pre (rest))

private theorem exitTest {i : Nat} (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s416 : CPU) (H416 : Ready e (shape a) 416 u s416) (mem : s416.mem = m)
    (x12 : s416.reg 12 = addr (a.out))
    (x14 : s416.reg 14 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i)))
    (prefixOk : u8At m (cursor a i+48) = 1) (ad : same m a.request (cursor a i+60) 20)
    (act : u64At m (cursor a i+104) ≤ current a) :
    Runs e m a u s416 (exitLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have al := he.stateAligned
  have ai : cursor a i % 8 = 0 := by have := he.aligned;unfold cursor;omega
  obtain ⟨u420,f416,H420⟩ := read (s := s416) ha H416 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+112) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 112 (by change s416.reg 14 + addr 112 = _;rw [show s416.reg 14 = addr (cursor a i) from x14,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode416 _ _ H416.board)
  have val416 : u64At s416.mem (cursor a i+112+0) = u64At m (cursor a i+112) := by change u64At s416.mem _ = _;rw [mem] <;> rfl
  rw [val416] at f416 H420
  let s420 := cpuPut (cpuAdvance s416 4) 6 (addr (u64At m (cursor a i+112)))
  obtain ⟨u424,f420,H424⟩ := setReg (s := s420) H420 (by decide) (by unfold lengthOf;decide) (addi 7 0 (-1))
    (by cases shape a <;> decide) (decode420 _ _ H420.board) (retireAddi _ _ H420.agree H420.board _ _ _) rfl
    7 (addr (2^64-1)) (by decide) (by change cpuPut _ 7 ((0 : Addr) + ((-1) : BitVec 12).signExtend 64) = _;exact congrArg (cpuPut (cpuAdvance s420 4) 7) (by decide))
    (ev := quiet e 420) (Event.mk.injEq .. |>.mpr ⟨H420.pc,H420.sp,rfl,rfl⟩)
  let s424 := cpuPut (cpuAdvance s420 4) 7 (addr (2^64-1))
  have taken : s424.pc + (32 : BitVec 13).signExtend 64 = pcAt e 456 := by
    rw [show s424.pc = pcAt e 424 from H424.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s424 (br 6 7 32 .BNE) = {s424 with pc := pcAt e (if u64At m (cursor a i+112) = 2^64-1 then 428 else 456)} := by
    have eq : (s424.reg 6 ≠ s424.reg 7) ↔ ¬u64At m (cursor a i+112) = 2^64-1 := by
      change addr (u64At m (cursor a i+112)) ≠ addr (2^64-1) ↔ _
      exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (by decide))
    change (if decide (s424.reg 6 ≠ s424.reg 7) then {s424 with pc := s424.pc + (32 : BitVec 13).signExtend 64} else cpuAdvance s424 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s424 with pc := p}) (advanceAt (s := s424) H424.pc 4)
    · rfl
  obtain ⟨u428,f424,H428⟩ := branch (s := s424) H424 (by decide) (by unfold lengthOf;decide) (br 6 7 32 .BNE)
    (by cases shape a <;> decide) (decode424 _ _ H424.board)
    (retireBne _ s424 H424.agree H424.board 6 7 32 (by decide) (H424.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if u64At m (cursor a i+112) = 2^64-1 then 428 else 456) = pc424 at f424 H428
  let s428 := {s424 with pc := pc424}
  change Ready e (shape a) (if u64At m (cursor a i+112) = 2^64-1 then 428 else 456) u428 s428 at H428
  have rest : Runs e m a u428 s428
      (if u64At m (cursor a i+112) = 2^64-1 then yesLog e a else noLog e a) := by
    by_cases h : u64At m (cursor a i+112) = 2^64-1
    · rw [ite_eq_left h] at H428 ⊢
      have ok : valid m a i := ⟨prefixOk,ad,act,h⟩
      rw [decide_eq_true ok] at ans
      exact accept he ha s428 H428 mem x12 ans
    · rw [ite_eq_right h] at H428 ⊢
      exact reject he ha s428 H428 mem x12 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.2.2.2);rw [dec] at ans;exact ans)
  exact f416.pre (f420.pre (f424.pre (rest)))

private theorem activeTest {i : Nat} (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s400 : CPU) (H400 : Ready e (shape a) 400 u s400) (mem : s400.mem = m)
    (x10 : s400.reg 10 = addr (a.state))
    (x12 : s400.reg 12 = addr (a.out))
    (x14 : s400.reg 14 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i)))
    (prefixOk : u8At m (cursor a i+48) = 1) (ad : same m a.request (cursor a i+60) 20) :
    Runs e m a u s400 (activeLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have al := he.stateAligned
  have ai : cursor a i % 8 = 0 := by have := he.aligned;unfold cursor;omega
  obtain ⟨u404,f400,H404⟩ := read (s := s400) ha H400 (by decide) (by unfold lengthOf;decide)
    10 (a.state+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 48 (by change s400.reg 10 + addr 48 = _;rw [show s400.reg 10 = addr (a.state) from x10,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode400 _ _ H400.board)
  have val400 : u64At s400.mem (a.state+48+0) = a.slot.toNat := by change u64At s400.mem _ = _;rw [mem,he.slotEq] <;> rfl
  rw [val400] at f400 H404
  let s404 := cpuPut (cpuAdvance s400 4) 6 (addr (a.slot.toNat))
  have ep := epochBound a
  obtain ⟨u408,f404,H408⟩ := setReg (s := s404) H404 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (log2SlotsPerEpoch (shape a))) .SRLI)
    (by cases shape a <;> decide) (decode404 _ _ H404.board) (retireSrl _ _ H404.agree H404.board _ _ _) rfl
    6 (addr (current a)) (by decide) (by
      have eq : ∀ p, cpuStep s404 (shift 6 6 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SRLI) =
          cpuPut (cpuAdvance s404 4) 6 (s404.reg 6 >>> log2SlotsPerEpoch p) := by intro p;cases p <;> rfl
      rw [eq,show s404.reg 6 = addr a.slot.toNat from rfl]
      apply congrArg (cpuPut (cpuAdvance s404 4) 6);apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (show current a < 2^64 by omega)];rfl)
    (ev := quiet e 404) (Event.mk.injEq .. |>.mpr ⟨H404.pc,H404.sp,rfl,rfl⟩)
  let s408 := cpuPut (cpuAdvance s404 4) 6 (addr (current a))
  obtain ⟨u412,f408,H412⟩ := read (s := s408) ha H408 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+104) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 7 (by decide) 104 (by change s408.reg 14 + addr 104 = _;rw [show s408.reg 14 = addr (cursor a i) from x14,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode408 _ _ H408.board)
  have val408 : u64At s408.mem (cursor a i+104+0) = u64At m (cursor a i+104) := by change u64At s400.mem _ = _;rw [mem] <;> rfl
  rw [val408] at f408 H412
  let s412 := cpuPut (cpuAdvance s408 4) 7 (addr (u64At m (cursor a i+104)))
  have taken : s412.pc + (44 : BitVec 13).signExtend 64 = pcAt e 456 := by
    rw [show s412.pc = pcAt e 412 from H412.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s412 (br 6 7 44 .BLTU) = {s412 with pc := pcAt e (if current a < u64At m (cursor a i+104) then 456 else 416)} := by
    have eq : ((s412.reg 6).toNat < (s412.reg 7).toNat) ↔ current a < u64At m (cursor a i+104) := by
      change (addr (current a)).toNat < (addr (u64At m (cursor a i+104))).toNat ↔ _
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show current a < 2^64 by omega),
        Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _)]
    change (if decide ((s412.reg 6).toNat < (s412.reg 7).toNat) then {s412 with pc := s412.pc + (44 : BitVec 13).signExtend 64} else cpuAdvance s412 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s412 with pc := p}) (advanceAt (s := s412) H412.pc 4)
  obtain ⟨u416,f412,H416⟩ := branch (s := s412) H412 (by decide) (by unfold lengthOf;decide) (br 6 7 44 .BLTU)
    (by cases shape a <;> decide) (decode412 _ _ H412.board)
    (retireBltu _ s412 H412.agree H412.board 6 7 44 (by
      change Sail.BitVec.access (s412.pc + (44 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H412.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if current a < u64At m (cursor a i+104) then 456 else 416) = pc412 at f412 H416
  let s416 := {s412 with pc := pc412}
  change Ready e (shape a) (if current a < u64At m (cursor a i+104) then 456 else 416) u416 s416 at H416
  have rest : Runs e m a u416 s416
      (if current a < u64At m (cursor a i+104) then noLog e a else exitLog e m a i) := by
    by_cases h : current a < u64At m (cursor a i+104)
    · rw [ite_eq_left h] at H416 ⊢
      exact reject he ha s416 H416 mem x12 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact Nat.not_lt_of_le hv.2.2.1 h);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h] at H416 ⊢
      exact exitTest he ha hi s416 H416 mem x12 x14 ans prefixOk ad (Nat.le_of_not_lt h)
  exact f400.pre (f404.pre (f408.pre (f412.pre (rest))))

private theorem requestArea (ha : admitted e m a) (he : Entry m a) {x n : Nat}
    (l : a.request ≤ x) (r : x+n ≤ a.request+116) (al : x%4 = 0) : Area a x n := by
  have := he.bounds
  refine ⟨by unfold Fits;omega,al,?_,fun q hq => .inr (by unfold Within at hq ⊢;omega)⟩
  rw [show addr x = addr a.request + addr (x-a.request) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le l]]
  exact ha.2.2.2.2.offset (by omega)

private theorem stateArea (ha : admitted e m a) (he : Entry m a) {x n : Nat}
    (l : a.state ≤ x) (r : x+n ≤ a.state+a.extent) (al : x%4 = 0) : Area a x n := by
  have := he.bounds
  refine ⟨by unfold Fits;omega,al,?_,fun q hq => .inl (by unfold Within at hq ⊢;omega)⟩
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le l]]
  exact ha.2.2.1.offset (by omega)


private theorem check {i : Nat} (he : Entry m a) (ha : admitted e m a) (hi : i < a.count)
    (s320 : CPU) (H320 : Ready e (shape a) 320 u s320) (mem : s320.mem = m)
    (x10 : s320.reg 10 = addr (a.state))
    (x11 : s320.reg 11 = addr (a.request))
    (x12 : s320.reg 12 = addr (a.out))
    (x14 : s320.reg 14 = addr (cursor a i))
    (ans : Answer m a (decide (valid m a i))) :
    Runs e m a u s320 (checkLog e m a i) := by
  have hb := he.bounds
  have hc := he.range hi
  have al := he.stateAligned
  have ai : cursor a i % 8 = 0 := by have := he.aligned;unfold cursor;omega
  obtain ⟨u324,f320,H324⟩ := read (s := s320) ha H320 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 48 (by change s320.reg 14 + addr 48 = _;rw [show s320.reg 14 = addr (cursor a i) from x14,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode320 _ _ H320.board)
  have val320 : u64At s320.mem (cursor a i+48+0) = u64At m (cursor a i+48) := by change u64At s320.mem _ = _;rw [mem] <;> rfl
  rw [val320] at f320 H324
  let s324 := cpuPut (cpuAdvance s320 4) 6 (addr (u64At m (cursor a i+48)))
  obtain ⟨u328,f324,H328⟩ := setReg (s := s324) H324 (by decide) (by unfold lengthOf;decide) (shift 6 6 56 .SLLI)
    (by cases shape a <;> decide) (decode324 _ _ H324.board) (retireSll _ _ H324.agree H324.board _ _ _) rfl
    6 (addr (u64At m (cursor a i+48)) <<< 56) (by decide) (rfl)
    (ev := quiet e 324) (Event.mk.injEq .. |>.mpr ⟨H324.pc,H324.sp,rfl,rfl⟩)
  let s328 := cpuPut (cpuAdvance s324 4) 6 (addr (u64At m (cursor a i+48)) <<< 56)
  obtain ⟨u332,f328,H332⟩ := setReg (s := s328) H328 (by decide) (by unfold lengthOf;decide) (shift 6 6 56 .SRLI)
    (by cases shape a <;> decide) (decode328 _ _ H328.board) (retireSrl _ _ H328.agree H328.board _ _ _) rfl
    6 (addr (u8At m (cursor a i+48))) (by decide) (by
      have mask (p : Nat) : (addr (u64At m p) <<< 56) >>> 56 = addr (u8At m p) := by
        rw [← low]
        have h : ∀ x : BitVec 64, (x <<< 56) >>> 56 = (x.setWidth 8).setWidth 64 := by
          intro x
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
            Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
          omega
        rw [h,← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _),BitVec.toNat_ofNat]
      change cpuPut _ 6 ((addr (u64At m (cursor a i+48)) <<< 56) >>> 56) = _
      rw [mask])
    (ev := quiet e 328) (Event.mk.injEq .. |>.mpr ⟨H328.pc,H328.sp,rfl,rfl⟩)
  let s332 := cpuPut (cpuAdvance s328 4) 6 (addr (u8At m (cursor a i+48)))
  obtain ⟨u336,f332,H336⟩ := setReg (s := s332) H332 (by decide) (by unfold lengthOf;decide) (addi 7 0 1)
    (by cases shape a <;> decide) (decode332 _ _ H332.board) (retireAddi _ _ H332.agree H332.board _ _ _) rfl
    7 (addr 1) (by decide) (rfl)
    (ev := quiet e 332) (Event.mk.injEq .. |>.mpr ⟨H332.pc,H332.sp,rfl,rfl⟩)
  let s336 := cpuPut (cpuAdvance s332 4) 7 (addr 1)
  have u8 : u8At m (cursor a i+48) < 256 := (byteAt m _).toBitVec.isLt
  have ral := he.requestAligned
  have taken : s336.pc + (120 : BitVec 13).signExtend 64 = pcAt e 456 := by
    rw [show s336.pc = pcAt e 336 from H336.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s336 (br 6 7 120 .BNE) = {s336 with pc := pcAt e (if u8At m (cursor a i+48) = 1 then 340 else 456)} := by
    have eq : (s336.reg 6 ≠ s336.reg 7) ↔ ¬u8At m (cursor a i+48) = 1 := by
      change addr (u8At m (cursor a i+48)) ≠ addr 1 ↔ _
      exact not_congr (natEq _ _ (by omega) (by decide))
    change (if decide (s336.reg 6 ≠ s336.reg 7) then {s336 with pc := s336.pc + (120 : BitVec 13).signExtend 64} else cpuAdvance s336 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s336 with pc := p}) (advanceAt (s := s336) H336.pc 4)
    · rfl
  obtain ⟨u340,f336,H340⟩ := branch (s := s336) H336 (by decide) (by unfold lengthOf;decide) (br 6 7 120 .BNE)
    (by cases shape a <;> decide) (decode336 _ _ H336.board)
    (retireBne _ s336 H336.agree H336.board 6 7 120 (by decide) (H336.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if u8At m (cursor a i+48) = 1 then 340 else 456) = pc336 at f336 H340
  let s340 := {s336 with pc := pc336}
  change Ready e (shape a) (if u8At m (cursor a i+48) = 1 then 340 else 456) u340 s340 at H340
  have rest : Runs e m a u340 s340
      (if u8At m (cursor a i+48) = 1 then compareLog e m (activeLog e m a i) (noLog e a) 5 340 a.request (cursor a i+60) else noLog e a) := by
    by_cases h : u8At m (cursor a i+48) = 1
    · rw [ite_eq_left h] at H340 ⊢
      refine compareWords ha (by decide) (by decide) _ _ _ _ _ _ _ _ _ s340
        (addressBlocks (shape a)) H340 mem ?_ ?_
        (requestArea ha he (by omega) (by omega) (by omega))
        (stateArea ha he (by omega) (by omega) (by omega)) ?_ ?_
      · rw [show s340.reg 11 = addr a.request from x11,← BitVec.ofNat_add];rfl
      · rw [show s340.reg 14 = addr (cursor a i) from x14,← BitVec.ofNat_add]
      · intro v t ht stay ad
        exact activeTest he ha hi t ht (stay.mem.trans mem)
          ((stay.reg 10 (by decide) (by decide)).trans x10) ((stay.reg 12 (by decide) (by decide)).trans x12) ((stay.reg 14 (by decide) (by decide)).trans x14) ans h ad
      · intro v t ht stay no
        exact reject he ha t ht (stay.mem.trans mem) ((stay.reg 12 (by decide) (by decide)).trans x12)
          (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact no hv.2.1);rw [dec] at ans;exact ans)
    · rw [ite_eq_right h] at H340 ⊢
      exact reject he ha s340 H340 mem x12 (by have dec : decide (valid m a i) = false := decide_eq_false (by intro hv;exact h hv.1);rw [dec] at ans;exact ans)
  exact f320.pre (f324.pre (f328.pre (f332.pre (f336.pre (rest)))))

private structure Loop (a : Args) (i : Nat) (s : CPU) : Prop where
  x10 : s.reg 10 = addr a.state
  x11 : s.reg 11 = addr a.request
  x12 : s.reg 12 = addr a.out
  x14 : s.reg 14 = addr (cursor a i)
  x15 : s.reg 15 = addr a.count
  x16 : s.reg 16 = addr i

private theorem advance {i : Nat} (_ha : admitted e m a) (s444 : CPU)
    (H444 : Ready e (shape a) 444 u s444) (mem : s444.mem = m)
    (rgs : Loop a i s444) (tail : List Event)
    (next : ∀ t {v}, Ready e (shape a) 172 v t → t.mem = m → Loop a (i+1) t → Runs e m a v t tail) :
    Runs e m a u s444 (advanceLog e tail) := by
  obtain ⟨u448,f444,H448⟩ := setReg (s := s444) H444 (by decide) (by unfold lengthOf;decide) (addi 14 14 128)
    (by cases shape a <;> decide) (decode444 _ _ H444.board) (retireAddi _ _ H444.agree H444.board _ _ _) rfl
    14 (addr (cursor a i+128)) (by decide) (by
      change cpuPut _ 14 (s444.reg 14 + addr 128) = _
      rw [rgs.x14,← BitVec.ofNat_add])
    (ev := quiet e 444) (Event.mk.injEq .. |>.mpr ⟨H444.pc,H444.sp,rfl,rfl⟩)
  let s448 := cpuPut (cpuAdvance s444 4) 14 (addr (cursor a i+128))
  obtain ⟨u452,f448,H452⟩ := setReg (s := s448) H448 (by decide) (by unfold lengthOf;decide) (addi 16 16 1)
    (by cases shape a <;> decide) (decode448 _ _ H448.board) (retireAddi _ _ H448.agree H448.board _ _ _) rfl
    16 (addr (i+1)) (by decide) (by
      change cpuPut _ 16 (s444.reg 16 + addr 1) = _
      rw [rgs.x16,← BitVec.ofNat_add])
    (ev := quiet e 448) (Event.mk.injEq .. |>.mpr ⟨H448.pc,H448.sp,rfl,rfl⟩)
  let s452 := cpuPut (cpuAdvance s448 4) 16 (addr (i+1))
  have taken : s452.pc + ((-280) : BitVec 13).signExtend 64 = pcAt e 172 := by
    rw [show s452.pc = pcAt e 452 from H452.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s452 (br 0 0 (-280) .BGEU) = {s452 with pc := pcAt e 172} := by
    have eq : ((s452.reg 0).toNat ≤ (s452.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s452.reg 0).toNat ≤ (s452.reg 0).toNat) then {s452 with pc := s452.pc + ((-280) : BitVec 13).signExtend 64} else cpuAdvance s452 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u456,f452,H456⟩ := branch (s := s452) H452 (by decide) (by unfold lengthOf;decide) (br 0 0 (-280) .BGEU)
    (by cases shape a <;> decide) (decode452 _ _ H452.board)
    (retireBgeu _ s452 H452.agree H452.board 0 0 (-280) (by decide) (H452.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e 172 = pc452 at f452 H456
  let s456 := {s452 with pc := pc452}
  change Ready e (shape a) 172 u456 s456 at H456
  have eq : cursor a (i+1) = cursor a i+128 := by unfold cursor;omega
  have rest := next s456 H456 mem
    ⟨rgs.x10,rgs.x11,rgs.x12,by rw [eq];rfl,rgs.x15,rfl⟩
  exact f444.pre (f448.pre (f452.pre (rest)))

private theorem scan (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (prior : Prior m a i) (s172 : CPU) {u : SailMachine} (H172 : Ready e (shape a) 172 u s172)
    (mem : s172.mem = m) (rgs : Loop a i s172) : Runs e m a u s172 (loopLog e m a i n) := by
  induction n generalizing i s172 u with
  | zero =>
    have last : i = a.count := by omega
    subst i
    have taken : s172.pc + (284 : BitVec 13).signExtend 64 = pcAt e 456 := by
      rw [show s172.pc = pcAt e 172 from H172.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s172 (br 16 15 284 .BGEU) = {s172 with pc := pcAt e 456} := by
      have eq : ((s172.reg 15).toNat ≤ (s172.reg 16).toNat)  := by
        rw [rgs.x15,rgs.x16];exact Nat.le_refl _
      change (if decide ((s172.reg 15).toNat ≤ (s172.reg 16).toNat) then {s172 with pc := s172.pc + (284 : BitVec 13).signExtend 64} else cpuAdvance s172 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      rfl
    obtain ⟨u176,f172,H176⟩ := branch (s := s172) H172 (by decide) (by unfold lengthOf;decide) (br 16 15 284 .BGEU)
      (by cases shape a <;> decide) (decode172 _ _ H172.board)
      (retireBgeu _ s172 H172.agree H172.board 16 15 284 (by decide) (H172.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e 456 = pc172 at f172 H176
    let s176 := {s172 with pc := pc172}
    change Ready e (shape a) 456 u176 s176 at H176
    have rest := reject he ha s176 H176 mem rgs.x12 (absent he prior)
    exact f172.pre (rest)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hb := he.bounds
    have hc := he.range hi
    have num := he.num
    have ral := he.requestAligned
    have al := he.stateAligned
    have ai : cursor a i % 8 = 0 := by have := he.aligned;unfold cursor;omega
    have taken : s172.pc + (284 : BitVec 13).signExtend 64 = pcAt e 456 := by
      rw [show s172.pc = pcAt e 172 from H172.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s172 (br 16 15 284 .BGEU) = {s172 with pc := pcAt e (if i < a.count then 176 else 456)} := by
      have eq : ((s172.reg 15).toNat ≤ (s172.reg 16).toNat) ↔ ¬i < a.count := by
        rw [rgs.x15,rgs.x16,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt num,
          Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        omega
      change (if decide ((s172.reg 15).toNat ≤ (s172.reg 16).toNat) then {s172 with pc := s172.pc + (284 : BitVec 13).signExtend 64} else cpuAdvance s172 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s172 with pc := p}) (advanceAt (s := s172) H172.pc 4)
      · contradiction
    obtain ⟨u176,f172,H176⟩ := branch (s := s172) H172 (by decide) (by unfold lengthOf;decide) (br 16 15 284 .BGEU)
      (by cases shape a <;> decide) (decode172 _ _ H172.board)
      (retireBgeu _ s172 H172.agree H172.board 16 15 284 (by decide) (H172.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 176 else 456) = pc172 at f172 H176
    let s176 := {s172 with pc := pc172}
    change Ready e (shape a) (if i < a.count then 176 else 456) u176 s176 at H176
    rw [ite_eq_left hi] at H176
    have rest : Runs e m a u176 s176
        (compareLog e m (checkLog e m a i) (advanceLog e (loopLog e m a (i+1) n))
          12 176 (a.request+20) (cursor a i)) := by
      refine compareWords ha (by decide) (by decide) _ _ _ _ _ _ _ _ _ s176 (hitBlocks (shape a))
        H176 mem ?_ ?_ (requestArea ha he (by omega) (by omega) (by omega))
        (stateArea ha he (by omega) (by omega) (by omega)) ?_ ?_
      · rw [show s176.reg 11 = addr a.request from rgs.x11,← BitVec.ofNat_add]
      · rw [show s176.reg 14 = addr (cursor a i) from rgs.x14,← BitVec.ofNat_add];rfl
      · intro v t ht stay yes
        exact check he ha hi t ht (stay.mem.trans mem)
          ((stay.reg 10 (by decide) (by decide)).trans rgs.x10) ((stay.reg 11 (by decide) (by decide)).trans rgs.x11) ((stay.reg 12 (by decide) (by decide)).trans rgs.x12) ((stay.reg 14 (by decide) (by decide)).trans rgs.x14)
          (found he hi prior yes)
      · intro v t ht stay no
        exact advance ha t ht (stay.mem.trans mem)
          ⟨((stay.reg 10 (by decide) (by decide)).trans rgs.x10),((stay.reg 11 (by decide) (by decide)).trans rgs.x11),((stay.reg 12 (by decide) (by decide)).trans rgs.x12),((stay.reg 14 (by decide) (by decide)).trans rgs.x14),((stay.reg 15 (by decide) (by decide)).trans rgs.x15),((stay.reg 16 (by decide) (by decide)).trans rgs.x16)⟩ _
          (ih (i+1) (by omega) (priorNext prior no))
    exact f172.pre (rest)

private theorem start (he : Entry m a) (ha : admitted e m a) (s144 : CPU)
    (H144 : Ready e (shape a) 144 u s144) (mem : s144.mem = m)
    (x10 : s144.reg 10 = addr a.state) (x11 : s144.reg 11 = addr a.request)
    (x12 : s144.reg 12 = addr a.out) (yes : gate m a) : Runs e m a u s144 (startLog e m a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have al : headAt a % 8 = 0 := by
    have := he.stateAligned
    have : valRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt;omega
  obtain ⟨u148,f144,H148⟩ := setReg (s := s144) H144 (by decide) (by unfold lengthOf;decide) (high 13 (valRef (shape a)))
    (by cases shape a <;> decide) (decode144 _ _ H144.board) (retireHigh _ _ _ _ H144.agree H144.board) rfl
    13 (addr (((valRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 13 (addr (((valRef (shape a)+2048)/4096)*4096))
  obtain ⟨u152,f148,H152⟩ := setReg (s := s148) H148 (by decide) (by unfold lengthOf;decide) (addi 13 13 296)
    (by cases shape a <;> decide) (decode148 _ _ H148.board) (retireAddi _ _ H148.agree H148.board _ _ _) rfl
    13 (addr (valRef (shape a))) (by decide) (by
      change cpuPut _ 13 (addr (((valRef (shape a)+2048)/4096)*4096) + addr 296) = _
      cases shape a <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 13 (addr (valRef (shape a)))
  obtain ⟨u156,f152,H156⟩ := setReg (s := s152) H152 (by decide) (by unfold lengthOf;decide) (alu 13 10 13 .ADD)
    (by cases shape a <;> decide) (decode152 _ _ H152.board) (retireAdd _ _ H152.agree H152.board _ _ _) rfl
    13 (addr (headAt a)) (by decide) (by
      change cpuPut _ 13 (s152.reg 10 + s152.reg 13) = _
      rw [show s152.reg 10 = addr a.state from x10,show s152.reg 13 = addr (valRef (shape a)) from rfl,
        ← BitVec.ofNat_add];rfl)
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 13 (addr (headAt a))
  have x13 : s156.reg 13 = addr (headAt a) := rfl
  obtain ⟨u160,f156,H160⟩ := read (s := s156) ha H156 (by decide) (by unfold lengthOf;decide)
    13 (headAt a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 14 (by decide) 0 (by change s156.reg 13 + addr 0 = _;rw [show s156.reg 13 = addr (headAt a) from x13,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode156 _ _ H156.board)
  have val156 : u64At s156.mem (headAt a+0) = a.offset := by change u64At s144.mem _ = _;rw [mem,Nat.add_zero,he.offsetEq] <;> rfl
  rw [val156] at f156 H160
  let s160 := cpuPut (cpuAdvance s156 4) 14 (addr (a.offset))
  obtain ⟨u164,f160,H164⟩ := setReg (s := s160) H160 (by decide) (by unfold lengthOf;decide) (alu 14 10 14 .ADD)
    (by cases shape a <;> decide) (decode160 _ _ H160.board) (retireAdd _ _ H160.agree H160.board _ _ _) rfl
    14 (addr (cursor a 0)) (by decide) (by
      change cpuPut _ 14 (s160.reg 10 + s160.reg 14) = _
      rw [show s160.reg 10 = addr a.state from x10,show s160.reg 14 = addr a.offset from rfl,
        ← BitVec.ofNat_add];rfl)
    (ev := quiet e 160) (Event.mk.injEq .. |>.mpr ⟨H160.pc,H160.sp,rfl,rfl⟩)
  let s164 := cpuPut (cpuAdvance s160 4) 14 (addr (cursor a 0))
  obtain ⟨u168,f164,H168⟩ := read (s := s164) ha H164 (by decide) (by unfold lengthOf;decide)
    13 (headAt a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 15 (by decide) 8 (by change s164.reg 13 + addr 8 = _;rw [show s164.reg 13 = addr (headAt a) from x13,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode164 _ _ H164.board)
  have val164 : u64At s164.mem (headAt a+8+0) = a.count := by change u64At s144.mem _ = _;rw [mem,he.countEq] <;> rfl
  rw [val164] at f164 H168
  let s168 := cpuPut (cpuAdvance s164 4) 15 (addr (a.count))
  obtain ⟨u172,f168,H172⟩ := setReg (s := s168) H168 (by decide) (by unfold lengthOf;decide) (addi 16 0 0)
    (by cases shape a <;> decide) (decode168 _ _ H168.board) (retireAddi _ _ H168.agree H168.board _ _ _) rfl
    16 (0) (by decide) (rfl)
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s168 4) 16 (0)
  have rest := scan he ha a.count 0 (by omega) ⟨yes,fun j hj => by omega⟩ s172 H172 mem
    ⟨x10,x11,x12,rfl,rfl,rfl⟩
  exact f144.pre (f148.pre (f152.pre (f156.pre (f160.pre (f164.pre (f168.pre (rest)))))))
theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.request) (x12 : s0.reg 12 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by



  have ral := he.requestAligned
  refine compareWords ha (by decide) (by decide) _ _ _ _ _ _ _ _ _ s0 (gateBlocks (shape a))
    H0 mem (by rw [x11,← BitVec.ofNat_add]) (by rw [x11,← BitVec.ofNat_add])
    (requestArea ha he (by omega) (by omega) (by omega))
    (requestArea ha he (by omega) (by omega) (by omega)) ?_ ?_
  · intro v t ht stay yes
    exact start he ha t ht (stay.mem.trans mem)
      ((stay.reg 10 (by decide) (by decide)).trans x10) ((stay.reg 11 (by decide) (by decide)).trans x11) ((stay.reg 12 (by decide) (by decide)).trans x12) yes
  · intro v t ht stay no
    exact reject he ha t ht (stay.mem.trans mem) ((stay.reg 12 (by decide) (by decide)).trans x12) (different no)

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
  have arg1 : s0.reg 11 = addr a.request := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have runOK := run ha he s0 H0 mem arg0 arg1 arg2
  obtain ⟨out,walk,ret,sys,post⟩ := runOK
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_is_valid_switch_to_compounding_request
