import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_get_eligible_validator_indices.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_eligible_validator_indices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetEligibleValidatorIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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
private theorem listRAM (ha : admitted e m a) {x : Nat} (h : a.out ≤ x) (hi : x+8 ≤ a.out+a.room) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.out + addr (x-a.out) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.offset (by omega)
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl
def flagLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩


def advanceLog (e : Env) (tail : List Event) := quiet e 116 :: quiet e 120 :: quiet e 124 :: tail
def putLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 100 :: quiet e 104 :: writeLog e 108 (cell a (used a i)) :: quiet e 112 :: advanceLog e tail
def flagTail (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  flagLog e 84 (cursor a i+88) :: quiet e 88 :: (if slashed a i then
    readLog e 92 (cursor a i+120) :: quiet e 96 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail)
    else advanceLog e tail)
def loopLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 64 :: quiet e 128 :: writeLog e 132 (a.out+8) :: writeLog e 136 (a.out+16) :: quiet e 140 :: quiet e 144 :: []
  | n+1 =>
    let tail := loopLog e a (i+1) n
    quiet e 64 :: readLog e 68 (cursor a i+104) :: quiet e 72 ::
    (if prev a < act a i then flagTail e a i tail else
      readLog e 76 (cursor a i+112) :: quiet e 80 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail))
def initLog (e : Env) (a : Args) := quiet e 44 :: readLog e 48 (headAt a) :: quiet e 52 :: quiet e 56 :: quiet e 60 :: loopLog e a 0 a.count
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: readLog e 8 (headAt a+8) :: quiet e 12 :: quiet e 16 :: readLog e 20 (a.out) :: quiet e 24 :: (if a.room < need a then quiet e 148 :: quiet e 152 :: [] else
    readLog e 28 (a.state+48) :: quiet e 32 :: quiet e 36 :: (if current a = 0 then initLog e a else quiet e 40 :: initLog e a))

private structure Loop (a : Args) (i : Nat) (s : CPU) : Prop where
  dst : s.reg 11 = addr a.out
  num : s.reg 12 = addr a.count
  epoch : s.reg 13 = addr (prev a)
  cur : s.reg 14 = addr (cursor a i)
  idx : s.reg 15 = addr i
  len : s.reg 16 = addr (used a i)
  next : s.reg 17 = addr (prev a+1)


private theorem advance (_ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s116 : CPU) (H116 : Ready e (shape a) 116 u s116)
    (h : Scanned m a (i+1) s116.mem)
    (dst : s116.reg 11 = addr a.out) (num : s116.reg 12 = addr a.count)
    (epoch : s116.reg 13 = addr (prev a)) (cur : s116.reg 14 = addr (cursor a i))
    (idx : s116.reg 15 = addr i) (len : s116.reg 16 = addr (used a (i+1)))
    (nx : s116.reg 17 = addr (prev a+1)) :
    Runs e m a u s116 (advanceLog e tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide) (by unfold lengthOf;decide) (addi 14 14 128)
    (by cases shape a <;> decide) (decode116 _ _ H116.board) (retireAddi _ _ H116.agree H116.board _ _ _) rfl
    14 (addr (cursor a (i+1))) (by decide) (by
      change cpuPut _ 14 (s116.reg 14 + addr 128) = _
      rw [show s116.reg 14 = addr (cursor a i) from cur,← BitVec.ofNat_add];rw [show cursor a i + 128 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 14 (addr (cursor a (i+1)))
  obtain ⟨u124,f120,H124⟩ := setReg (s := s120) H120 (by decide) (by unfold lengthOf;decide) (addi 15 15 1)
    (by cases shape a <;> decide) (decode120 _ _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    15 (addr (i+1)) (by decide) (by
      change cpuPut _ 15 (s120.reg 15 + addr 1) = _
      rw [show s120.reg 15 = addr (i) from idx,← BitVec.ofNat_add])
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 15 (addr (i+1))
  have taken : s124.pc + ((-60) : BitVec 13).signExtend 64 = pcAt e 64 := by
    rw [show s124.pc = pcAt e 124 from H124.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s124 (br 0 0 (-60) .BGEU) = {s124 with pc := pcAt e 64} := by
    have eq : ((s124.reg 0).toNat ≤ (s124.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s124.reg 0).toNat ≤ (s124.reg 0).toNat) then {s124 with pc := s124.pc + ((-60) : BitVec 13).signExtend 64} else cpuAdvance s124 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u128,f124,H128⟩ := branch (s := s124) H124 (by decide) (by unfold lengthOf;decide) (br 0 0 (-60) .BGEU)
    (by cases shape a <;> decide) (decode124 _ _ H124.board)
    (retireBgeu _ s124 H124.agree H124.board 0 0 (-60) (by decide) (H124.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e 64 = pc124 at f124 H128
  let s128 := {s124 with pc := pc124}
  change Ready e (shape a) 64 u128 s128 at H128
  have rest := cont _ s128 H128 ⟨dst,num,epoch,rfl,rfl,len,nx⟩ h
  exact f116.pre (f120.pre (f124.pre (rest)))

private theorem pushIndex (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s100 : CPU) (H100 : Ready e (shape a) 100 u s100) (l : Loop a i s100) (h : Scanned m a i s100.mem)
    (yes : selected a i = true) :
    Runs e m a u s100 (putLog e a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (shift 7 16 3 .SLLI)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireSll _ _ H100.agree H100.board _ _ _) rfl
    7 (addr (8*(used a i))) (by decide) (by
      change cpuPut _ 7 (s100.reg 16 <<< 3) = _
      rw [show s100.reg 16 = addr (used a i) from l.len]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show used a i < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 7 (addr (8*(used a i)))
  obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (alu 7 11 7 .ADD)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireAdd _ _ H104.agree H104.board _ _ _) rfl
    7 (addr (a.out+8*used a i)) (by decide) (by
      change cpuPut _ 7 (s104.reg 11 + s104.reg 7) = _
      rw [show s104.reg 11 = addr a.out from l.dst,show s104.reg 7 = addr (8*used a i) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 7 (addr (a.out+8*used a i))
  have cellFit : cell a (used a i)+8 ≤ a.out+a.room := by unfold need at cap;unfold cell;omega
  obtain ⟨u112,f108,H112,wr⟩ := write (s := s108) ha H108 (by decide) (by unfold lengthOf;decide)
    15 7 24 (cell a (used a i)) i
    (by change addr (a.out+8*used a i) + addr 24 = _;rw [← BitVec.ofNat_add];unfold cell;congr 1;omega) l.idx
    (by unfold Fits;omega) (by have := he.outAligned;unfold cell;omega)
    (listRAM ha (by unfold cell;omega) cellFit) (by omega)
    (fun _ hq => writableCell cap hi yes hq) (by cases shape a <;> decide) (decode108 _ _ H108.board)
  let s112 := {cpuAdvance s108 4 with mem := store64Mem s108.mem (addr (cell a (used a i))) (addr i)}
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (addi 16 16 1)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    16 (addr (used a (i+1))) (by decide) (by
      change cpuPut _ 16 (s112.reg 16 + addr 1) = _
      rw [show s112.reg 16 = addr (used a i) from l.len,← BitVec.ofNat_add];rw [usedNext yes])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 16 (addr (used a (i+1)))
  have rest := advance ha he cap hi cont _ H116 (h.push he cap hi yes wr) l.dst l.num l.epoch l.cur l.idx rfl l.next
  exact f100.pre (f104.pre (f108.pre (f112.pre (rest))))

private theorem skipIndexStep (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s116 : CPU) (H116 : Ready e (shape a) 116 u s116) (l : Loop a i s116) (h : Scanned m a i s116.mem)
    (no : selected a i = false) :
    Runs e m a u s116 (advanceLog e tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  exact advance ha he cap hi cont _ H116 (h.skip no) l.dst l.num l.epoch l.cur l.idx
    (by rw [usedSame no];exact l.len) l.next

private theorem withdrawStep (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s92 : CPU) (H92 : Ready e (shape a) 92 u s92) (l : Loop a i s92) (h : Scanned m a i s92.mem)
    (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) (sl : slashed a i = true) :
    Runs e m a u s92 (readLog e 92 (cursor a i+120) :: quiet e 96 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail)) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  obtain ⟨u96,f92,H96⟩ := read (s := s92) ha H92 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+120) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 120 (by change s92.reg 14 + addr 120 = _;rw [l.cur,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  have val92 : u64At s92.mem (cursor a i+120+0) = withdraw a i := by exact (h.fields he cap hi).2.2.1
  rw [val92] at f92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 6 (addr (withdraw a i))
  have be := EpochBounds a
  have taken : s96.pc + (20 : BitVec 13).signExtend 64 = pcAt e 116 := by
    rw [show s96.pc = pcAt e 96 from H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s96 (br 17 6 20 .BGEU) = {s96 with pc := pcAt e (if prev a+1 < withdraw a i then 100 else 116)} := by
    have eq : ((s96.reg 6).toNat ≤ (s96.reg 17).toNat) ↔ ¬prev a+1 < withdraw a i := by
      have left : s96.reg 17 = addr (prev a+1) := l.next
      have right : s96.reg 6 = addr (withdraw a i) := rfl
      rw [left,right,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show prev a+1 < 2^64 by omega),Nat.mod_eq_of_lt (show withdraw a i < 2^64 from UInt64.toNat_lt _)]
      omega
    change (if decide ((s96.reg 6).toNat ≤ (s96.reg 17).toNat) then {s96 with pc := s96.pc + (20 : BitVec 13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
    · rfl
  obtain ⟨u100,f96,H100⟩ := branch (s := s96) H96 (by decide) (by unfold lengthOf;decide) (br 17 6 20 .BGEU)
    (by cases shape a <;> decide) (decode96 _ _ H96.board)
    (retireBgeu _ s96 H96.agree H96.board 17 6 20 (by decide) (H96.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if prev a+1 < withdraw a i then 100 else 116) = pc96 at f96 H100
  let s100 := {s96 with pc := pc96}
  change Ready e (shape a) (if prev a+1 < withdraw a i then 100 else 116) u100 s100 at H100
  have rest : Runs e m a u100 s100 (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail) := by
    by_cases lt : prev a+1 < withdraw a i
    · simp only [ite_eq_left lt] at H100 ⊢
      exact pushIndex ha he cap hi cont _ H100 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by simp [selected,sl,lt])
    · simp only [ite_eq_right lt] at H100 ⊢
      exact skipIndexStep ha he cap hi cont _ H100 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by simp [selected,lt];omega)
  exact f92.pre (f96.pre (rest))

private theorem flagStep (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s84 : CPU) (H84 : Ready e (shape a) 84 u s84) (l : Loop a i s84) (h : Scanned m a i s84.mem)
    (off : ¬(act a i ≤ prev a ∧ prev a < leaveEpoch a i)) :
    Runs e m a u s84 (flagTail e a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  have ptr : s84.reg 14 + (88 : BitVec 12).signExtend 64 = addr (cursor a i+88) := by
    change s84.reg 14 + addr 88 = _;rw [l.cur,← BitVec.ofNat_add]
  have win : RAMWindow (s84.reg 14 + (88 : BitVec 12).signExtend 64) 1 := by
    rw [ptr,show addr (cursor a i+88) = addr a.state + addr (cursor a i+88-a.state) by
      rw [← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]]
    exact ha.2.2.1.offset (by omega)
  have perm : canReadSpan e.canRead (s84.reg 14 + (88 : BitVec 12).signExtend 64) 1 = true := by
    rw [ptr];apply bytePermissions
    intro j hj
    apply ha.2.1.readPerm
    left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have retired : Retired e.canRead u s84 4 flagAt := by
    obtain ⟨v,rt,bv,av,sys⟩ := lantern_rlp_uint256.retire_load_1 u s84 H84.agree H84.board 4 14 6 88 win (Nat.mod_one _) perm
    exact ⟨v,rt,bv,av,sys⟩
  let byte := s84.mem (addr (cursor a i+88))
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;decide) flagAt
    (by cases shape a <;> decide) (decode84 _ _ H84.board) retired rfl
    6 (byte.zeroExtend 64) (by decide) (by
      change cpuPut _ 6 ((s84.mem (s84.reg 14 + (88 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [ptr])
    (ev := flagLog e 84 (cursor a i+88)) (Event.mk.injEq .. |>.mpr
      ⟨H84.pc,H84.sp,congrArg (fun p => [DataAccess.mk false p 1]) ptr,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 6 (byte.zeroExtend 64)
  have taken : s88.pc + (28 : BitVec 13).signExtend 64 = pcAt e 116 := by
    rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s88 (br 6 0 28 .BEQ) = {s88 with pc := pcAt e (if (slashed a i = true) then 92 else 116)} := by
    have eq : (s88.reg 6 = s88.reg 0) ↔ ¬(slashed a i = true) := by
      change byte.setWidth 64 = 0 ↔ _
      rw [← (h.fields he cap hi).2.2.2]
      change byte.setWidth 64 = 0 ↔ ¬byte.toNat ≠ 0
      rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := byte.isLt;omega)]
      simp
    change (if decide (s88.reg 6 = s88.reg 0) then {s88 with pc := s88.pc + (28 : BitVec 13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
    · rfl
  obtain ⟨u92,f88,H92⟩ := branch (s := s88) H88 (by decide) (by unfold lengthOf;decide) (br 6 0 28 .BEQ)
    (by cases shape a <;> decide) (decode88 _ _ H88.board)
    (NodeStreamList.retireBeq _ s88 H88.agree H88.board 6 0 28 (by decide) (H88.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if (slashed a i = true) then 92 else 116) = pc88 at f88 H92
  let s92 := {s88 with pc := pc88}
  change Ready e (shape a) (if (slashed a i = true) then 92 else 116) u92 s92 at H92
  have rest : Runs e m a u92 s92 (if slashed a i then readLog e 92 (cursor a i+120) :: quiet e 96 :: (if prev a+1 < withdraw a i then putLog e a i tail else advanceLog e tail) else advanceLog e tail) := by
    by_cases lt : slashed a i = true
    · simp only [ite_eq_left lt] at H92 ⊢
      exact withdrawStep ha he cap hi cont _ H92 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h off lt
    · simp only [ite_eq_right lt] at H92 ⊢
      exact skipIndexStep ha he cap hi cont _ H92 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by simp [selected,lt];omega)
  exact f84.pre (f88.pre (rest))

private theorem exitStep (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s76 : CPU) (H76 : Ready e (shape a) 76 u s76) (l : Loop a i s76) (h : Scanned m a i s76.mem)
    (lo : act a i ≤ prev a) :
    Runs e m a u s76 (readLog e 76 (cursor a i+112) :: quiet e 80 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail)) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  obtain ⟨u80,f76,H80⟩ := read (s := s76) ha H76 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+112) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 112 (by change s76.reg 14 + addr 112 = _;rw [l.cur,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode76 _ _ H76.board)
  have val76 : u64At s76.mem (cursor a i+112+0) = leaveEpoch a i := by exact (h.fields he cap hi).2.1
  rw [val76] at f76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 6 (addr (leaveEpoch a i))
  have be := EpochBounds a
  have taken : s80.pc + (20 : BitVec 13).signExtend 64 = pcAt e 100 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s80 (br 13 6 20 .BLTU) = {s80 with pc := pcAt e (if prev a < leaveEpoch a i then 100 else 84)} := by
    have eq : ((s80.reg 13).toNat < (s80.reg 6).toNat) ↔ prev a < leaveEpoch a i := by
      have left : s80.reg 13 = addr (prev a) := l.epoch
      have right : s80.reg 6 = addr (leaveEpoch a i) := rfl
      rw [left,right,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show prev a < 2^64 by omega),Nat.mod_eq_of_lt (show leaveEpoch a i < 2^64 from UInt64.toNat_lt _)]

    change (if decide ((s80.reg 13).toNat < (s80.reg 6).toNat) then {s80 with pc := s80.pc + (20 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;decide) (br 13 6 20 .BLTU)
    (by cases shape a <;> decide) (decode80 _ _ H80.board)
    (retireBltu _ s80 H80.agree H80.board 13 6 20 (by
      change Sail.BitVec.access (s80.pc + (20 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H80.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if prev a < leaveEpoch a i then 100 else 84) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e (shape a) (if prev a < leaveEpoch a i then 100 else 84) u84 s84 at H84
  have rest : Runs e m a u84 s84 (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail) := by
    by_cases lt : prev a < leaveEpoch a i
    · simp only [ite_eq_left lt] at H84 ⊢
      exact pushIndex ha he cap hi cont _ H84 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by simp [selected,lo,lt])
    · simp only [ite_eq_right lt] at H84 ⊢
      exact flagStep ha he cap hi cont _ H84 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by omega)
  exact f76.pre (f80.pre (rest))

private theorem actStep (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 64 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s68 : CPU) (H68 : Ready e (shape a) 68 u s68) (l : Loop a i s68) (h : Scanned m a i s68.mem)
     :
    Runs e m a u s68 (readLog e 68 (cursor a i+104) :: quiet e 72 :: (if prev a < act a i then flagTail e a i tail else readLog e 76 (cursor a i+112) :: quiet e 80 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail))) := by
  have hb := he.bounds
  have hc := he.range hi
  have hu := usedBound a i
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by have := he.aligned;have := he.stateAligned;unfold cursor;omega
  obtain ⟨u72,f68,H72⟩ := read (s := s68) ha H68 (by decide) (by unfold lengthOf;decide)
    14 (cursor a i+104) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 104 (by change s68.reg 14 + addr 104 = _;rw [l.cur,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode68 _ _ H68.board)
  have val68 : u64At s68.mem (cursor a i+104+0) = act a i := by exact (h.fields he cap hi).1
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 6 (addr (act a i))
  have be := EpochBounds a
  have taken : s72.pc + (12 : BitVec 13).signExtend 64 = pcAt e 84 := by
    rw [show s72.pc = pcAt e 72 from H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s72 (br 13 6 12 .BLTU) = {s72 with pc := pcAt e (if prev a < act a i then 84 else 76)} := by
    have eq : ((s72.reg 13).toNat < (s72.reg 6).toNat) ↔ prev a < act a i := by
      have left : s72.reg 13 = addr (prev a) := l.epoch
      have right : s72.reg 6 = addr (act a i) := rfl
      rw [left,right,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show prev a < 2^64 by omega),Nat.mod_eq_of_lt (show act a i < 2^64 from UInt64.toNat_lt _)]

    change (if decide ((s72.reg 13).toNat < (s72.reg 6).toNat) then {s72 with pc := s72.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u76,f72,H76⟩ := branch (s := s72) H72 (by decide) (by unfold lengthOf;decide) (br 13 6 12 .BLTU)
    (by cases shape a <;> decide) (decode72 _ _ H72.board)
    (retireBltu _ s72 H72.agree H72.board 13 6 12 (by
      change Sail.BitVec.access (s72.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H72.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if prev a < act a i then 84 else 76) = pc72 at f72 H76
  let s76 := {s72 with pc := pc72}
  change Ready e (shape a) (if prev a < act a i then 84 else 76) u76 s76 at H76
  have rest : Runs e m a u76 s76 (if prev a < act a i then flagTail e a i tail else readLog e 76 (cursor a i+112) :: quiet e 80 :: (if prev a < leaveEpoch a i then putLog e a i tail else flagTail e a i tail)) := by
    by_cases lt : prev a < act a i
    · simp only [ite_eq_left lt] at H76 ⊢
      exact flagStep ha he cap hi cont _ H76 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by omega)
    · simp only [ite_eq_right lt] at H76 ⊢
      exact exitStep ha he cap hi cont _ H76 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h (by omega)
  exact f68.pre (f72.pre (rest))

private theorem publishList (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    (s128 : CPU) (H128 : Ready e (shape a) 128 u s128)
    (l : Loop a a.count s128) (h : Scanned m a a.count s128.mem) :
    Runs e m a u s128 (quiet e 128 :: writeLog e 132 (a.out+8) :: writeLog e 136 (a.out+16) :: quiet e 140 :: quiet e 144 :: []) := by
  have hb := he.bounds
  have hu := usedBound a a.count
  have hn := he.num
  have room : 24+8*a.count ≤ a.room := cap
  have align := he.outAligned
  obtain ⟨u132,f128,H132⟩ := setReg (s := s128) H128 (by decide) (by unfold lengthOf;decide) (addi 5 0 24)
    (by cases shape a <;> decide) (decode128 _ _ H128.board) (retireAddi _ _ H128.agree H128.board _ _ _) rfl
    5 (addr 24) (by decide) (rfl)
    (ev := quiet e 128) (Event.mk.injEq .. |>.mpr ⟨H128.pc,H128.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s128 4) 5 (addr 24)
  obtain ⟨u136,f132,H136,w132⟩ := write (s := s132) ha H132 (by decide) (by unfold lengthOf;decide)
    5 11 8 (a.out+8) (24)
    (by change s132.reg 11 + addr 8 = _;rw [show s132.reg 11 = addr a.out from l.dst,← BitVec.ofNat_add]) rfl
    (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq; refine ⟨cap,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode132 _ _ H132.board)
  let s136 := {cpuAdvance s132 4 with mem := store64Mem s132.mem (addr (a.out+8)) (addr (24))}
  obtain ⟨u140,f136,H140,w136⟩ := write (s := s136) ha H136 (by decide) (by unfold lengthOf;decide)
    16 11 16 (a.out+16) (used a a.count)
    (by change s136.reg 11 + addr 16 = _;rw [show s136.reg 11 = addr a.out from l.dst,← BitVec.ofNat_add]) l.len
    (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq; refine ⟨cap,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode136 _ _ H136.board)
  let s140 := {cpuAdvance s136 4 with mem := store64Mem s136.mem (addr (a.out+16)) (addr (used a a.count))}
  have rest := finish ha H140 (status := 0) (by decide) (h.finish he cap w132 w136) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode140 _ _ H140.board) (decode144 _)
  exact f128.pre (f132.pre (f136.pre (rest)))

private theorem scanLoop (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    (n i : Nat) (count : i+n = a.count)
    (s64 : CPU) (H64 : Ready e (shape a) 64 u s64) (l : Loop a i s64)
    (h : Scanned m a i s64.mem) : Runs e m a u s64 (loopLog e a i n) := by
  induction n generalizing i u s64 with
  | zero =>
    have hn := he.num
    have taken : s64.pc + (64 : BitVec 13).signExtend 64 = pcAt e 128 := by
      rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s64 (br 15 12 64 .BGEU) = {s64 with pc := pcAt e (if i < a.count then 68 else 128)} := by
      have eq : ((s64.reg 12).toNat ≤ (s64.reg 15).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s64.reg 12).toNat ≤ (s64.reg 15).toNat) then {s64 with pc := s64.pc + (64 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
      · rfl
    obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 15 12 64 .BGEU)
      (by cases shape a <;> decide) (decode64 _ _ H64.board)
      (retireBgeu _ s64 H64.agree H64.board 15 12 64 (by decide) (H64.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 68 else 128) = pc64 at f64 H68
    let s68 := {s64 with pc := pc64}
    change Ready e (shape a) (if i < a.count then 68 else 128) u68 s68 at H68
    rw [ite_eq_right (by omega)] at H68
    have eq : i = a.count := by omega
    subst i
    exact f64.pre (publishList ha he cap _ H68 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h)
  | succ n ih =>
    have hn := he.num
    have taken : s64.pc + (64 : BitVec 13).signExtend 64 = pcAt e 128 := by
      rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s64 (br 15 12 64 .BGEU) = {s64 with pc := pcAt e (if i < a.count then 68 else 128)} := by
      have eq : ((s64.reg 12).toNat ≤ (s64.reg 15).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s64.reg 12).toNat ≤ (s64.reg 15).toNat) then {s64 with pc := s64.pc + (64 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
      · rfl
    obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 15 12 64 .BGEU)
      (by cases shape a <;> decide) (decode64 _ _ H64.board)
      (retireBgeu _ s64 H64.agree H64.board 15 12 64 (by decide) (H64.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 68 else 128) = pc64 at f64 H68
    let s68 := {s64 with pc := pc64}
    change Ready e (shape a) (if i < a.count then 68 else 128) u68 s68 at H68
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H68
    exact f64.pre (actStep ha he cap hi (fun _ s hs => ih (i+1) (by omega) s hs) _ H68 ⟨l.dst,l.num,l.epoch,l.cur,l.idx,l.len,l.next⟩ h)

private theorem prepare (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    (s44 : CPU) (H44 : Ready e (shape a) 44 u s44) (mem : s44.mem = m)
    (x10 : s44.reg 10 = addr a.state) (x11 : s44.reg 11 = addr a.out)
    (x5 : s44.reg 5 = addr (a.state+((valRef (shape a)+2048)/4096)*4096)) (x12 : s44.reg 12 = addr a.count)
    (x13 : s44.reg 13 = addr (prev a)) :
    Runs e m a u s44 (initLog e a) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : valRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt;omega
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;decide) (addi 17 13 1)
    (by cases shape a <;> decide) (decode44 _ _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    17 (addr (prev a+1)) (by decide) (by change cpuPut _ 17 (s44.reg 13 + addr 1) = _;rw [x13,← BitVec.ofNat_add])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 17 (addr (prev a+1))
  obtain ⟨u52,f48,H52⟩ := read (s := s48) ha H48 (by decide) (by unfold lengthOf;decide)
    5 (headAt a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 14 (by decide) 296 (by
      have ptr : s48.reg 5 = addr (a.state+((valRef (shape a)+2048)/4096)*4096) := x5
      have eq : addr (((valRef (shape a)+2048)/4096)*4096) + (296 : BitVec 12).signExtend 64 =
          addr (valRef (shape a)) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((valRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((valRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [headAt,Nat.add_assoc,Nat.add_zero])
    (by decide) (by cases shape a <;> decide) (decode48 _ _ H48.board)
  have val48 : u64At s48.mem (headAt a+0) = a.offset := by change u64At s44.mem _ = _;rw [mem];exact he.offsetEq
  rw [val48] at f48 H52
  let s52 := cpuPut (cpuAdvance s48 4) 14 (addr (a.offset))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 14 10 14 .ADD)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    14 (addr (cursor a 0)) (by decide) (by change cpuPut _ 14 (s52.reg 10 + s52.reg 14) = _;rw [show s52.reg 10 = addr a.state from x10,show s52.reg 14 = addr a.offset from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 14 (addr (cursor a 0))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (addi 15 0 0)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    15 (0) (by decide) (rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 15 (0)
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (addi 16 0 0)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    16 (0) (by decide) (rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 16 (0)
  have rest := scanLoop ha he cap a.count 0 (by omega) _ H64 ⟨x11,x12,x13,rfl,rfl,rfl,rfl⟩
    (by change Scanned m a 0 s44.mem;rw [mem];exact start ..)
  exact f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (rest)))))

private theorem setup (ha : admitted e m a) (he : Entry m a) (cap : need a ≤ a.room)
    (s28 : CPU) (H28 : Ready e (shape a) 28 u s28) (mem : s28.mem = m)
    (x10 : s28.reg 10 = addr a.state) (x11 : s28.reg 11 = addr a.out)
    (x5 : s28.reg 5 = addr (a.state+((valRef (shape a)+2048)/4096)*4096)) (x12 : s28.reg 12 = addr a.count) :
    Runs e m a u s28 (readLog e 28 (a.state+48) :: quiet e 32 :: quiet e 36 :: (if current a = 0 then initLog e a else quiet e 40 :: initLog e a)) := by
  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : valRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt;omega
  obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold lengthOf;decide)
    10 (a.state+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 13 (by decide) 48 (by change s28.reg 10 + addr 48 = _;rw [x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode28 _ _ H28.board)
  have val28 : u64At s28.mem (a.state+48+0) = a.slot.toNat := by change u64At s28.mem _ = _;rw [mem];exact he.slotEq
  rw [val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 13 (addr (a.slot.toNat))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (shift 13 13 (BitVec.ofNat 6 (log2SlotsPerEpoch (shape a))) .SRLI)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireSrl _ _ H32.agree H32.board _ _ _) rfl
    13 (addr (current a)) (by decide) (by
      have eq : ∀ p, cpuStep s32 (shift 13 13 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SRLI) =
          cpuPut (cpuAdvance s32 4) 13 (s32.reg 13 >>> log2SlotsPerEpoch p) := by intro p;cases p <;> rfl
      rw [eq,show s32.reg 13 = addr a.slot.toNat from rfl]
      congr 1;apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (EpochBounds a).1];rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 13 (addr (current a))
  have taken : s36.pc + (8 : BitVec 13).signExtend 64 = pcAt e 44 := by
    rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s36 (br 13 0 8 .BEQ) = {s36 with pc := pcAt e (if current a = 0 then 44 else 40)} := by
    have eq : (s36.reg 13 = s36.reg 0) ↔ current a = 0 := by
      change addr (current a) = addr 0 ↔ _;exact natEq _ _ (EpochBounds a).1 (by decide)
    change (if decide (s36.reg 13 = s36.reg 0) then {s36 with pc := s36.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s36 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
  obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (br 13 0 8 .BEQ)
    (by cases shape a <;> decide) (decode36 _ _ H36.board)
    (NodeStreamList.retireBeq _ s36 H36.agree H36.board 13 0 8 (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if current a = 0 then 44 else 40) = pc36 at f36 H40
  let s40 := {s36 with pc := pc36}
  change Ready e (shape a) (if current a = 0 then 44 else 40) u40 s40 at H40
  have rest : Runs e m a u40 s40 (if current a = 0 then initLog e a else quiet e 40 :: initLog e a) := by
    by_cases hz : current a = 0
    · simp only [ite_eq_left hz] at H40 ⊢
      exact prepare ha he cap _ H40 mem x10 x11 x5 x12 (by change addr (current a) = addr (prev a);unfold prev;rw [hz])
    · simp only [ite_eq_right hz] at H40 ⊢
      obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (addi 13 13 (-1))
        (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
        13 (addr (prev a)) (by decide) (by
          change cpuPut _ 13 (addr (current a) + (-1)) = _
          rw [show current a = prev a+1 by unfold prev;omega]
          unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
        (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
      let s44 := cpuPut (cpuAdvance s40 4) 13 (addr (prev a))
      exact f40.pre (prepare ha he cap _ H44 mem x10 x11 x5 x12 rfl)
  exact f28.pre (f32.pre (f36.pre (rest)))
theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by

  have hb := he.bounds
  have mono : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : valRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt;omega
  obtain ⟨u4,f0,H4⟩ := setReg (s := s0) H0 (by decide) (by unfold lengthOf;decide) (high 5 (valRef (shape a)))
    (by cases shape a <;> decide) (decode0 _ _ H0.board) (retireHigh _ _ _ _ H0.agree H0.board) rfl
    5 (addr (((valRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (((valRef (shape a)+2048)/4096)*4096))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (alu 5 10 5 .ADD)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
    5 (addr (a.state+((valRef (shape a)+2048)/4096)*4096)) (by decide) (by change cpuPut _ 5 (s4.reg 10 + s4.reg 5) = _;rw [show s4.reg 10 = addr a.state from x10,show s4.reg 5 = addr (((valRef (shape a)+2048)/4096)*4096) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (a.state+((valRef (shape a)+2048)/4096)*4096))
  obtain ⟨u12,f8,H12⟩ := read (s := s8) ha H8 (by decide) (by unfold lengthOf;decide)
    5 (headAt a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 12 (by decide) 304 (by
      have ptr : s8.reg 5 = addr (a.state+((valRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((valRef (shape a)+2048)/4096)*4096) + (304 : BitVec 12).signExtend 64 =
          addr (valRef (shape a)+8) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((valRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((valRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [headAt,Nat.add_assoc,Nat.add_zero])
    (by decide) (by cases shape a <;> decide) (decode8 _ _ H8.board)
  have val8 : u64At s8.mem (headAt a+8+0) = a.count := by change u64At s0.mem _ = _;rw [mem];exact he.countEq
  rw [val8] at f8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 12 (addr (a.count))
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (shift 6 12 3 .SLLI)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireSll _ _ H12.agree H12.board _ _ _) rfl
    6 (addr (8*(a.count))) (by decide) (by
      change cpuPut _ 6 (s12.reg 12 <<< 3) = _
      rw [show s12.reg 12 = addr (a.count) from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (8*(a.count)))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (addi 6 6 24)
    (by cases shape a <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    6 (addr (need a)) (by decide) (by change cpuPut _ 6 (addr (8*a.count) + addr 24) = _;rw [← BitVec.ofNat_add,Nat.add_comm];rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr (need a))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;decide)
    11 (a.out) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 7 (by decide) 0 (by change s20.reg 11 + addr 0 = _;rw [show s20.reg 11 = addr a.out from x11,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode20 _ _ H20.board)
  have val20 : u64At s20.mem (a.out+0) = a.room := by change u64At s0.mem _ = _;rw [mem];exact he.sizeEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 7 (addr (a.room))
  have taken : s24.pc + (124 : BitVec 13).signExtend 64 = pcAt e 148 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s24 (br 7 6 124 .BLTU) = {s24 with pc := pcAt e (if a.room < need a then 148 else 28)} := by
    have eq : ((s24.reg 7).toNat < (s24.reg 6).toNat) ↔ a.room < need a := by
      change (addr a.room).toNat < (addr (need a)).toNat ↔ _
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s24.reg 7).toNat < (s24.reg 6).toNat) then {s24 with pc := s24.pc + (124 : BitVec 13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u28,f24,H28⟩ := branch (s := s24) H24 (by decide) (by unfold lengthOf;decide) (br 7 6 124 .BLTU)
    (by cases shape a <;> decide) (decode24 _ _ H24.board)
    (retireBltu _ s24 H24.agree H24.board 7 6 124 (by
      change Sail.BitVec.access (s24.pc + (124 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H24.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if a.room < need a then 148 else 28) = pc24 at f24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e (shape a) (if a.room < need a then 148 else 28) u28 s28 at H28
  have rest : Runs e m a u28 s28 (if a.room < need a then quiet e 148 :: quiet e 152 :: [] else
      readLog e 28 (a.state+48) :: quiet e 32 :: quiet e 36 :: (if current a = 0 then initLog e a else quiet e 40 :: initLog e a)) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H28 ⊢
      exact finish ha H28 (status := 1) (by decide) (by change Post m a 1 s0.mem;rw [mem];exact short m bad) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl (decode148 _ _ H28.board) (decode152 _)
    · simp only [ite_eq_right bad] at H28 ⊢
      exact setup ha he (by omega) _ H28 mem x10 x11 rfl rfl
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (rest)))))))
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
  have arg1 : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])

  have runOK := run ha he s0 H0 mem arg0 arg1
  obtain ⟨out,walk,ret,sys,post⟩ := runOK
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_eligible_validator_indices
