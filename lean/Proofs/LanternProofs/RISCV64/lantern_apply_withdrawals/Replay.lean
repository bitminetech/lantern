import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_apply_withdrawals.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_apply_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApplyWithdrawals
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
private theorem listRAM (ha : admitted e m a) {x : Nat} (h : a.list ≤ x) (hi : x+8 ≤ a.list+a.listBytes) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.list + addr (x-a.list) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.offset (by omega)
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl
namespace Legacy

def payLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 104,quiet e 108]
  | n+1 => readLog e 56 (cursor a i+32) ::
    quiet e 60 :: quiet e 64 ::
    (readLog e 68 (cell a i) :: readLog e 72 (cursor a i+64) :: quiet e 76 :: quiet e 80 :: (if amount a i ≤ remaining m a i i then writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n else quiet e 84 :: writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n))
def badLog (e : Env) := quiet e 112 :: quiet e 116 :: []
def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => readLog e 52 (a.list+16) :: payLog e m a 0 a.count
  | n+1 => readLog e 32 (cursor a i+32) ::
    quiet e 36 :: (if valid a i then quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n else badLog e)
def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.list+16) :: quiet e 4 ::
  (if a.count = 0 then payLog e m a 0 0 else quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: checkLog e m a 0 a.count)
private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  paid : Paid m a i s.mem
  cur : s.reg 11 = addr (cursor a i)
  rem : s.reg 17 = addr n
  vals : s.reg 15 = addr (valBase a)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  mem : s.mem = m
  src : s.reg 11 = addr a.list
  rem : s.reg 17 = addr n
  cur : s.reg 29 = addr (cursor a i)
  vals : s.reg 15 = addr (valBase a)
  len : s.reg 13 = addr a.vals

private theorem store (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s88 : CPU) (H88 : Ready e (shape a) 88 u s88) (l : Paying m a i (n+1) s88)
    (ok : valid a i) (ptr : s88.reg 16 = addr (cell a i))
    (value : s88.reg 5 = addr (after s88.mem a i)) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 104 else 56) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s88 (writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  obtain ⟨u92,f88,H92,wr⟩ := write (s := s88) ha H88 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 16 0 (cell a i) (after s88.mem a i)
    (by change s88.reg 16 + 0 = _;rw [ptr];exact BitVec.add_zero _) value
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (afterBound ..)
    (fun q h => ⟨i,hi,ok,h⟩) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode88 _ hg _ H88.board)
  let s92 := {cpuAdvance s88 4 with mem := store64Mem s88.mem (addr (cell a i)) (addr (after s88.mem a i))}
  have paid := l.paid.step he hi ok wr
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 11 11 48)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode92 _ hg _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    11 (addr (cursor a (i+1))) (by decide) (by
      have cur : s92.reg 11 = addr (cursor a i) := l.cur
      change cpuPut _ 11 (s92.reg 11 + addr 48) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+48 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 11 (addr (cursor a (i+1)))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode96 _ hg _ H96.board) (retireAddi _ _ H96.agree H96.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s96.reg 17 = addr (n+1) := l.rem
      change cpuPut _ 17 (s96.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 17 (addr n)
  have taken : s100.pc + ((-44) : BitVec 13).signExtend 64 = pcAt e 56 := by
    rw [show s100.pc = pcAt e 100 from H100.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s100 (br 17 0 (-44) .BNE) = {s100 with pc := pcAt e (if n = 0 then 104 else 56)} := by
    have eq : (s100.reg 17 ≠ s100.reg 0) ↔ ¬n = 0 := by
      have lhs : s100.reg 17 = addr n := rfl
      have rhs : s100.reg 0 = addr 0 := rfl
      rw [lhs,rhs];exact not_congr (natEq n 0 (by omega) (by decide))
    change (if decide (s100.reg 17 ≠ s100.reg 0) then {s100 with pc := s100.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s100 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s100 with pc := p}) (advanceAt (s := s100) H100.pc 4)
    · rfl
  obtain ⟨u104,f100,H104⟩ := branch (s := s100) H100 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 (-44) .BNE)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode100 _ hg _ H100.board)
    (retireBne _ s100 H100.agree H100.board 17 0 (-44) (by decide) (H100.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if n = 0 then 104 else 56) = pc100 at f100 H104
  let s104 := {s100 with pc := pc100}
  change Ready e (shape a) (if n = 0 then 104 else 56) u104 s104 at H104
  have rest := cont _ s104 H104 ⟨paid,rfl,rfl,l.vals⟩
  exact f88.pre (f92.pre (f96.pre (f100.pre (rest))))

private theorem advance (_ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s40 : CPU) (H40 : Ready e (shape a) 40 u s40) (l : Checking m a i (n+1) s40)
    (cont : ∀ u s, Ready e (shape a) (if n = 0 then 52 else 32) u s →
      Checking m a (i+1) n s → Runs e m a u s (checkLog e m a (i+1) n)) :
    Runs e m a u s40 (quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 29 48)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode40 _ hg _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    29 (addr (cursor a (i+1))) (by decide) (by
      have cur : s40.reg 29 = addr (cursor a i) := l.cur
      change cpuPut _ 29 (s40.reg 29 + addr 48) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+48 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 29 (addr (cursor a (i+1)))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode44 _ hg _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s44.reg 17 = addr (n+1) := l.rem
      change cpuPut _ 17 (s44.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 17 (addr n)
  have taken : s48.pc + ((-16) : BitVec 13).signExtend 64 = pcAt e 32 := by
    rw [show s48.pc = pcAt e 48 from H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s48 (br 17 0 (-16) .BNE) = {s48 with pc := pcAt e (if n = 0 then 52 else 32)} := by
    have eq : (s48.reg 17 ≠ s48.reg 0) ↔ ¬n = 0 := by
      have lhs : s48.reg 17 = addr n := rfl
      have rhs : s48.reg 0 = addr 0 := rfl
      rw [lhs,rhs];exact not_congr (natEq n 0 (by omega) (by decide))
    change (if decide (s48.reg 17 ≠ s48.reg 0) then {s48 with pc := s48.pc + ((-16) : BitVec 13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
    · rfl
  obtain ⟨u52,f48,H52⟩ := branch (s := s48) H48 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 (-16) .BNE)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode48 _ hg _ H48.board)
    (retireBne _ s48 H48.agree H48.board 17 0 (-16) (by decide) (H48.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if n = 0 then 52 else 32) = pc48 at f48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e (shape a) (if n = 0 then 52 else 32) u52 s52 at H52
  have rest := cont _ s52 H52 ⟨l.mem,l.src,rfl,rfl,l.vals,l.len⟩
  exact f40.pre (f44.pre (f48.pre (rest)))

private theorem debit (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s68 : CPU) (H68 : Ready e (shape a) 68 u s68) (l : Paying m a i (n+1) s68)
    (ok : valid a i) (ptr : s68.reg 16 = addr (cell a i)) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 104 else 56) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s68 (readLog e 68 (cell a i) :: readLog e 72 (cursor a i+64) :: quiet e 76 :: quiet e 80 :: (if amount a i ≤ remaining m a i i then writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n else quiet e 84 :: writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨u72,f68,H72⟩ := read (s := s68) ha H68 (by decide) (by unfold lengthOf;rw [hg];decide)
    16 (cell a i) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 0 (by change s68.reg 16 + addr 0 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode68 _ hg _ H68.board)
  let s72 := cpuPut (cpuAdvance s68 4) 6 (addr (u64At s68.mem (cell a i)))
  obtain ⟨u76,f72,H76⟩ := read (s := s72) ha H72 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 (cursor a i+64) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 7 (by decide) 64 (by
      have h : s72.reg 11 = addr (cursor a i) := l.cur
      change s72.reg 11 + addr 64 = _
      rw [h,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode72 _ hg _ H72.board)
  have val72 : u64At s72.mem (cursor a i+64+0) = amount a i := by exact l.paid.amountEq he hi
  rw [val72] at f72 H76
  let s76 := cpuPut (cpuAdvance s72 4) 7 (addr (amount a i))
  let val := u64At s68.mem (cell a i)
  have hv : val < 2^64 := GetCurrentEpoch.u64At_lt ..
  have hv' : remaining m a i i = val := (l.paid.current i hi ok).symm
  have ha' := (values a i).2.2
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 6 7 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode76 _ hg _ H76.board) (retireSub _ _ H76.agree H76.board _ _ _) rfl
    5 (addr val - addr (amount a i)) (by decide) (by rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr val - addr (amount a i))
  have taken : s80.pc + (8 : BitVec 13).signExtend 64 = pcAt e 88 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s80 (br 6 7 8 .BGEU) = {s80 with pc := pcAt e (if amount a i ≤ remaining m a i i then 88 else 84)} := by
    have eq : ((s80.reg 7).toNat ≤ (s80.reg 6).toNat) ↔ amount a i ≤ remaining m a i i := by
      have left : s80.reg 6 = addr val := rfl
      have right : s80.reg 7 = addr (amount a i) := rfl
      rw [left,right,hv',BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt ha']
    change (if decide ((s80.reg 7).toNat ≤ (s80.reg 6).toNat) then {s80 with pc := s80.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;rw [hg];decide) (br 6 7 8 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode80 _ hg _ H80.board)
    (retireBgeu _ s80 H80.agree H80.board 6 7 8 (by decide) (H80.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if amount a i ≤ remaining m a i i then 88 else 84) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e (shape a) (if amount a i ≤ remaining m a i i then 88 else 84) u84 s84 at H84
  have rest : Runs e m a u84 s84 (if amount a i ≤ remaining m a i i then writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n else quiet e 84 :: writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n) := by
    split
    · next h =>
      rw [ite_eq_left h] at H84
      apply store ha he hg count _ H84 ⟨l.paid,l.cur,l.rem,l.vals⟩ ok ptr _ cont
      change addr val - addr (amount a i) = addr (val-amount a i)
      rw [hv'] at h
      have eq : val = (val-amount a i)+amount a i := by omega
      conv => lhs;lhs;rw [eq]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    · next h =>
      rw [ite_eq_right h] at H84
      obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 5 0 0)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode84 _ hg _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
        5 (addr 0) (by decide) (by rfl)
        (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
      let s88 := cpuPut (cpuAdvance s84 4) 5 (addr 0)
      apply f84.pre
      apply store ha he hg count s88 H88 ⟨l.paid,l.cur,l.rem,l.vals⟩ ok ptr _ cont
      change addr 0 = addr (val-amount a i)
      rw [hv'] at h
      rw [Nat.sub_eq_zero_of_le (by omega)]
  exact f68.pre (f72.pre (f76.pre (f80.pre (rest))))

private theorem payVal (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s60 : CPU) (H60 : Ready e (shape a) 60 u s60) (l : Paying m a i (n+1) s60)
    (idx : s60.reg 16 = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 104 else 56) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s60 (quiet e 60 :: quiet e 64 :: readLog e 68 (cell a i) :: readLog e 72 (cursor a i+64) :: quiet e 76 :: quiet e 80 :: (if amount a i ≤ remaining m a i i then writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n else quiet e 84 :: writeLog e 88 (cell a i) :: quiet e 92 :: quiet e 96 :: quiet e 100 :: payLog e m a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (lantern_store_size.shift 16 16 3 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board) (retireSll _ _ H60.agree H60.board _ _ _) rfl
    16 (addr (raw a i*8)) (by decide) (by
      change cpuPut _ 16 (s60.reg 16 <<< (3 : Nat)) = _
      rw [idx]
      apply congrArg (cpuPut (cpuAdvance s60 4) 16)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (values a i).1,Nat.shiftLeft_eq];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 16 (addr (raw a i*8))
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 15 16 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode64 _ hg _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    16 (addr (cell a i)) (by decide) (by
      change cpuPut _ 16 (s64.reg 15 + s64.reg 16) = _
      rw [show s64.reg 15 = addr (valBase a) from l.vals,show s64.reg 16 = addr (raw a i*8) from rfl,
        ← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 16 (addr (cell a i))
  have rest := debit ha he hg count s68 H68 ⟨l.paid,l.cur,l.rem,l.vals⟩ ok rfl cont
  exact f60.pre (f64.pre (rest))

private theorem pay (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    (all : allValid a) (n i : Nat) (count : i+n = a.count)
    (s : CPU) (h : Ready e (shape a) (if n = 0 then 104 else 56) u s)
    (l : Paying m a i n s) :
    Runs e m a u s (payLog e m a i n) := by
  have hb := he.bounds
  induction n generalizing i u s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    have H104 : Ready e (shape a) 104 u s := h
    exact finish ha H104 (status := 0) (by decide) (l.paid.toApplied.finish all) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode104 _ hg _ H104.board) (decode108 _ hg)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s56 := s
    have H56 : Ready e (shape a) 56 u s56 := h
    rw [payLog]
    have cont := fun v w hw p => ih (i+1) (by omega) (u := v) w hw p
    obtain ⟨u60,f56,H60⟩ := read (s := s56) ha H56 (by decide) (by unfold lengthOf;rw [hg];decide)
      11 (cursor a i+32) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 16 (by decide) 32 (by
        change s56.reg 11 + addr 32 = _
        rw [l.cur,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode56 _ hg _ H56.board)
    have val56 : u64At s56.mem (cursor a i+32+0) = raw a i := by exact l.paid.rawEq he hi
    rw [val56] at f56 H60
    let s60 := cpuPut (cpuAdvance s56 4) 16 (addr (raw a i))
    have rest := payVal ha he hg count _ H60 ⟨l.paid,l.cur,l.rem,l.vals⟩ rfl (all i hi)
      (by simp [isBuild,active,hg]) cont
    exact f56.pre (rest)

private theorem checkVal (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s36 : CPU) (H36 : Ready e (shape a) 36 u s36) (l : Checking m a i (n+1) s36)
    (idx : s36.reg 16 = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ u s, Ready e (shape a) 40 u s →
      Checking m a i (n+1) s → Runs e m a u s (quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n)) :
    Runs e m a u s36 (quiet e 36 :: (if valid a i then quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n else badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := values a i
  have len : s36.reg 13 = addr a.vals := l.len
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  have taken : s36.pc + (76 : BitVec 13).signExtend 64 = pcAt e 112 := by
    rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s36 (br 16 13 76 .BGEU) = {s36 with pc := pcAt e (if valid a i then 40 else 112)} := by
    have eq : ((s36.reg 13).toNat ≤ (s36.reg 16).toNat) ↔ ¬valid a i := by
      have value : s36.reg 16 = addr (raw a i) := idx
      simp only [value,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq,Nat.not_lt]
    change (if decide ((s36.reg 13).toNat ≤ (s36.reg 16).toNat) then {s36 with pc := s36.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s36 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
    · rfl
  obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;rw [hg];decide) (br 16 13 76 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode36 _ hg _ H36.board)
    (retireBgeu _ s36 H36.agree H36.board 16 13 76 (by decide) (H36.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if valid a i then 40 else 112) = pc36 at f36 H40
  let s40 := {s36 with pc := pc36}
  change Ready e (shape a) (if valid a i then 40 else 112) u40 s40 at H40
  have rest : Runs e m a u40 s40 (if valid a i then quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n else badLog e) := by
    by_cases ok : valid a i
    · rw [ite_eq_left ok] at H40 ⊢
      exact cont ok _ _ H40 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.len⟩
    · rw [ite_eq_right ok] at H40 ⊢
      have mm : s40.mem = m := l.mem
      exact finish ha H40 (status := 31) (by decide) (by rw [mm];exact postError (fun h => ok (h i hi))) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 31) rfl (decode112 _ hg _ H40.board) (decode116 _ hg)
  exact f36.pre (rest)

private theorem scan (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    (pos : a.count ≠ 0) (n i : Nat) (count : i+n = a.count)
    (s : CPU) (h : Ready e (shape a) (if n = 0 then 52 else 32) u s)
    (l : Checking m a i n s) (checked : validThrough a i) :
    Runs e m a u s (checkLog e m a i n) := by
  have hb := he.bounds
  induction n generalizing i u s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s52 := s
    have H52 : Ready e (shape a) 52 u s52 := h
    have al := he.listAligned
    obtain ⟨u56,f52,H56⟩ := read (s := s52) ha H52 (by decide) (by unfold lengthOf;rw [hg];decide)
      11 (a.list+16) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 17 (by decide) 16 (by change s52.reg 11 + addr 16 = _;rw [l.src,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode52 _ hg _ H52.board)
    have val52 : u64At s52.mem (a.list+16+0) = a.count := by rw [l.mem];exact he.countEq
    rw [val52] at f52 H56
    let s56 := cpuPut (cpuAdvance s52 4) 17 (addr (a.count))
    have rest := pay ha he hg checked a.count 0 (by omega) s56
      (by rw [ite_eq_right pos];exact H56) ⟨by change Paid m a 0 s.mem;rw [l.mem];exact beginPay m a,
        l.src,rfl,l.vals⟩
    exact f52.pre (rest)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s32 := s
    have H32 : Ready e (shape a) 32 u s32 := h
    rw [checkLog]
    have cont (ok : valid a i) (z : SailMachine) (w : CPU) (hw : Ready e (shape a) 40 z w)
        (r : Checking m a i (n+1) w) : Runs e m a z w (quiet e 40 :: quiet e 44 :: quiet e 48 :: checkLog e m a (i+1) n) :=
      advance ha he hg count w hw r (fun _ p hp q => ih (i+1) (by omega) p hp q (checkedNext checked ok))
    obtain ⟨u36,f32,H36⟩ := read (s := s32) ha H32 (by decide) (by unfold lengthOf;rw [hg];decide)
      29 (cursor a i+32) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 16 (by decide) 32 (by
        change s32.reg 29 + addr 32 = _
        rw [l.cur,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode32 _ hg _ H32.board)
    have val32 : u64At s32.mem (cursor a i+32+0) = raw a i := by rw [l.mem];exact he.rawEq hi
    rw [val32] at f32 H36
    let s36 := cpuPut (cpuAdvance s32 4) 16 (addr (raw a i))
    have rest := checkVal ha he hg count _ H36 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.len⟩ rfl
      (by simp [isBuild,active,hg]) cont
    exact f32.pre (rest)
private theorem prepare (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    (s8 : CPU) (H8 : Ready e (shape a) 8 u s8) (mem : s8.mem = m)
    (x10 : s8.reg 10 = addr a.state) (x11 : s8.reg 11 = addr a.list)
    (x17 : s8.reg 17 = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a u s8 (quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: checkLog e m a 0 a.count) := by
  have hb := he.bounds
  have al := he.stateAligned
  have ha8 : balHead a % 8 = 0 := by
    have : balRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold balHead;omega
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;rw [hg];decide) (high 5 (balRef (shape a)))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode8 _ hg _ H8.board) (retireHigh _ _ _ _ H8.agree H8.board) rfl
    5 (addr (((balRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr (((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 10 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode12 _ hg _ H12.board) (retireAdd _ _ H12.agree H12.board _ _ _) rfl
    5 (addr (a.state+((balRef (shape a)+2048)/4096)*4096)) (by decide) (by
      change cpuPut _ 5 (s12.reg 10 + s12.reg 5) = _
      rw [show s12.reg 10 = addr a.state from by simp (config := {decide := true}) only [s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s12.reg 5 = addr (((balRef (shape a)+2048)/4096)*4096) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (a.state+((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u20,f16,H20⟩ := read (s := s16) ha H16 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (balHead a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 13 (by decide) 320 (by
      have ptr : s16.reg 5 = addr (a.state+((balRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (320 : BitVec 12).signExtend 64 =
          addr (balRef (shape a)+8) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [balHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode16 _ hg _ H16.board)
  have val16 : u64At s16.mem (balHead a+8+0) = a.vals := by change u64At s8.mem _ = _;rw [mem];exact he.valsEq
  rw [val16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 13 (addr (a.vals))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (balHead a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 15 (by decide) 312 (by
      have ptr : s20.reg 5 = addr (a.state+((balRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (312 : BitVec 12).signExtend 64 =
          addr (balRef (shape a)) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [balHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode20 _ hg _ H20.board)
  have val20 : u64At s20.mem (balHead a+0) = a.bals := by change u64At s8.mem _ = _;rw [mem];exact he.balEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 15 (addr (a.bals))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 15 10 15 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode24 _ hg _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    15 (addr (a.state+a.bals)) (by decide) (by
      change cpuPut _ 15 (s24.reg 10 + s24.reg 15) = _
      rw [show s24.reg 10 = addr a.state from by simp (config := {decide := true}) only [s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s24.reg 15 = addr a.bals from rfl,← BitVec.ofNat_add])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 15 (addr (a.state+a.bals))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 11 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode28 _ hg _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    29 (addr a.list) (by decide) (by
      change cpuPut _ 29 (s28.reg 11 + 0) = _
      rw [show s28.reg 11 = addr a.list from by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl];exact congrArg (cpuPut (cpuAdvance s28 4) 29) (BitVec.add_zero _))
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 29 (addr a.list)
  have rest := scan ha he hg pos a.count 0 (by omega) s32 (u := u32)
    (by rw [ite_eq_right pos];exact H32) (by constructor <;> (simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl)) (by intro z hz;omega)
  exact f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (rest))))))
theorem run (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = false)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.list) :
    Runs e m a u s0 (trace e m a) := by
  have hb := he.bounds
  have al := he.listAligned
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 (a.list+16) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 17 (by decide) 16 (by change s0.reg 11 + addr 16 = _;rw [x11,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode0 _ hg _ H0.board)
  have val0 : u64At s0.mem (a.list+16+0) = a.count := by rw [mem];exact he.countEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 17 (addr (a.count))
  have taken : s4.pc + (100 : BitVec 13).signExtend 64 = pcAt e 104 := by
    rw [show s4.pc = pcAt e 4 from H4.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s4 (br 17 0 100 .BEQ) = {s4 with pc := pcAt e (if a.count = 0 then 104 else 8)} := by
    have eq : (s4.reg 17 = s4.reg 0) ↔ a.count = 0 := by
      change addr a.count = addr 0 ↔ _;exact natEq _ _ (by omega) (by decide)
    change (if decide (s4.reg 17 = s4.reg 0) then {s4 with pc := s4.pc + (100 : BitVec 13).signExtend 64} else cpuAdvance s4 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) H4.pc 4)
  obtain ⟨u8,f4,H8⟩ := branch (s := s4) H4 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 100 .BEQ)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode4 _ hg _ H4.board)
    (NodeStreamList.retireBeq _ s4 H4.agree H4.board 17 0 100 (by decide) (H4.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if a.count = 0 then 104 else 8) = pc4 at f4 H8
  let s8 := {s4 with pc := pc4}
  change Ready e (shape a) (if a.count = 0 then 104 else 8) u8 s8 at H8
  have rest : Runs e m a u8 s8 (if a.count = 0 then payLog e m a 0 0 else quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: checkLog e m a 0 a.count) := by
    by_cases hz : a.count = 0
    · rw [ite_eq_left hz] at H8 ⊢
      have ok : Post m a 0 s8.mem := by
        change Post m a 0 s0.mem
        rw [mem]
        exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
      exact finish ha H8 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode104 _ hg _ H8.board) (decode108 _ hg)
    · rw [ite_eq_right hz] at H8 ⊢
      exact prepare ha he hg _ H8 mem x10 x11 rfl hz
  exact f0.pre (f4.pre (rest))
end Legacy
namespace Gloas

def payLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 152,quiet e 156]
  | n+1 => readLog e 96 (cursor a i+32) :: quiet e 100 :: quiet e 104 ::
    (if isBuild a i then quiet e 180 :: quiet e 184 :: quiet e 188 :: quiet e 192 :: quiet e 196 :: [] else [quiet e 108,quiet e 112]) ++
    (readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n))
def badLog (e : Env) := quiet e 160 :: quiet e 164 :: []
def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => readLog e 92 (a.list+16) :: payLog e m a 0 a.count
  | n+1 => readLog e 64 (cursor a i+32) :: quiet e 68 :: quiet e 72 ::
    (if isBuild a i then quiet e 168 :: quiet e 172 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else quiet e 176 :: badLog e) else quiet e 76 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else badLog e))
def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.list+16) :: quiet e 4 ::
  (if a.count = 0 then payLog e m a 0 0 else quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (buildHead a+8) :: readLog e 40 (buildHead a) :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: checkLog e m a 0 a.count)
private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  paid : Paid m a i s.mem
  cur : s.reg 11 = addr (cursor a i)
  rem : s.reg 17 = addr n
  vals : s.reg 15 = addr (valBase a)
  mask : s.reg 12 = addr flag
  builders : s.reg 14 = addr (buildBase a)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  mem : s.mem = m
  src : s.reg 11 = addr a.list
  rem : s.reg 17 = addr n
  cur : s.reg 29 = addr (cursor a i)
  vals : s.reg 15 = addr (valBase a)
  mask : s.reg 12 = addr flag
  builders : s.reg 14 = addr (buildBase a)
  len : s.reg 13 = addr a.vals
  size : s.reg 28 = addr a.size

private theorem store (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s136 : CPU) (H136 : Ready e (shape a) 136 u s136) (l : Paying m a i (n+1) s136)
    (ok : valid a i) (ptr : s136.reg 16 = addr (cell a i))
    (value : s136.reg 5 = addr (after s136.mem a i)) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 152 else 96) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s136 (writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  obtain ⟨u140,f136,H140,wr⟩ := write (s := s136) ha H136 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 16 0 (cell a i) (after s136.mem a i)
    (by change s136.reg 16 + 0 = _;rw [ptr];exact BitVec.add_zero _) value
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (afterBound ..)
    (fun q h => ⟨i,hi,ok,h⟩) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode136 _ hg _ H136.board)
  let s140 := {cpuAdvance s136 4 with mem := store64Mem s136.mem (addr (cell a i)) (addr (after s136.mem a i))}
  have paid := l.paid.step he hi ok wr
  obtain ⟨u144,f140,H144⟩ := setReg (s := s140) H140 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 11 11 48)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode140 _ hg _ H140.board) (retireAddi _ _ H140.agree H140.board _ _ _) rfl
    11 (addr (cursor a (i+1))) (by decide) (by
      have cur : s140.reg 11 = addr (cursor a i) := l.cur
      change cpuPut _ 11 (s140.reg 11 + addr 48) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+48 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
  let s144 := cpuPut (cpuAdvance s140 4) 11 (addr (cursor a (i+1)))
  obtain ⟨u148,f144,H148⟩ := setReg (s := s144) H144 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode144 _ hg _ H144.board) (retireAddi _ _ H144.agree H144.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s144.reg 17 = addr (n+1) := l.rem
      change cpuPut _ 17 (s144.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 17 (addr n)
  have taken : s148.pc + ((-52) : BitVec 13).signExtend 64 = pcAt e 96 := by
    rw [show s148.pc = pcAt e 148 from H148.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s148 (br 17 0 (-52) .BNE) = {s148 with pc := pcAt e (if n = 0 then 152 else 96)} := by
    have eq : (s148.reg 17 ≠ s148.reg 0) ↔ ¬n = 0 := by
      have lhs : s148.reg 17 = addr n := rfl
      have rhs : s148.reg 0 = addr 0 := rfl
      rw [lhs,rhs];exact not_congr (natEq n 0 (by omega) (by decide))
    change (if decide (s148.reg 17 ≠ s148.reg 0) then {s148 with pc := s148.pc + ((-52) : BitVec 13).signExtend 64} else cpuAdvance s148 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s148 with pc := p}) (advanceAt (s := s148) H148.pc 4)
    · rfl
  obtain ⟨u152,f148,H152⟩ := branch (s := s148) H148 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 (-52) .BNE)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode148 _ hg _ H148.board)
    (retireBne _ s148 H148.agree H148.board 17 0 (-52) (by decide) (H148.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if n = 0 then 152 else 96) = pc148 at f148 H152
  let s152 := {s148 with pc := pc148}
  change Ready e (shape a) (if n = 0 then 152 else 96) u152 s152 at H152
  have rest := cont _ s152 H152 ⟨paid,rfl,rfl,l.vals,l.mask,l.builders⟩
  exact f136.pre (f140.pre (f144.pre (f148.pre (rest))))

private theorem advance (_ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s80 : CPU) (H80 : Ready e (shape a) 80 u s80) (l : Checking m a i (n+1) s80)
    (cont : ∀ u s, Ready e (shape a) (if n = 0 then 92 else 64) u s →
      Checking m a (i+1) n s → Runs e m a u s (checkLog e m a (i+1) n)) :
    Runs e m a u s80 (quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 29 48)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode80 _ hg _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    29 (addr (cursor a (i+1))) (by decide) (by
      have cur : s80.reg 29 = addr (cursor a i) := l.cur
      change cpuPut _ 29 (s80.reg 29 + addr 48) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+48 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 29 (addr (cursor a (i+1)))
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode84 _ hg _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s84.reg 17 = addr (n+1) := l.rem
      change cpuPut _ 17 (s84.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 17 (addr n)
  have taken : s88.pc + ((-24) : BitVec 13).signExtend 64 = pcAt e 64 := by
    rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s88 (br 17 0 (-24) .BNE) = {s88 with pc := pcAt e (if n = 0 then 92 else 64)} := by
    have eq : (s88.reg 17 ≠ s88.reg 0) ↔ ¬n = 0 := by
      have lhs : s88.reg 17 = addr n := rfl
      have rhs : s88.reg 0 = addr 0 := rfl
      rw [lhs,rhs];exact not_congr (natEq n 0 (by omega) (by decide))
    change (if decide (s88.reg 17 ≠ s88.reg 0) then {s88 with pc := s88.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
    · rfl
  obtain ⟨u92,f88,H92⟩ := branch (s := s88) H88 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 (-24) .BNE)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode88 _ hg _ H88.board)
    (retireBne _ s88 H88.agree H88.board 17 0 (-24) (by decide) (H88.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if n = 0 then 92 else 64) = pc88 at f88 H92
  let s92 := {s88 with pc := pc88}
  change Ready e (shape a) (if n = 0 then 92 else 64) u92 s92 at H92
  have rest := cont _ s92 H92 ⟨l.mem,l.src,rfl,rfl,l.vals,l.mask,l.builders,l.len,l.size⟩
  exact f80.pre (f84.pre (f88.pre (rest)))

private theorem debit (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s116 : CPU) (H116 : Ready e (shape a) 116 u s116) (l : Paying m a i (n+1) s116)
    (ok : valid a i) (ptr : s116.reg 16 = addr (cell a i)) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 152 else 96) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s116 (readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨u120,f116,H120⟩ := read (s := s116) ha H116 (by decide) (by unfold lengthOf;rw [hg];decide)
    16 (cell a i) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 0 (by change s116.reg 16 + addr 0 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode116 _ hg _ H116.board)
  let s120 := cpuPut (cpuAdvance s116 4) 6 (addr (u64At s116.mem (cell a i)))
  obtain ⟨u124,f120,H124⟩ := read (s := s120) ha H120 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 (cursor a i+64) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 7 (by decide) 64 (by
      have h : s120.reg 11 = addr (cursor a i) := l.cur
      change s120.reg 11 + addr 64 = _
      rw [h,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode120 _ hg _ H120.board)
  have val120 : u64At s120.mem (cursor a i+64+0) = amount a i := by exact l.paid.amountEq he hi
  rw [val120] at f120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr (amount a i))
  let val := u64At s116.mem (cell a i)
  have hv : val < 2^64 := GetCurrentEpoch.u64At_lt ..
  have hv' : remaining m a i i = val := (l.paid.current i hi ok).symm
  have ha' := (values a i).2.2
  obtain ⟨u128,f124,H128⟩ := setReg (s := s124) H124 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 6 7 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode124 _ hg _ H124.board) (retireSub _ _ H124.agree H124.board _ _ _) rfl
    5 (addr val - addr (amount a i)) (by decide) (by rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 5 (addr val - addr (amount a i))
  have taken : s128.pc + (8 : BitVec 13).signExtend 64 = pcAt e 136 := by
    rw [show s128.pc = pcAt e 128 from H128.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s128 (br 6 7 8 .BGEU) = {s128 with pc := pcAt e (if amount a i ≤ remaining m a i i then 136 else 132)} := by
    have eq : ((s128.reg 7).toNat ≤ (s128.reg 6).toNat) ↔ amount a i ≤ remaining m a i i := by
      have left : s128.reg 6 = addr val := rfl
      have right : s128.reg 7 = addr (amount a i) := rfl
      rw [left,right,hv',BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt ha']
    change (if decide ((s128.reg 7).toNat ≤ (s128.reg 6).toNat) then {s128 with pc := s128.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s128 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
  obtain ⟨u132,f128,H132⟩ := branch (s := s128) H128 (by decide) (by unfold lengthOf;rw [hg];decide) (br 6 7 8 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode128 _ hg _ H128.board)
    (retireBgeu _ s128 H128.agree H128.board 6 7 8 (by decide) (H128.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if amount a i ≤ remaining m a i i then 136 else 132) = pc128 at f128 H132
  let s132 := {s128 with pc := pc128}
  change Ready e (shape a) (if amount a i ≤ remaining m a i i then 136 else 132) u132 s132 at H132
  have rest : Runs e m a u132 s132 (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n) := by
    split
    · next h =>
      rw [ite_eq_left h] at H132
      apply store ha he hg count _ H132 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ ok ptr _ cont
      change addr val - addr (amount a i) = addr (val-amount a i)
      rw [hv'] at h
      have eq : val = (val-amount a i)+amount a i := by omega
      conv => lhs;lhs;rw [eq]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    · next h =>
      rw [ite_eq_right h] at H132
      obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 5 0 0)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode132 _ hg _ H132.board) (retireAddi _ _ H132.agree H132.board _ _ _) rfl
        5 (addr 0) (by decide) (by rfl)
        (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
      let s136 := cpuPut (cpuAdvance s132 4) 5 (addr 0)
      apply f132.pre
      apply store ha he hg count s136 H136 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ ok ptr _ cont
      change addr 0 = addr (val-amount a i)
      rw [hv'] at h
      rw [Nat.sub_eq_zero_of_le (by omega)]
  exact f116.pre (f120.pre (f124.pre (f128.pre (rest))))

private theorem payVal (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s108 : CPU) (H108 : Ready e (shape a) 108 u s108) (l : Paying m a i (n+1) s108)
    (idx : s108.reg 16 = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 152 else 96) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s108 (quiet e 108 :: quiet e 112 :: readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;rw [hg];decide) (lantern_store_size.shift 16 16 3 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode108 _ hg _ H108.board) (retireSll _ _ H108.agree H108.board _ _ _) rfl
    16 (addr (raw a i*8)) (by decide) (by
      change cpuPut _ 16 (s108.reg 16 <<< (3 : Nat)) = _
      rw [idx]
      apply congrArg (cpuPut (cpuAdvance s108 4) 16)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (values a i).1,Nat.shiftLeft_eq];rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 16 (addr (raw a i*8))
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 15 16 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode112 _ hg _ H112.board) (retireAdd _ _ H112.agree H112.board _ _ _) rfl
    16 (addr (cell a i)) (by decide) (by
      change cpuPut _ 16 (s112.reg 15 + s112.reg 16) = _
      rw [show s112.reg 15 = addr (valBase a) from l.vals,show s112.reg 16 = addr (raw a i*8) from rfl,
        ← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 16 (addr (cell a i))
  have rest := debit ha he hg count s116 H116 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ ok rfl cont
  exact f108.pre (f112.pre (rest))

private theorem payBuilder (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s180 : CPU) (H180 : Ready e (shape a) 180 u s180) (l : Paying m a i (n+1) s180)
    (idx : s180.reg 16 = addr (raw a i)) (ok : valid a i)
    (sel : isBuild a i) (cont : ∀ u s, Ready e (shape a) (if n = 0 then 152 else 96) u s →
      Paying m a (i+1) n s → Runs e m a u s (payLog e m a (i+1) n)) :
    Runs e m a u s180 (quiet e 180 :: quiet e 184 :: quiet e 188 :: quiet e 192 :: quiet e 196 :: readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u184,f180,H184⟩ := setReg (s := s180) H180 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 16 12 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode180 _ hg _ H180.board) (retireSub _ _ H180.agree H180.board _ _ _) rfl
    16 (addr (builder a i)) (by decide) (by
      change cpuPut _ 16 (s180.reg 16 - s180.reg 12) = _
      rw [idx,l.mask,clear sel.2])
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  let s184 := cpuPut (cpuAdvance s180 4) 16 (addr (builder a i))
  obtain ⟨u188,f184,H188⟩ := setReg (s := s184) H184 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 5 0 96)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode184 _ hg _ H184.board) (retireAddi _ _ H184.agree H184.board _ _ _) rfl
    5 (addr 96) (by decide) (by rfl)
    (ev := quiet e 184) (Event.mk.injEq .. |>.mpr ⟨H184.pc,H184.sp,rfl,rfl⟩)
  let s188 := cpuPut (cpuAdvance s184 4) 5 (addr 96)
  obtain ⟨u192,f188,H192⟩ := setReg (s := s188) H188 (by decide) (by unfold lengthOf;rw [hg];decide) (product 16 16 5)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode188 _ hg _ H188.board) (retireProduct _ _ H188.agree H188.board _ _ _) rfl
    16 (addr (builder a i*96)) (by decide) (by
      change cpuPut _ 16 (mult_to_bits_half (l := 64) .Signed .Signed (s188.reg 16) (s188.reg 5) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,
        show s188.reg 16 = addr (builder a i) from rfl,show s188.reg 5 = addr 96 from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 188) (Event.mk.injEq .. |>.mpr ⟨H188.pc,H188.sp,rfl,rfl⟩)
  let s192 := cpuPut (cpuAdvance s188 4) 16 (addr (builder a i*96))
  obtain ⟨u196,f192,H196⟩ := setReg (s := s192) H192 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 14 16 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode192 _ hg _ H192.board) (retireAdd _ _ H192.agree H192.board _ _ _) rfl
    16 (addr (cell a i)) (by decide) (by
      change cpuPut _ 16 (s192.reg 14 + s192.reg 16) = _
      rw [show s192.reg 14 = addr (buildBase a) from l.builders,show s192.reg 16 = addr (builder a i*96) from rfl,
        ← BitVec.ofNat_add,cellBuild sel,buildCell,Nat.mul_comm 96])
    (ev := quiet e 192) (Event.mk.injEq .. |>.mpr ⟨H192.pc,H192.sp,rfl,rfl⟩)
  let s196 := cpuPut (cpuAdvance s192 4) 16 (addr (cell a i))
  have taken : s196.pc + ((-80) : BitVec 13).signExtend 64 = pcAt e 116 := by
    rw [show s196.pc = pcAt e 196 from H196.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s196 (br 0 0 (-80) .BGEU) = {s196 with pc := pcAt e 116} := by
    have eq : ((s196.reg 0).toNat ≤ (s196.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s196.reg 0).toNat ≤ (s196.reg 0).toNat) then {s196 with pc := s196.pc + ((-80) : BitVec 13).signExtend 64} else cpuAdvance s196 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u200,f196,H200⟩ := branch (s := s196) H196 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-80) .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode196 _ hg _ H196.board)
    (retireBgeu _ s196 H196.agree H196.board 0 0 (-80) (by decide) (H196.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e 116 = pc196 at f196 H200
  let s200 := {s196 with pc := pc196}
  change Ready e (shape a) 116 u200 s200 at H200
  have rest := debit ha he hg count s200 H200 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ ok rfl cont
  exact f180.pre (f184.pre (f188.pre (f192.pre (f196.pre (rest)))))

private theorem pay (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    (all : allValid a) (n i : Nat) (count : i+n = a.count)
    (s : CPU) (h : Ready e (shape a) (if n = 0 then 152 else 96) u s)
    (l : Paying m a i n s) :
    Runs e m a u s (payLog e m a i n) := by
  have hb := he.bounds
  induction n generalizing i u s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    have H152 : Ready e (shape a) 152 u s := h
    exact finish ha H152 (status := 0) (by decide) (l.paid.toApplied.finish all) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode152 _ hg _ H152.board) (decode156 _ hg)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s96 := s
    have H96 : Ready e (shape a) 96 u s96 := h
    rw [payLog]
    have cont := fun v w hw p => ih (i+1) (by omega) (u := v) w hw p
    obtain ⟨u100,f96,H100⟩ := read (s := s96) ha H96 (by decide) (by unfold lengthOf;rw [hg];decide)
      11 (cursor a i+32) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 16 (by decide) 32 (by
        change s96.reg 11 + addr 32 = _
        rw [l.cur,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode96 _ hg _ H96.board)
    have val96 : u64At s96.mem (cursor a i+32+0) = raw a i := by exact l.paid.rawEq he hi
    rw [val96] at f96 H100
    let s100 := cpuPut (cpuAdvance s96 4) 16 (addr (raw a i))
    obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 16 12 .AND)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode100 _ hg _ H100.board) (retireAnd _ _ H100.agree H100.board _ _ _) rfl
      5 (addr (raw a i) &&& addr flag) (by decide) (by
        change cpuPut _ 5 (s100.reg 16 &&& s100.reg 12) = _
        rw [show s100.reg 12 = addr flag from l.mask];rfl)
      (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
    let s104 := cpuPut (cpuAdvance s100 4) 5 (addr (raw a i) &&& addr flag)
    have taken : s104.pc + (76 : BitVec 13).signExtend 64 = pcAt e 180 := by
      rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s104 (br 5 0 76 .BNE) = {s104 with pc := pcAt e (if isBuild a i then 180 else 108)} := by
      have eq : (s104.reg 5 ≠ s104.reg 0) ↔ isBuild a i := by
        change (addr (raw a i) &&& addr flag) ≠ 0 ↔ _
        simp only [isBuild,active,hg,true_and,markedIff]
      change (if decide (s104.reg 5 ≠ s104.reg 0) then {s104 with pc := s104.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s104 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s104 with pc := p}) (advanceAt (s := s104) H104.pc 4)
    obtain ⟨u108,f104,H108⟩ := branch (s := s104) H104 (by decide) (by unfold lengthOf;rw [hg];decide) (br 5 0 76 .BNE)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode104 _ hg _ H104.board)
      (retireBne _ s104 H104.agree H104.board 5 0 76 (by decide) (H104.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if isBuild a i then 180 else 108) = pc104 at f104 H108
    let s108 := {s104 with pc := pc104}
    change Ready e (shape a) (if isBuild a i then 180 else 108) u108 s108 at H108
    have rest : Runs e m a u108 s108
        ((if isBuild a i then quiet e 180 :: quiet e 184 :: quiet e 188 :: quiet e 192 :: quiet e 196 :: [] else [quiet e 108,quiet e 112]) ++ (readLog e 116 (cell a i) :: readLog e 120 (cursor a i+64) :: quiet e 124 :: quiet e 128 :: (if amount a i ≤ remaining m a i i then writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n else quiet e 132 :: writeLog e 136 (cell a i) :: quiet e 140 :: quiet e 144 :: quiet e 148 :: payLog e m a (i+1) n))) := by
      by_cases sel : isBuild a i
      · rw [ite_eq_left sel] at H108 ⊢
        exact payBuilder ha he hg count _ H108 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ rfl (all i hi) sel cont
      · rw [ite_eq_right sel] at H108 ⊢
        exact payVal ha he hg count _ H108 ⟨l.paid,l.cur,l.rem,l.vals,l.mask,l.builders⟩ rfl (all i hi) sel cont
    exact f96.pre (f100.pre (f104.pre (rest)))

private theorem checkVal (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s76 : CPU) (H76 : Ready e (shape a) 76 u s76) (l : Checking m a i (n+1) s76)
    (idx : s76.reg 16 = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ u s, Ready e (shape a) 80 u s →
      Checking m a i (n+1) s → Runs e m a u s (quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n)) :
    Runs e m a u s76 (quiet e 76 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := values a i
  have len : s76.reg 13 = addr a.vals := l.len
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  have taken : s76.pc + (84 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s76 (br 16 13 84 .BGEU) = {s76 with pc := pcAt e (if valid a i then 80 else 160)} := by
    have eq : ((s76.reg 13).toNat ≤ (s76.reg 16).toNat) ↔ ¬valid a i := by
      have value : s76.reg 16 = addr (raw a i) := idx
      simp only [value,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq,Nat.not_lt]
    change (if decide ((s76.reg 13).toNat ≤ (s76.reg 16).toNat) then {s76 with pc := s76.pc + (84 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
    · rfl
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;rw [hg];decide) (br 16 13 84 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode76 _ hg _ H76.board)
    (retireBgeu _ s76 H76.agree H76.board 16 13 84 (by decide) (H76.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if valid a i then 80 else 160) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if valid a i then 80 else 160) u80 s80 at H80
  have rest : Runs e m a u80 s80 (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else badLog e) := by
    by_cases ok : valid a i
    · rw [ite_eq_left ok] at H80 ⊢
      exact cont ok _ _ H80 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.mask,l.builders,l.len,l.size⟩
    · rw [ite_eq_right ok] at H80 ⊢
      have mm : s80.mem = m := l.mem
      exact finish ha H80 (status := 31) (by decide) (by rw [mm];exact postError (fun h => ok (h i hi))) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 31) rfl (decode160 _ hg _ H80.board) (decode164 _ hg)
  exact f76.pre (rest)

private theorem checkBuilder (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s168 : CPU) (H168 : Ready e (shape a) 168 u s168) (l : Checking m a i (n+1) s168)
    (idx : s168.reg 16 = addr (raw a i))
    (sel : isBuild a i) (cont : valid a i → ∀ u s, Ready e (shape a) 80 u s →
      Checking m a i (n+1) s → Runs e m a u s (quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n)) :
    Runs e m a u s168 (quiet e 168 :: quiet e 172 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else quiet e 176 :: badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  obtain ⟨u172,f168,H172⟩ := setReg (s := s168) H168 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 16 12 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode168 _ hg _ H168.board) (retireSub _ _ H168.agree H168.board _ _ _) rfl
    16 (addr (builder a i)) (by decide) (by
      change cpuPut _ 16 (s168.reg 16 - s168.reg 12) = _
      rw [idx,l.mask,clear sel.2])
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s168 4) 16 (addr (builder a i))
  have hd := he.bBounds hg
  have hr := values a i
  have len : s172.reg 28 = addr a.size := l.size
  have lo : builder a i < 2^64 := by omega
  have up : a.size < 2^64 := by omega
  have validEq : valid a i ↔ builder a i < a.size := by unfold valid;rw [ite_eq_left sel]
  have taken : s172.pc + ((-92) : BitVec 13).signExtend 64 = pcAt e 80 := by
    rw [show s172.pc = pcAt e 172 from H172.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s172 (br 16 28 (-92) .BLTU) = {s172 with pc := pcAt e (if valid a i then 80 else 176)} := by
    have eq : ((s172.reg 16).toNat < (s172.reg 28).toNat) ↔ valid a i := by
      have value : s172.reg 16 = addr (builder a i) := rfl
      simp only [value,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq,Nat.not_lt]
    change (if decide ((s172.reg 16).toNat < (s172.reg 28).toNat) then {s172 with pc := s172.pc + ((-92) : BitVec 13).signExtend 64} else cpuAdvance s172 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s172 with pc := p}) (advanceAt (s := s172) H172.pc 4)
  obtain ⟨u176,f172,H176⟩ := branch (s := s172) H172 (by decide) (by unfold lengthOf;rw [hg];decide) (br 16 28 (-92) .BLTU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode172 _ hg _ H172.board)
    (retireBltu _ s172 H172.agree H172.board 16 28 (-92) (by
      change Sail.BitVec.access (s172.pc + ((-92) : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H172.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if valid a i then 80 else 176) = pc172 at f172 H176
  let s176 := {s172 with pc := pc172}
  change Ready e (shape a) (if valid a i then 80 else 176) u176 s176 at H176
  have rest : Runs e m a u176 s176 (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else quiet e 176 :: badLog e) := by
    by_cases ok : valid a i
    · rw [ite_eq_left ok] at H176 ⊢
      exact cont ok _ _ H176 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.mask,l.builders,l.len,l.size⟩
    · rw [ite_eq_right ok] at H176 ⊢
      have taken : s176.pc + ((-16) : BitVec 13).signExtend 64 = pcAt e 160 := by
        rw [show s176.pc = pcAt e 176 from H176.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s176 (br 0 0 (-16) .BGEU) = {s176 with pc := pcAt e 160} := by
        have eq : ((s176.reg 0).toNat ≤ (s176.reg 0).toNat)  := by
          exact Nat.le_refl _
        change (if decide ((s176.reg 0).toNat ≤ (s176.reg 0).toNat) then {s176 with pc := s176.pc + ((-16) : BitVec 13).signExtend 64} else cpuAdvance s176 4) = _
        simp only [decide_eq_true_eq,eq,taken]
        rfl
      obtain ⟨u180,f176,H180⟩ := branch (s := s176) H176 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-16) .BGEU)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode176 _ hg _ H176.board)
        (retireBgeu _ s176 H176.agree H176.board 0 0 (-16) (by decide) (H176.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
      generalize pcAt e 160 = pc176 at f176 H180
      let s180 := {s176 with pc := pc176}
      change Ready e (shape a) 160 u180 s180 at H180
      apply f176.pre
      have mm : s180.mem = m := l.mem
      exact finish ha H180 (status := 31) (by decide) (by rw [mm];exact postError (fun h => ok (h i hi))) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 31) rfl (decode160 _ hg _ H180.board) (decode164 _ hg)
  exact f168.pre (f172.pre (rest))

private theorem scan (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    (pos : a.count ≠ 0) (n i : Nat) (count : i+n = a.count)
    (s : CPU) (h : Ready e (shape a) (if n = 0 then 92 else 64) u s)
    (l : Checking m a i n s) (checked : validThrough a i) :
    Runs e m a u s (checkLog e m a i n) := by
  have hb := he.bounds
  induction n generalizing i u s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s92 := s
    have H92 : Ready e (shape a) 92 u s92 := h
    have al := he.listAligned
    obtain ⟨u96,f92,H96⟩ := read (s := s92) ha H92 (by decide) (by unfold lengthOf;rw [hg];decide)
      11 (a.list+16) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 17 (by decide) 16 (by change s92.reg 11 + addr 16 = _;rw [l.src,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode92 _ hg _ H92.board)
    have val92 : u64At s92.mem (a.list+16+0) = a.count := by rw [l.mem];exact he.countEq
    rw [val92] at f92 H96
    let s96 := cpuPut (cpuAdvance s92 4) 17 (addr (a.count))
    have rest := pay ha he hg checked a.count 0 (by omega) s96
      (by rw [ite_eq_right pos];exact H96) ⟨by change Paid m a 0 s.mem;rw [l.mem];exact beginPay m a,
        l.src,rfl,l.vals,l.mask,l.builders⟩
    exact f92.pre (rest)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s64 := s
    have H64 : Ready e (shape a) 64 u s64 := h
    rw [checkLog]
    have cont (ok : valid a i) (z : SailMachine) (w : CPU) (hw : Ready e (shape a) 80 z w)
        (r : Checking m a i (n+1) w) : Runs e m a z w (quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n) :=
      advance ha he hg count w hw r (fun _ p hp q => ih (i+1) (by omega) p hp q (checkedNext checked ok))
    obtain ⟨u68,f64,H68⟩ := read (s := s64) ha H64 (by decide) (by unfold lengthOf;rw [hg];decide)
      29 (cursor a i+32) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
      (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 16 (by decide) 32 (by
        change s64.reg 29 + addr 32 = _
        rw [l.cur,← BitVec.ofNat_add])
      (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode64 _ hg _ H64.board)
    have val64 : u64At s64.mem (cursor a i+32+0) = raw a i := by rw [l.mem];exact he.rawEq hi
    rw [val64] at f64 H68
    let s68 := cpuPut (cpuAdvance s64 4) 16 (addr (raw a i))
    obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 16 12 .AND)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode68 _ hg _ H68.board) (retireAnd _ _ H68.agree H68.board _ _ _) rfl
      5 (addr (raw a i) &&& addr flag) (by decide) (by
        change cpuPut _ 5 (s68.reg 16 &&& s68.reg 12) = _
        rw [show s68.reg 12 = addr flag from l.mask];rfl)
      (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
    let s72 := cpuPut (cpuAdvance s68 4) 5 (addr (raw a i) &&& addr flag)
    have taken : s72.pc + (96 : BitVec 13).signExtend 64 = pcAt e 168 := by
      rw [show s72.pc = pcAt e 72 from H72.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s72 (br 5 0 96 .BNE) = {s72 with pc := pcAt e (if isBuild a i then 168 else 76)} := by
      have eq : (s72.reg 5 ≠ s72.reg 0) ↔ isBuild a i := by
        change (addr (raw a i) &&& addr flag) ≠ 0 ↔ _
        simp only [isBuild,active,hg,true_and,markedIff]
      change (if decide (s72.reg 5 ≠ s72.reg 0) then {s72 with pc := s72.pc + (96 : BitVec 13).signExtend 64} else cpuAdvance s72 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
    obtain ⟨u76,f72,H76⟩ := branch (s := s72) H72 (by decide) (by unfold lengthOf;rw [hg];decide) (br 5 0 96 .BNE)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode72 _ hg _ H72.board)
      (retireBne _ s72 H72.agree H72.board 5 0 96 (by decide) (H72.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if isBuild a i then 168 else 76) = pc72 at f72 H76
    let s76 := {s72 with pc := pc72}
    change Ready e (shape a) (if isBuild a i then 168 else 76) u76 s76 at H76
    have rest : Runs e m a u76 s76
        (if isBuild a i then quiet e 168 :: quiet e 172 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else quiet e 176 :: badLog e) else quiet e 76 :: (if valid a i then quiet e 80 :: quiet e 84 :: quiet e 88 :: checkLog e m a (i+1) n else badLog e)) := by
      by_cases sel : isBuild a i
      · rw [ite_eq_left sel] at H76 ⊢
        exact checkBuilder ha he hg count _ H76 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.mask,l.builders,l.len,l.size⟩ rfl sel cont
      · rw [ite_eq_right sel] at H76 ⊢
        exact checkVal ha he hg count _ H76 ⟨l.mem,l.src,l.rem,l.cur,l.vals,l.mask,l.builders,l.len,l.size⟩ rfl sel cont
    exact f64.pre (f68.pre (f72.pre (rest)))
private theorem prepare (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    (s8 : CPU) (H8 : Ready e (shape a) 8 u s8) (mem : s8.mem = m)
    (x10 : s8.reg 10 = addr a.state) (x11 : s8.reg 11 = addr a.list)
    (x17 : s8.reg 17 = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a u s8 (quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (buildHead a+8) :: readLog e 40 (buildHead a) :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: checkLog e m a 0 a.count) := by
  have hb := he.bounds
  have al := he.stateAligned
  have hd := he.bBounds hg
  have ha8 : balHead a % 8 = 0 := by
    have : balRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold balHead;omega
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;rw [hg];decide) (high 5 (balRef (shape a)))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode8 _ hg _ H8.board) (retireHigh _ _ _ _ H8.agree H8.board) rfl
    5 (addr (((balRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr (((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 10 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode12 _ hg _ H12.board) (retireAdd _ _ H12.agree H12.board _ _ _) rfl
    5 (addr (a.state+((balRef (shape a)+2048)/4096)*4096)) (by decide) (by
      change cpuPut _ 5 (s12.reg 10 + s12.reg 5) = _
      rw [show s12.reg 10 = addr a.state from by simp (config := {decide := true}) only [s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s12.reg 5 = addr (((balRef (shape a)+2048)/4096)*4096) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (a.state+((balRef (shape a)+2048)/4096)*4096))
  obtain ⟨u20,f16,H20⟩ := read (s := s16) ha H16 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (balHead a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 13 (by decide) 320 (by
      have ptr : s16.reg 5 = addr (a.state+((balRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (320 : BitVec 12).signExtend 64 =
          addr (balRef (shape a)+8) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [balHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode16 _ hg _ H16.board)
  have val16 : u64At s16.mem (balHead a+8+0) = a.vals := by change u64At s8.mem _ = _;rw [mem];exact he.valsEq
  rw [val16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 13 (addr (a.vals))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (balHead a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 15 (by decide) 312 (by
      have ptr : s20.reg 5 = addr (a.state+((balRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((balRef (shape a)+2048)/4096)*4096) + (312 : BitVec 12).signExtend 64 =
          addr (balRef (shape a)) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((balRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((balRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [balHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode20 _ hg _ H20.board)
  have val20 : u64At s20.mem (balHead a+0) = a.bals := by change u64At s8.mem _ = _;rw [mem];exact he.balEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 15 (addr (a.bals))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 15 10 15 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode24 _ hg _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    15 (addr (a.state+a.bals)) (by decide) (by
      change cpuPut _ 15 (s24.reg 10 + s24.reg 15) = _
      rw [show s24.reg 10 = addr a.state from by simp (config := {decide := true}) only [s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s24.reg 15 = addr a.bals from rfl,← BitVec.ofNat_add])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 15 (addr (a.state+a.bals))
  have ha28 : buildHead a % 8 = 0 := by
    have : buildRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold buildHead;omega
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;rw [hg];decide) (high 5 (buildRef (shape a)))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode28 _ hg _ H28.board) (retireHigh _ _ _ _ H28.agree H28.board) rfl
    5 (addr (((buildRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (addr (((buildRef (shape a)+2048)/4096)*4096))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 5 10 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode32 _ hg _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _) rfl
    5 (addr (a.state+((buildRef (shape a)+2048)/4096)*4096)) (by decide) (by
      change cpuPut _ 5 (s32.reg 10 + s32.reg 5) = _
      rw [show s32.reg 10 = addr a.state from by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s32.reg 5 = addr (((buildRef (shape a)+2048)/4096)*4096) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr (a.state+((buildRef (shape a)+2048)/4096)*4096))
  obtain ⟨u40,f36,H40⟩ := read (s := s36) ha H36 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (buildHead a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 28 (by decide) (lower (buildRef (shape a)+8)) (by
      have ptr : s36.reg 5 = addr (a.state+((buildRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((buildRef (shape a)+2048)/4096)*4096) + ((lower (buildRef (shape a)+8)) : BitVec 12).signExtend 64 =
          addr (buildRef (shape a)+8) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((buildRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((buildRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [buildHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode36 _ hg _ H36.board)
  have val36 : u64At s36.mem (buildHead a+8+0) = a.size := by change u64At s8.mem _ = _;rw [mem];exact he.lenEq hg
  rw [val36] at f36 H40
  let s40 := cpuPut (cpuAdvance s36 4) 28 (addr (a.size))
  obtain ⟨u44,f40,H44⟩ := read (s := s40) ha H40 (by decide) (by unfold lengthOf;rw [hg];decide)
    5 (buildHead a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 14 (by decide) (lower (buildRef (shape a))) (by
      have ptr : s40.reg 5 = addr (a.state+((buildRef (shape a)+2048)/4096)*4096) := rfl
      have eq : addr (((buildRef (shape a)+2048)/4096)*4096) + ((lower (buildRef (shape a))) : BitVec 12).signExtend 64 =
          addr (buildRef (shape a)) := by cases shape a <;> decide
      rw [ptr,show addr (a.state+((buildRef (shape a)+2048)/4096)*4096) = addr a.state + addr (((buildRef (shape a)+2048)/4096)*4096) by rw [← BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [buildHead,Nat.add_assoc,Nat.add_zero])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode40 _ hg _ H40.board)
  have val40 : u64At s40.mem (buildHead a+0) = a.builders := by change u64At s8.mem _ = _;rw [mem];exact he.buildEq hg
  rw [val40] at f40 H44
  let s44 := cpuPut (cpuAdvance s40 4) 14 (addr (a.builders))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 10 14 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode44 _ hg _ H44.board) (retireAdd _ _ H44.agree H44.board _ _ _) rfl
    14 (addr (a.state+a.builders)) (by decide) (by
      change cpuPut _ 14 (s44.reg 10 + s44.reg 14) = _
      rw [show s44.reg 10 = addr a.state from by simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl,show s44.reg 14 = addr a.builders from rfl,← BitVec.ofNat_add])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 14 (addr (a.state+a.builders))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 14 14 72)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode48 _ hg _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    14 (addr (buildBase a)) (by decide) (by
      change cpuPut _ 14 (s48.reg 14 + addr 72) = _
      rw [show s48.reg 14 = addr (a.state+a.builders) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 14 (addr (buildBase a))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 12 0 1)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode52 _ hg _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    12 (addr 1) (by decide) (by rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 12 (addr 1)
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;rw [hg];decide) (lantern_store_size.shift 12 12 40 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode56 _ hg _ H56.board) (retireSll _ _ H56.agree H56.board _ _ _) rfl
    12 (addr flag) (by decide) (by
      change cpuPut _ 12 (s56.reg 12 <<< (40 : Nat)) = _
      have eq : s56.reg 12 = addr 1 := putSelf _ _ _ _ (by decide)
      rw [eq, show addr 1 <<< (40 : Nat) = addr flag by decide])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 12 (addr flag)
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 11 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    29 (addr a.list) (by decide) (by
      change cpuPut _ 29 (s60.reg 11 + 0) = _
      rw [show s60.reg 11 = addr a.list from by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl];exact congrArg (cpuPut (cpuAdvance s60 4) 29) (BitVec.add_zero _))
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 29 (addr a.list)
  have rest := scan ha he hg pos a.count 0 (by omega) s64 (u := u64)
    (by rw [ite_eq_right pos];exact H64) (by constructor <;> (simp (config := {decide := true}) only [s64, s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, regMem, mem, putOther, putSelf, x10, x11, x17, valBase, buildBase, cursor, Nat.mul_zero, Nat.add_zero] <;> rfl)) (by intro z hz;omega)
  exact f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (rest))))))))))))))
theorem run (ha : admitted e m a) (he : Entry m a) (hg : (shape a).active = true)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.list) :
    Runs e m a u s0 (trace e m a) := by
  have hb := he.bounds
  have al := he.listAligned
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 (a.list+16) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr (by unfold Within at hq ⊢;omega)) 17 (by decide) 16 (by change s0.reg 11 + addr 16 = _;rw [x11,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode0 _ hg _ H0.board)
  have val0 : u64At s0.mem (a.list+16+0) = a.count := by rw [mem];exact he.countEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 17 (addr (a.count))
  have taken : s4.pc + (148 : BitVec 13).signExtend 64 = pcAt e 152 := by
    rw [show s4.pc = pcAt e 4 from H4.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s4 (br 17 0 148 .BEQ) = {s4 with pc := pcAt e (if a.count = 0 then 152 else 8)} := by
    have eq : (s4.reg 17 = s4.reg 0) ↔ a.count = 0 := by
      change addr a.count = addr 0 ↔ _;exact natEq _ _ (by omega) (by decide)
    change (if decide (s4.reg 17 = s4.reg 0) then {s4 with pc := s4.pc + (148 : BitVec 13).signExtend 64} else cpuAdvance s4 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) H4.pc 4)
  obtain ⟨u8,f4,H8⟩ := branch (s := s4) H4 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 148 .BEQ)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode4 _ hg _ H4.board)
    (NodeStreamList.retireBeq _ s4 H4.agree H4.board 17 0 148 (by decide) (H4.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if a.count = 0 then 152 else 8) = pc4 at f4 H8
  let s8 := {s4 with pc := pc4}
  change Ready e (shape a) (if a.count = 0 then 152 else 8) u8 s8 at H8
  have rest : Runs e m a u8 s8 (if a.count = 0 then payLog e m a 0 0 else quiet e 8 :: quiet e 12 :: readLog e 16 (balHead a+8) :: readLog e 20 (balHead a) :: quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (buildHead a+8) :: readLog e 40 (buildHead a) :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: checkLog e m a 0 a.count) := by
    by_cases hz : a.count = 0
    · rw [ite_eq_left hz] at H8 ⊢
      have ok : Post m a 0 s8.mem := by
        change Post m a 0 s0.mem
        rw [mem]
        exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
      exact finish ha H8 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode152 _ hg _ H8.board) (decode156 _ hg)
    · rw [ite_eq_right hz] at H8 ⊢
      exact prepare ha he hg _ H8 mem x10 x11 rfl hz
  exact f0.pre (f4.pre (rest))
end Gloas
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if active a then Gloas.trace e m a else Legacy.trace e m a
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
  have arg1 : s0.reg 11 = addr a.list := h.argRegs 1 (by simp [argsList])
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    split
    · next hg => exact Gloas.run ha he hg s0 H0 mem arg0 arg1
    · next hg => exact Legacy.run ha he (Bool.eq_false_iff.mpr hg) s0 H0 mem arg0 arg1
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_apply_withdrawals
