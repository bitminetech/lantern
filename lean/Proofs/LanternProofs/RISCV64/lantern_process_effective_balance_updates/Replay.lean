import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessEffectiveBalanceUpdates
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
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl
private theorem overflow (x d : Nat) (hx : x < 2^64) (hd : 0 < d) (hu : d < 2^64) :
    (addr (x+d)).toNat < (addr x).toNat ↔ ¬x+d < 2^64 := by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  by_cases h : x+d < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega



private theorem choosePath {u : SailMachine} {s : CPU} {j k : Nat} {t f : List Event}
    {cond : Prop} [Decidable cond]
    (h : Ready e (shape a) (if cond then j else k) u s)
    (yes : cond → Ready e (shape a) j u s → Runs e m a u s t)
    (no : ¬cond → Ready e (shape a) k u s → Runs e m a u s f) :
    Runs e m a u s (if cond then t else f) := by
  by_cases hc : cond
  · rw [ite_eq_left hc] at h ⊢
    exact yes hc h
  · rw [ite_eq_right hc] at h ⊢
    exact no hc h

namespace PreFork

def stop (e : Env) (a : Args) := quiet e 200 :: writeLog e 204 (a.out) :: quiet e 208 :: quiet e 212 :: []
def success (e : Env) (a : Args) := writeLog e 188 (a.out) :: quiet e 192 :: quiet e 196 :: []
def writeBack (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 160 ::
  if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 164 :: writeLog e 168 (cell a i) :: tail
  else writeLog e 168 (cell a i) :: tail
def changeLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 148 :: quiet e 152 :: quiet e 156 ::
  writeBack e a i tail
def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 120 :: success e a
  | n+1 =>
    let tail := quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n
    quiet e 120 :: readLog e 124 (funds a i) :: readLog e 128 (cell a i) :: quiet e 132 :: quiet e 136 ::
      if 250000000 + a.bal i < a.eff i then changeLog e a i tail
      else quiet e 140 :: quiet e 144 ::
        if 1250000000 + a.eff i < a.bal i then changeLog e a i tail else tail
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 60 :: quiet e 108 :: quiet e 112 :: quiet e 116 :: payLog e a 0 a.count
  | n+1 =>
    let tail := quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n
    quiet e 60 :: readLog e 64 (funds a i) :: readLog e 68 (cell a i) :: quiet e 72 :: quiet e 76 ::
      if 250000000 + a.bal i < 2^64 then
        quiet e 80 :: if 250000000 + a.bal i < a.eff i then tail
          else quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then tail else stop e a
      else stop e a
def trace (e : Env) (a : Args) := quiet e 0 :: quiet e 4 :: quiet e 8 :: readLog e 12 (headAt a) :: quiet e 16 :: readLog e 20 (headAt a+16) :: quiet e 24 :: readLog e 28 (headAt a+8) :: quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: checkLog e a 0 a.count

private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  paid : Applied m a i s.mem
  x5 : s.reg 5 = addr (250000000)
  x6 : s.reg 6 = addr (1250000000)
  x7 : s.reg 7 = addr (1000000000)
  x13 : s.reg 13 = addr (a.out)
  x15 : s.reg 15 = addr (cursor a i)
  x16 : s.reg 16 = addr (funds a i)
  x17 : s.reg 17 = addr (n)
  x28 : s.reg 28 = addr (32000000000)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  mem : s.mem = m
  x5 : s.reg 5 = addr (250000000)
  x6 : s.reg 6 = addr (1250000000)
  x7 : s.reg 7 = addr (cursor a i)
  x13 : s.reg 13 = addr (a.out)
  x15 : s.reg 15 = addr (cursor a 0)
  x16 : s.reg 16 = addr (funds a 0)
  x17 : s.reg 17 = addr (a.count)
  x28 : s.reg 28 = addr (funds a i)
  x29 : s.reg 29 = addr (n)

private theorem endsuccess (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (s188 : CPU) (H188 : Ready e (shape a) 188 u s188) (dst : s188.reg 13 = addr a.out) (ok : allValid a) (h : Applied m a a.count s188.mem) :
    Runs e m a u s188 (success e a) := by
  obtain ⟨u192,f188,H192,wr⟩ := write (s := s188) ha H188 (by decide) (by unfold lengthOf;rw [hg];decide)
    0 13 0 a.out 0
    (by change s188.reg 13 + addr 0 = _;rw [show s188.reg 13 = addr a.out from dst,← BitVec.ofNat_add,Nat.add_zero]) rfl
    he.outFit he.outAligned ha.2.2.2 (by decide) (fun _ w => .inl w) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode188 _ hg _ H188.board)
  let s192 := {cpuAdvance s188 4 with mem := store64Mem s188.mem (addr a.out) (addr 0)}
  have ok : Post m a 0 s192.mem := h.finish he ok wr
  have rest := finish ha H192 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode192 _ hg _ H192.board) (decode196 _ hg)
  exact f188.pre (rest)

private theorem endstop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (s200 : CPU) (H200 : Ready e (shape a) 200 u s200) (dst : s200.reg 13 = addr a.out) (no : ¬allValid a) (mem : s200.mem = m) :
    Runs e m a u s200 (stop e a) := by
  obtain ⟨u204,f200,H204⟩ := setReg (s := s200) H200 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 11 0 4)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode200 _ hg _ H200.board) (retireAddi _ _ H200.agree H200.board _ _ _) rfl
    11 (addr 4) (by decide) (rfl)
    (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
  let s204 := cpuPut (cpuAdvance s200 4) 11 (addr 4)
  obtain ⟨u208,f204,H208,wr⟩ := write (s := s204) ha H204 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 13 0 a.out 4
    (by change s204.reg 13 + addr 0 = _;rw [show s204.reg 13 = addr a.out from dst,← BitVec.ofNat_add,Nat.add_zero]) rfl
    he.outFit he.outAligned ha.2.2.2 (by decide) (fun _ w => .inl w) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode204 _ hg _ H204.board)
  let s208 := {cpuAdvance s204 4 with mem := store64Mem s204.mem (addr a.out) (addr 4)}
  have h : s204.mem = m := mem
  rw [h] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have ok : Post m a 0 s208.mem := by
    change Post m a 0 (store64Mem s204.mem (addr a.out) (addr 4))
    rw [h]
    exact finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := finish ha H208 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode208 _ hg _ H208.board) (decode212 _ hg)
  exact f200.pre (f204.pre (rest))

private theorem advanceCheck (_ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s92 : CPU) (H92 : Ready e (shape a) 92 u s92) (l : Checking m a i (n+1) s92)
    (ok : safe (a.bal i) (a.eff i)) (past : validThrough a i) (cont : validThrough a (i+1) → ∀ u s, Ready e (shape a) 60 u s → Checking m a (i+1) n s → Runs e m a u s (checkLog e a (i+1) n)) :
    Runs e m a u s92 ((quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 7 128)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode92 _ hg _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    7 (addr (cursor a (i+1))) (by decide) (by
      have cur : s92.reg 7 = addr (cursor a i) := l.x7
      change cpuPut _ 7 (s92.reg 7 + addr 128) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+128 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (addr (cursor a (i+1)))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 28 28 8)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode96 _ hg _ H96.board) (retireAddi _ _ H96.agree H96.board _ _ _) rfl
    28 (addr (funds a (i+1))) (by decide) (by
      have cur : s96.reg 28 = addr (funds a i) := l.x28
      change cpuPut _ 28 (s96.reg 28 + addr 8) = _
      rw [cur,← BitVec.ofNat_add,show funds a i+8 = funds a (i+1) by unfold funds;omega])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 28 (addr (funds a (i+1)))
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 29 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode100 _ hg _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    29 (addr n) (by decide) (by
      have rem : s100.reg 29 = addr (n+1) := l.x29
      change cpuPut _ 29 (s100.reg 29 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 29 (addr n)
  have taken : s104.pc + ((-44) : BitVec 13).signExtend 64 = pcAt e 60 := by
    rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s104 (br 0 0 (-44) .BGEU) = {s104 with pc := pcAt e 60} := by
    have eq : ((s104.reg 0).toNat ≤ (s104.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s104.reg 0).toNat ≤ (s104.reg 0).toNat) then {s104 with pc := s104.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u108,f104,H108⟩ := branch (s := s104) H104 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-44) .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode104 _ hg _ H104.board)
    (retireBgeu _ s104 H104.agree H104.board 0 0 (-44) (by decide) (H104.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e 60 = pc104 at f104 H108
  let s108 := {s104 with pc := pc104}
  change Ready e (shape a) 60 u108 s108 at H108
  have rest := cont (checkedNext past ok) _ s108 H108 ⟨l.mem,l.x5,l.x6,rfl,l.x13,l.x15,l.x16,l.x17,rfl,rfl⟩
  exact f92.pre (f96.pre (f100.pre (f104.pre (rest))))

private theorem advance (hg : (shape a).late = false) {i n : Nat}
    (s172 : CPU) (H172 : Ready e (shape a) 172 u s172)
    (paid : Applied m a (i+1) s172.mem)
    (x5 : s172.reg 5 = addr (250000000))
    (x6 : s172.reg 6 = addr (1250000000))
    (x7 : s172.reg 7 = addr (1000000000))
    (x13 : s172.reg 13 = addr (a.out))
    (x15 : s172.reg 15 = addr (cursor a i))
    (x16 : s172.reg 16 = addr (funds a i))
    (x17 : s172.reg 17 = addr (n+1))
    (x28 : s172.reg 28 = addr (32000000000))
    (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) : Runs e m a u s172 (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) := by
  obtain ⟨u176,f172,H176⟩ := setReg (s := s172) H172 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 15 15 128)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode172 _ hg _ H172.board) (retireAddi _ _ H172.agree H172.board _ _ _) rfl
    15 (addr (cursor a (i+1))) (by decide) (by
      have cur : s172.reg 15 = addr (cursor a i) := x15
      change cpuPut _ 15 (s172.reg 15 + addr 128) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+128 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 172) (Event.mk.injEq .. |>.mpr ⟨H172.pc,H172.sp,rfl,rfl⟩)
  let s176 := cpuPut (cpuAdvance s172 4) 15 (addr (cursor a (i+1)))
  obtain ⟨u180,f176,H180⟩ := setReg (s := s176) H176 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 16 16 8)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode176 _ hg _ H176.board) (retireAddi _ _ H176.agree H176.board _ _ _) rfl
    16 (addr (funds a (i+1))) (by decide) (by
      have cur : s176.reg 16 = addr (funds a i) := x16
      change cpuPut _ 16 (s176.reg 16 + addr 8) = _
      rw [cur,← BitVec.ofNat_add,show funds a i+8 = funds a (i+1) by unfold funds;omega])
    (ev := quiet e 176) (Event.mk.injEq .. |>.mpr ⟨H176.pc,H176.sp,rfl,rfl⟩)
  let s180 := cpuPut (cpuAdvance s176 4) 16 (addr (funds a (i+1)))
  obtain ⟨u184,f180,H184⟩ := setReg (s := s180) H180 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode180 _ hg _ H180.board) (retireAddi _ _ H180.agree H180.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s180.reg 17 = addr (n+1) := x17
      change cpuPut _ 17 (s180.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  let s184 := cpuPut (cpuAdvance s180 4) 17 (addr n)
  have taken : s184.pc + ((-64) : BitVec 13).signExtend 64 = pcAt e 120 := by
    rw [show s184.pc = pcAt e 184 from H184.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s184 (br 0 0 (-64) .BGEU) = {s184 with pc := pcAt e 120} := by
    have eq : ((s184.reg 0).toNat ≤ (s184.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s184.reg 0).toNat ≤ (s184.reg 0).toNat) then {s184 with pc := s184.pc + ((-64) : BitVec 13).signExtend 64} else cpuAdvance s184 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u188,f184,H188⟩ := branch (s := s184) H184 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-64) .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode184 _ hg _ H184.board)
    (retireBgeu _ s184 H184.agree H184.board 0 0 (-64) (by decide) (H184.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e 120 = pc184 at f184 H188
  let s188 := {s184 with pc := pc184}
  change Ready e (shape a) 120 u188 s188 at H188
  have rest := cont _ s188 H188 ⟨paid,x5,x6,x7,x13,rfl,rfl,rfl,x28⟩
  exact f172.pre (f176.pre (f180.pre (f184.pre (rest))))

private theorem publishValue (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s168 : CPU) (H168 : Ready e (shape a) 168 u s168) (l : Paying m a i (n+1) s168)
    (val : s168.reg 14 = addr (target a i)) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s168 (writeLog e 168 (cell a i) :: (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have bound : target a i < 2^64 := by
    unfold target adjust cap;split
    · split <;> omega
    · omega
  have loc : cell a i % 8 = 0 := by
    have := he.stateAligned
    have := he.valAligned
    unfold cell cursor;omega
  obtain ⟨u172,f168,H172,wr⟩ := write (s := s168) ha H168 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 15 80 (cell a i) (target a i)
    (by change s168.reg 15 + addr 80 = _;rw [l.x15,← BitVec.ofNat_add];rfl) val
    (by unfold Fits cell;omega) loc (stateRAM ha (by unfold cell;omega) (by unfold cell;omega)) bound
    (fun _ h => .inr ⟨i,hi,h⟩) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode168 _ hg _ H168.board)
  let s172 := {cpuAdvance s168 4 with mem := store64Mem s168.mem (addr (cell a i)) (addr (target a i))}
  have rest := advance hg s172 H172 (l.paid.step he hi wr)
    l.x5 l.x6 l.x7 l.x13 l.x15 l.x16 l.x17 l.x28 cont
  exact f168.pre (rest)

private theorem clamp (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s160 : CPU) (H160 : Ready e (shape a) 160 u s160) (l : Paying m a i (n+1) s160)
    (outside : leaves (a.bal i) (a.eff i)) (value : s160.reg 14 = addr (a.bal i - a.bal i % 1000000000))
    (lim : s160.reg 12 = addr (cap a i)) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s160 (writeBack e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have maxlt : cap a i < 2^64 := by unfold cap;split <;> decide
  have taken : s160.pc + (8 : BitVec 13).signExtend 64 = pcAt e 168 := by
    rw [show s160.pc = pcAt e 160 from H160.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s160 (br 12 14 8 .BGEU) = {s160 with pc := pcAt e (if cap a i < a.bal i - a.bal i % 1000000000 then 164 else 168)} := by
    have eq : ((s160.reg 14).toNat ≤ (s160.reg 12).toNat) ↔ ¬cap a i < a.bal i - a.bal i % 1000000000 := by
      rw [lim,value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt maxlt,
        Nat.mod_eq_of_lt (by omega : a.bal i - a.bal i % 1000000000 < 2^64),Nat.not_lt]
    change (if decide ((s160.reg 14).toNat ≤ (s160.reg 12).toNat) then {s160 with pc := s160.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s160 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s160 with pc := p}) (advanceAt (s := s160) H160.pc 4)
    · rfl
  obtain ⟨u164,f160,H164⟩ := branch (s := s160) H160 (by decide) (by unfold lengthOf;rw [hg];decide) (br 12 14 8 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode160 _ hg _ H160.board)
    (retireBgeu _ s160 H160.agree H160.board 12 14 8 (by decide) (H160.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if cap a i < a.bal i - a.bal i % 1000000000 then 164 else 168) = pc160 at f160 H164
  let s164 := {s160 with pc := pc160}
  change Ready e (shape a) (if cap a i < a.bal i - a.bal i % 1000000000 then 164 else 168) u164 s164 at H164
  have rest : Runs e m a u164 s164
      (if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 164 :: writeLog e 168 (cell a i) :: (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else writeLog e 168 (cell a i) :: (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)) := by
    split
    · next lt =>
      rw [ite_eq_left lt] at H164
      obtain ⟨u168,f164,H168⟩ := setReg (s := s164) H164 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 14 12 0)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode164 _ hg _ H164.board) (retireAddi _ _ H164.agree H164.board _ _ _) rfl
        14 (addr (cap a i)) (by decide) (by change cpuPut _ 14 (s164.reg 12 + 0#64) = _;rw [show s164.reg 12 = addr (cap a i) from lim,BitVec.add_zero])
        (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
      let s168 := cpuPut (cpuAdvance s164 4) 14 (addr (cap a i))
      exact f164.pre (publishValue ha he hg count _ H168 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ (by rw [rounded outside,Nat.min_eq_right (by omega)];rfl) cont)
    · next lt =>
      rw [ite_eq_right lt] at H164
      exact publishValue ha he hg count _ H164 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩
        (by rw [rounded outside,Nat.min_eq_left (by omega)];exact value) cont
  exact f160.pre (rest)

private theorem adjustRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s148 : CPU) (H148 : Ready e (shape a) 148 u s148) (l : Paying m a i (n+1) s148)
    (value : s148.reg 11 = addr (a.bal i)) (outside : leaves (a.bal i) (a.eff i))
    (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s148 (changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u152,f148,H152⟩ := setReg (s := s148) H148 (by decide) (by unfold lengthOf;rw [hg];decide) (remInst)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode148 _ hg _ H148.board) (retireRem _ _ H148.agree H148.board (by rw [l.x7];decide)) rfl
    14 (addr (a.bal i % 1000000000)) (by decide) (by
      change cpuPut _ 14 (addr ((s148.reg 11).toNat % (s148.reg 7).toNat)) = _
      rw [value,l.x7,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr.2.2.2.2.1]
      rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 14 (addr (a.bal i % 1000000000))
  obtain ⟨u156,f152,H156⟩ := setReg (s := s152) H152 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 14 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode152 _ hg _ H152.board) (retireSub _ _ H152.agree H152.board _ _ _) rfl
    14 (addr (a.bal i - a.bal i % 1000000000)) (by decide) (by
      change cpuPut _ 14 (s152.reg 11 - s152.reg 14) = _
      have eq : a.bal i = (a.bal i - a.bal i % 1000000000) + a.bal i % 1000000000 :=
        (Nat.sub_add_cancel (Nat.mod_le _ _)).symm
      rw [show s152.reg 11 = addr (a.bal i) from value,show s152.reg 14 = addr (a.bal i % 1000000000) from rfl]
      apply congrArg
      conv => lhs;lhs;rw [eq]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel])
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 14 (addr (a.bal i - a.bal i % 1000000000))
  obtain ⟨u160,f156,H160⟩ := setReg (s := s156) H156 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 12 28 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode156 _ hg _ H156.board) (retireAddi _ _ H156.agree H156.board _ _ _) rfl
    12 (addr 32000000000) (by decide) (by change cpuPut _ 12 (s156.reg 28 + 0#64) = _;rw [show s156.reg 28 = addr 32000000000 from l.x28,BitVec.add_zero])
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H156.pc,H156.sp,rfl,rfl⟩)
  let s160 := cpuPut (cpuAdvance s156 4) 12 (addr 32000000000)
  have cl : cap a i = 32000000000 := ite_eq_right (fun h => by have hh := h.1;rw [hg] at hh;contradiction)
  have rest := clamp ha he hg count _ H160 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ outside rfl (by rw [cl];rfl) cont
  exact f148.pre (f152.pre (f156.pre (rest)))
set_option maxRecDepth 1500
set_option maxHeartbeats 370000

private theorem applyRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s124 : CPU) (H124 : Ready e (shape a) 124 u s124) (l : Paying m a i (n+1) s124)
    (ok : allValid a) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s124 (readLog e 124 (funds a i) :: readLog e 128 (cell a i) :: quiet e 132 :: quiet e 136 :: (if 250000000 + a.bal i < a.eff i then changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else (quiet e 140 :: quiet e 144 :: if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)))) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨u128,f124,H128⟩ := read (s := s124) ha H124 (by decide) (by unfold lengthOf;rw [hg];decide)
    16 (funds a i) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold funds;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 11 (by decide) 0 (by change s124.reg 16 + addr 0 = _;rw [show s124.reg 16 = addr (funds a i) from l.x16,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode124 _ hg _ H124.board)
  have val124 : u64At s124.mem (funds a i+0) = a.bal i := by exact (l.paid.reads he hi).1
  rw [val124] at f124 H128
  let s128 := cpuPut (cpuAdvance s124 4) 11 (addr (a.bal i))
  obtain ⟨u132,f128,H132⟩ := read (s := s128) ha H128 (by decide) (by unfold lengthOf;rw [hg];decide)
    15 (cell a i) 8 0 (by unfold Fits;unfold cell;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold cell cursor;omega) (stateRAM ha (by unfold cell;omega) (by unfold cell;omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;unfold cell at hq;omega)) 12 (by decide) 80 (by change s128.reg 15 + addr 80 = _;rw [show s128.reg 15 = addr (cursor a i) from l.x15,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode128 _ hg _ H128.board)
  have val128 : u64At s128.mem (cell a i+0) = a.eff i := by exact (l.paid.reads he hi).2.1
  rw [val128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 12 (addr (a.eff i))
  obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode132 _ hg _ H132.board) (retireAdd _ _ H132.agree H132.board _ _ _) rfl
    14 (addr (250000000 + a.bal i)) (by decide) (by
      change cpuPut _ 14 (s132.reg 11 + s132.reg 5) = _
      rw [show s132.reg 11 = addr (a.bal i) from rfl,
        show s132.reg 5 = addr 250000000 from l.x5,← BitVec.ofNat_add,Nat.add_comm])
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 14 (addr (250000000 + a.bal i))
  have taken : s136.pc + (12 : BitVec 13).signExtend 64 = pcAt e 148 := by
    rw [show s136.pc = pcAt e 136 from H136.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s136 (br 14 12 12 .BLTU) = {s136 with pc := pcAt e (if 250000000 + a.bal i < a.eff i then 148 else 140)} := by
    have eq : ((s136.reg 14).toNat < (s136.reg 12).toNat) ↔ 250000000 + a.bal i < a.eff i := by
      rw [show s136.reg 14 = addr (250000000 + a.bal i) from rfl,show s136.reg 12 = addr (a.eff i) from rfl]
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 250000000 + a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : a.eff i < 2^64)]
    change (if decide ((s136.reg 14).toNat < (s136.reg 12).toNat) then {s136 with pc := s136.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s136 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s136 with pc := p}) (advanceAt (s := s136) H136.pc 4)
  obtain ⟨u140,f136,H140⟩ := branch (s := s136) H136 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 12 .BLTU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode136 _ hg _ H136.board)
    (retireBltu _ s136 H136.agree H136.board 14 12 12 (by
      change Sail.BitVec.access (s136.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H136.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if 250000000 + a.bal i < a.eff i then 148 else 140) = pc136 at f136 H140
  let s140 := {s136 with pc := pc136}
  change Ready e (shape a) (if 250000000 + a.bal i < a.eff i then 148 else 140) u140 s140 at H140
  have rest : Runs e m a u140 s140 (if 250000000 + a.bal i < a.eff i then changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else (quiet e 140 :: quiet e 144 :: if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n))) := by
    refine choosePath H140 ?_ ?_
    · intro down H140
      exact adjustRow ha he hg count _ H140 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ rfl (Or.inl (by omega)) cont
    · intro down H140
      obtain ⟨u144,f140,H144⟩ := setReg (s := s140) H140 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 12 6 .ADD)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode140 _ hg _ H140.board) (retireAdd _ _ H140.agree H140.board _ _ _) rfl
        14 (addr (1250000000 + a.eff i)) (by decide) (by
          change cpuPut _ 14 (s140.reg 12 + s140.reg 6) = _
          rw [show s140.reg 12 = addr (a.eff i) from rfl,
            show s140.reg 6 = addr 1250000000 from l.x6,← BitVec.ofNat_add,Nat.add_comm])
        (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
      let s144 := cpuPut (cpuAdvance s140 4) 14 (addr (1250000000 + a.eff i))
      have taken : s144.pc + (28 : BitVec 13).signExtend 64 = pcAt e 172 := by
        rw [show s144.pc = pcAt e 144 from H144.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s144 (br 14 11 28 .BGEU) = {s144 with pc := pcAt e (if 1250000000 + a.eff i < a.bal i then 148 else 172)} := by
        have eq : ((s144.reg 11).toNat ≤ (s144.reg 14).toNat) ↔ ¬1250000000 + a.eff i < a.bal i := by
          rw [show s144.reg 14 = addr (1250000000 + a.eff i) from rfl,show s144.reg 11 = addr (a.bal i) from rfl]
          rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : 1250000000 + a.eff i < 2^64),Nat.not_lt]
        change (if decide ((s144.reg 11).toNat ≤ (s144.reg 14).toNat) then {s144 with pc := s144.pc + (28 : BitVec 13).signExtend 64} else cpuAdvance s144 4) = _
        simp only [decide_eq_true_eq,eq,taken,ite_not]
        split
        · exact congrArg (fun p => {s144 with pc := p}) (advanceAt (s := s144) H144.pc 4)
        · rfl
      obtain ⟨u148,f144,H148⟩ := branch (s := s144) H144 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 11 28 .BGEU)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode144 _ hg _ H144.board)
        (retireBgeu _ s144 H144.agree H144.board 14 11 28 (by decide) (H144.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
      generalize pcAt e (if 1250000000 + a.eff i < a.bal i then 148 else 172) = pc144 at f144 H148
      let s148 := {s144 with pc := pc144}
      change Ready e (shape a) (if 1250000000 + a.eff i < a.bal i then 148 else 172) u148 s148 at H148
      have rest : Runs e m a u148 s148
          (if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n) else (quiet e 172 :: quiet e 176 :: quiet e 180 :: quiet e 184 :: payLog e a (i+1) n)) := by
        refine choosePath H148 ?_ ?_
        · intro up H148
          exact adjustRow ha he hg count _ H148 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ rfl (Or.inr (by omega)) cont
        · intro up H148
          exact advance hg s148 H148 (l.paid.stay he hi (fun h => h.elim (by omega) (by omega)))
            l.x5 l.x6 l.x7 l.x13 l.x15 l.x16 l.x17 l.x28 cont
      exact f140.pre (f144.pre (rest))
  exact f124.pre (f128.pre (f132.pre (f136.pre (rest))))

private theorem checkRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s64 : CPU) (H64 : Ready e (shape a) 64 u s64) (l : Checking m a i (n+1) s64)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ u s, Ready e (shape a) 60 u s → Checking m a (i+1) n s → Runs e m a u s (checkLog e a (i+1) n)) :
    Runs e m a u s64 (readLog e 64 (funds a i) :: readLog e 68 (cell a i) :: quiet e 72 :: quiet e 76 :: (if 250000000 + a.bal i < 2^64 then quiet e 80 :: (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) else stop e a)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u68,f64,H68⟩ := read (s := s64) ha H64 (by decide) (by unfold lengthOf;rw [hg];decide)
    28 (funds a i) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold funds;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 11 (by decide) 0 (by change s64.reg 28 + addr 0 = _;rw [show s64.reg 28 = addr (funds a i) from l.x28,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode64 _ hg _ H64.board)
  have val64 : u64At s64.mem (funds a i+0) = a.bal i := by change u64At s64.mem _ = _;rw [l.mem];exact he.balance i hi
  rw [val64] at f64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 11 (addr (a.bal i))
  obtain ⟨u72,f68,H72⟩ := read (s := s68) ha H68 (by decide) (by unfold lengthOf;rw [hg];decide)
    7 (cell a i) 8 0 (by unfold Fits;unfold cell;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold cell cursor;omega) (stateRAM ha (by unfold cell;omega) (by unfold cell;omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;unfold cell at hq;omega)) 12 (by decide) 80 (by change s68.reg 7 + addr 80 = _;rw [show s68.reg 7 = addr (cursor a i) from l.x7,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode68 _ hg _ H68.board)
  have val68 : u64At s68.mem (cell a i+0) = a.eff i := by change u64At s64.mem _ = _;rw [l.mem];exact he.effective i hi
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 12 (addr (a.eff i))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode72 _ hg _ H72.board) (retireAdd _ _ H72.agree H72.board _ _ _) rfl
    14 (addr (250000000 + a.bal i)) (by decide) (by
      change cpuPut _ 14 (s72.reg 11 + s72.reg 5) = _
      rw [show s72.reg 11 = addr (a.bal i) from rfl,
        show s72.reg 5 = addr 250000000 from l.x5,← BitVec.ofNat_add,Nat.add_comm])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 14 (addr (250000000 + a.bal i))
  have taken : s76.pc + (124 : BitVec 13).signExtend 64 = pcAt e 200 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s76 (br 14 11 124 .BLTU) = {s76 with pc := pcAt e (if 250000000 + a.bal i < 2^64 then 80 else 200)} := by
    have eq : ((s76.reg 14).toNat < (s76.reg 11).toNat) ↔ ¬250000000 + a.bal i < 2^64 := by
      rw [show s76.reg 14 = addr (250000000 + a.bal i) from rfl,show s76.reg 11 = addr (a.bal i) from rfl]
      rw [Nat.add_comm 250000000]
      exact overflow (a.bal i) 250000000 (by omega) (by decide) (by decide)
    change (if decide ((s76.reg 14).toNat < (s76.reg 11).toNat) then {s76 with pc := s76.pc + (124 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
    · rfl
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 11 124 .BLTU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode76 _ hg _ H76.board)
    (retireBltu _ s76 H76.agree H76.board 14 11 124 (by
      change Sail.BitVec.access (s76.pc + (124 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H76.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if 250000000 + a.bal i < 2^64 then 80 else 200) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if 250000000 + a.bal i < 2^64 then 80 else 200) u80 s80 at H80
  have rest : Runs e m a u80 s80 (if 250000000 + a.bal i < 2^64 then quiet e 80 :: (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
    refine choosePath H80 ?_ ?_
    · intro ok H80
      have taken : s80.pc + (12 : BitVec 13).signExtend 64 = pcAt e 92 := by
        rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s80 (br 14 12 12 .BLTU) = {s80 with pc := pcAt e (if 250000000 + a.bal i < a.eff i then 92 else 84)} := by
        have eq : ((s80.reg 14).toNat < (s80.reg 12).toNat) ↔ 250000000 + a.bal i < a.eff i := by
          rw [show s80.reg 14 = addr (250000000 + a.bal i) from rfl,show s80.reg 12 = addr (a.eff i) from rfl]
          rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 250000000 + a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : a.eff i < 2^64)]
        change (if decide ((s80.reg 14).toNat < (s80.reg 12).toNat) then {s80 with pc := s80.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
        simp only [decide_eq_true_eq,eq,taken]
        split
        · rfl
        · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
      obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 12 .BLTU)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode80 _ hg _ H80.board)
        (retireBltu _ s80 H80.agree H80.board 14 12 12 (by
          change Sail.BitVec.access (s80.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1
          rw [taken];apply access0_of_mod2
          have := H80.code.aligned
          unfold pcAt
          rw [BitVec.toNat_add,BitVec.toNat_ofNat]
          omega)) rfl _ cpu rfl
      generalize pcAt e (if 250000000 + a.bal i < a.eff i then 92 else 84) = pc80 at f80 H84
      let s84 := {s80 with pc := pc80}
      change Ready e (shape a) (if 250000000 + a.bal i < a.eff i then 92 else 84) u84 s84 at H84
      have rest : Runs e m a u84 s84 (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) := by
        refine choosePath H84 ?_ ?_
        · intro down H84
          exact advanceCheck ha he hg count _ H84 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ ⟨by omega,Or.inl (by omega)⟩ past cont
        · intro down H84
          obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 12 6 .ADD)
            (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode84 _ hg _ H84.board) (retireAdd _ _ H84.agree H84.board _ _ _) rfl
            14 (addr (1250000000 + a.eff i)) (by decide) (by
              change cpuPut _ 14 (s84.reg 12 + s84.reg 6) = _
              rw [show s84.reg 12 = addr (a.eff i) from rfl,
                show s84.reg 6 = addr 1250000000 from l.x6,← BitVec.ofNat_add,Nat.add_comm])
            (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
          let s88 := cpuPut (cpuAdvance s84 4) 14 (addr (1250000000 + a.eff i))
          have taken : s88.pc + (112 : BitVec 13).signExtend 64 = pcAt e 200 := by
            rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
          have cpu : cpuStep s88 (br 14 12 112 .BLTU) = {s88 with pc := pcAt e (if 1250000000 + a.eff i < 2^64 then 92 else 200)} := by
            have eq : ((s88.reg 14).toNat < (s88.reg 12).toNat) ↔ ¬1250000000 + a.eff i < 2^64 := by
              rw [show s88.reg 14 = addr (1250000000 + a.eff i) from rfl,show s88.reg 12 = addr (a.eff i) from rfl]
              rw [Nat.add_comm 1250000000]
              exact overflow (a.eff i) 1250000000 (by omega) (by decide) (by decide)
            change (if decide ((s88.reg 14).toNat < (s88.reg 12).toNat) then {s88 with pc := s88.pc + (112 : BitVec 13).signExtend 64} else cpuAdvance s88 4) = _
            simp only [decide_eq_true_eq,eq,taken,ite_not]
            split
            · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
            · rfl
          obtain ⟨u92,f88,H92⟩ := branch (s := s88) H88 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 112 .BLTU)
            (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode88 _ hg _ H88.board)
            (retireBltu _ s88 H88.agree H88.board 14 12 112 (by
              change Sail.BitVec.access (s88.pc + (112 : BitVec 13).signExtend 64) 0 = 0#1
              rw [taken];apply access0_of_mod2
              have := H88.code.aligned
              unfold pcAt
              rw [BitVec.toNat_add,BitVec.toNat_ofNat]
              omega)) rfl _ cpu rfl
          generalize pcAt e (if 1250000000 + a.eff i < 2^64 then 92 else 200) = pc88 at f88 H92
          let s92 := {s88 with pc := pc88}
          change Ready e (shape a) (if 1250000000 + a.eff i < 2^64 then 92 else 200) u92 s92 at H92
          have rest : Runs e m a u92 s92 (if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a) := by
            refine choosePath H92 ?_ ?_
            · intro up H92
              exact advanceCheck ha he hg count _ H92 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ ⟨by omega,Or.inr (by omega)⟩ past cont
            · intro up H92
              exact endstop ha he hg _ H92 l.x13 (fun h => by have h := h i hi;unfold safe at h;omega) l.mem
          exact f84.pre (f88.pre (rest))
      exact f80.pre (rest)
    · intro no H80
      exact endstop ha he hg _ H80 l.x13 (fun h => by have h := (h i hi).1;omega) l.mem
  exact f64.pre (f68.pre (f72.pre (f76.pre (rest))))

private theorem payLoop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (n i : Nat) (count : i+n = a.count)
    (s120 : CPU) (H120 : Ready e (shape a) 120 u s120) (l : Paying m a i n s120) (ok : allValid a) :
    Runs e m a u s120 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i u s120 with
  | zero =>
    have taken : s120.pc + (68 : BitVec 13).signExtend 64 = pcAt e 188 := by
      rw [show s120.pc = pcAt e 120 from H120.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s120 (br 17 0 68 .BEQ) = {s120 with pc := pcAt e (if 0 = (0 : Nat) then 188 else 124)} := by
      have eq : (s120.reg 17 = s120.reg 0) ↔ 0 = (0 : Nat) := by
        rw [l.x17];exact natEq 0 0 (by decide) (by decide)
      change (if decide (s120.reg 17 = s120.reg 0) then {s120 with pc := s120.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s120 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) H120.pc 4)
    obtain ⟨u124,f120,H124⟩ := branch (s := s120) H120 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 68 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode120 _ hg _ H120.board)
      (NodeStreamList.retireBeq _ s120 H120.agree H120.board 17 0 68 (by decide) (H120.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if 0 = (0 : Nat) then 188 else 124) = pc120 at f120 H124
    let s124 := {s120 with pc := pc120}
    change Ready e (shape a) (if 0 = (0 : Nat) then 188 else 124) u124 s124 at H124
    rw [ite_eq_left rfl] at H124
    have eq : i = a.count := by omega
    subst i
    exact f120.pre (endsuccess ha he hg _ H124 l.x13 ok l.paid)
  | succ n ih =>
    have taken : s120.pc + (68 : BitVec 13).signExtend 64 = pcAt e 188 := by
      rw [show s120.pc = pcAt e 120 from H120.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s120 (br 17 0 68 .BEQ) = {s120 with pc := pcAt e (if n+1 = 0 then 188 else 124)} := by
      have eq : (s120.reg 17 = s120.reg 0) ↔ n+1 = 0 := by
        rw [l.x17];exact natEq (n+1) 0 (by omega) (by decide)
      change (if decide (s120.reg 17 = s120.reg 0) then {s120 with pc := s120.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s120 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) H120.pc 4)
    obtain ⟨u124,f120,H124⟩ := branch (s := s120) H120 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 68 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode120 _ hg _ H120.board)
      (NodeStreamList.retireBeq _ s120 H120.agree H120.board 17 0 68 (by decide) (H120.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if n+1 = 0 then 188 else 124) = pc120 at f120 H124
    let s124 := {s120 with pc := pc120}
    change Ready e (shape a) (if n+1 = 0 then 188 else 124) u124 s124 at H124
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H124
    exact f120.pre (applyRow ha he hg count _ H124 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ ok
      (fun _ t ht paid => ih (i+1) (by omega) t ht paid))

private theorem prepare (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (s108 : CPU) (H108 : Ready e (shape a) 108 u s108) (mem : s108.mem = m)
    (x5 : s108.reg 5 = addr (250000000))
    (x6 : s108.reg 6 = addr (1250000000))
    (x13 : s108.reg 13 = addr (a.out))
    (x15 : s108.reg 15 = addr (cursor a 0))
    (x16 : s108.reg 16 = addr (funds a 0))
    (x17 : s108.reg 17 = addr (a.count))
    (ok : allValid a) : Runs e m a u s108 (quiet e 108 :: quiet e 112 :: quiet e 116 :: payLog e a 0 a.count) := by
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;rw [hg];decide) (high 7 1000000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode108 _ hg _ H108.board) (retireHigh _ _ _ _ H108.agree H108.board) rfl
    7 (addr 1000001536) (by decide) (rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 7 (addr 1000001536)
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 7 (lower 1000000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode112 _ hg _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    7 (addr 1000000000) (by decide) (by
      change cpuPut _ 7 (s112.reg 7 + (lower 1000000000).signExtend 64) = _
      rw [show s112.reg 7 = addr 1000001536 from rfl,
        show addr 1000001536 + (lower 1000000000).signExtend 64 = addr 1000000000 by decide])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (addr 1000000000)
  obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide) (by unfold lengthOf;rw [hg];decide) (shift 28 7 5 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode116 _ hg _ H116.board) (retireSll _ _ H116.agree H116.board _ _ _) rfl
    28 (addr 32000000000) (by decide) (by change cpuPut _ 28 (s116.reg 7 <<< (5 : Nat)) = _;rw [show s116.reg 7 = addr 1000000000 from rfl,show addr 1000000000 <<< (5 : Nat) = addr 32000000000 by decide])
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 28 (addr 32000000000)
  have paid : Applied m a 0 s108.mem := by rw [mem];exact start m a
  have rest := payLoop ha he hg a.count 0 (by omega) s120 H120
    ⟨paid,x5,x6,rfl,x13,x15,x16,x17,rfl⟩ ok
  exact f108.pre (f112.pre (f116.pre (rest)))

private theorem checkLoop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (n i : Nat) (count : i+n = a.count)
    (s60 : CPU) (H60 : Ready e (shape a) 60 u s60) (l : Checking m a i n s60) (past : validThrough a i) :
    Runs e m a u s60 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i u s60 with
  | zero =>
    have taken : s60.pc + (48 : BitVec 13).signExtend 64 = pcAt e 108 := by
      rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s60 (br 29 0 48 .BEQ) = {s60 with pc := pcAt e (if 0 = (0 : Nat) then 108 else 64)} := by
      have eq : (s60.reg 29 = s60.reg 0) ↔ 0 = (0 : Nat) := by
        rw [l.x29];exact natEq 0 0 (by decide) (by decide)
      change (if decide (s60.reg 29 = s60.reg 0) then {s60 with pc := s60.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (br 29 0 48 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board)
      (NodeStreamList.retireBeq _ s60 H60.agree H60.board 29 0 48 (by decide) (H60.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if 0 = (0 : Nat) then 108 else 64) = pc60 at f60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (shape a) (if 0 = (0 : Nat) then 108 else 64) u64 s64 at H64
    rw [ite_eq_left rfl] at H64
    have eq : i = a.count := by omega
    subst i
    exact f60.pre (prepare ha he hg s64 H64 l.mem l.x5 l.x6 l.x13 l.x15 l.x16 l.x17 past)
  | succ n ih =>
    have taken : s60.pc + (48 : BitVec 13).signExtend 64 = pcAt e 108 := by
      rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s60 (br 29 0 48 .BEQ) = {s60 with pc := pcAt e (if n+1 = 0 then 108 else 64)} := by
      have eq : (s60.reg 29 = s60.reg 0) ↔ n+1 = 0 := by
        rw [l.x29];exact natEq (n+1) 0 (by omega) (by decide)
      change (if decide (s60.reg 29 = s60.reg 0) then {s60 with pc := s60.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (br 29 0 48 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board)
      (NodeStreamList.retireBeq _ s60 H60.agree H60.board 29 0 48 (by decide) (H60.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if n+1 = 0 then 108 else 64) = pc60 at f60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (shape a) (if n+1 = 0 then 108 else 64) u64 s64 at H64
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H64
    exact f60.pre (checkRow ha he hg count _ H64 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ past
      (fun next _ t ht checked => ih (i+1) (by omega) t ht checked next))
set_option maxHeartbeats 1500000
theorem run (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = false)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x13 : s0.reg 13 = addr a.out) :
    Runs e m a u s0 (trace e a) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨u4,f0,H4⟩ := setReg (s := s0) H0 (by decide) (by unfold lengthOf;rw [hg];decide) (high 14 (valRef (shape a)))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode0 _ hg _ H0.board) (retireHigh _ _ _ _ H0.agree H0.board) rfl
    14 (addr (((valRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 14 (addr (((valRef (shape a)+2048)/4096)*4096))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 14 14 296)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode4 _ hg _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    14 (addr (valRef (shape a))) (by decide) (by
      change cpuPut _ 14 (s4.reg 14 + addr 296) = _
      rw [show s4.reg 14 = addr (((valRef (shape a)+2048)/4096)*4096) from rfl,
        show addr (((valRef (shape a)+2048)/4096)*4096) + addr 296 = addr (valRef (shape a)) by cases shape a <;> decide])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 14 (addr (valRef (shape a)))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 10 14 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode8 _ hg _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    14 (addr (headAt a)) (by decide) (by
      change cpuPut _ 14 (s8.reg 10 + s8.reg 14) = _
      rw [show s8.reg 10 = addr a.state from x10,show s8.reg 14 = addr (valRef (shape a)) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 14 (addr (headAt a))
  obtain ⟨u16,f12,H16⟩ := read (s := s12) ha H12 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 15 (by decide) 0 (by change s12.reg 14 + addr 0 = _;rw [show s12.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode12 _ hg _ H12.board)
  have val12 : u64At s12.mem (headAt a+0) = a.vals := by change u64At s0.mem _ = _;rw [mem];exact he.valsEq
  rw [val12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 15 (addr (a.vals))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 15 10 15 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode16 _ hg _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    15 (addr (cursor a 0)) (by decide) (by
      change cpuPut _ 15 (s16.reg 10 + s16.reg 15) = _
      rw [show s16.reg 10 = addr a.state from x10,show s16.reg 15 = addr a.vals from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 15 (addr (cursor a 0))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a+16) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 16 (by decide) 16 (by change s20.reg 14 + addr 16 = _;rw [show s20.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode20 _ hg _ H20.board)
  have val20 : u64At s20.mem (headAt a+16+0) = a.bals := by change u64At s0.mem _ = _;rw [mem];exact he.balsEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 16 (addr (a.bals))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 10 16 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode24 _ hg _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    16 (addr (funds a 0)) (by decide) (by
      change cpuPut _ 16 (s24.reg 10 + s24.reg 16) = _
      rw [show s24.reg 10 = addr a.state from x10,show s24.reg 16 = addr a.bals from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 16 (addr (funds a 0))
  obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a+8) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 17 (by decide) 8 (by change s28.reg 14 + addr 8 = _;rw [show s28.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode28 _ hg _ H28.board)
  have val28 : u64At s28.mem (headAt a+8+0) = a.count := by change u64At s0.mem _ = _;rw [mem];exact he.countEq
  rw [val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 17 (addr (a.count))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;rw [hg];decide) (high 5 250000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode32 _ hg _ H32.board) (retireHigh _ _ _ _ H32.agree H32.board) rfl
    5 (addr 249999360) (by decide) (rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr 249999360)
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 5 5 (lower 250000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode36 _ hg _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    5 (addr 250000000) (by decide) (by
      change cpuPut _ 5 (s36.reg 5 + (lower 250000000).signExtend 64) = _
      rw [show s36.reg 5 = addr 249999360 from rfl,
        show addr 249999360 + (lower 250000000).signExtend 64 = addr 250000000 by decide])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 5 (addr 250000000)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;rw [hg];decide) (high 6 1250000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode40 _ hg _ H40.board) (retireHigh _ _ _ _ H40.agree H40.board) rfl
    6 (addr 1250000896) (by decide) (rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 6 (addr 1250000896)
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 6 6 (lower 1250000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode44 _ hg _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    6 (addr 1250000000) (by decide) (by
      change cpuPut _ 6 (s44.reg 6 + (lower 1250000000).signExtend 64) = _
      rw [show s44.reg 6 = addr 1250000896 from rfl,
        show addr 1250000896 + (lower 1250000000).signExtend 64 = addr 1250000000 by decide])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 6 (addr 1250000000)
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 15 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode48 _ hg _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    7 (addr (cursor a 0)) (by decide) (by
      change cpuPut _ 7 (s48.reg 15 + 0) = _
      rw [show s48.reg 15 = addr (cursor a 0) from rfl];exact congrArg (cpuPut (cpuAdvance s48 4) 7) (BitVec.add_zero _))
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 7 (addr (cursor a 0))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 28 16 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode52 _ hg _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    28 (addr (funds a 0)) (by decide) (by
      change cpuPut _ 28 (s52.reg 16 + 0) = _
      rw [show s52.reg 16 = addr (funds a 0) from rfl];exact congrArg (cpuPut (cpuAdvance s52 4) 28) (BitVec.add_zero _))
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 28 (addr (funds a 0))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 17 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode56 _ hg _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    29 (addr (a.count)) (by decide) (by
      change cpuPut _ 29 (s56.reg 17 + 0) = _
      rw [show s56.reg 17 = addr (a.count) from rfl];exact congrArg (cpuPut (cpuAdvance s56 4) 29) (BitVec.add_zero _))
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 29 (addr (a.count))
  have rest := checkLoop ha he hg a.count 0 (by omega) s60 H60
    (by constructor <;> simp (config := {decide := true}) only [s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,mem,putOther,putSelf,x13]) (by intro i hi;omega)
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (rest)))))))))))))))
end PreFork
namespace PostFork

def stop (e : Env) (a : Args) := quiet e 224 :: writeLog e 228 (a.out) :: quiet e 232 :: quiet e 236 :: []
def success (e : Env) (a : Args) := writeLog e 212 (a.out) :: quiet e 216 :: quiet e 220 :: []
def writeBack (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 184 ::
  if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 188 :: writeLog e 192 (cell a i) :: tail
  else writeLog e 192 (cell a i) :: tail
def changeLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 148 :: quiet e 152 :: quiet e 156 :: readLog e 160 (cursor a i+48) :: quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 ::
  if a.cred i = 2 then quiet e 180 :: writeBack e a i tail else writeBack e a i tail
def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 120 :: success e a
  | n+1 =>
    let tail := quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n
    quiet e 120 :: readLog e 124 (funds a i) :: readLog e 128 (cell a i) :: quiet e 132 :: quiet e 136 ::
      if 250000000 + a.bal i < a.eff i then changeLog e a i tail
      else quiet e 140 :: quiet e 144 ::
        if 1250000000 + a.eff i < a.bal i then changeLog e a i tail else tail
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 60 :: quiet e 108 :: quiet e 112 :: quiet e 116 :: payLog e a 0 a.count
  | n+1 =>
    let tail := quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n
    quiet e 60 :: readLog e 64 (funds a i) :: readLog e 68 (cell a i) :: quiet e 72 :: quiet e 76 ::
      if 250000000 + a.bal i < 2^64 then
        quiet e 80 :: if 250000000 + a.bal i < a.eff i then tail
          else quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then tail else stop e a
      else stop e a
def trace (e : Env) (a : Args) := quiet e 0 :: quiet e 4 :: quiet e 8 :: readLog e 12 (headAt a) :: quiet e 16 :: readLog e 20 (headAt a+16) :: quiet e 24 :: readLog e 28 (headAt a+8) :: quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: checkLog e a 0 a.count

private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  paid : Applied m a i s.mem
  x5 : s.reg 5 = addr (250000000)
  x6 : s.reg 6 = addr (1250000000)
  x7 : s.reg 7 = addr (1000000000)
  x13 : s.reg 13 = addr (a.out)
  x15 : s.reg 15 = addr (cursor a i)
  x16 : s.reg 16 = addr (funds a i)
  x17 : s.reg 17 = addr (n)
  x28 : s.reg 28 = addr (32000000000)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : CPU) : Prop where
  mem : s.mem = m
  x5 : s.reg 5 = addr (250000000)
  x6 : s.reg 6 = addr (1250000000)
  x7 : s.reg 7 = addr (cursor a i)
  x13 : s.reg 13 = addr (a.out)
  x15 : s.reg 15 = addr (cursor a 0)
  x16 : s.reg 16 = addr (funds a 0)
  x17 : s.reg 17 = addr (a.count)
  x28 : s.reg 28 = addr (funds a i)
  x29 : s.reg 29 = addr (n)

private theorem endsuccess (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (s212 : CPU) (H212 : Ready e (shape a) 212 u s212) (dst : s212.reg 13 = addr a.out) (ok : allValid a) (h : Applied m a a.count s212.mem) :
    Runs e m a u s212 (success e a) := by
  obtain ⟨u216,f212,H216,wr⟩ := write (s := s212) ha H212 (by decide) (by unfold lengthOf;rw [hg];decide)
    0 13 0 a.out 0
    (by change s212.reg 13 + addr 0 = _;rw [show s212.reg 13 = addr a.out from dst,← BitVec.ofNat_add,Nat.add_zero]) rfl
    he.outFit he.outAligned ha.2.2.2 (by decide) (fun _ w => .inl w) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode212 _ hg _ H212.board)
  let s216 := {cpuAdvance s212 4 with mem := store64Mem s212.mem (addr a.out) (addr 0)}
  have ok : Post m a 0 s216.mem := h.finish he ok wr
  have rest := finish ha H216 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode216 _ hg _ H216.board) (decode220 _ hg)
  exact f212.pre (rest)

private theorem endstop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (s224 : CPU) (H224 : Ready e (shape a) 224 u s224) (dst : s224.reg 13 = addr a.out) (no : ¬allValid a) (mem : s224.mem = m) :
    Runs e m a u s224 (stop e a) := by
  obtain ⟨u228,f224,H228⟩ := setReg (s := s224) H224 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 11 0 4)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode224 _ hg _ H224.board) (retireAddi _ _ H224.agree H224.board _ _ _) rfl
    11 (addr 4) (by decide) (rfl)
    (ev := quiet e 224) (Event.mk.injEq .. |>.mpr ⟨H224.pc,H224.sp,rfl,rfl⟩)
  let s228 := cpuPut (cpuAdvance s224 4) 11 (addr 4)
  obtain ⟨u232,f228,H232,wr⟩ := write (s := s228) ha H228 (by decide) (by unfold lengthOf;rw [hg];decide)
    11 13 0 a.out 4
    (by change s228.reg 13 + addr 0 = _;rw [show s228.reg 13 = addr a.out from dst,← BitVec.ofNat_add,Nat.add_zero]) rfl
    he.outFit he.outAligned ha.2.2.2 (by decide) (fun _ w => .inl w) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode228 _ hg _ H228.board)
  let s232 := {cpuAdvance s228 4 with mem := store64Mem s228.mem (addr a.out) (addr 4)}
  have h : s228.mem = m := mem
  rw [h] at wr
  unfold allValid validThrough at no
  obtain ⟨i,bad⟩ := Classical.not_forall.mp no
  have hi : i < a.count := Classical.byContradiction (fun n => bad (fun h => False.elim (n h)))
  have ok : Post m a 0 s232.mem := by
    change Post m a 0 (store64Mem s228.mem (addr a.out) (addr 4))
    rw [h]
    exact finishError hi (fun hs => bad (fun _ => hs)) wr
  have rest := finish ha H232 (status := 0) (by decide) (ok) (by decide) (by unfold lengthOf;rw [hg];decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (imm := 0) rfl (decode232 _ hg _ H232.board) (decode236 _ hg)
  exact f224.pre (f228.pre (rest))

private theorem advanceCheck (_ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s92 : CPU) (H92 : Ready e (shape a) 92 u s92) (l : Checking m a i (n+1) s92)
    (ok : safe (a.bal i) (a.eff i)) (past : validThrough a i) (cont : validThrough a (i+1) → ∀ u s, Ready e (shape a) 60 u s → Checking m a (i+1) n s → Runs e m a u s (checkLog e a (i+1) n)) :
    Runs e m a u s92 ((quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 7 128)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode92 _ hg _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    7 (addr (cursor a (i+1))) (by decide) (by
      have cur : s92.reg 7 = addr (cursor a i) := l.x7
      change cpuPut _ 7 (s92.reg 7 + addr 128) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+128 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (addr (cursor a (i+1)))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 28 28 8)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode96 _ hg _ H96.board) (retireAddi _ _ H96.agree H96.board _ _ _) rfl
    28 (addr (funds a (i+1))) (by decide) (by
      have cur : s96.reg 28 = addr (funds a i) := l.x28
      change cpuPut _ 28 (s96.reg 28 + addr 8) = _
      rw [cur,← BitVec.ofNat_add,show funds a i+8 = funds a (i+1) by unfold funds;omega])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 28 (addr (funds a (i+1)))
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 29 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode100 _ hg _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    29 (addr n) (by decide) (by
      have rem : s100.reg 29 = addr (n+1) := l.x29
      change cpuPut _ 29 (s100.reg 29 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 29 (addr n)
  have taken : s104.pc + ((-44) : BitVec 13).signExtend 64 = pcAt e 60 := by
    rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s104 (br 0 0 (-44) .BGEU) = {s104 with pc := pcAt e 60} := by
    have eq : ((s104.reg 0).toNat ≤ (s104.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s104.reg 0).toNat ≤ (s104.reg 0).toNat) then {s104 with pc := s104.pc + ((-44) : BitVec 13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u108,f104,H108⟩ := branch (s := s104) H104 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-44) .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode104 _ hg _ H104.board)
    (retireBgeu _ s104 H104.agree H104.board 0 0 (-44) (by decide) (H104.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e 60 = pc104 at f104 H108
  let s108 := {s104 with pc := pc104}
  change Ready e (shape a) 60 u108 s108 at H108
  have rest := cont (checkedNext past ok) _ s108 H108 ⟨l.mem,l.x5,l.x6,rfl,l.x13,l.x15,l.x16,l.x17,rfl,rfl⟩
  exact f92.pre (f96.pre (f100.pre (f104.pre (rest))))

private theorem advance (hg : (shape a).late = true) {i n : Nat}
    (s196 : CPU) (H196 : Ready e (shape a) 196 u s196)
    (paid : Applied m a (i+1) s196.mem)
    (x5 : s196.reg 5 = addr (250000000))
    (x6 : s196.reg 6 = addr (1250000000))
    (x7 : s196.reg 7 = addr (1000000000))
    (x13 : s196.reg 13 = addr (a.out))
    (x15 : s196.reg 15 = addr (cursor a i))
    (x16 : s196.reg 16 = addr (funds a i))
    (x17 : s196.reg 17 = addr (n+1))
    (x28 : s196.reg 28 = addr (32000000000))
    (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) : Runs e m a u s196 (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) := by
  obtain ⟨u200,f196,H200⟩ := setReg (s := s196) H196 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 15 15 128)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode196 _ hg _ H196.board) (retireAddi _ _ H196.agree H196.board _ _ _) rfl
    15 (addr (cursor a (i+1))) (by decide) (by
      have cur : s196.reg 15 = addr (cursor a i) := x15
      change cpuPut _ 15 (s196.reg 15 + addr 128) = _
      rw [cur,← BitVec.ofNat_add,show cursor a i+128 = cursor a (i+1) by unfold cursor;omega])
    (ev := quiet e 196) (Event.mk.injEq .. |>.mpr ⟨H196.pc,H196.sp,rfl,rfl⟩)
  let s200 := cpuPut (cpuAdvance s196 4) 15 (addr (cursor a (i+1)))
  obtain ⟨u204,f200,H204⟩ := setReg (s := s200) H200 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 16 16 8)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode200 _ hg _ H200.board) (retireAddi _ _ H200.agree H200.board _ _ _) rfl
    16 (addr (funds a (i+1))) (by decide) (by
      have cur : s200.reg 16 = addr (funds a i) := x16
      change cpuPut _ 16 (s200.reg 16 + addr 8) = _
      rw [cur,← BitVec.ofNat_add,show funds a i+8 = funds a (i+1) by unfold funds;omega])
    (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
  let s204 := cpuPut (cpuAdvance s200 4) 16 (addr (funds a (i+1)))
  obtain ⟨u208,f204,H208⟩ := setReg (s := s204) H204 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 17 17 (-1))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode204 _ hg _ H204.board) (retireAddi _ _ H204.agree H204.board _ _ _) rfl
    17 (addr n) (by decide) (by
      have rem : s204.reg 17 = addr (n+1) := x17
      change cpuPut _ 17 (s204.reg 17 + (-1)) = _
      rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 204) (Event.mk.injEq .. |>.mpr ⟨H204.pc,H204.sp,rfl,rfl⟩)
  let s208 := cpuPut (cpuAdvance s204 4) 17 (addr n)
  have taken : s208.pc + ((-88) : BitVec 13).signExtend 64 = pcAt e 120 := by
    rw [show s208.pc = pcAt e 208 from H208.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s208 (br 0 0 (-88) .BGEU) = {s208 with pc := pcAt e 120} := by
    have eq : ((s208.reg 0).toNat ≤ (s208.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s208.reg 0).toNat ≤ (s208.reg 0).toNat) then {s208 with pc := s208.pc + ((-88) : BitVec 13).signExtend 64} else cpuAdvance s208 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u212,f208,H212⟩ := branch (s := s208) H208 (by decide) (by unfold lengthOf;rw [hg];decide) (br 0 0 (-88) .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode208 _ hg _ H208.board)
    (retireBgeu _ s208 H208.agree H208.board 0 0 (-88) (by decide) (H208.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e 120 = pc208 at f208 H212
  let s212 := {s208 with pc := pc208}
  change Ready e (shape a) 120 u212 s212 at H212
  have rest := cont _ s212 H212 ⟨paid,x5,x6,x7,x13,rfl,rfl,rfl,x28⟩
  exact f196.pre (f200.pre (f204.pre (f208.pre (rest))))

private theorem publishValue (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s192 : CPU) (H192 : Ready e (shape a) 192 u s192) (l : Paying m a i (n+1) s192)
    (val : s192.reg 14 = addr (target a i)) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s192 (writeLog e 192 (cell a i) :: (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have bound : target a i < 2^64 := by
    unfold target adjust cap;split
    · split <;> omega
    · omega
  have loc : cell a i % 8 = 0 := by
    have := he.stateAligned
    have := he.valAligned
    unfold cell cursor;omega
  obtain ⟨u196,f192,H196,wr⟩ := write (s := s192) ha H192 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 15 80 (cell a i) (target a i)
    (by change s192.reg 15 + addr 80 = _;rw [l.x15,← BitVec.ofNat_add];rfl) val
    (by unfold Fits cell;omega) loc (stateRAM ha (by unfold cell;omega) (by unfold cell;omega)) bound
    (fun _ h => .inr ⟨i,hi,h⟩) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode192 _ hg _ H192.board)
  let s196 := {cpuAdvance s192 4 with mem := store64Mem s192.mem (addr (cell a i)) (addr (target a i))}
  have rest := advance hg s196 H196 (l.paid.step he hi wr)
    l.x5 l.x6 l.x7 l.x13 l.x15 l.x16 l.x17 l.x28 cont
  exact f192.pre (rest)

private theorem clamp (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s184 : CPU) (H184 : Ready e (shape a) 184 u s184) (l : Paying m a i (n+1) s184)
    (outside : leaves (a.bal i) (a.eff i)) (value : s184.reg 14 = addr (a.bal i - a.bal i % 1000000000))
    (lim : s184.reg 12 = addr (cap a i)) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s184 (writeBack e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have maxlt : cap a i < 2^64 := by unfold cap;split <;> decide
  have taken : s184.pc + (8 : BitVec 13).signExtend 64 = pcAt e 192 := by
    rw [show s184.pc = pcAt e 184 from H184.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s184 (br 12 14 8 .BGEU) = {s184 with pc := pcAt e (if cap a i < a.bal i - a.bal i % 1000000000 then 188 else 192)} := by
    have eq : ((s184.reg 14).toNat ≤ (s184.reg 12).toNat) ↔ ¬cap a i < a.bal i - a.bal i % 1000000000 := by
      rw [lim,value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt maxlt,
        Nat.mod_eq_of_lt (by omega : a.bal i - a.bal i % 1000000000 < 2^64),Nat.not_lt]
    change (if decide ((s184.reg 14).toNat ≤ (s184.reg 12).toNat) then {s184 with pc := s184.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s184 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s184 with pc := p}) (advanceAt (s := s184) H184.pc 4)
    · rfl
  obtain ⟨u188,f184,H188⟩ := branch (s := s184) H184 (by decide) (by unfold lengthOf;rw [hg];decide) (br 12 14 8 .BGEU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode184 _ hg _ H184.board)
    (retireBgeu _ s184 H184.agree H184.board 12 14 8 (by decide) (H184.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if cap a i < a.bal i - a.bal i % 1000000000 then 188 else 192) = pc184 at f184 H188
  let s188 := {s184 with pc := pc184}
  change Ready e (shape a) (if cap a i < a.bal i - a.bal i % 1000000000 then 188 else 192) u188 s188 at H188
  have rest : Runs e m a u188 s188
      (if cap a i < a.bal i - a.bal i % 1000000000 then quiet e 188 :: writeLog e 192 (cell a i) :: (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else writeLog e 192 (cell a i) :: (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
    split
    · next lt =>
      rw [ite_eq_left lt] at H188
      obtain ⟨u192,f188,H192⟩ := setReg (s := s188) H188 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 14 12 0)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode188 _ hg _ H188.board) (retireAddi _ _ H188.agree H188.board _ _ _) rfl
        14 (addr (cap a i)) (by decide) (by change cpuPut _ 14 (s188.reg 12 + 0#64) = _;rw [show s188.reg 12 = addr (cap a i) from lim,BitVec.add_zero])
        (ev := quiet e 188) (Event.mk.injEq .. |>.mpr ⟨H188.pc,H188.sp,rfl,rfl⟩)
      let s192 := cpuPut (cpuAdvance s188 4) 14 (addr (cap a i))
      exact f188.pre (publishValue ha he hg count _ H192 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ (by rw [rounded outside,Nat.min_eq_right (by omega)];rfl) cont)
    · next lt =>
      rw [ite_eq_right lt] at H188
      exact publishValue ha he hg count _ H188 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩
        (by rw [rounded outside,Nat.min_eq_left (by omega)];exact value) cont
  exact f184.pre (rest)

private theorem adjustRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s148 : CPU) (H148 : Ready e (shape a) 148 u s148) (l : Paying m a i (n+1) s148)
    (value : s148.reg 11 = addr (a.bal i)) (outside : leaves (a.bal i) (a.eff i))
    (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s148 (changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u152,f148,H152⟩ := setReg (s := s148) H148 (by decide) (by unfold lengthOf;rw [hg];decide) (remInst)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode148 _ hg _ H148.board) (retireRem _ _ H148.agree H148.board (by rw [l.x7];decide)) rfl
    14 (addr (a.bal i % 1000000000)) (by decide) (by
      change cpuPut _ 14 (addr ((s148.reg 11).toNat % (s148.reg 7).toNat)) = _
      rw [value,l.x7,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr.2.2.2.2.1]
      rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 14 (addr (a.bal i % 1000000000))
  obtain ⟨u156,f152,H156⟩ := setReg (s := s152) H152 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 14 .SUB)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode152 _ hg _ H152.board) (retireSub _ _ H152.agree H152.board _ _ _) rfl
    14 (addr (a.bal i - a.bal i % 1000000000)) (by decide) (by
      change cpuPut _ 14 (s152.reg 11 - s152.reg 14) = _
      have eq : a.bal i = (a.bal i - a.bal i % 1000000000) + a.bal i % 1000000000 :=
        (Nat.sub_add_cancel (Nat.mod_le _ _)).symm
      rw [show s152.reg 11 = addr (a.bal i) from value,show s152.reg 14 = addr (a.bal i % 1000000000) from rfl]
      apply congrArg
      conv => lhs;lhs;rw [eq]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel])
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 14 (addr (a.bal i - a.bal i % 1000000000))
  obtain ⟨u160,f156,H160⟩ := setReg (s := s156) H156 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 12 28 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode156 _ hg _ H156.board) (retireAddi _ _ H156.agree H156.board _ _ _) rfl
    12 (addr 32000000000) (by decide) (by change cpuPut _ 12 (s156.reg 28 + 0#64) = _;rw [show s156.reg 28 = addr 32000000000 from l.x28,BitVec.add_zero])
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H156.pc,H156.sp,rfl,rfl⟩)
  let s160 := cpuPut (cpuAdvance s156 4) 12 (addr 32000000000)
  obtain ⟨u164,f160,H164⟩ := read (s := s160) ha H160 (by decide) (by unfold lengthOf;rw [hg];decide)
    15 (cursor a i+48) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold cursor;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 11 (by decide) 48 (by change s160.reg 15 + addr 48 = _;rw [show s160.reg 15 = addr (cursor a i) from l.x15,← BitVec.ofNat_add])
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode160 _ hg _ H160.board)
  have val160 : u64At s160.mem (cursor a i+48+0) = u64At m (cursor a i+48) := by exact (l.paid.reads he hi).2.2
  rw [val160] at f160 H164
  let s164 := cpuPut (cpuAdvance s160 4) 11 (addr (u64At m (cursor a i+48)))
  obtain ⟨u168,f164,H168⟩ := setReg (s := s164) H164 (by decide) (by unfold lengthOf;rw [hg];decide) (shift 11 11 56 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode164 _ hg _ H164.board) (retireSll _ _ H164.agree H164.board _ _ _) rfl
    11 (addr (u64At m (cursor a i+48)) <<< 56) (by decide) (rfl)
    (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  let s168 := cpuPut (cpuAdvance s164 4) 11 (addr (u64At m (cursor a i+48)) <<< 56)
  obtain ⟨u172,f168,H172⟩ := setReg (s := s168) H168 (by decide) (by unfold lengthOf;rw [hg];decide) (shift 11 11 56 .SRLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode168 _ hg _ H168.board) (retireSrl _ _ H168.agree H168.board _ _ _) rfl
    11 (addr (a.cred i)) (by decide) (by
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
      change cpuPut _ 11 ((addr (u64At m (cursor a i+48)) <<< 56) >>> 56) = _
      rw [mask,he.credential i hi])
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s168 4) 11 (addr (a.cred i))
  obtain ⟨u176,f172,H176⟩ := setReg (s := s172) H172 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 0 2)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode172 _ hg _ H172.board) (retireAddi _ _ H172.agree H172.board _ _ _) rfl
    29 (addr 2) (by decide) (rfl)
    (ev := quiet e 172) (Event.mk.injEq .. |>.mpr ⟨H172.pc,H172.sp,rfl,rfl⟩)
  let s176 := cpuPut (cpuAdvance s172 4) 29 (addr 2)
  have taken : s176.pc + (8 : BitVec 13).signExtend 64 = pcAt e 184 := by
    rw [show s176.pc = pcAt e 176 from H176.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s176 (br 11 29 8 .BNE) = {s176 with pc := pcAt e (if a.cred i = 2 then 180 else 184)} := by
    have eq : (s176.reg 11 ≠ s176.reg 29) ↔ ¬a.cred i = 2 := by
      have cred : a.cred i < 256 := by rw [← he.credential i hi];exact (byteAt m _).toBitVec.isLt
      have v : s176.reg 11 = addr (a.cred i) := rfl
      rw [v,show s176.reg 29 = addr 2 from rfl]
      exact not_congr (natEq _ _ (by omega) (by decide))
    change (if decide (s176.reg 11 ≠ s176.reg 29) then {s176 with pc := s176.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s176 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s176 with pc := p}) (advanceAt (s := s176) H176.pc 4)
    · rfl
  obtain ⟨u180,f176,H180⟩ := branch (s := s176) H176 (by decide) (by unfold lengthOf;rw [hg];decide) (br 11 29 8 .BNE)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode176 _ hg _ H176.board)
    (retireBne _ s176 H176.agree H176.board 11 29 8 (by decide) (H176.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
  generalize pcAt e (if a.cred i = 2 then 180 else 184) = pc176 at f176 H180
  let s180 := {s176 with pc := pc176}
  change Ready e (shape a) (if a.cred i = 2 then 180 else 184) u180 s180 at H180
  have rest : Runs e m a u180 s180
      (if a.cred i = 2 then quiet e 180 :: writeBack e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else writeBack e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
    split
    · next yes =>
      rw [ite_eq_left yes] at H180
      obtain ⟨u184,f180,H184⟩ := setReg (s := s180) H180 (by decide) (by unfold lengthOf;rw [hg];decide) (shift 12 7 11 .SLLI)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode180 _ hg _ H180.board) (retireSll _ _ H180.agree H180.board _ _ _) rfl
        12 (addr 2048000000000) (by decide) (by change cpuPut _ 12 (s180.reg 7 <<< 11) = _;rw [show s180.reg 7 = addr 1000000000 from l.x7,show addr 1000000000 <<< (11 : Nat) = addr 2048000000000 by decide])
        (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
      let s184 := cpuPut (cpuAdvance s180 4) 12 (addr 2048000000000)
      have cl : cap a i = 2048000000000 := ite_eq_left ⟨hg,yes⟩
      exact f180.pre (clamp ha he hg count _ H184 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ outside rfl (by rw [cl];rfl) cont)
    · next no =>
      rw [ite_eq_right no] at H180
      have cl : cap a i = 32000000000 := ite_eq_right (fun h => no h.2)
      exact clamp ha he hg count _ H180 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ outside rfl (by rw [cl];rfl) cont
  exact f148.pre (f152.pre (f156.pre (f160.pre (f164.pre (f168.pre (f172.pre (f176.pre (rest))))))))
set_option maxRecDepth 1500
set_option maxHeartbeats 370000

private theorem applyRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s124 : CPU) (H124 : Ready e (shape a) 124 u s124) (l : Paying m a i (n+1) s124)
    (ok : allValid a) (cont : ∀ u s, Ready e (shape a) 120 u s → Paying m a (i+1) n s → Runs e m a u s (payLog e a (i+1) n)) :
    Runs e m a u s124 (readLog e 124 (funds a i) :: readLog e 128 (cell a i) :: quiet e 132 :: quiet e 136 :: (if 250000000 + a.bal i < a.eff i then changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else (quiet e 140 :: quiet e 144 :: if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)))) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  have sums := ok i hi
  unfold safe at sums
  obtain ⟨u128,f124,H128⟩ := read (s := s124) ha H124 (by decide) (by unfold lengthOf;rw [hg];decide)
    16 (funds a i) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold funds;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 11 (by decide) 0 (by change s124.reg 16 + addr 0 = _;rw [show s124.reg 16 = addr (funds a i) from l.x16,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode124 _ hg _ H124.board)
  have val124 : u64At s124.mem (funds a i+0) = a.bal i := by exact (l.paid.reads he hi).1
  rw [val124] at f124 H128
  let s128 := cpuPut (cpuAdvance s124 4) 11 (addr (a.bal i))
  obtain ⟨u132,f128,H132⟩ := read (s := s128) ha H128 (by decide) (by unfold lengthOf;rw [hg];decide)
    15 (cell a i) 8 0 (by unfold Fits;unfold cell;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold cell cursor;omega) (stateRAM ha (by unfold cell;omega) (by unfold cell;omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;unfold cell at hq;omega)) 12 (by decide) 80 (by change s128.reg 15 + addr 80 = _;rw [show s128.reg 15 = addr (cursor a i) from l.x15,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode128 _ hg _ H128.board)
  have val128 : u64At s128.mem (cell a i+0) = a.eff i := by exact (l.paid.reads he hi).2.1
  rw [val128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 12 (addr (a.eff i))
  obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode132 _ hg _ H132.board) (retireAdd _ _ H132.agree H132.board _ _ _) rfl
    14 (addr (250000000 + a.bal i)) (by decide) (by
      change cpuPut _ 14 (s132.reg 11 + s132.reg 5) = _
      rw [show s132.reg 11 = addr (a.bal i) from rfl,
        show s132.reg 5 = addr 250000000 from l.x5,← BitVec.ofNat_add,Nat.add_comm])
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 14 (addr (250000000 + a.bal i))
  have taken : s136.pc + (12 : BitVec 13).signExtend 64 = pcAt e 148 := by
    rw [show s136.pc = pcAt e 136 from H136.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s136 (br 14 12 12 .BLTU) = {s136 with pc := pcAt e (if 250000000 + a.bal i < a.eff i then 148 else 140)} := by
    have eq : ((s136.reg 14).toNat < (s136.reg 12).toNat) ↔ 250000000 + a.bal i < a.eff i := by
      rw [show s136.reg 14 = addr (250000000 + a.bal i) from rfl,show s136.reg 12 = addr (a.eff i) from rfl]
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 250000000 + a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : a.eff i < 2^64)]
    change (if decide ((s136.reg 14).toNat < (s136.reg 12).toNat) then {s136 with pc := s136.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s136 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s136 with pc := p}) (advanceAt (s := s136) H136.pc 4)
  obtain ⟨u140,f136,H140⟩ := branch (s := s136) H136 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 12 .BLTU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode136 _ hg _ H136.board)
    (retireBltu _ s136 H136.agree H136.board 14 12 12 (by
      change Sail.BitVec.access (s136.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H136.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if 250000000 + a.bal i < a.eff i then 148 else 140) = pc136 at f136 H140
  let s140 := {s136 with pc := pc136}
  change Ready e (shape a) (if 250000000 + a.bal i < a.eff i then 148 else 140) u140 s140 at H140
  have rest : Runs e m a u140 s140 (if 250000000 + a.bal i < a.eff i then changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else (quiet e 140 :: quiet e 144 :: if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n))) := by
    refine choosePath H140 ?_ ?_
    · intro down H140
      exact adjustRow ha he hg count _ H140 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ rfl (Or.inl (by omega)) cont
    · intro down H140
      obtain ⟨u144,f140,H144⟩ := setReg (s := s140) H140 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 12 6 .ADD)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode140 _ hg _ H140.board) (retireAdd _ _ H140.agree H140.board _ _ _) rfl
        14 (addr (1250000000 + a.eff i)) (by decide) (by
          change cpuPut _ 14 (s140.reg 12 + s140.reg 6) = _
          rw [show s140.reg 12 = addr (a.eff i) from rfl,
            show s140.reg 6 = addr 1250000000 from l.x6,← BitVec.ofNat_add,Nat.add_comm])
        (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
      let s144 := cpuPut (cpuAdvance s140 4) 14 (addr (1250000000 + a.eff i))
      have taken : s144.pc + (52 : BitVec 13).signExtend 64 = pcAt e 196 := by
        rw [show s144.pc = pcAt e 144 from H144.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s144 (br 14 11 52 .BGEU) = {s144 with pc := pcAt e (if 1250000000 + a.eff i < a.bal i then 148 else 196)} := by
        have eq : ((s144.reg 11).toNat ≤ (s144.reg 14).toNat) ↔ ¬1250000000 + a.eff i < a.bal i := by
          rw [show s144.reg 14 = addr (1250000000 + a.eff i) from rfl,show s144.reg 11 = addr (a.bal i) from rfl]
          rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : 1250000000 + a.eff i < 2^64),Nat.not_lt]
        change (if decide ((s144.reg 11).toNat ≤ (s144.reg 14).toNat) then {s144 with pc := s144.pc + (52 : BitVec 13).signExtend 64} else cpuAdvance s144 4) = _
        simp only [decide_eq_true_eq,eq,taken,ite_not]
        split
        · exact congrArg (fun p => {s144 with pc := p}) (advanceAt (s := s144) H144.pc 4)
        · rfl
      obtain ⟨u148,f144,H148⟩ := branch (s := s144) H144 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 11 52 .BGEU)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode144 _ hg _ H144.board)
        (retireBgeu _ s144 H144.agree H144.board 14 11 52 (by decide) (H144.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
      generalize pcAt e (if 1250000000 + a.eff i < a.bal i then 148 else 196) = pc144 at f144 H148
      let s148 := {s144 with pc := pc144}
      change Ready e (shape a) (if 1250000000 + a.eff i < a.bal i then 148 else 196) u148 s148 at H148
      have rest : Runs e m a u148 s148
          (if 1250000000 + a.eff i < a.bal i then changeLog e a i (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n) else (quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: payLog e a (i+1) n)) := by
        refine choosePath H148 ?_ ?_
        · intro up H148
          exact adjustRow ha he hg count _ H148 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ rfl (Or.inr (by omega)) cont
        · intro up H148
          exact advance hg s148 H148 (l.paid.stay he hi (fun h => h.elim (by omega) (by omega)))
            l.x5 l.x6 l.x7 l.x13 l.x15 l.x16 l.x17 l.x28 cont
      exact f140.pre (f144.pre (rest))
  exact f124.pre (f128.pre (f132.pre (f136.pre (rest))))

private theorem checkRow (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s64 : CPU) (H64 : Ready e (shape a) 64 u s64) (l : Checking m a i (n+1) s64)
    (past : validThrough a i) (cont : validThrough a (i+1) → ∀ u s, Ready e (shape a) 60 u s → Checking m a (i+1) n s → Runs e m a u s (checkLog e a (i+1) n)) :
    Runs e m a u s64 (readLog e 64 (funds a i) :: readLog e 68 (cell a i) :: quiet e 72 :: quiet e 76 :: (if 250000000 + a.bal i < 2^64 then quiet e 80 :: (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) else stop e a)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := he.row hi
  obtain ⟨u68,f64,H68⟩ := read (s := s64) ha H64 (by decide) (by unfold lengthOf;rw [hg];decide)
    28 (funds a i) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold funds;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 11 (by decide) 0 (by change s64.reg 28 + addr 0 = _;rw [show s64.reg 28 = addr (funds a i) from l.x28,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode64 _ hg _ H64.board)
  have val64 : u64At s64.mem (funds a i+0) = a.bal i := by change u64At s64.mem _ = _;rw [l.mem];exact he.balance i hi
  rw [val64] at f64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 11 (addr (a.bal i))
  obtain ⟨u72,f68,H72⟩ := read (s := s68) ha H68 (by decide) (by unfold lengthOf;rw [hg];decide)
    7 (cell a i) 8 0 (by unfold Fits;unfold cell;omega) (by have := he.stateAligned;have := he.valAligned;have := he.balAligned;unfold cell cursor;omega) (stateRAM ha (by unfold cell;omega) (by unfold cell;omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;unfold cell at hq;omega)) 12 (by decide) 80 (by change s68.reg 7 + addr 80 = _;rw [show s68.reg 7 = addr (cursor a i) from l.x7,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode68 _ hg _ H68.board)
  have val68 : u64At s68.mem (cell a i+0) = a.eff i := by change u64At s64.mem _ = _;rw [l.mem];exact he.effective i hi
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 12 (addr (a.eff i))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 11 5 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode72 _ hg _ H72.board) (retireAdd _ _ H72.agree H72.board _ _ _) rfl
    14 (addr (250000000 + a.bal i)) (by decide) (by
      change cpuPut _ 14 (s72.reg 11 + s72.reg 5) = _
      rw [show s72.reg 11 = addr (a.bal i) from rfl,
        show s72.reg 5 = addr 250000000 from l.x5,← BitVec.ofNat_add,Nat.add_comm])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 14 (addr (250000000 + a.bal i))
  have taken : s76.pc + (148 : BitVec 13).signExtend 64 = pcAt e 224 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s76 (br 14 11 148 .BLTU) = {s76 with pc := pcAt e (if 250000000 + a.bal i < 2^64 then 80 else 224)} := by
    have eq : ((s76.reg 14).toNat < (s76.reg 11).toNat) ↔ ¬250000000 + a.bal i < 2^64 := by
      rw [show s76.reg 14 = addr (250000000 + a.bal i) from rfl,show s76.reg 11 = addr (a.bal i) from rfl]
      rw [Nat.add_comm 250000000]
      exact overflow (a.bal i) 250000000 (by omega) (by decide) (by decide)
    change (if decide ((s76.reg 14).toNat < (s76.reg 11).toNat) then {s76 with pc := s76.pc + (148 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
    · rfl
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 11 148 .BLTU)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode76 _ hg _ H76.board)
    (retireBltu _ s76 H76.agree H76.board 14 11 148 (by
      change Sail.BitVec.access (s76.pc + (148 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H76.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if 250000000 + a.bal i < 2^64 then 80 else 224) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if 250000000 + a.bal i < 2^64 then 80 else 224) u80 s80 at H80
  have rest : Runs e m a u80 s80 (if 250000000 + a.bal i < 2^64 then quiet e 80 :: (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) else stop e a) := by
    refine choosePath H80 ?_ ?_
    · intro ok H80
      have taken : s80.pc + (12 : BitVec 13).signExtend 64 = pcAt e 92 := by
        rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s80 (br 14 12 12 .BLTU) = {s80 with pc := pcAt e (if 250000000 + a.bal i < a.eff i then 92 else 84)} := by
        have eq : ((s80.reg 14).toNat < (s80.reg 12).toNat) ↔ 250000000 + a.bal i < a.eff i := by
          rw [show s80.reg 14 = addr (250000000 + a.bal i) from rfl,show s80.reg 12 = addr (a.eff i) from rfl]
          rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 250000000 + a.bal i < 2^64),Nat.mod_eq_of_lt (by omega : a.eff i < 2^64)]
        change (if decide ((s80.reg 14).toNat < (s80.reg 12).toNat) then {s80 with pc := s80.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
        simp only [decide_eq_true_eq,eq,taken]
        split
        · rfl
        · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
      obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 12 .BLTU)
        (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode80 _ hg _ H80.board)
        (retireBltu _ s80 H80.agree H80.board 14 12 12 (by
          change Sail.BitVec.access (s80.pc + (12 : BitVec 13).signExtend 64) 0 = 0#1
          rw [taken];apply access0_of_mod2
          have := H80.code.aligned
          unfold pcAt
          rw [BitVec.toNat_add,BitVec.toNat_ofNat]
          omega)) rfl _ cpu rfl
      generalize pcAt e (if 250000000 + a.bal i < a.eff i then 92 else 84) = pc80 at f80 H84
      let s84 := {s80 with pc := pc80}
      change Ready e (shape a) (if 250000000 + a.bal i < a.eff i then 92 else 84) u84 s84 at H84
      have rest : Runs e m a u84 s84 (if 250000000 + a.bal i < a.eff i then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else (quiet e 84 :: quiet e 88 :: if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a)) := by
        refine choosePath H84 ?_ ?_
        · intro down H84
          exact advanceCheck ha he hg count _ H84 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ ⟨by omega,Or.inl (by omega)⟩ past cont
        · intro down H84
          obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 12 6 .ADD)
            (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode84 _ hg _ H84.board) (retireAdd _ _ H84.agree H84.board _ _ _) rfl
            14 (addr (1250000000 + a.eff i)) (by decide) (by
              change cpuPut _ 14 (s84.reg 12 + s84.reg 6) = _
              rw [show s84.reg 12 = addr (a.eff i) from rfl,
                show s84.reg 6 = addr 1250000000 from l.x6,← BitVec.ofNat_add,Nat.add_comm])
            (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
          let s88 := cpuPut (cpuAdvance s84 4) 14 (addr (1250000000 + a.eff i))
          have taken : s88.pc + (136 : BitVec 13).signExtend 64 = pcAt e 224 := by
            rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
          have cpu : cpuStep s88 (br 14 12 136 .BLTU) = {s88 with pc := pcAt e (if 1250000000 + a.eff i < 2^64 then 92 else 224)} := by
            have eq : ((s88.reg 14).toNat < (s88.reg 12).toNat) ↔ ¬1250000000 + a.eff i < 2^64 := by
              rw [show s88.reg 14 = addr (1250000000 + a.eff i) from rfl,show s88.reg 12 = addr (a.eff i) from rfl]
              rw [Nat.add_comm 1250000000]
              exact overflow (a.eff i) 1250000000 (by omega) (by decide) (by decide)
            change (if decide ((s88.reg 14).toNat < (s88.reg 12).toNat) then {s88 with pc := s88.pc + (136 : BitVec 13).signExtend 64} else cpuAdvance s88 4) = _
            simp only [decide_eq_true_eq,eq,taken,ite_not]
            split
            · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
            · rfl
          obtain ⟨u92,f88,H92⟩ := branch (s := s88) H88 (by decide) (by unfold lengthOf;rw [hg];decide) (br 14 12 136 .BLTU)
            (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode88 _ hg _ H88.board)
            (retireBltu _ s88 H88.agree H88.board 14 12 136 (by
              change Sail.BitVec.access (s88.pc + (136 : BitVec 13).signExtend 64) 0 = 0#1
              rw [taken];apply access0_of_mod2
              have := H88.code.aligned
              unfold pcAt
              rw [BitVec.toNat_add,BitVec.toNat_ofNat]
              omega)) rfl _ cpu rfl
          generalize pcAt e (if 1250000000 + a.eff i < 2^64 then 92 else 224) = pc88 at f88 H92
          let s92 := {s88 with pc := pc88}
          change Ready e (shape a) (if 1250000000 + a.eff i < 2^64 then 92 else 224) u92 s92 at H92
          have rest : Runs e m a u92 s92 (if 1250000000 + a.eff i < 2^64 then (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: checkLog e a (i+1) n) else stop e a) := by
            refine choosePath H92 ?_ ?_
            · intro up H92
              exact advanceCheck ha he hg count _ H92 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ ⟨by omega,Or.inr (by omega)⟩ past cont
            · intro up H92
              exact endstop ha he hg _ H92 l.x13 (fun h => by have h := h i hi;unfold safe at h;omega) l.mem
          exact f84.pre (f88.pre (rest))
      exact f80.pre (rest)
    · intro no H80
      exact endstop ha he hg _ H80 l.x13 (fun h => by have h := (h i hi).1;omega) l.mem
  exact f64.pre (f68.pre (f72.pre (f76.pre (rest))))

private theorem payLoop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (n i : Nat) (count : i+n = a.count)
    (s120 : CPU) (H120 : Ready e (shape a) 120 u s120) (l : Paying m a i n s120) (ok : allValid a) :
    Runs e m a u s120 (payLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i u s120 with
  | zero =>
    have taken : s120.pc + (92 : BitVec 13).signExtend 64 = pcAt e 212 := by
      rw [show s120.pc = pcAt e 120 from H120.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s120 (br 17 0 92 .BEQ) = {s120 with pc := pcAt e (if 0 = (0 : Nat) then 212 else 124)} := by
      have eq : (s120.reg 17 = s120.reg 0) ↔ 0 = (0 : Nat) := by
        rw [l.x17];exact natEq 0 0 (by decide) (by decide)
      change (if decide (s120.reg 17 = s120.reg 0) then {s120 with pc := s120.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s120 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) H120.pc 4)
    obtain ⟨u124,f120,H124⟩ := branch (s := s120) H120 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 92 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode120 _ hg _ H120.board)
      (NodeStreamList.retireBeq _ s120 H120.agree H120.board 17 0 92 (by decide) (H120.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if 0 = (0 : Nat) then 212 else 124) = pc120 at f120 H124
    let s124 := {s120 with pc := pc120}
    change Ready e (shape a) (if 0 = (0 : Nat) then 212 else 124) u124 s124 at H124
    rw [ite_eq_left rfl] at H124
    have eq : i = a.count := by omega
    subst i
    exact f120.pre (endsuccess ha he hg _ H124 l.x13 ok l.paid)
  | succ n ih =>
    have taken : s120.pc + (92 : BitVec 13).signExtend 64 = pcAt e 212 := by
      rw [show s120.pc = pcAt e 120 from H120.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s120 (br 17 0 92 .BEQ) = {s120 with pc := pcAt e (if n+1 = 0 then 212 else 124)} := by
      have eq : (s120.reg 17 = s120.reg 0) ↔ n+1 = 0 := by
        rw [l.x17];exact natEq (n+1) 0 (by omega) (by decide)
      change (if decide (s120.reg 17 = s120.reg 0) then {s120 with pc := s120.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s120 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) H120.pc 4)
    obtain ⟨u124,f120,H124⟩ := branch (s := s120) H120 (by decide) (by unfold lengthOf;rw [hg];decide) (br 17 0 92 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode120 _ hg _ H120.board)
      (NodeStreamList.retireBeq _ s120 H120.agree H120.board 17 0 92 (by decide) (H120.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if n+1 = 0 then 212 else 124) = pc120 at f120 H124
    let s124 := {s120 with pc := pc120}
    change Ready e (shape a) (if n+1 = 0 then 212 else 124) u124 s124 at H124
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H124
    exact f120.pre (applyRow ha he hg count _ H124 ⟨l.paid,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28⟩ ok
      (fun _ t ht paid => ih (i+1) (by omega) t ht paid))

private theorem prepare (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (s108 : CPU) (H108 : Ready e (shape a) 108 u s108) (mem : s108.mem = m)
    (x5 : s108.reg 5 = addr (250000000))
    (x6 : s108.reg 6 = addr (1250000000))
    (x13 : s108.reg 13 = addr (a.out))
    (x15 : s108.reg 15 = addr (cursor a 0))
    (x16 : s108.reg 16 = addr (funds a 0))
    (x17 : s108.reg 17 = addr (a.count))
    (ok : allValid a) : Runs e m a u s108 (quiet e 108 :: quiet e 112 :: quiet e 116 :: payLog e a 0 a.count) := by
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;rw [hg];decide) (high 7 1000000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode108 _ hg _ H108.board) (retireHigh _ _ _ _ H108.agree H108.board) rfl
    7 (addr 1000001536) (by decide) (rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 7 (addr 1000001536)
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 7 (lower 1000000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode112 _ hg _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    7 (addr 1000000000) (by decide) (by
      change cpuPut _ 7 (s112.reg 7 + (lower 1000000000).signExtend 64) = _
      rw [show s112.reg 7 = addr 1000001536 from rfl,
        show addr 1000001536 + (lower 1000000000).signExtend 64 = addr 1000000000 by decide])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (addr 1000000000)
  obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide) (by unfold lengthOf;rw [hg];decide) (shift 28 7 5 .SLLI)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode116 _ hg _ H116.board) (retireSll _ _ H116.agree H116.board _ _ _) rfl
    28 (addr 32000000000) (by decide) (by change cpuPut _ 28 (s116.reg 7 <<< (5 : Nat)) = _;rw [show s116.reg 7 = addr 1000000000 from rfl,show addr 1000000000 <<< (5 : Nat) = addr 32000000000 by decide])
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 28 (addr 32000000000)
  have paid : Applied m a 0 s108.mem := by rw [mem];exact start m a
  have rest := payLoop ha he hg a.count 0 (by omega) s120 H120
    ⟨paid,x5,x6,rfl,x13,x15,x16,x17,rfl⟩ ok
  exact f108.pre (f112.pre (f116.pre (rest)))

private theorem checkLoop (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (n i : Nat) (count : i+n = a.count)
    (s60 : CPU) (H60 : Ready e (shape a) 60 u s60) (l : Checking m a i n s60) (past : validThrough a i) :
    Runs e m a u s60 (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i u s60 with
  | zero =>
    have taken : s60.pc + (48 : BitVec 13).signExtend 64 = pcAt e 108 := by
      rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s60 (br 29 0 48 .BEQ) = {s60 with pc := pcAt e (if 0 = (0 : Nat) then 108 else 64)} := by
      have eq : (s60.reg 29 = s60.reg 0) ↔ 0 = (0 : Nat) := by
        rw [l.x29];exact natEq 0 0 (by decide) (by decide)
      change (if decide (s60.reg 29 = s60.reg 0) then {s60 with pc := s60.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (br 29 0 48 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board)
      (NodeStreamList.retireBeq _ s60 H60.agree H60.board 29 0 48 (by decide) (H60.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if 0 = (0 : Nat) then 108 else 64) = pc60 at f60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (shape a) (if 0 = (0 : Nat) then 108 else 64) u64 s64 at H64
    rw [ite_eq_left rfl] at H64
    have eq : i = a.count := by omega
    subst i
    exact f60.pre (prepare ha he hg s64 H64 l.mem l.x5 l.x6 l.x13 l.x15 l.x16 l.x17 past)
  | succ n ih =>
    have taken : s60.pc + (48 : BitVec 13).signExtend 64 = pcAt e 108 := by
      rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s60 (br 29 0 48 .BEQ) = {s60 with pc := pcAt e (if n+1 = 0 then 108 else 64)} := by
      have eq : (s60.reg 29 = s60.reg 0) ↔ n+1 = 0 := by
        rw [l.x29];exact natEq (n+1) 0 (by omega) (by decide)
      change (if decide (s60.reg 29 = s60.reg 0) then {s60 with pc := s60.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;rw [hg];decide) (br 29 0 48 .BEQ)
      (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode60 _ hg _ H60.board)
      (NodeStreamList.retireBeq _ s60 H60.agree H60.board 29 0 48 (by decide) (H60.even (by decide) (by unfold lengthOf;rw [hg];decide))) rfl _ cpu rfl
    generalize pcAt e (if n+1 = 0 then 108 else 64) = pc60 at f60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (shape a) (if n+1 = 0 then 108 else 64) u64 s64 at H64
    rw [ite_eq_right (Nat.succ_ne_zero n)] at H64
    exact f60.pre (checkRow ha he hg count _ H64 ⟨l.mem,l.x5,l.x6,l.x7,l.x13,l.x15,l.x16,l.x17,l.x28,l.x29⟩ past
      (fun next _ t ht checked => ih (i+1) (by omega) t ht checked next))
set_option maxHeartbeats 1500000
theorem run (ha : admitted e m a) (he : Entry m a) (hg : (shape a).late = true)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x13 : s0.reg 13 = addr a.out) :
    Runs e m a u s0 (trace e a) := by
  have hb := he.bounds
  have c0 : cursor a 0 ≤ cursor a a.count := by unfold cursor;omega
  have f0 : funds a 0 ≤ funds a a.count := by unfold funds;omega
  obtain ⟨u4,f0,H4⟩ := setReg (s := s0) H0 (by decide) (by unfold lengthOf;rw [hg];decide) (high 14 (valRef (shape a)))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode0 _ hg _ H0.board) (retireHigh _ _ _ _ H0.agree H0.board) rfl
    14 (addr (((valRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 14 (addr (((valRef (shape a)+2048)/4096)*4096))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 14 14 296)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode4 _ hg _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    14 (addr (valRef (shape a))) (by decide) (by
      change cpuPut _ 14 (s4.reg 14 + addr 296) = _
      rw [show s4.reg 14 = addr (((valRef (shape a)+2048)/4096)*4096) from rfl,
        show addr (((valRef (shape a)+2048)/4096)*4096) + addr 296 = addr (valRef (shape a)) by cases shape a <;> decide])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 14 (addr (valRef (shape a)))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 14 10 14 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode8 _ hg _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    14 (addr (headAt a)) (by decide) (by
      change cpuPut _ 14 (s8.reg 10 + s8.reg 14) = _
      rw [show s8.reg 10 = addr a.state from x10,show s8.reg 14 = addr (valRef (shape a)) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 14 (addr (headAt a))
  obtain ⟨u16,f12,H16⟩ := read (s := s12) ha H12 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 15 (by decide) 0 (by change s12.reg 14 + addr 0 = _;rw [show s12.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode12 _ hg _ H12.board)
  have val12 : u64At s12.mem (headAt a+0) = a.vals := by change u64At s0.mem _ = _;rw [mem];exact he.valsEq
  rw [val12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 15 (addr (a.vals))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 15 10 15 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode16 _ hg _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    15 (addr (cursor a 0)) (by decide) (by
      change cpuPut _ 15 (s16.reg 10 + s16.reg 15) = _
      rw [show s16.reg 10 = addr a.state from x10,show s16.reg 15 = addr a.vals from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 15 (addr (cursor a 0))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a+16) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 16 (by decide) 16 (by change s20.reg 14 + addr 16 = _;rw [show s20.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode20 _ hg _ H20.board)
  have val20 : u64At s20.mem (headAt a+16+0) = a.bals := by change u64At s0.mem _ = _;rw [mem];exact he.balsEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 16 (addr (a.bals))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;rw [hg];decide) (alu 16 10 16 .ADD)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode24 _ hg _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    16 (addr (funds a 0)) (by decide) (by
      change cpuPut _ 16 (s24.reg 10 + s24.reg 16) = _
      rw [show s24.reg 10 = addr a.state from x10,show s24.reg 16 = addr a.bals from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 16 (addr (funds a 0))
  obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold lengthOf;rw [hg];decide)
    14 (headAt a+8) 8 0 (by unfold Fits;omega) (by have := he.stateAligned;have : valRef (shape a) % 8 = 0 := (by cases shape a <;> decide);unfold headAt;omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => (by change Readable a q;unfold Readable Within;unfold Within at hq;omega)) 17 (by decide) 8 (by change s28.reg 14 + addr 8 = _;rw [show s28.reg 14 = addr (headAt a) from rfl,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode28 _ hg _ H28.board)
  have val28 : u64At s28.mem (headAt a+8+0) = a.count := by change u64At s0.mem _ = _;rw [mem];exact he.countEq
  rw [val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 17 (addr (a.count))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;rw [hg];decide) (high 5 250000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode32 _ hg _ H32.board) (retireHigh _ _ _ _ H32.agree H32.board) rfl
    5 (addr 249999360) (by decide) (rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr 249999360)
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 5 5 (lower 250000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode36 _ hg _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    5 (addr 250000000) (by decide) (by
      change cpuPut _ 5 (s36.reg 5 + (lower 250000000).signExtend 64) = _
      rw [show s36.reg 5 = addr 249999360 from rfl,
        show addr 249999360 + (lower 250000000).signExtend 64 = addr 250000000 by decide])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 5 (addr 250000000)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;rw [hg];decide) (high 6 1250000000)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode40 _ hg _ H40.board) (retireHigh _ _ _ _ H40.agree H40.board) rfl
    6 (addr 1250000896) (by decide) (rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 6 (addr 1250000896)
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 6 6 (lower 1250000000))
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode44 _ hg _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    6 (addr 1250000000) (by decide) (by
      change cpuPut _ 6 (s44.reg 6 + (lower 1250000000).signExtend 64) = _
      rw [show s44.reg 6 = addr 1250000896 from rfl,
        show addr 1250000896 + (lower 1250000000).signExtend 64 = addr 1250000000 by decide])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 6 (addr 1250000000)
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 7 15 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode48 _ hg _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    7 (addr (cursor a 0)) (by decide) (by
      change cpuPut _ 7 (s48.reg 15 + 0) = _
      rw [show s48.reg 15 = addr (cursor a 0) from rfl];exact congrArg (cpuPut (cpuAdvance s48 4) 7) (BitVec.add_zero _))
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 7 (addr (cursor a 0))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 28 16 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode52 _ hg _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    28 (addr (funds a 0)) (by decide) (by
      change cpuPut _ 28 (s52.reg 16 + 0) = _
      rw [show s52.reg 16 = addr (funds a 0) from rfl];exact congrArg (cpuPut (cpuAdvance s52 4) 28) (BitVec.add_zero _))
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 28 (addr (funds a 0))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;rw [hg];decide) (addi 29 17 0)
    (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (decode56 _ hg _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    29 (addr (a.count)) (by decide) (by
      change cpuPut _ 29 (s56.reg 17 + 0) = _
      rw [show s56.reg 17 = addr (a.count) from rfl];exact congrArg (cpuPut (cpuAdvance s56 4) 29) (BitVec.add_zero _))
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 29 (addr (a.count))
  have rest := checkLoop ha he hg a.count 0 (by omega) s60 H60
    (by constructor <;> simp (config := {decide := true}) only [s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,mem,putOther,putSelf,x13]) (by intro i hi;omega)
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (rest)))))))))))))))
end PostFork
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  if (shape a).late = true then PostFork.trace e a else PreFork.trace e a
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
  have arg3 : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    split
    · next hg => exact PostFork.run ha he hg s0 H0 mem arg0 arg3
    · next hg => exact PreFork.run ha he (Bool.eq_false_iff.mpr hg) s0 H0 mem arg0 arg3
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates
