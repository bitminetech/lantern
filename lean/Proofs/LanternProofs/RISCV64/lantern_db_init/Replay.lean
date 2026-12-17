import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_db_init.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbInit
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

private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : a.db ≤ x) (hi : x+8 ≤ a.db+a.extent) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.db + addr (x-a.db) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.2.offset (by omega)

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
open Lantern.Proofs.DbSize
open lantern_store_size (retireMultiply multiply)
open lantern_db_size (retireBeq mulhu_stride mul_stride)

def wipe (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 144,quiet e 148]
  | n+1 => writeLog e 128 (base a+ i) :: quiet e 132 :: quiet e 136 :: quiet e 140 :: wipe e a (i+8) n

def check (e : Env) (a : Args) :=
  readLog e 68 (a.db) :: quiet e 72 :: if a.extent < need a then [quiet e 152,quiet e 156] else
  readLog e 76 (a.slot) :: writeLog e 80 (a.db+8) :: writeLog e 84 (a.db+16) :: quiet e 88 :: writeLog e 92 (a.db+24) :: readLog e 96 (a.room) :: writeLog e 100 (a.db+32) :: quiet e 104 :: writeLog e 108 (a.db+40) :: readLog e 112 (a.room+8) :: writeLog e 116 (a.db+48) :: quiet e 120 :: quiet e 124 :: wipe e a 0 (words a)

def trace (e : Env) (a : Args) : Exit → List Event
  | .zeroRoots => readLog e 0 (a.room+8) :: quiet e 4 :: [quiet e 160,quiet e 164]
  | .invalidRoots => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: [quiet e 160,quiet e 164]
  | .rootOverflow => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: [quiet e 160,quiet e 164]
  | .slotOverflow => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: readLog e 32 (a.room) :: quiet e 36 :: quiet e 40 :: quiet e 44 :: [quiet e 160,quiet e 164]
  | .partsOverflow => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: readLog e 32 (a.room) :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: [quiet e 160,quiet e 164]
  | .fixedOverflow => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: readLog e 32 (a.room) :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: [quiet e 160,quiet e 164]
  | .success => readLog e 0 (a.room+8) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: readLog e 32 (a.room) :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: check e a
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) := trace e a (exitFor a.slots a.roots)

private theorem clearLoop {u : SailMachine} (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+8*(n+1) = bytes a) (al : i%8 = 0)
    (s128 : CPU) (H128 : Ready e (shape a) 128 u s128) (done : Cleared m a i s128.mem)
    (ptr : s128.reg 5 = addr (base a+ i)) (cnt : s128.reg 7 = addr (8*(n+1))) :
    Runs e m a u s128 (wipe e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes a
  obtain ⟨u132,f128,H132,w128⟩ := write ha (s := s128) H128 (by decide) (by unfold lengthOf;decide)
    0 5 0 (base a+ i) (0) (by change s128.reg 5 + addr 0 = _;rw [ptr,← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;unfold base;omega) (by have := he.dbAligned;unfold base;omega)
    (stateRAM ha (by unfold base;omega) (by unfold base;omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;unfold base at hq;omega) (by cases shape a <;> decide) (decode128 _ _ H128.board)
  let s132 := {cpuAdvance s128 4 with mem := store64Mem s128.mem (addr (base a+ i)) (addr (0))}
  obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;decide) (addi 5 5 8)
    (by cases shape a <;> decide) (decode132 _ _ H132.board) (retireAddi _ _ H132.agree H132.board _ _ _) rfl
    5 (addr (base a+(i+8))) (by decide) (by
      change cpuPut _ 5 (s132.reg 5 + addr 8) = _
      rw [show s132.reg 5 = addr (base a+ i) from ptr,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 5 (addr (base a+(i+8)))
  obtain ⟨u140,f136,H140⟩ := setReg (s := s136) H136 (by decide) (by unfold lengthOf;decide) (addi 7 7 (-8))
    (by cases shape a <;> decide) (decode136 _ _ H136.board) (retireAddi _ _ H136.agree H136.board _ _ _) rfl
    7 (addr (8*n)) (by decide) (by
      change cpuPut _ 7 (s136.reg 7 + (-8)) = _
      rw [show s136.reg 7 = addr (8*(n+1)) from cnt,show 8*(n+1) = 8*n+8 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 7 (addr (8*n))
  have taken140 : s140.pc + ((-12) : BitVec 13).signExtend 64 = pcAt e 128 := by
    rw [show s140.pc = pcAt e 140 from H140.pc,pcAt,BitVec.add_assoc];rfl
  have cpu140 : cpuStep s140 (br 7 0 (-12) .BNE) = {s140 with pc := pcAt e (if n ≠ 0 then 128 else 144)} := by
    have eq : (s140.reg 7 ≠ 0#64) ↔ n ≠ 0 := by
      change addr (8*n) ≠ 0#64 ↔ _
      rw [ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s140.reg 7 ≠ 0#64) then {s140 with pc := s140.pc + ((-12) : BitVec 13).signExtend 64} else cpuAdvance s140 4) = _
    simp only [decide_eq_true_eq,eq,taken140]
    split
    · rfl
    · exact congrArg (fun p => {s140 with pc := p}) (advanceAt (s := s140) H140.pc 4)
  obtain ⟨u144,f140,H144⟩ := branch (s := s140) H140 (by decide) (by unfold lengthOf;decide) (br 7 0 (-12) .BNE)
    (by cases shape a <;> decide) (decode140 _ _ H140.board)
    (retireBne _ s140 H140.agree H140.board 7 0 (-12) (by decide) (H140.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu140 rfl
  generalize pcAt e (if n ≠ 0 then 128 else 144) = pc140 at f140 H144
  let s144 := {s140 with pc := pc140}
  change Ready e (shape a) (if n ≠ 0 then 128 else 144) u144 s144 at H144
  have next := done.word he fit w128
  rw [wipe]
  refine f128.pre (f132.pre (f136.pre (f140.pre ?_)))
  cases n with
  | zero =>
    rw [ite_eq_right (by simp)] at H144
    rw [show i+8 = bytes a by omega] at next
    exact finish ha H144 (by decide) (next.done he ok fit) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode144 _ _ H144.board) (decode148 _)
  | succ n =>
    rw [ite_eq_left (by omega)] at H144
    exact clearLoop ha he ok fit n (i+8) (by omega) (by omega) s144 H144 next rfl rfl
termination_by n

private theorem populate (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (s76 : CPU) (H76 : Ready e (shape a) 76 u s76) (mem : s76.mem = m)
    (x10 : s76.reg 10 = addr a.room) (x11 : s76.reg 11 = addr a.slot) (x12 : s76.reg 12 = addr a.db)
    (part : s76.reg 5 = addr (a.slots*104)) (sz : s76.reg 7 = addr (need a)) :
    Runs e m a u s76 (readLog e 76 (a.slot) :: writeLog e 80 (a.db+8) :: writeLog e 84 (a.db+16) :: quiet e 88 :: writeLog e 92 (a.db+24) :: readLog e 96 (a.room) :: writeLog e 100 (a.db+32) :: quiet e 104 :: writeLog e 108 (a.db+40) :: readLog e 112 (a.room+8) :: writeLog e 116 (a.db+48) :: quiet e 120 :: quiet e 124 :: wipe e a 0 (words a)) := by
  have hb := he.bounds
  have hz := sizes a
  have h8 : Filled m a 8 s76.mem := by rw [mem];exact DbInit.initial m a
  obtain ⟨u80,f76,H80⟩ := read ha (s := s76) H76 (by decide) (by unfold lengthOf;decide)
    11 a.slot 8 0 he.slotFit (by have := he.slotAligned;omega) ha.2.2.2.1
    (fun _ h => Or.inr (Or.inl h)) 28 (by decide) 0
    (by change s76.reg 11 + addr 0 = _;rw [show s76.reg 11 = addr a.slot from x11,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode76 _ _ H76.board)
  have val76 : u64At s76.mem (a.slot+0) = a.first := by rw [mem];exact he.firstEq
  rw [val76] at f76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 28 (addr a.first)
  obtain ⟨u84,f80,H84,w80⟩ := write ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    28 12 8 (a.db+8) (a.first) (by change s80.reg 12 + addr 8 = _;rw [show s80.reg 12 = addr a.db by simp (config := {decide := true}) only [s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode80 _ _ H80.board)
  let s84 := {cpuAdvance s80 4 with mem := store64Mem s80.mem (addr (a.db+8)) (addr (a.first))}
  have h16 := h8.write he fit (by decide) (by decide) (by decide) w80
  obtain ⟨u88,f84,H88,w84⟩ := write ha (s := s84) H84 (by decide) (by unfold lengthOf;decide)
    28 12 16 (a.db+16) (a.first) (by change s84.reg 12 + addr 16 = _;rw [show s84.reg 12 = addr a.db by simp (config := {decide := true}) only [s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode84 _ _ H84.board)
  let s88 := {cpuAdvance s84 4 with mem := store64Mem s84.mem (addr (a.db+16)) (addr (a.first))}
  have h24 := h16.write he fit (by decide) (by decide) (by decide) w84
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (addi 6 0 64)
    (by cases shape a <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    6 (addr 64) (by decide) (by
      rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 6 (addr 64)
  obtain ⟨u96,f92,H96,w92⟩ := write ha (s := s92) H92 (by decide) (by unfold lengthOf;decide)
    6 12 24 (a.db+24) (64) (by change s92.reg 12 + addr 24 = _;rw [show s92.reg 12 = addr a.db by simp (config := {decide := true}) only [s92,s88,s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  let s96 := {cpuAdvance s92 4 with mem := store64Mem s92.mem (addr (a.db+24)) (addr (64))}
  have h32 := h24.write he fit (by decide) (by decide) (by decide) w92
  obtain ⟨u100,f96,H100⟩ := read ha (s := s96) H96 (by decide) (by unfold lengthOf;decide)
    10 a.room 16 0 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 28 (by decide) 0
    (by change s96.reg 10 + addr 0 = _;rw [show s96.reg 10 = addr a.room by simp (config := {decide := true}) only [s96,s92,s88,s84,s80,putSelf,putOther,keep,x10],← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode96 _ _ H96.board)
  have val96 : u64At s96.mem (a.room+0) = a.slots := by exact (roomRead he (h32.unchanged fit (by decide))).1
  rw [val96] at f96 H100
  let s100 := cpuPut (cpuAdvance s96 4) 28 (addr a.slots)
  obtain ⟨u104,f100,H104,w100⟩ := write ha (s := s100) H100 (by decide) (by unfold lengthOf;decide)
    28 12 32 (a.db+32) (a.slots) (by change s100.reg 12 + addr 32 = _;rw [show s100.reg 12 = addr a.db by simp (config := {decide := true}) only [s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode100 _ _ H100.board)
  let s104 := {cpuAdvance s100 4 with mem := store64Mem s100.mem (addr (a.db+32)) (addr (a.slots))}
  have h40 := h32.write he fit (by decide) (by decide) (by decide) w100
  obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (addi 5 5 64)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    5 (addr (rootAt a)) (by decide) (by
      change cpuPut _ 5 (s104.reg 5 + addr 64) = _
      rw [show s104.reg 5 = addr (a.slots*104) by simp (config := {decide := true}) only [s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,part],← BitVec.ofNat_add];rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 5 (addr (rootAt a))
  obtain ⟨u112,f108,H112,w108⟩ := write ha (s := s108) H108 (by decide) (by unfold lengthOf;decide)
    5 12 40 (a.db+40) (rootAt a) (by change s108.reg 12 + addr 40 = _;rw [show s108.reg 12 = addr a.db by simp (config := {decide := true}) only [s108,s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode108 _ _ H108.board)
  let s112 := {cpuAdvance s108 4 with mem := store64Mem s108.mem (addr (a.db+40)) (addr (rootAt a))}
  have h48 := h40.write he fit (by decide) (by decide) (by decide) w108
  obtain ⟨u116,f112,H116⟩ := read ha (s := s112) H112 (by decide) (by unfold lengthOf;decide)
    10 a.room 16 8 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 28 (by decide) 8
    (by change s112.reg 10 + addr 8 = _;rw [show s112.reg 10 = addr a.room by simp (config := {decide := true}) only [s112,s108,s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,x10],← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode112 _ _ H112.board)
  have val112 : u64At s112.mem (a.room+8) = a.roots := by exact (roomRead he (h48.unchanged fit (by decide))).2
  rw [val112] at f112 H116
  let s116 := cpuPut (cpuAdvance s112 4) 28 (addr a.roots)
  obtain ⟨u120,f116,H120,w116⟩ := write ha (s := s116) H116 (by decide) (by unfold lengthOf;decide)
    28 12 48 (a.db+48) (a.roots) (by change s116.reg 12 + addr 48 = _;rw [show s116.reg 12 = addr a.db by simp (config := {decide := true}) only [s116,s112,s108,s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;omega) (by have := he.dbAligned;omega)
    (stateRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) (by cases shape a <;> decide) (decode116 _ _ H116.board)
  let s120 := {cpuAdvance s116 4 with mem := store64Mem s116.mem (addr (a.db+48)) (addr (a.roots))}
  have h56 := h48.write he fit (by decide) (by decide) (by decide) w116
  obtain ⟨u124,f120,H124⟩ := setReg (s := s120) H120 (by decide) (by unfold lengthOf;decide) (addi 5 12 56)
    (by cases shape a <;> decide) (decode120 _ _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    5 (addr (base a)) (by decide) (by
      change cpuPut _ 5 (s120.reg 12 + addr 56) = _
      rw [show s120.reg 12 = addr a.db by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,x12],← BitVec.ofNat_add];rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 5 (addr (base a))
  obtain ⟨u128,f124,H128⟩ := setReg (s := s124) H124 (by decide) (by unfold lengthOf;decide) (addi 7 7 (-56))
    (by cases shape a <;> decide) (decode124 _ _ H124.board) (retireAddi _ _ H124.agree H124.board _ _ _) rfl
    7 (addr (bytes a)) (by decide) (by
      change cpuPut _ 7 (s124.reg 7 + (-56)) = _
      rw [show s124.reg 7 = addr (need a) by simp (config := {decide := true}) only [s124,s120,s116,s112,s108,s104,s100,s96,s92,s88,s84,s80,putSelf,putOther,keep,sz],show need a = bytes a+56 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 7 (addr (bytes a))
  have run : Runs e m a u128 s128 (wipe e a 0 (words a)) := by
    generalize hh : words a = n
    cases n with
    | zero => omega
    | succ n =>
      exact clearLoop ha he ok fit n 0 (by omega) (by decide) s128 H128 (h56.ready he) rfl
        (by rw [show 8*(n+1) = bytes a by omega];rfl)
  exact f76.pre (f80.pre (f84.pre (f88.pre (f92.pre (f96.pre (f100.pre (f104.pre (f108.pre (f112.pre (f116.pre (f120.pre (f124.pre (run)))))))))))))

private theorem capacityCheck (ha : admitted e m a) (he : Entry m a) (ok : valid a)
    (s68 : CPU) (H68 : Ready e (shape a) 68 u s68) (mem : s68.mem = m)
    (x10 : s68.reg 10 = addr a.room) (x11 : s68.reg 11 = addr a.slot) (x12 : s68.reg 12 = addr a.db)
    (part : s68.reg 5 = addr (a.slots*104)) (sz : s68.reg 7 = addr (need a)) :
    Runs e m a u s68 (check e a) := by
  have hb := he.bounds
  have hn : need a < 2^64 := ok.2
  obtain ⟨u72,f68,H72⟩ := read ha (s := s68) H68 (by decide) (by unfold lengthOf;decide)
    12 a.db 8 0 (by unfold Fits;omega) (by have := he.dbAligned;omega) (stateRAM ha (by omega) (by omega))
    (fun _ h => Or.inr (Or.inr h)) 28 (by decide) 0
    (by change s68.reg 12 + addr 0 = _;rw [show s68.reg 12 = addr a.db from x12,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode68 _ _ H68.board)
  have val68 : u64At s68.mem (a.db+0) = a.extent := by rw [mem];exact he.sizeEq
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 28 (addr a.extent)
  have taken72 : s72.pc + (80 : BitVec 13).signExtend 64 = pcAt e 152 := by
    rw [show s72.pc = pcAt e 72 from H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu72 : cpuStep s72 (br 28 7 80 .BLTU) = {s72 with pc := pcAt e (if a.extent < need a then 152 else 76)} := by
    have eq : ((s72.reg 28).toNat < (s72.reg 7).toNat) ↔ a.extent < need a := by
      rw [show s72.reg 28 = addr a.extent by rfl,show s72.reg 7 = addr (need a) from sz]
      rw [addr_exact hn,addr_exact (show a.extent < 2^64 by omega)]
    change (if decide ((s72.reg 28).toNat < (s72.reg 7).toNat) then {s72 with pc := s72.pc + (80 : BitVec 13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,eq,taken72]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u76,f72,H76⟩ := branch (s := s72) H72 (by decide) (by unfold lengthOf;decide) (br 28 7 80 .BLTU)
    (by cases shape a <;> decide) (decode72 _ _ H72.board)
    (retireBltu _ s72 H72.agree H72.board 28 7 80 (by
      change Sail.BitVec.access (s72.pc + (80 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken72];apply access0_of_mod2
      have := H72.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu72 rfl
  generalize pcAt e (if a.extent < need a then 152 else 76) = pc72 at f72 H76
  let s76 := {s72 with pc := pc72}
  change Ready e (shape a) (if a.extent < need a then 152 else 76) u76 s76 at H76
  unfold check
  refine f68.pre (f72.pre ?_)
  by_cases h : a.extent < need a
  · rw [ite_eq_left h] at H76 ⊢
    have post : Post m a 1 s76.mem := by change Post m a 1 s68.mem;rw [mem];exact tooSmall he ok h
    exact finish ha H76 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl (decode152 _ _ H76.board) (decode156 _)
  · rw [ite_eq_right h] at H76 ⊢
    exact populate ha he ok (by omega) s76 H76 mem x10 x11 x12 part sz


private def relocate (s : CPU) (x : Addr) := {s with pc := x}
private theorem takeReg (s : CPU) (x : Addr) (i : Reg) : (relocate s x).reg i = s.reg i := rfl
private theorem takeMem (s : CPU) (x : Addr) : (relocate s x).mem = s.mem := rfl

set_option maxHeartbeats 6000000 in
private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.room) (x11 : s0.reg 11 = addr a.slot) (x12 : s0.reg 12 = addr a.db) :
    Runs e m a u s0 (footprint e m a) := by
  have hb := he.bounds
  have hr : a.roots < 2^64 := by omega
  have hs : a.slots < 2^64 := by omega
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 a.room 16 8 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 8
    (by change s0.reg 10 + addr 8 = _;rw [show s0.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.room+8) = a.roots := by rw [mem];exact he.rootsEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.roots)
  have taken4 : s4.pc + (156 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s4.pc = pcAt e 4 from H4.pc,pcAt,BitVec.add_assoc];rfl
  have cpu4 : cpuStep s4 (br 5 0 156 .BEQ) = {s4 with pc := pcAt e (if a.roots = 0 then 160 else 8)} := by
    have eq : (s4.reg 5 = 0#64) ↔ a.roots = 0 := by
      rw [show s4.reg 5 = addr a.roots by simp (config := {decide := true}) only [s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],addr_zero_iff hr]
    change (if decide (s4.reg 5 = 0#64) then {s4 with pc := s4.pc + (156 : BitVec 13).signExtend 64} else cpuAdvance s4 4) = _
    simp only [decide_eq_true_eq,eq,taken4]
    split
    · rfl
    · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) H4.pc 4)
  obtain ⟨u8,f4,H8⟩ := branch (s := s4) H4 (by decide) (by unfold lengthOf;decide) (br 5 0 156 .BEQ)
    (by cases shape a <;> decide) (decode4 _ _ H4.board)
    (retireBeq _ s4 H4.agree H4.board 5 0 156 (by decide) (H4.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu4 rfl
  generalize pcAt e (if a.roots = 0 then 160 else 8) = pc4 at f4 H8
  let s8 := relocate s4 pc4
  change Ready e (shape a) (if a.roots = 0 then 160 else 8) u8 s8 at H8
  by_cases bad4 : a.roots = 0
  · rw [ite_eq_left bad4] at H8
    have ex : exitFor a.slots a.roots = .zeroRoots := by
      simp [exitFor,bad4]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s8.mem := by
      rw [show s8.mem = m by simp (config := {decide := true}) only [s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H8 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H8.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (last))
  rw [ite_eq_right bad4] at H8
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;decide) (addi 6 5 (-1))
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    6 (addr a.roots - 1#64) (by decide) (by
      change cpuPut _ 6 (s8.reg 5 + (-1)) = _
      rw [show s8.reg 5 = addr a.roots by simp (config := {decide := true}) only [s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],BitVec.sub_eq_add_neg];rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr a.roots - 1#64)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (alu 6 6 5 .AND)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireAnd _ _ H12.agree H12.board _ _ _) rfl
    6 (addr a.roots &&& (addr a.roots - 1#64)) (by decide) (by
      change cpuPut _ 6 (s12.reg 6 &&& s12.reg 5) = _
      rw [show s12.reg 6 = addr a.roots - 1#64 by simp (config := {decide := true}) only [s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s12.reg 5 = addr a.roots by simp (config := {decide := true}) only [s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],BitVec.and_comm])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr a.roots &&& (addr a.roots - 1#64))
  have taken16 : s16.pc + (144 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s16.pc = pcAt e 16 from H16.pc,pcAt,BitVec.add_assoc];rfl
  have cpu16 : cpuStep s16 (br 6 0 144 .BNE) = {s16 with pc := pcAt e (if ¬a.roots.isPowerOfTwo then 160 else 20)} := by
    have eq : (s16.reg 6 ≠ 0#64) ↔ ¬a.roots.isPowerOfTwo := by
      rw [show s16.reg 6 = addr a.roots &&& (addr a.roots - 1#64) by simp (config := {decide := true}) only [s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],ne_eq,rootsTest hr bad4]
    change (if decide (s16.reg 6 ≠ 0#64) then {s16 with pc := s16.pc + (144 : BitVec 13).signExtend 64} else cpuAdvance s16 4) = _
    simp only [decide_eq_true_eq,eq,taken16]
    split
    · rfl
    · exact congrArg (fun p => {s16 with pc := p}) (advanceAt (s := s16) H16.pc 4)
  obtain ⟨u20,f16,H20⟩ := branch (s := s16) H16 (by decide) (by unfold lengthOf;decide) (br 6 0 144 .BNE)
    (by cases shape a <;> decide) (decode16 _ _ H16.board)
    (retireBne _ s16 H16.agree H16.board 6 0 144 (by decide) (H16.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu16 rfl
  generalize pcAt e (if ¬a.roots.isPowerOfTwo then 160 else 20) = pc16 at f16 H20
  let s20 := relocate s16 pc16
  change Ready e (shape a) (if ¬a.roots.isPowerOfTwo then 160 else 20) u20 s20 at H20
  by_cases bad16 : ¬a.roots.isPowerOfTwo
  · rw [ite_eq_left bad16] at H20
    have ex : exitFor a.slots a.roots = .invalidRoots := by
      simp [exitFor,bad4,bad16]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s20.mem := by
      rw [show s20.mem = m by simp (config := {decide := true}) only [s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H20 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H20.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (last)))))
  rw [ite_eq_right bad16] at H20
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (shift 6 5 61 .SRLI)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireSrl _ _ H20.agree H20.board _ _ _) rfl
    6 (addr a.roots >>> 61) (by decide) (by
      change cpuPut _ 6 (s20.reg 5 >>> 61) = _
      rw [show s20.reg 5 = addr a.roots by simp (config := {decide := true}) only [s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr a.roots >>> 61)
  have taken24 : s24.pc + (136 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu24 : cpuStep s24 (br 6 0 136 .BNE) = {s24 with pc := pcAt e (if 2^64 ≤ a.roots*8 then 160 else 28)} := by
    have eq : (s24.reg 6 ≠ 0#64) ↔ 2^64 ≤ a.roots*8 := by
      rw [show s24.reg 6 = addr a.roots >>> 61 by simp (config := {decide := true}) only [s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],ne_eq,rootBytesHigh hr,Nat.not_lt]
    change (if decide (s24.reg 6 ≠ 0#64) then {s24 with pc := s24.pc + (136 : BitVec 13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,eq,taken24]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u28,f24,H28⟩ := branch (s := s24) H24 (by decide) (by unfold lengthOf;decide) (br 6 0 136 .BNE)
    (by cases shape a <;> decide) (decode24 _ _ H24.board)
    (retireBne _ s24 H24.agree H24.board 6 0 136 (by decide) (H24.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu24 rfl
  generalize pcAt e (if 2^64 ≤ a.roots*8 then 160 else 28) = pc24 at f24 H28
  let s28 := relocate s24 pc24
  change Ready e (shape a) (if 2^64 ≤ a.roots*8 then 160 else 28) u28 s28 at H28
  by_cases bad24 : 2^64 ≤ a.roots*8
  · rw [ite_eq_left bad24] at H28
    have ex : exitFor a.slots a.roots = .rootOverflow := by
      simp [exitFor,bad4,bad16,bad24]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s28.mem := by
      rw [show s28.mem = m by simp (config := {decide := true}) only [s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H28 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H28.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (last)))))))
  rw [ite_eq_right bad24] at H28
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (shift 7 5 3 .SLLI)
    (by cases shape a <;> decide) (decode28 _ _ H28.board) (retireSll _ _ H28.agree H28.board _ _ _) rfl
    7 (addr (a.roots*8)) (by decide) (by
      change cpuPut _ 7 (s28.reg 5 <<< 3) = _
      rw [show s28.reg 5 = addr a.roots by simp (config := {decide := true}) only [s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],rootBytesLow])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 7 (addr (a.roots*8))
  obtain ⟨u36,f32,H36⟩ := read ha (s := s32) H32 (by decide) (by unfold lengthOf;decide)
    10 a.room 16 0 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 0
    (by change s32.reg 10 + addr 0 = _;rw [show s32.reg 10 = addr a.room by simp (config := {decide := true}) only [s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode32 _ _ H32.board)
  have val32 : u64At s32.mem (a.room+0) = a.slots := by rw [show s32.mem = m by simp (config := {decide := true}) only [s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact he.slotsEq
  rw [val32] at f32 H36
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr a.slots)
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (addi 6 0 104)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    6 (104#64) (by decide) (by
      rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 6 (104#64)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (multiply 28 mulhuOp)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireMultiply _ _ H40.agree H40.board _ _) rfl
    28 (addr (a.slots*104 / 2^64)) (by decide) (by
      change cpuPut _ 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s40.reg 5) (s40.reg 6) .High) = _
      rw [show s40.reg 5 = addr a.slots by simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s40.reg 6 = 104#64 by simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],mulhu_stride,addr_exact hs])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 28 (addr (a.slots*104 / 2^64))
  have taken44 : s44.pc + (116 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 28 0 116 .BNE) = {s44 with pc := pcAt e (if 2^64 ≤ a.slots*104 then 160 else 48)} := by
    have eq : (s44.reg 28 ≠ 0#64) ↔ 2^64 ≤ a.slots*104 := by
      rw [show s44.reg 28 = addr (a.slots*104 / 2^64) by simp (config := {decide := true}) only [s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s44.reg 28 ≠ 0#64) then {s44 with pc := s44.pc + (116 : BitVec 13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,eq,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 28 0 116 .BNE)
    (by cases shape a <;> decide) (decode44 _ _ H44.board)
    (retireBne _ s44 H44.agree H44.board 28 0 116 (by decide) (H44.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu44 rfl
  generalize pcAt e (if 2^64 ≤ a.slots*104 then 160 else 48) = pc44 at f44 H48
  let s48 := relocate s44 pc44
  change Ready e (shape a) (if 2^64 ≤ a.slots*104 then 160 else 48) u48 s48 at H48
  by_cases bad44 : 2^64 ≤ a.slots*104
  · rw [ite_eq_left bad44] at H48
    have ex : exitFor a.slots a.roots = .slotOverflow := by
      simp [exitFor,bad4,bad16,bad24,bad44]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s48.mem := by
      rw [show s48.mem = m by simp (config := {decide := true}) only [s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H48 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H48.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (last))))))))))))
  rw [ite_eq_right bad44] at H48
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (multiply 5 mulOp)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireMultiply _ _ H48.agree H48.board _ _) rfl
    5 (addr (a.slots*104)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s48.reg 5) (s48.reg 6) .Low) = _
      rw [show s48.reg 5 = addr a.slots by simp (config := {decide := true}) only [s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s48.reg 6 = 104#64 by simp (config := {decide := true}) only [s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],mul_stride,addr_exact hs]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [addr,Nat.mod_mod])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (a.slots*104))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 28 7 5 .ADD)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    28 (addr (a.roots*8+a.slots*104)) (by decide) (by
      change cpuPut _ 28 (s52.reg 7 + s52.reg 5) = _
      rw [show s52.reg 7 = addr (a.roots*8) by simp (config := {decide := true}) only [s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s52.reg 5 = addr (a.slots*104) by simp (config := {decide := true}) only [s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],← BitVec.ofNat_add])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 28 (addr (a.roots*8+a.slots*104))
  have taken56 : s56.pc + (104 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s56.pc = pcAt e 56 from H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 28 7 104 .BLTU) = {s56 with pc := pcAt e (if 2^64 ≤ a.roots*8+a.slots*104 then 160 else 60)} := by
    have eq : ((s56.reg 28).toNat < (s56.reg 7).toNat) ↔ 2^64 ≤ a.roots*8+a.slots*104 := by
      rw [show s56.reg 28 = addr (a.roots*8+a.slots*104) by simp (config := {decide := true}) only [s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s56.reg 7 = addr (a.roots*8) by simp (config := {decide := true}) only [s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]]
      exact addCarry (by omega) (by omega)
    change (if decide ((s56.reg 28).toNat < (s56.reg 7).toNat) then {s56 with pc := s56.pc + (104 : BitVec 13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,eq,taken56]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u60,f56,H60⟩ := branch (s := s56) H56 (by decide) (by unfold lengthOf;decide) (br 28 7 104 .BLTU)
    (by cases shape a <;> decide) (decode56 _ _ H56.board)
    (retireBltu _ s56 H56.agree H56.board 28 7 104 (by
      change Sail.BitVec.access (s56.pc + (104 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken56];apply access0_of_mod2
      have := H56.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu56 rfl
  generalize pcAt e (if 2^64 ≤ a.roots*8+a.slots*104 then 160 else 60) = pc56 at f56 H60
  let s60 := relocate s56 pc56
  change Ready e (shape a) (if 2^64 ≤ a.roots*8+a.slots*104 then 160 else 60) u60 s60 at H60
  by_cases bad56 : 2^64 ≤ a.roots*8+a.slots*104
  · rw [ite_eq_left bad56] at H60
    have ex : exitFor a.slots a.roots = .partsOverflow := by
      simp [exitFor,bad4,bad16,bad24,bad44,bad56]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s60.mem := by
      rw [show s60.mem = m by simp (config := {decide := true}) only [s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H60 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H60.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (last)))))))))))))))
  rw [ite_eq_right bad56] at H60
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (addi 7 28 64)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    7 (addr (need a)) (by decide) (by
      change cpuPut _ 7 (s60.reg 28 + addr 64) = _
      rw [show s60.reg 28 = addr (a.roots*8+a.slots*104) by simp (config := {decide := true}) only [s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],← BitVec.ofNat_add];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 7 (addr (need a))
  have taken64 : s64.pc + (96 : BitVec 13).signExtend 64 = pcAt e 160 := by
    rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
  have cpu64 : cpuStep s64 (br 7 28 96 .BLTU) = {s64 with pc := pcAt e (if 2^64 ≤ DbSize.exactSize a.slots a.roots then 160 else 68)} := by
    have eq : ((s64.reg 7).toNat < (s64.reg 28).toNat) ↔ 2^64 ≤ DbSize.exactSize a.slots a.roots := by
      rw [show s64.reg 7 = addr (need a) by simp (config := {decide := true}) only [s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12],show s64.reg 28 = addr (a.roots*8+a.slots*104) by simp (config := {decide := true}) only [s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]]
      exact addCarry (x := a.roots*8+a.slots*104) (y := 64) (by omega) (by decide)
    change (if decide ((s64.reg 7).toNat < (s64.reg 28).toNat) then {s64 with pc := s64.pc + (96 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [decide_eq_true_eq,eq,taken64]
    split
    · rfl
    · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 7 28 96 .BLTU)
    (by cases shape a <;> decide) (decode64 _ _ H64.board)
    (retireBltu _ s64 H64.agree H64.board 7 28 96 (by
      change Sail.BitVec.access (s64.pc + (96 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken64];apply access0_of_mod2
      have := H64.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu64 rfl
  generalize pcAt e (if 2^64 ≤ DbSize.exactSize a.slots a.roots then 160 else 68) = pc64 at f64 H68
  let s68 := relocate s64 pc64
  change Ready e (shape a) (if 2^64 ≤ DbSize.exactSize a.slots a.roots then 160 else 68) u68 s68 at H68
  by_cases bad64 : 2^64 ≤ DbSize.exactSize a.slots a.roots
  · rw [ite_eq_left bad64] at H68
    have ex : exitFor a.slots a.roots = .fixedOverflow := by
      simp [exitFor,bad4,bad16,bad24,bad44,bad56,bad64]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s68.mem := by
      rw [show s68.mem = m by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12]];exact overflow he invalid
    have last := finish ha H68 (by decide) (post) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode160 _ _ H68.board) (decode164 _)
    unfold footprint;rw [ex]
    exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (f64.pre (last)))))))))))))))))
  rw [ite_eq_right bad64] at H68
  have ex : exitFor a.slots a.roots = .success := by
    simp [exitFor,bad4,bad16,bad24,bad44,bad56,bad64]
  have last := capacityCheck ha he ((exitSuccess_iff _ _).1 ex) s68 H68
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
    (by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,s44,s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,regMem,takeReg,takeMem,putOther,putSelf,mem,x10,x11,x12])
  unfold footprint;rw [ex]
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (f64.pre (last)))))))))))))))))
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
  have arg0 : s0.reg 10 = addr a.room := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.slot := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.db := h.argRegs 2 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1 arg2
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_db_init
