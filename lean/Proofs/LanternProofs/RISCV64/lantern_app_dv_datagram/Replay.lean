import LanternProofs.AppDvDatagram
import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_app_dv_datagram.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_dv_datagram

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDvDatagram
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.AppDvDatagram
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 700000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 30 → r ≠ 31 → r ≠ 14 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 30 ∧ r ≠ 31 ∧ r ≠ 14 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 30 → r ≠ 31 → r ≠ 14 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 30 ∨ dst = 31 ∨ dst = 14 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11)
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
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 30 ∨ rd = 31 ∨ rd = 14 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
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

set_option maxHeartbeats 700000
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

open lantern_seen_size (imm)
open lantern_store_size (multiply retireMultiply)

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


theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]



private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem window (ha : admitted e m a) (_he : Entry m a) {p : Nat}
    (c : Input a p) : RAMWindow (addr p) 8 := by
  have hf := c.fit
  unfold Fits at hf
  have r := ha.1.readableRAM _ (ha.2.1.readPerm _ (c.permit 7 (by decide)))
  have l := ha.1.readableRAM _ (ha.2.1.readPerm _ (c.permit 0 (by decide)))
  unfold RAMWindow at r l ⊢
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at r l
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem outRam (ha : admitted e m a) {p : Nat} (c : Output a p) :
    RAMWindow (addr p) 8 := by
  rcases c.loc with rfl | loc
  · exact ha.2.2.2
  have q : addr p = addr a.out + addr (p-a.out) := by
    rw [← BitVec.ofNat_add,show a.out+(p-a.out) = p by omega]
  rw [q];exact ha.2.2.1.offset (by omega)

variable {i j n : Nat} {tail : List Event}

def hit (e : Env) (a : Args) : List Event := quiet e 136 :: writeLog e 140 (a.flag) :: quiet e 144 :: quiet e 148 :: []
def miss (e : Env) (a : Args) : List Event := quiet e 152 :: writeLog e 156 (a.flag) :: quiet e 160 :: quiet e 164 :: []
def short (e : Env) : List Event := quiet e 168 :: quiet e 172 :: []

def copyLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 128 :: writeLog e 132 (a.out+16) :: hit e a
  | i, n+1 => quiet e 104 :: readLog e 108 (src a i) :: quiet e 112 :: writeLog e 116 (dest a i) :: quiet e 120 :: quiet e 124 :: copyLog e a (i+1) n

def appendLog (e : Env) (a : Args) :=
  quiet e 64 :: quiet e 68 :: writeLog e 72 (dest a 0) :: quiet e 76 :: writeLog e 80 (dest a 1) :: readLog e 84 (a.event+32) :: writeLog e 88 (dest a 2) :: readLog e 92 (a.event+24) :: writeLog e 96 (dest a 3) :: quiet e 100 :: copyLog e a 4 (words a-4)

def roomLog (e : Env) (a : Args) :=
  readLog e 36 (a.event+0) :: quiet e 40 :: readLog e 44 (a.out+16) :: readLog e 48 (a.out+0) :: quiet e 52 :: quiet e 56 :: quiet e 60 :: if ¬Room a then short e else appendLog e a

def sizeLog (e : Env) (a : Args) :=
  readLog e 24 (a.event+56) :: quiet e 28 :: quiet e 32 :: if 1280 < a.size then hit e a else roomLog e a

def socketLog (e : Env) (a : Args) :=
  readLog e 12 (a.event+16) :: readLog e 16 (a.socket) :: quiet e 20 :: if a.source ≠ a.target then miss e a else sizeLog e a

def footprint (e : Env) (a : Args) :=
  readLog e 0 (a.event+8) :: quiet e 4 :: quiet e 8 :: if a.kind ≠ 24 then miss e a else socketLog e a

attribute [local irreducible] u64At record padded
private theorem consume (ha : admitted e m a) (he : Entry m a)
    (s136 : CPU) (H136 : Ready e (shape a) 136 u s136) (flag : s136.reg 13 = addr a.flag)
    (post : ∀ f, Write s136.mem a.flag 1 f → Post m a 0 f) :
    Runs e m a u s136 (hit e a) := by
  obtain ⟨u140,f136,H140⟩ := setReg (s := s136) H136 (by decide) (by unfold lengthOf;decide) (addi 5 0 1)
    (by cases shape a <;> decide) (decode136 _ _ H136.board) (retireAddi _ _ H136.agree H136.board _ _ _) rfl
    5 (addr 1) (by decide) (by
      rfl)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 5 (addr 1)
  have W140 : Output a (a.flag) := flagCell he
  obtain ⟨u144,f140,H144,w140⟩ := write ha (s := s140) H140 (by decide) (by unfold lengthOf;decide)
    5 13 0 (a.flag) (1) (by change s136.reg 13 + 0#64 = _;rw [flag,BitVec.add_zero]) (rfl)
    W140.fit W140.aligned (outRam ha W140) (by decide) W140.allow (by cases shape a <;> decide) (decode140 _ _ H140.board)
  let s144 := {cpuAdvance s140 4 with mem := store64Mem s140.mem (addr (a.flag)) (addr (1))}
  exact f136.pre (f140.pre (finish ha H144 (by decide : 0 < 2^64) (post _ w140) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode144 _ _ H144.board) (decode148 _)))

private theorem ignoreEvent (ha : admitted e m a) (he : Entry m a)
    (s152 : CPU) (H152 : Ready e (shape a) 152 u s152) (flag : s152.reg 13 = addr a.flag)
    (post : ∀ f, Write s152.mem a.flag 0 f → Post m a 0 f) :
    Runs e m a u s152 (miss e a) := by
  obtain ⟨u156,f152,H156⟩ := setReg (s := s152) H152 (by decide) (by unfold lengthOf;decide) (addi 5 0 0)
    (by cases shape a <;> decide) (decode152 _ _ H152.board) (retireAddi _ _ H152.agree H152.board _ _ _) rfl
    5 (addr 0) (by decide) (by
      rfl)
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 5 (addr 0)
  have W156 : Output a (a.flag) := flagCell he
  obtain ⟨u160,f156,H160,w156⟩ := write ha (s := s156) H156 (by decide) (by unfold lengthOf;decide)
    5 13 0 (a.flag) (0) (by change s152.reg 13 + 0#64 = _;rw [flag,BitVec.add_zero]) (rfl)
    W156.fit W156.aligned (outRam ha W156) (by decide) W156.allow (by cases shape a <;> decide) (decode156 _ _ H156.board)
  let s160 := {cpuAdvance s156 4 with mem := store64Mem s156.mem (addr (a.flag)) (addr (0))}
  exact f152.pre (f156.pre (finish ha H160 (by decide : 0 < 2^64) (post _ w156) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode160 _ _ H160.board) (decode164 _)))

private theorem publishSize (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s128 : CPU) (H128 : Ready e (shape a) 128 u s128)
    (c : Copied m s128.mem a (words a))
    (out : s128.reg 12 = addr a.out) (flag : s128.reg 13 = addr a.flag)
    (used : s128.reg 29 = addr a.used) (len : s128.reg 7 = addr (record a)) :
    Runs e m a u s128 (copyLog e a i 0) := by
  obtain ⟨u132,f128,H132⟩ := setReg (s := s128) H128 (by decide) (by unfold lengthOf;decide) (alu 29 29 7 .ADD)
    (by cases shape a <;> decide) (decode128 _ _ H128.board) (retireAdd _ _ H128.agree H128.board _ _ _) rfl
    29 (addr (a.used+record a)) (by decide) (by
      change cpuPut _ 29 (s128.reg 29 + s128.reg 7) = _;rw [used,len,← BitVec.ofNat_add])
    (ev := quiet e 128) (Event.mk.injEq .. |>.mpr ⟨H128.pc,H128.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s128 4) 29 (addr (a.used+record a))
  have W132 : Output a (a.out+16) := usedCell he yes ok
  obtain ⟨u136,f132,H136,w132⟩ := write ha (s := s132) H132 (by decide) (by unfold lengthOf;decide)
    29 12 16 (a.out+16) (a.used+record a) (by change s128.reg 12 + addr 16 = _;rw [out,← BitVec.ofNat_add]) (rfl)
    W132.fit W132.aligned (outRam ha W132) (he.usedBound ok) W132.allow (by cases shape a <;> decide) (decode132 _ _ H132.board)
  let s136 := {cpuAdvance s132 4 with mem := store64Mem s132.mem (addr (a.out+16)) (addr (a.used+record a))}
  exact f128.pre (f132.pre (consume ha he s136 H136 flag (fun _ w => c.finish he yes ok w132 w)))

private theorem copy (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (n : Nat) (sum : i+(n+1) = words a) (lo : 4 ≤ i)
    (s104 : CPU) (H104 : Ready e (shape a) 104 u s104)
    (c : Copied m s104.mem a i)
    (event : s104.reg 10 = addr a.event) (out : s104.reg 12 = addr a.out)
    (flag : s104.reg 13 = addr a.flag) (used : s104.reg 29 = addr a.used)
    (len : s104.reg 7 = addr (record a)) (start : s104.reg 30 = addr (dst a))
    (idx : s104.reg 31 = addr (i*8)) :
    Runs e m a u s104 (copyLog e a i (n+1)) := by
  have k := yes.1.1
  induction n using Nat.strongRecOn generalizing i u s104 with
  | ind n ih =>
  have hi : i < words a := by omega
  obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (alu 28 10 31 .ADD)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireAdd _ _ H104.agree H104.board _ _ _) rfl
    28 (addr (a.event + i*8)) (by decide) (by
      change cpuPut _ 28 (s104.reg 10 + s104.reg 31) = _;rw [event,idx,← BitVec.ofNat_add])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 28 (addr (a.event + i*8))
  have R108 : Input a (src a i) := srcCell he k hi
  obtain ⟨u112,f108,H112⟩ := read ha (s := s108) H108 (by decide) (by unfold lengthOf;decide)
    28 (src a i) 8 0 R108.fit R108.aligned (window ha he R108) R108.allow 5 (by decide) 8
    (by change addr (a.event + i*8) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_zero];rfl) (by decide) (by cases shape a <;> decide) (decode108 _ _ H108.board)
  have value108 : u64At s108.mem (src a i+0) = u64At m (src a i) := by
    exact loadSource c he k ok hi
  rw [value108] at f108 H112
  let s112 := cpuPut (cpuAdvance s108 4) 5 (addr (u64At m (src a i)))
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (alu 14 30 31 .ADD)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAdd _ _ H112.agree H112.board _ _ _) rfl
    14 (addr (dest a i)) (by decide) (by
      change cpuPut _ 14 (s104.reg 30 + s104.reg 31) = _;rw [start,idx,← BitVec.ofNat_add];rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 14 (addr (dest a i))
  have W116 : Output a (dest a i) := destCell he yes ok hi
  obtain ⟨u120,f116,H120,w116⟩ := write ha (s := s116) H116 (by decide) (by unfold lengthOf;decide)
    5 14 0 (dest a i) (u64At m (src a i)) (by change addr (dest a i) + 0#64 = _;rw [BitVec.add_zero]) (rfl)
    W116.fit W116.aligned (outRam ha W116) (SeenSize.u64At_lt _ _) W116.allow (by cases shape a <;> decide) (decode116 _ _ H116.board)
  let s120 := {cpuAdvance s116 4 with mem := store64Mem s116.mem (addr (dest a i)) (addr (u64At m (src a i)))}
  obtain ⟨u124,f120,H124⟩ := setReg (s := s120) H120 (by decide) (by unfold lengthOf;decide) (addi 31 31 8)
    (by cases shape a <;> decide) (decode120 _ _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    31 (addr ((i+1)*8)) (by decide) (by
      change cpuPut _ 31 (s104.reg 31 + addr 8) = _;rw [idx,addEight])
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 31 (addr ((i+1)*8))
  have taken124 : s124.pc + (8172 : BitVec 13).signExtend 64 = pcAt e 104 := by
    rw [show s124.pc = pcAt e 124 from H124.pc,pcAt,BitVec.add_assoc];rfl
  have cpu124 : cpuStep s124 (br 31 7 8172 .BNE) = {s124 with pc := pcAt e (if i+1 < words a then 104 else 128)} := by
    have eq : (s124.reg 31 ≠ s124.reg 7) ↔ i+1 < words a := by
      rw [show s124.reg 7 = addr (record a) from len];exact limitEq he k (Nat.succ_le_of_lt hi)
    change (if decide (s124.reg 31 ≠ s124.reg 7) then {s124 with pc := s124.pc + (8172 : BitVec 13).signExtend 64} else cpuAdvance s124 4) = _
    simp only [decide_eq_true_eq,eq,taken124]
    split
    · rfl
    · exact congrArg (fun p => {s124 with pc := p}) (advanceAt (s := s124) H124.pc 4)
  obtain ⟨u128,f124,H128⟩ := branch (s := s124) H124 (by decide) (by unfold lengthOf;decide) (br 31 7 8172 .BNE)
    (by cases shape a <;> decide) (decode124 _ _ H124.board) (retireBne _ s124 H124.agree H124.board 31 7 8172 (by decide) (H124.even (by decide) (by unfold lengthOf;decide))) rfl (if i+1 < words a then 104 else 128) cpu124 rfl

  generalize pcAt e (if i+1 < words a then 104 else 128) = pc124 at f124 H128
  let s128 := {s124 with pc := pc124}
  change Ready e (shape a) (if i+1 < words a then 104 else 128) u128 s128 at H128
  refine f104.pre (f108.pre (f112.pre (f116.pre (f120.pre (f124.pre (?_))))))
  have c' : Copied m s128.mem a (i+1) := c.push he ok hi (payload m a lo) w116
  cases n with
  | zero =>
    have stop : i+1 = words a := sum
    rw [ite_eq_right (by omega : ¬i+1 < words a)] at H128
    rw [stop] at c'
    exact publishSize (i := i+1) ha he yes ok s128 H128 c' out flag used len
  | succ r =>
    rw [ite_eq_left (by omega : i+1 < words a)] at H128
    exact ih r (by omega) (i := i+1) (by omega) (by omega) s128 H128 c' event out flag used len start rfl

private theorem endpoint (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s84 : CPU) (H84 : Ready e (shape a) 84 u s84) (c2 : Copied m s84.mem a 2)
    (start : s84.reg 30 = addr (dst a))
    (event : s84.reg 10 = addr a.event) (out : s84.reg 12 = addr a.out)
    (flag : s84.reg 13 = addr a.flag) (used : s84.reg 29 = addr a.used)
    (len : s84.reg 7 = addr (record a)) :
    Runs e m a u s84 (readLog e 84 (a.event+32) :: writeLog e 88 (dest a 2) :: readLog e 92 (a.event+24) :: writeLog e 96 (dest a 3) :: quiet e 100 :: copyLog e a 4 (words a-4)) := by
  have k := yes.1.1
  have R84 : Input a (a.event+32) := eventCell he 32 (by decide) (by have := bodyRoom he k;omega)
  obtain ⟨u88,f84,H88⟩ := read ha (s := s84) H84 (by decide) (by unfold lengthOf;decide)
    10 (a.event+32) 8 0 R84.fit R84.aligned (window ha he R84) R84.allow 5 (by decide) 32
    (by change s84.reg 10 + addr 32 = _;rw [event,← BitVec.ofNat_add,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode84 _ _ H84.board)
  have value84 : u64At s84.mem (a.event+32+0) = u64At m (a.event+32) := by
    exact c2.load he ok (by unfold words;omega) (d := 32) (by have := bodyRoom he k;omega)
  rw [value84] at f84 H88
  let s88 := cpuPut (cpuAdvance s84 4) 5 (addr (u64At m (a.event+32)))
  have W88 : Output a (dest a 2) := destCell he yes ok (by unfold words;omega)
  obtain ⟨u92,f88,H92,w88⟩ := write ha (s := s88) H88 (by decide) (by unfold lengthOf;decide)
    5 30 16 (dest a 2) (u64At m (a.event+32)) (by change s84.reg 30 + addr 16 = _;rw [start,← BitVec.ofNat_add];rfl) (rfl)
    W88.fit W88.aligned (outRam ha W88) (SeenSize.u64At_lt _ _) W88.allow (by cases shape a <;> decide) (decode88 _ _ H88.board)
  let s92 := {cpuAdvance s88 4 with mem := store64Mem s88.mem (addr (dest a 2)) (addr (u64At m (a.event+32)))}
  have c3 : Copied m s92.mem a 3 := c2.push he ok (by unfold words;omega) (port m a) w88
  have R92 : Input a (a.event+24) := eventCell he 24 (by decide) (by have := bodyRoom he k;omega)
  obtain ⟨u96,f92,H96⟩ := read ha (s := s92) H92 (by decide) (by unfold lengthOf;decide)
    10 (a.event+24) 8 0 R92.fit R92.aligned (window ha he R92) R92.allow 5 (by decide) 24
    (by change s84.reg 10 + addr 24 = _;rw [event,← BitVec.ofNat_add,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  have value92 : u64At s92.mem (a.event+24+0) = u64At m (a.event+24) := by
    exact c3.load he ok (by unfold words;omega) (d := 24) (by have := bodyRoom he k;omega)
  rw [value92] at f92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 5 (addr (u64At m (a.event+24)))
  have W96 : Output a (dest a 3) := destCell he yes ok (by unfold words;omega)
  obtain ⟨u100,f96,H100,w96⟩ := write ha (s := s96) H96 (by decide) (by unfold lengthOf;decide)
    5 30 24 (dest a 3) (u64At m (a.event+24)) (by change s84.reg 30 + addr 24 = _;rw [start,← BitVec.ofNat_add];rfl) (rfl)
    W96.fit W96.aligned (outRam ha W96) (SeenSize.u64At_lt _ _) W96.allow (by cases shape a <;> decide) (decode96 _ _ H96.board)
  let s100 := {cpuAdvance s96 4 with mem := store64Mem s96.mem (addr (dest a 3)) (addr (u64At m (a.event+24)))}
  have c4 : Copied m s100.mem a 4 := c3.push he ok (by unfold words;omega) (family m a) w96
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (addi 31 0 32)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    31 (addr (4*8)) (by decide) (by
      rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 31 (addr (4*8))
  refine f84.pre (f88.pre (f92.pre (f96.pre (f100.pre (?_)))))
  have ww : words a-4 = words a-5+1 := by unfold words;omega
  rw [ww]
  exact copy ha he yes ok (words a-5) (i := 4) (by unfold words;omega) (by decide)
    s104 H104 c4 event out flag used len start rfl

private theorem appendEvent (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s64 : CPU) (H64 : Ready e (shape a) 64 u s64) (mem : s64.mem = m)
    (event : s64.reg 10 = addr a.event) (out : s64.reg 12 = addr a.out)
    (flag : s64.reg 13 = addr a.flag) (used : s64.reg 29 = addr a.used)
    (len : s64.reg 7 = addr (record a)) :
    Runs e m a u s64 (appendLog e a) := by
  have k := yes.1.1
  have c0 : Copied m s64.mem a 0 := by rw [mem];exact AppDvDatagram.empty m a
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (alu 30 12 29 .ADD)
    (by cases shape a <;> decide) (decode64 _ _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    30 (addr (a.out+a.used)) (by decide) (by
      change cpuPut _ 30 (s64.reg 12 + s64.reg 29) = _;rw [out,used,← BitVec.ofNat_add])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 30 (addr (a.out+a.used))
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (addi 30 30 24)
    (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    30 (addr (dst a)) (by decide) (by
      change cpuPut _ 30 (addr (a.out+a.used) + addr 24) = _;rw [← BitVec.ofNat_add];rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 30 (addr (dst a))
  have W72 : Output a (dest a 0) := destCell he yes ok (by unfold words;omega)
  obtain ⟨u76,f72,H76,w72⟩ := write ha (s := s72) H72 (by decide) (by unfold lengthOf;decide)
    7 30 0 (dest a 0) (record a) (by change addr (dst a) + addr 0 = _;rw [← BitVec.ofNat_add];rfl) (len)
    W72.fit W72.aligned (outRam ha W72) (recordBound he k) W72.allow (by cases shape a <;> decide) (decode72 _ _ H72.board)
  let s76 := {cpuAdvance s72 4 with mem := store64Mem s72.mem (addr (dest a 0)) (addr (record a))}
  have c1 : Copied m s76.mem a 1 := c0.push he ok (by unfold words;omega) (rfl) w72
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (addi 5 0 1)
    (by cases shape a <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    5 (addr 1) (by decide) (by
      rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr 1)
  have W80 : Output a (dest a 1) := destCell he yes ok (by unfold words;omega)
  obtain ⟨u84,f80,H84,w80⟩ := write ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    5 30 8 (dest a 1) (1) (by change addr (dst a) + addr 8 = _;rw [← BitVec.ofNat_add];rfl) (rfl)
    W80.fit W80.aligned (outRam ha W80) (by decide) W80.allow (by cases shape a <;> decide) (decode80 _ _ H80.board)
  let s84 := {cpuAdvance s80 4 with mem := store64Mem s80.mem (addr (dest a 1)) (addr (1))}
  have c2 : Copied m s84.mem a 2 := c1.push he ok (by unfold words;omega) (rfl) w80
  exact f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (endpoint ha he yes ok s84 H84 c2 rfl event out flag used len)))))

private theorem checkRoom (ha : admitted e m a) (he : Entry m a) (yes : Wanted a)
    (s36 : CPU) (H36 : Ready e (shape a) 36 u s36) (mem : s36.mem = m)
    (event : s36.reg 10 = addr a.event)
    (out : s36.reg 12 = addr a.out) (flag : s36.reg 13 = addr a.flag) :
    Runs e m a u s36 (roomLog e a) := by
  have k := yes.1.1
  have R36 : Input a (a.event+0) := eventCell he 0 (by decide) (by have := he.extent;omega)
  obtain ⟨u40,f36,H40⟩ := read ha (s := s36) H36 (by decide) (by unfold lengthOf;decide)
    10 (a.event+0) 8 0 R36.fit R36.aligned (window ha he R36) R36.allow 7 (by decide) 0
    (by change s36.reg 10 + addr 0 = _;rw [event,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode36 _ _ H36.board)
  have value36 : u64At s36.mem (a.event+0+0) = a.bytes := by
    change u64At s36.mem _ = _;rw [mem];exact he.bytesEq
  rw [value36] at f36 H40
  let s40 := cpuPut (cpuAdvance s36 4) 7 (addr (a.bytes))
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (addi 7 7 4088)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    7 (addr (record a)) (by decide) (by
      change cpuPut _ 7 (addr a.bytes + (-8#64)) = _;rw [← sizeEq he k,BitVec.sub_eq_add_neg])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 7 (addr (record a))
  have R44 : Input a (a.out+16) := header he 16 (by decide)
  obtain ⟨u48,f44,H48⟩ := read ha (s := s44) H44 (by decide) (by unfold lengthOf;decide)
    12 (a.out+16) 8 0 R44.fit R44.aligned (window ha he R44) R44.allow 29 (by decide) 16
    (by change s36.reg 12 + addr 16 = _;rw [out,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode44 _ _ H44.board)
  have value44 : u64At s44.mem (a.out+16+0) = a.used := by
    change u64At s36.mem _ = _;rw [mem];exact he.usedEq
  rw [value44] at f44 H48
  let s48 := cpuPut (cpuAdvance s44 4) 29 (addr (a.used))
  have R48 : Input a (a.out+0) := header he 0 (by decide)
  obtain ⟨u52,f48,H52⟩ := read ha (s := s48) H48 (by decide) (by unfold lengthOf;decide)
    12 (a.out+0) 8 0 R48.fit R48.aligned (window ha he R48) R48.allow 5 (by decide) 0
    (by change s36.reg 12 + addr 0 = _;rw [out,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode48 _ _ H48.board)
  have value48 : u64At s48.mem (a.out+0+0) = a.capacity := by
    change u64At s36.mem _ = _;rw [mem];exact he.capacityEq
  rw [value48] at f48 H52
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (a.capacity))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (addi 5 5 4072)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    5 (addr a.capacity - 24#64) (by decide) (by
      change cpuPut _ 5 (addr a.capacity + (-24#64)) = _;rw [BitVec.sub_eq_add_neg])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 5 (addr a.capacity - 24#64)
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (alu 5 5 29 .SUB)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireSub _ _ H56.agree H56.board _ _ _) rfl
    5 (addr (a.capacity-24-a.used)) (by decide) (by
      change cpuPut _ 5 (addr a.capacity - 24#64 - addr a.used) = _;rw [freeEq he])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 5 (addr (a.capacity-24-a.used))
  have taken60 : s60.pc + (108 : BitVec 13).signExtend 64 = pcAt e 168 := by
    rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu60 : cpuStep s60 (br 5 7 108 .BLTU) = {s60 with pc := pcAt e (if ¬Room a then 168 else 64)} := by
    have eq : ((s60.reg 5).toNat < (s60.reg 7).toNat) ↔ ¬Room a := by
      exact shortEq he k
    change (if decide ((s60.reg 5).toNat < (s60.reg 7).toNat) then {s60 with pc := s60.pc + (108 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,eq,taken60]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;decide) (br 5 7 108 .BLTU)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireBltu _ s60 H60.agree H60.board 5 7 108 (by
      rw [taken60]
      apply access0_of_mod2
      rw [pcAt,pcNat H60.code (by unfold lengthOf;decide)]
      have := H60.code.aligned
      omega)) rfl (if ¬Room a then 168 else 64) cpu60 rfl

  generalize pcAt e (if ¬Room a then 168 else 64) = pc60 at f60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e (shape a) (if ¬Room a then 168 else 64) u64 s64 at H64
  refine f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (?_)))))))
  by_cases bad : ¬Room a
  · rw [ite_eq_left bad] at H64 ⊢
    exact finish ha H64 (by decide : 1 < 2^64) (by change Post m a 1 s36.mem;rw [mem];exact reject m a yes bad) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl
      (decode168 _ _ H64.board) (decode172 _)
  rw [ite_eq_right bad] at H64 ⊢
  exact appendEvent ha he yes (Classical.byContradiction bad) s64 H64 mem event out flag rfl rfl

private theorem checkSize (ha : admitted e m a) (he : Entry m a) (route : Routed a)
    (s24 : CPU) (H24 : Ready e (shape a) 24 u s24) (mem : s24.mem = m)
    (event : s24.reg 10 = addr a.event)
    (out : s24.reg 12 = addr a.out) (flag : s24.reg 13 = addr a.flag) :
    Runs e m a u s24 (sizeLog e a) := by
  have k := route.1
  have R24 : Input a (a.event+56) := eventCell he 56 (by decide) (bodyRoom he k)
  obtain ⟨u28,f24,H28⟩ := read ha (s := s24) H24 (by decide) (by unfold lengthOf;decide)
    10 (a.event+56) 8 0 R24.fit R24.aligned (window ha he R24) R24.allow 5 (by decide) 56
    (by change s24.reg 10 + addr 56 = _;rw [event,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode24 _ _ H24.board)
  have value24 : u64At s24.mem (a.event+56+0) = a.size := by
    change u64At s24.mem _ = _;rw [mem];exact (he.datagram k).2.1
  rw [value24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 5 (addr (a.size))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (addi 6 0 1280)
    (by cases shape a <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    6 (addr 1280) (by decide) (by
      rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 6 (addr 1280)
  have taken32 : s32.pc + (104 : BitVec 13).signExtend 64 = pcAt e 136 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu32 : cpuStep s32 (br 6 5 104 .BLTU) = {s32 with pc := pcAt e (if 1280 < a.size then 136 else 36)} := by
    have eq : ((s32.reg 6).toNat < (s32.reg 5).toNat) ↔ 1280 < a.size := by
      change (addr 1280).toNat < (addr a.size).toNat ↔ _
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countBound he k),Nat.mod_eq_of_lt (by decide : 1280 < 2^64)]
    change (if decide ((s32.reg 6).toNat < (s32.reg 5).toNat) then {s32 with pc := s32.pc + (104 : BitVec 13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,eq,taken32]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 6 5 104 .BLTU)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireBltu _ s32 H32.agree H32.board 6 5 104 (by
      rw [taken32]
      apply access0_of_mod2
      rw [pcAt,pcNat H32.code (by unfold lengthOf;decide)]
      have := H32.code.aligned
      omega)) rfl (if 1280 < a.size then 136 else 36) cpu32 rfl

  generalize pcAt e (if 1280 < a.size then 136 else 36) = pc32 at f32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e (shape a) (if 1280 < a.size then 136 else 36) u36 s36 at H36
  refine f24.pre (f28.pre (f32.pre (?_)))
  by_cases large : 1280 < a.size
  · rw [ite_eq_left large] at H36 ⊢
    apply consume ha he s36 H36 flag
    intro f w
    apply dropped route large
    rw [← mem];exact w
  rw [ite_eq_right large] at H36 ⊢
  exact checkRoom ha he ⟨route,Nat.le_of_not_lt large⟩ s36 H36 mem event out flag

private theorem checkSocket (ha : admitted e m a) (he : Entry m a) (k : a.kind = 24)
    (s12 : CPU) (H12 : Ready e (shape a) 12 u s12) (mem : s12.mem = m)
    (event : s12.reg 10 = addr a.event) (socket : s12.reg 11 = addr a.socket)
    (out : s12.reg 12 = addr a.out) (flag : s12.reg 13 = addr a.flag) :
    Runs e m a u s12 (socketLog e a) := by
  have R12 : Input a (a.event+16) := eventCell he 16 (by decide) (by have := bodyRoom he k;omega)
  obtain ⟨u16,f12,H16⟩ := read ha (s := s12) H12 (by decide) (by unfold lengthOf;decide)
    10 (a.event+16) 8 0 R12.fit R12.aligned (window ha he R12) R12.allow 5 (by decide) 16
    (by change s12.reg 10 + addr 16 = _;rw [event,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode12 _ _ H12.board)
  have value12 : u64At s12.mem (a.event+16+0) = a.source := by
    change u64At s12.mem _ = _;rw [mem];exact (he.datagram k).1
  rw [value12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (a.source))
  have R16 : Input a (a.socket) := socketCell he
  obtain ⟨u20,f16,H20⟩ := read ha (s := s16) H16 (by decide) (by unfold lengthOf;decide)
    11 (a.socket) 8 0 R16.fit R16.aligned (window ha he R16) R16.allow 6 (by decide) 0
    (by change s12.reg 11 + addr 0 = _;rw [socket,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  have value16 : u64At s16.mem (a.socket+0) = a.target := by
    change u64At s12.mem _ = _;rw [mem];exact he.targetEq
  rw [value16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr (a.target))
  have taken20 : s20.pc + (132 : BitVec 13).signExtend 64 = pcAt e 152 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 5 6 132 .BNE) = {s20 with pc := pcAt e (if a.source ≠ a.target then 152 else 24)} := by
    have eq : (s20.reg 5 ≠ s20.reg 6) ↔ a.source ≠ a.target := by
      exact not_congr (eqSocket he k)
    change (if decide (s20.reg 5 ≠ s20.reg 6) then {s20 with pc := s20.pc + (132 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 5 6 132 .BNE)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireBne _ s20 H20.agree H20.board 5 6 132 (by decide) (H20.even (by decide) (by unfold lengthOf;decide))) rfl (if a.source ≠ a.target then 152 else 24) cpu20 rfl

  generalize pcAt e (if a.source ≠ a.target then 152 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if a.source ≠ a.target then 152 else 24) u24 s24 at H24
  refine f12.pre (f16.pre (f20.pre (?_)))
  by_cases no : a.source ≠ a.target
  · rw [ite_eq_left no] at H24 ⊢
    apply ignoreEvent ha he s24 H24 flag
    intro f w;apply skipped (fun h => no h.2);rw [← mem];exact w
  rw [ite_eq_right no] at H24 ⊢
  exact checkSize ha he ⟨k,Classical.byContradiction no⟩ s24 H24 mem event out flag

private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (event : s0.reg 10 = addr a.event) (socket : s0.reg 11 = addr a.socket)
    (out : s0.reg 12 = addr a.out) (flag : s0.reg 13 = addr a.flag) :
    Runs e m a u s0 (footprint e a) := by
  have R0 : Input a (a.event+8) := eventCell he 8 (by decide) he.extent
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 (a.event+8) 8 0 R0.fit R0.aligned (window ha he R0) R0.allow 5 (by decide) 8
    (by change s0.reg 10 + addr 8 = _;rw [event,← BitVec.ofNat_add] <;> rfl) (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have value0 : u64At s0.mem (a.event+8+0) = a.kind := by
    change u64At s0.mem _ = _;rw [mem];exact he.kindEq
  rw [value0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (a.kind))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (addi 6 0 24)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    6 (addr 24) (by decide) (by
      rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr 24)
  have taken8 : s8.pc + (144 : BitVec 13).signExtend 64 = pcAt e 152 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu8 : cpuStep s8 (br 5 6 144 .BNE) = {s8 with pc := pcAt e (if a.kind ≠ 24 then 152 else 12)} := by
    have eq : (s8.reg 5 ≠ s8.reg 6) ↔ a.kind ≠ 24 := by
      exact not_congr (eqKind he)
    change (if decide (s8.reg 5 ≠ s8.reg 6) then {s8 with pc := s8.pc + (144 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,eq,taken8]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 5 6 144 .BNE)
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireBne _ s8 H8.agree H8.board 5 6 144 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl (if a.kind ≠ 24 then 152 else 12) cpu8 rfl

  generalize pcAt e (if a.kind ≠ 24 then 152 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e (shape a) (if a.kind ≠ 24 then 152 else 12) u12 s12 at H12
  refine f0.pre (f4.pre (f8.pre (?_)))
  by_cases no : a.kind ≠ 24
  · rw [ite_eq_left no] at H12 ⊢
    apply ignoreEvent ha he s12 H12 flag
    intro f w;apply skipped (fun h => no h.1);rw [← mem];exact w
  rw [ite_eq_right no] at H12 ⊢
  exact checkSocket ha he (Classical.byContradiction no) s12 H12 mem event socket out flag

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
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
  have arg0 : s0.reg 10 = addr a.event := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.socket := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.flag := h.argRegs 3 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1 arg2 arg3
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_app_dv_datagram
