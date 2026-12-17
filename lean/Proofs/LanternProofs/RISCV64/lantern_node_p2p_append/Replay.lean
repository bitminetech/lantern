import LanternProofs.NodeP2pAppend
import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_node_p2p_append.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_p2p_append

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeP2pAppend
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.NodeP2pAppend
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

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
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 30 → r ≠ 31 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 30 ∧ r ≠ 31 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 30 → r ≠ 31 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 30 ∨ dst = 31 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11)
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
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 30 ∨ rd = 31 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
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

set_option maxHeartbeats 6000000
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
  have := c.loc
  have q : addr p = addr a.out + addr (p-a.out) := by
    rw [← BitVec.ofNat_add,show a.out+(p-a.out) = p by omega]
  rw [q];exact ha.2.2.offset (by omega)

variable {i j n : Nat} {tail : List Event}

def carry (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 88 (atIndex m a i) :: quiet e 92 :: quiet e 96 :: tail

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :
    Nat → Nat → List Event
  | _, 0 => tail
  | j, n+1 => readLog e 60 (src m a i j) :: quiet e 64 :: writeLog e 68 (dest m a i j) :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: copyLog e m a i tail (j+1) n

def packet (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 52 (atIndex m a i+16) :: quiet e 56 :: copyLog e m a i tail 0 (pieces m a i)

def classify (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 36 :: readLog e 40 (atIndex m a i+8) :: quiet e 44 :: quiet e 48 ::
    if kind m a i ≠ 8 then carry e m a i tail else packet e m a i (carry e m a i tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 32 :: writeLog e 100 (a.out+16) :: quiet e 104 :: quiet e 108 :: []
  | i, n+1 => quiet e 32 :: classify e m a i (scan e m a (i+1) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.out+16) :: readLog e 4 (a.out) :: quiet e 8 :: quiet e 12 :: readLog e 16 (a.query+8) :: quiet e 20 ::
    if ¬Enough a then quiet e 112 :: quiet e 116 :: []
    else readLog e 24 (a.query) :: quiet e 28 :: scan e m a 0 (count m a)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) : Prop :=
  ∀ {u : SailMachine} (s : CPU), Ready e (shape a) 32 u s →
    Copied m s.mem a (collect m a (i)) →
    s.reg 10 = addr a.table → s.reg 12 = addr a.out →
    s.reg 5 = addr (position m a i) → s.reg 6 = addr a.bytes →
    s.reg 29 = addr (usedAt m a (i) 0) →
    Runs e m a u s (tail)

private def Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) : Prop :=
  ∀ {u : SailMachine} (s : CPU), Ready e (shape a) 88 u s →
    Copied m s.mem a (collect m a (i+1)) →
    s.reg 10 = addr a.table → s.reg 12 = addr a.out →
    s.reg 5 = addr (position m a i) → s.reg 6 = addr a.bytes →
    s.reg 29 = addr (usedAt m a (i+1) 0) → s.reg 30 = addr (atIndex m a i) →
    Runs e m a u s (carry e m a i tail)

private theorem resume (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Chain e m a (i+1) tail) :
    Resume e m a i tail := by
  intro u s88 H88 c tab out pos len used cur
  have R88 : Input a (atIndex m a i) := lengthCell he hi
  obtain ⟨u92,f88,H92⟩ := read ha (s := s88) H88 (by decide) (by unfold lengthOf;decide)
    30 (atIndex m a i) 8 0 R88.fit R88.aligned (window ha he R88) R88.allow 31 (by decide) 0
    (by change s88.reg 30 + 0#64 = _;rw [cur,BitVec.add_zero,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode88 _ _ H88.board)
  have value88 : u64At s88.mem (atIndex m a i+0) = lengthAt m a i := by
    exact c.load he ok (lengthLe he hi) hi (d := 0) (by have := (he.valid hi).1;omega)
  rw [value88] at f88 H92
  let s92 := cpuPut (cpuAdvance s88 4) 31 (addr (lengthAt m a i))
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;decide) (alu 5 5 31 .ADD)
    (by cases shape a <;> decide) (decode92 _ _ H92.board) (retireAdd _ _ H92.agree H92.board _ _ _) rfl
    5 (addr (position m a (i+1))) (by decide) (by
      change cpuPut _ 5 (s88.reg 5 + addr (lengthAt m a i)) = _;rw [pos,← BitVec.ofNat_add,NodeP2pAppend.next])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 5 (addr (position m a (i+1)))
  have taken96 : s96.pc + (8128 : BitVec 13).signExtend 64 = pcAt e 32 := by
    rw [show s96.pc = pcAt e 96 from H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 0 0 8128 .BEQ) = {s96 with pc := pcAt e 32} := by
    have eq :  (s96.reg 0 = 0#64) := by
      rfl
    change (if decide (s96.reg 0 = 0#64) then {s96 with pc := s96.pc + (8128 : BitVec 13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,ite_eq_left eq]
    rw [taken96]
  obtain ⟨u100,f96,H100⟩ := branch (s := s96) H96 (by decide) (by unfold lengthOf;decide) (br 0 0 8128 .BEQ)
    (by cases shape a <;> decide) (decode96 _ _ H96.board) (retireBeq _ s96 H96.agree H96.board 0 0 8128 (by decide) (H96.even (by decide) (by unfold lengthOf;decide))) rfl 32 cpu96 rfl

  let s100 := {s96 with pc := pcAt e 32}
  exact f88.pre (f92.pre (f96.pre (cont s100 H100 c tab out rfl len used)))

private theorem copy (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (k : kind m a i = 8) (cont : Resume e m a i tail)
    {j : Nat} {u : SailMachine} (n : Nat) (sum : j+(n+1) = pieces m a i)
    (s60 : CPU) (H60 : Ready e (shape a) 60 u s60)
    (c : Copied m s60.mem a (partialWords m a i j))
    (tab : s60.reg 10 = addr a.table) (out : s60.reg 12 = addr a.out)
    (pos : s60.reg 5 = addr (position m a i)) (len : s60.reg 6 = addr a.bytes)
    (used : s60.reg 29 = addr (usedAt m a i j)) (cur : s60.reg 30 = addr (atIndex m a i))
    (ptr : s60.reg 28 = addr (src m a i j)) (left : s60.reg 7 = addr (leftBytes m a i j)) :
    Runs e m a u s60 (copyLog e m a i (carry e m a i tail) j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s60 with
  | ind n ih =>
  have hj : j < pieces m a i := by omega
  have R60 : Input a (src m a i j) := srcCell he hi k hj
  obtain ⟨u64,f60,H64⟩ := read ha (s := s60) H60 (by decide) (by unfold lengthOf;decide)
    28 (src m a i j) 8 0 R60.fit R60.aligned (window ha he R60) R60.allow 31 (by decide) 0
    (by change s60.reg 28 + 0#64 = _;rw [ptr,BitVec.add_zero,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode60 _ _ H60.board)
  have value60 : u64At s60.mem (src m a i j+0) = u64At m (src m a i j) := by
    exact c.source he ok hi k hj
  rw [value60] at f60 H64
  let s64 := cpuPut (cpuAdvance s60 4) 31 (addr (u64At m (src m a i j)))
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (alu 13 12 29 .ADD)
    (by cases shape a <;> decide) (decode64 _ _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    13 (addr (a.out+usedAt m a i j)) (by decide) (by
      change cpuPut _ 13 (s60.reg 12 + s60.reg 29) = _; rw [out,used,← BitVec.ofNat_add])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 13 (addr (a.out+usedAt m a i j))
  have W68 : Output a (dest m a i j) := destCell he ok hi k hj
  obtain ⟨u72,f68,H72,w68⟩ := write ha (s := s68) H68 (by decide) (by unfold lengthOf;decide)
    31 13 24 (dest m a i j) (u64At m (src m a i j)) (by change addr (a.out+usedAt m a i j) + addr 24 = _;rw [← BitVec.ofNat_add,dest,Nat.add_right_comm]) (rfl)
    W68.fit W68.aligned (outRam ha W68) (SeenSize.u64At_lt _ _) W68.allow (by cases shape a <;> decide) (decode68 _ _ H68.board)
  let s72 := {cpuAdvance s68 4 with mem := store64Mem s68.mem (addr (dest m a i j)) (addr (u64At m (src m a i j)))}
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (addi 28 28 8)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    28 (addr (src m a i (j+1))) (by decide) (by
      change cpuPut _ 28 (s60.reg 28 + addr 8) = _; rw [ptr,← BitVec.ofNat_add,nextSource])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 28 (addr (src m a i (j+1)))
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (addi 29 29 8)
    (by cases shape a <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    29 (addr (usedAt m a i (j+1))) (by decide) (by
      change cpuPut _ 29 (s60.reg 29 + addr 8) = _; rw [used,← BitVec.ofNat_add,nextUsed])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 29 (addr (usedAt m a i (j+1)))
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold lengthOf;decide) (addi 7 7 4088)
    (by cases shape a <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    7 (addr (leftBytes m a i (j+1))) (by decide) (by
      change cpuPut _ 7 (s60.reg 7 + (-8#64)) = _;rw [left,← leftStep hj,BitVec.sub_eq_add_neg])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 7 (addr (leftBytes m a i (j+1)))
  have taken84 : s84.pc + (8168 : BitVec 13).signExtend 64 = pcAt e 60 := by
    rw [show s84.pc = pcAt e 84 from H84.pc,pcAt,BitVec.add_assoc];rfl
  have cpu84 : cpuStep s84 (br 7 0 8168 .BNE) = {s84 with pc := pcAt e (if j+1 < pieces m a i then 60 else 88)} := by
    have eq : (s84.reg 7 ≠ 0#64) ↔ j+1 < pieces m a i := by
      exact leftNe he hi k (Nat.succ_le_of_lt hj)
    change (if decide (s84.reg 7 ≠ 0#64) then {s84 with pc := s84.pc + (8168 : BitVec 13).signExtend 64} else cpuAdvance s84 4) = _
    simp only [decide_eq_true_eq,eq,taken84]
    split
    · rfl
    · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
  obtain ⟨u88,f84,H88⟩ := branch (s := s84) H84 (by decide) (by unfold lengthOf;decide) (br 7 0 8168 .BNE)
    (by cases shape a <;> decide) (decode84 _ _ H84.board) (retireBne _ s84 H84.agree H84.board 7 0 8168 (by decide) (H84.even (by decide) (by unfold lengthOf;decide))) rfl (if j+1 < pieces m a i then 60 else 88) cpu84 rfl

  generalize pcAt e (if j+1 < pieces m a i then 60 else 88) = pc84 at f84 H88
  let s88 := {s84 with pc := pc84}
  change Ready e (shape a) (if j+1 < pieces m a i then 60 else 88) u88 s88 at H88
  refine f60.pre (f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (f84.pre (?_)))))))
  have c' : Copied m s88.mem a (partialWords m a i (j+1)) := c.advance he ok hi k hj w68
  cases n with
  | zero =>
    have stop : j+1 = pieces m a i := sum
    rw [ite_eq_right (by omega : ¬j+1 < pieces m a i)] at H88
    apply cont s88 H88 _ tab out pos len _ cur
    · rw [more,ite_eq_left k,← stop];exact c'
    · rw [taken _ _ _ k,← stop];rfl
  | succ r =>
    rw [ite_eq_left (by omega : j+1 < pieces m a i)] at H88
    exact ih r (by omega) (by omega : j+1+(r+1) = pieces m a i)
      s88 H88 c' tab out pos len rfl cur rfl rfl


private theorem enter (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Resume e m a i tail)
    (s52 : CPU) (H52 : Ready e (shape a) 52 u s52)
    (c : Copied m s52.mem a (collect m a i))
    (tab : s52.reg 10 = addr a.table) (out : s52.reg 12 = addr a.out)
    (pos : s52.reg 5 = addr (position m a i)) (len : s52.reg 6 = addr a.bytes)
    (used : s52.reg 29 = addr (usedAt m a i 0))
    (cur : s52.reg 30 = addr (atIndex m a i)) (k : kind m a i = 8) :
    Runs e m a u s52 (packet e m a i (carry e m a i tail)) := by
  have R52 : Input a (atIndex m a i+16) := innerCell he hi k
  obtain ⟨u56,f52,H56⟩ := read ha (s := s52) H52 (by decide) (by unfold lengthOf;decide)
    30 (atIndex m a i+16) 8 0 R52.fit R52.aligned (window ha he R52) R52.allow 7 (by decide) 16
    (by change s52.reg 30 + addr 16 = _;rw [cur,← BitVec.ofNat_add,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode52 _ _ H52.board)
  have value52 : u64At s52.mem (atIndex m a i+16+0) = inside m a i := by
    exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 16) (by have := (he.valid hi).2.2 k;omega)
  rw [value52] at f52 H56
  let s56 := cpuPut (cpuAdvance s52 4) 7 (addr (inside m a i))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (addi 28 30 16)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    28 (addr (src m a i 0)) (by decide) (by
      change cpuPut _ 28 (s52.reg 30 + addr 16) = _; rw [cur,← BitVec.ofNat_add];rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 28 (addr (src m a i 0))
  refine f52.pre (f56.pre (?_))
  have bound := (pieceBytes he hi k).1
  obtain ⟨n,hn⟩ : ∃ n, pieces m a i = n+1 := ⟨pieces m a i-1,by omega⟩
  rw [hn]
  exact copy ha he ok hi k cont (j := 0) n (by omega) s60 H60 (by rw [NodeP2pAppend.zero];exact c)
    tab out pos len used cur rfl (by rw [startLength he hi k];rfl)

private theorem inspect (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Resume e m a i tail)
    (s36 : CPU) (H36 : Ready e (shape a) 36 u s36)
    (c : Copied m s36.mem a (collect m a i))
    (tab : s36.reg 10 = addr a.table) (out : s36.reg 12 = addr a.out)
    (pos : s36.reg 5 = addr (position m a i)) (len : s36.reg 6 = addr a.bytes)
    (used : s36.reg 29 = addr (usedAt m a i 0)) :
    Runs e m a u s36 (classify e m a i tail) := by
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (alu 30 10 5 .ADD)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _) rfl
    30 (addr (atIndex m a i)) (by decide) (by
      change cpuPut _ 30 (s36.reg 10 + s36.reg 5) = _;rw [tab,pos,← BitVec.ofNat_add];rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 30 (addr (atIndex m a i))
  have R40 : Input a (atIndex m a i+8) := kindCell he hi
  obtain ⟨u44,f40,H44⟩ := read ha (s := s40) H40 (by decide) (by unfold lengthOf;decide)
    30 (atIndex m a i+8) 8 0 R40.fit R40.aligned (window ha he R40) R40.allow 31 (by decide) 8
    (by change addr (atIndex m a i) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_zero]) (by decide) (by cases shape a <;> decide) (decode40 _ _ H40.board)
  have value40 : u64At s40.mem (atIndex m a i+8+0) = kind m a i := by
    exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 8) (he.valid hi).1
  rw [value40] at f40 H44
  let s44 := cpuPut (cpuAdvance s40 4) 31 (addr (kind m a i))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;decide) (addi 31 31 4088)
    (by cases shape a <;> decide) (decode44 _ _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    31 (addr (kind m a i) + (-8#64)) (by decide) (by
      rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 31 (addr (kind m a i) + (-8#64))
  have taken48 : s48.pc + (40 : BitVec 13).signExtend 64 = pcAt e 88 := by
    rw [show s48.pc = pcAt e 48 from H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 31 0 40 .BNE) = {s48 with pc := pcAt e (if kind m a i ≠ 8 then 88 else 52)} := by
    have eq : (s48.reg 31 ≠ 0#64) ↔ kind m a i ≠ 8 := by
      exact kindDiff m a i
    change (if decide (s48.reg 31 ≠ 0#64) then {s48 with pc := s48.pc + (40 : BitVec 13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,eq,taken48]
    split
    · rfl
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u52,f48,H52⟩ := branch (s := s48) H48 (by decide) (by unfold lengthOf;decide) (br 31 0 40 .BNE)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireBne _ s48 H48.agree H48.board 31 0 40 (by decide) (H48.even (by decide) (by unfold lengthOf;decide))) rfl (if kind m a i ≠ 8 then 88 else 52) cpu48 rfl

  generalize pcAt e (if kind m a i ≠ 8 then 88 else 52) = pc48 at f48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e (shape a) (if kind m a i ≠ 8 then 88 else 52) u52 s52 at H52
  refine f36.pre (f40.pre (f44.pre (f48.pre (?_))))
  by_cases k : kind m a i ≠ 8
  · rw [ite_eq_left k] at H52 ⊢
    exact cont s52 H52 (by rw [more,ite_eq_right k];exact c) tab out pos len
      (by rw [skip _ _ _ k];exact used) rfl
  · rw [ite_eq_right k] at H52 ⊢
    exact enter ha he ok hi cont s52 H52 c tab out pos len used rfl (Classical.byContradiction k)

private theorem done (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (s100 : CPU) (H100 : Ready e (shape a) 100 u s100)
    (c : Copied m s100.mem a (ref m a)) (out : s100.reg 12 = addr a.out)
    (used : s100.reg 29 = addr (usedAt m a (count m a) 0)) :
    Runs e m a u s100 [writeLog e 100 (a.out+16),quiet e 104,quiet e 108] := by
  have W100 : Output a (a.out+16) := usedCell he
  obtain ⟨u104,f100,H104,w100⟩ := write ha (s := s100) H100 (by decide) (by unfold lengthOf;decide)
    29 12 16 (a.out+16) (a.used+a.added) (by change s100.reg 12 + addr 16 = _;rw [out,← BitVec.ofNat_add]) (by rw [used,endUsed he])
    W100.fit W100.aligned (outRam ha W100) (endBound he ok) W100.allow (by cases shape a <;> decide) (decode100 _ _ H100.board)
  let s104 := {cpuAdvance s100 4 with mem := store64Mem s100.mem (addr (a.out+16)) (addr (a.used+a.added))}
  exact f100.pre (finish ha H104 (by decide : 0 < 2^64) (c.finish he ok w100) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode104 _ _ H104.board) (decode108 _))

private theorem loop (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (sum : i+n = count m a) : Chain e m a i (scan e m a i n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    intro u s32 H32 c tab out pos len used
    have taken32 : s32.pc + (68 : BitVec 13).signExtend 64 = pcAt e 100 := by
      rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
    have cpu32 : cpuStep s32 (br 5 6 68 .BEQ) = {s32 with pc := pcAt e 100} := by
      have eq :  (s32.reg 5 = s32.reg 6) := by
        rw [pos,len];exact (he.atEnd (Nat.le_refl _)).mpr rfl
      change (if decide (s32.reg 5 = s32.reg 6) then {s32 with pc := s32.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s32 4) = _
      simp only [decide_eq_true_eq,ite_eq_left eq]
      rw [taken32]
    obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 5 6 68 .BEQ)
      (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireBeq _ s32 H32.agree H32.board 5 6 68 (by decide) (H32.even (by decide) (by unfold lengthOf;decide))) rfl 100 cpu32 rfl

    let s36 := {s32 with pc := pcAt e 100}
    exact f32.pre (done ha he ok s36 H36 c out used)
  | succ n ih =>
    intro u s32 H32 c tab out pos len used
    have hi : i < count m a := by omega
    have taken32 : s32.pc + (68 : BitVec 13).signExtend 64 = pcAt e 100 := by
      rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
    have cpu32 : cpuStep s32 (br 5 6 68 .BEQ) = {s32 with pc := pcAt e 36} := by
      have eq : ¬(s32.reg 5 = s32.reg 6) := by
        rw [pos,len,he.atEnd (Nat.le_of_lt hi)];omega
      change (if decide (s32.reg 5 = s32.reg 6) then {s32 with pc := s32.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s32 4) = _
      simp only [decide_eq_true_eq,ite_eq_right eq]
      exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
    obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 5 6 68 .BEQ)
      (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireBeq _ s32 H32.agree H32.board 5 6 68 (by decide) (H32.even (by decide) (by unfold lengthOf;decide))) rfl 36 cpu32 rfl

    let s36 := {s32 with pc := pcAt e 36}
    exact f32.pre (inspect ha he ok hi (resume ha he ok hi (ih (i := i+1) (by omega)))
      s36 H36 c tab out pos len used)

private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (tab : s0.reg 10 = addr a.table) (qry : s0.reg 11 = addr a.query)
    (out : s0.reg 12 = addr a.out) : Runs e m a u s0 (footprint e m a) := by
  have R0 : Input a (a.out+16) := header he 16 (by decide)
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    12 (a.out+16) 8 0 R0.fit R0.aligned (window ha he R0) R0.allow 29 (by decide) 16
    (by change s0.reg 12 + addr 16 = _;rw [out,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have value0 : u64At s0.mem (a.out+16+0) = a.used := by
    change u64At s0.mem _ = _;rw [mem];exact he.usedEq
  rw [value0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 29 (addr (a.used))
  have R4 : Input a (a.out) := header he 0 (by decide)
  obtain ⟨u8,f4,H8⟩ := read ha (s := s4) H4 (by decide) (by unfold lengthOf;decide)
    12 (a.out) 8 0 R4.fit R4.aligned (window ha he R4) R4.allow 5 (by decide) 0
    (by change s0.reg 12 + addr 0 = _;rw [out,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode4 _ _ H4.board)
  have value4 : u64At s4.mem (a.out+0) = a.capacity := by
    change u64At s0.mem _ = _;rw [mem];exact he.capacityEq
  rw [value4] at f4 H8
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (a.capacity))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;decide) (addi 5 5 4072)
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    5 (addr a.capacity - 24#64) (by decide) (by
      change cpuPut _ 5 (addr a.capacity + (-24#64)) = _;rw [BitVec.sub_eq_add_neg])
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr a.capacity - 24#64)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (alu 5 5 29 .SUB)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireSub _ _ H12.agree H12.board _ _ _) rfl
    5 (addr (a.capacity-24-a.used)) (by decide) (by
      change cpuPut _ 5 (addr a.capacity - 24#64 - addr a.used) = _; rw [freeEq he])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (a.capacity-24-a.used))
  have R16 : Input a (a.query+8) := query he 8 (by decide)
  obtain ⟨u20,f16,H20⟩ := read ha (s := s16) H16 (by decide) (by unfold lengthOf;decide)
    11 (a.query+8) 8 0 R16.fit R16.aligned (window ha he R16) R16.allow 7 (by decide) 8
    (by change s0.reg 11 + addr 8 = _;rw [qry,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  have value16 : u64At s16.mem (a.query+8+0) = a.added := by
    change u64At s0.mem _ = _;rw [mem];exact he.addedEq
  rw [value16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 7 (addr (a.added))
  have taken20 : s20.pc + (92 : BitVec 13).signExtend 64 = pcAt e 112 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 5 7 92 .BLTU) = {s20 with pc := pcAt e (if ¬Enough a then 112 else 24)} := by
    have eq : ((s20.reg 5).toNat < (s20.reg 7).toNat) ↔ ¬Enough a := by
      exact shortEq he
    change (if decide ((s20.reg 5).toNat < (s20.reg 7).toNat) then {s20 with pc := s20.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 5 7 92 .BLTU)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireBltu _ s20 H20.agree H20.board 5 7 92 (by
      rw [taken20]
      apply access0_of_mod2
      rw [pcAt,pcNat H20.code (by unfold lengthOf;decide)]
      have := H20.code.aligned
      omega)) rfl (if ¬Enough a then 112 else 24) cpu20 rfl

  generalize pcAt e (if ¬Enough a then 112 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if ¬Enough a then 112 else 24) u24 s24 at H24
  refine f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (?_))))))
  by_cases bad : ¬Enough a
  · rw [ite_eq_left bad] at H24 ⊢
    exact finish ha H24 (by decide : 1 < 2^64) (by change Post m a 1 s0.mem;rw [mem];exact reject m a bad) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl
      (decode112 _ _ H24.board) (decode116 _)
  rw [ite_eq_right bad] at H24 ⊢
  have R24 : Input a (a.query) := query he 0 (by decide)
  obtain ⟨u28,f24,H28⟩ := read ha (s := s24) H24 (by decide) (by unfold lengthOf;decide)
    11 (a.query) 8 0 R24.fit R24.aligned (window ha he R24) R24.allow 6 (by decide) 0
    (by change s0.reg 11 + addr 0 = _;rw [qry,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode24 _ _ H24.board)
  have value24 : u64At s24.mem (a.query+0) = a.bytes := by
    change u64At s0.mem _ = _;rw [mem];exact he.bytesEq
  rw [value24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 6 (addr (a.bytes))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (addi 5 0 0)
    (by cases shape a <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    5 (addr (position m a 0)) (by decide) (by
      rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (addr (position m a 0))
  exact f24.pre (f28.pre (loop ha he (Classical.byContradiction bad) (Nat.zero_add (count m a)) s32 H32
    (by change Copied m s0.mem a [];rw [mem];exact NodeP2pAppend.empty m a) tab out rfl rfl rfl))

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
  have arg0 : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1 arg2
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_p2p_append
