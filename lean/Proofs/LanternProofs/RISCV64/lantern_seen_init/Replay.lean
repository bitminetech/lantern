import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_seen_init.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenInit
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

private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : a.seen ≤ x) (hi : x+8 ≤ a.seen+a.extent) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.seen + addr (x-a.seen) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.offset (by omega)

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
open Lantern.Proofs.SeenSize (addr_exact loopCount loopCount_spec)
open lantern_seen_size (imm retireAndi retireBgeu)
open lantern_store_size (retireMultiply multiply)
open lantern_db_size (retireBeq mulhu_stride mul_stride)

private theorem addr_zero_iff {n : Nat} (hn : n < 2^64) : addr n = 0#64 ↔ n = 0 :=
  natEq n 0 hn (by decide)

def byteLog (e : Env) (p : Nat) : Event := ⟨pcAt e 244,e.cpu.reg 2,[⟨true,addr p,1⟩],none⟩

def suffix (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 260,quiet e 264]
  | n+1 => byteLog e (base a+ i) :: quiet e 248 :: quiet e 252 :: quiet e 256 :: suffix e a (i+1) n

def wipe (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 240 :: suffix e a i (tail a)
  | n+1 => writeLog e 224 (base a+ i) :: quiet e 228 :: quiet e 232 :: quiet e 236 :: wipe e a (i+8) n

private theorem writeByte (ha : admitted e m a) (he : Entry m a) (fit : need a ≤ a.extent)
    {i : Nat} (len : i < bytes a) (h : Ready e (shape a) 244 u s)
    (ptr : s.reg 5 = addr (base a+ i)) (done : Cleared m a i s.mem) :
    let post := writeMem1 s.mem (addr (base a+ i)) 0
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (byteLog e (base a+ i)) ∧ Ready e (shape a) 248 v dest ∧
      Cleared m a (i+1) post := by
  intro post dest
  have hb := he.bounds
  have hz := sizes fit
  have lim : base a+ i < 2^64 := by unfold base;omega
  have ram : RAMWindow (addr (base a+ i)) 1 := by
    rw [show addr (base a+ i) = addr a.seen + addr (112+ i) by rw [← BitVec.ofNat_add];unfold base;rw [Nat.add_assoc]]
    exact ha.2.2.2.offset (by omega)
  have loc : s.reg 5 + (0#12).signExtend 64 = addr (base a+ i) := by
    rw [ptr];exact BitVec.add_zero _
  have rt : Retired e.canRead u s 4 clearOne :=
    lantern_rlp_uint256.retireByte u s h.agree h.board 5 0 0 (loc.symm ▸ ram)
  have cpu : cpuStep s clearOne = dest := by
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 5 + (0#12).signExtend 64) 0} = _
    rw [loc]
  have obs : (⟨s.pc,s.reg 2,accesses s clearOne,none⟩ : Event) = byteLog e (base a+ i) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩
  have allow : ∀ q, Within (base a+ i) 1 q → Writable a q := by
    intro q hq;unfold Within base at hq;unfold Writable Within;omega
  have frame : ∀ q, ¬Within (base a+ i) 1 q → post q = s.mem q := by
    intro q hq
    apply ite_eq_right
    intro eq;apply hq;rw [eq];unfold Within;rw [addr_exact lim];omega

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

  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by unfold lengthOf;decide) _
    (by cases shape a <;> decide) (decode244 _ _ h.board) rt rfl cpu obs (j := 248)
    (advanceAt (s := s) (i := 244) h.pc 4) code h.saved
  refine ⟨v,frag,rdy,done.step he fit ?_ frame⟩
  intro q hq
  exact ite_eq_left (BitVec.eq_of_toNat_eq (by rw [addr_exact lim];unfold Within at hq;omega))

private theorem byteLoop {u : SailMachine} (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+1*(n+1) = bytes a)
    (s244 : CPU) (H244 : Ready e (shape a) 244 u s244) (done : Cleared m a i s244.mem)
    (ptr : s244.reg 5 = addr (base a+ i)) (cnt : s244.reg 6 = addr (1*(n+1))) :
    Runs e m a u s244 (suffix e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes fit
  obtain ⟨u248,f244,H248,next⟩ := writeByte ha he fit (by omega) H244 ptr done
  let s248 := {cpuAdvance s244 4 with mem := writeMem1 s244.mem (addr (base a+ i)) 0}
  obtain ⟨u252,f248,H252⟩ := setReg (s := s248) H248 (by decide) (by unfold lengthOf;decide) (addi 5 5 1)
    (by cases shape a <;> decide) (decode248 _ _ H248.board) (retireAddi _ _ H248.agree H248.board _ _ _) rfl
    5 (addr (base a+(i+1))) (by decide) (by
      change cpuPut _ 5 (s248.reg 5 + addr 1) = _
      rw [show s248.reg 5 = addr (base a+ i) from ptr,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e 248) (Event.mk.injEq .. |>.mpr ⟨H248.pc,H248.sp,rfl,rfl⟩)
  let s252 := cpuPut (cpuAdvance s248 4) 5 (addr (base a+(i+1)))
  obtain ⟨u256,f252,H256⟩ := setReg (s := s252) H252 (by decide) (by unfold lengthOf;decide) (addi 6 6 (-1))
    (by cases shape a <;> decide) (decode252 _ _ H252.board) (retireAddi _ _ H252.agree H252.board _ _ _) rfl
    6 (addr (1*n)) (by decide) (by
      change cpuPut _ 6 (s252.reg 6 + (-1)) = _
      rw [show s252.reg 6 = addr (1*(n+1)) from cnt,show 1*(n+1) = 1*n+1 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 252) (Event.mk.injEq .. |>.mpr ⟨H252.pc,H252.sp,rfl,rfl⟩)
  let s256 := cpuPut (cpuAdvance s252 4) 6 (addr (1*n))
  have taken256 : s256.pc + ((-12) : BitVec 13).signExtend 64 = pcAt e 244 := by
    rw [show s256.pc = pcAt e 256 from H256.pc,pcAt,BitVec.add_assoc];rfl
  have cpu256 : cpuStep s256 (br 6 0 (-12) .BNE) = {s256 with pc := pcAt e (if n ≠ 0 then 244 else 260)} := by
    have eq : (s256.reg 6 ≠ 0#64) ↔ n ≠ 0 := by
      change addr (1*n) ≠ 0#64 ↔ _
      rw [ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s256.reg 6 ≠ 0#64) then {s256 with pc := s256.pc + ((-12) : BitVec 13).signExtend 64} else cpuAdvance s256 4) = _
    simp only [decide_eq_true_eq,eq,taken256]
    split
    · rfl
    · exact congrArg (fun p => {s256 with pc := p}) (advanceAt (s := s256) H256.pc 4)
  obtain ⟨u260,f256,H260⟩ := branch (s := s256) H256 (by decide) (by unfold lengthOf;decide) (br 6 0 (-12) .BNE)
    (by cases shape a <;> decide) (decode256 _ _ H256.board)
    (retireBne _ s256 H256.agree H256.board 6 0 (-12) (by decide) (H256.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu256 rfl
  generalize pcAt e (if n ≠ 0 then 244 else 260) = pc256 at f256 H260
  let s260 := {s256 with pc := pc256}
  change Ready e (shape a) (if n ≠ 0 then 244 else 260) u260 s260 at H260
  rw [suffix]
  refine f244.pre (f248.pre (f252.pre (f256.pre ?_)))
  cases n with
  | zero =>
    rw [ite_eq_right (by simp)] at H260
    rw [show i+1 = bytes a by omega] at next
    exact finish ha H260 (by decide) (next.done he ok fit) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode260 _ _ H260.board) (decode264 _)
  | succ n =>
    rw [ite_eq_left (by omega)] at H260
    exact byteLoop ha he ok fit n (i+1) (by omega) s260 H260 next rfl rfl
termination_by n


private theorem remainder (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    {i : Nat} (len : i+tail a = bytes a)
    (s240 : CPU) (H240 : Ready e (shape a) 240 u s240) (done : Cleared m a i s240.mem)
    (ptr : s240.reg 5 = addr (base a+ i)) (cnt : s240.reg 6 = addr (tail a)) :
    Runs e m a u s240 (wipe e a i 0) := by
  have hz := sizes fit
  have taken240 : s240.pc + (20 : BitVec 13).signExtend 64 = pcAt e 260 := by
    rw [show s240.pc = pcAt e 240 from H240.pc,pcAt,BitVec.add_assoc];rfl
  have cpu240 : cpuStep s240 (br 6 0 20 .BEQ) = {s240 with pc := pcAt e (if tail a = 0 then 260 else 244)} := by
    have eq : (s240.reg 6 = 0#64) ↔ tail a = 0 := by
      rw [cnt,addr_zero_iff (by omega)]
    change (if decide (s240.reg 6 = 0#64) then {s240 with pc := s240.pc + (20 : BitVec 13).signExtend 64} else cpuAdvance s240 4) = _
    simp only [decide_eq_true_eq,eq,taken240]
    split
    · rfl
    · exact congrArg (fun p => {s240 with pc := p}) (advanceAt (s := s240) H240.pc 4)
  obtain ⟨u244,f240,H244⟩ := branch (s := s240) H240 (by decide) (by unfold lengthOf;decide) (br 6 0 20 .BEQ)
    (by cases shape a <;> decide) (decode240 _ _ H240.board)
    (retireBeq _ s240 H240.agree H240.board 6 0 20 (by decide) (H240.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu240 rfl
  generalize pcAt e (if tail a = 0 then 260 else 244) = pc240 at f240 H244
  let s244 := {s240 with pc := pc240}
  change Ready e (shape a) (if tail a = 0 then 260 else 244) u244 s244 at H244
  rw [wipe]
  refine f240.pre ?_
  cases ht : tail a with
  | zero =>
    rw [ite_eq_left ht] at H244
    rw [show i = bytes a by omega] at done
    exact finish ha H244 (by decide) (done.done he ok fit) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode260 _ _ H244.board) (decode264 _)
  | succ n =>
    rw [ite_eq_right (by omega)] at H244
    exact byteLoop ha he ok fit n i (by omega) s244 H244 done ptr
      (by rw [Nat.one_mul,← ht];exact cnt)

private theorem clearLoop {u : SailMachine} (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+8*(n+1)+tail a = bytes a) (al : i%8 = 0)
    (s224 : CPU) (H224 : Ready e (shape a) 224 u s224) (done : Cleared m a i s224.mem)
    (ptr : s224.reg 5 = addr (base a+ i)) (cnt : s224.reg 7 = addr (8*(n+1))) (rem : s224.reg 6 = addr (tail a)) :
    Runs e m a u s224 (wipe e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes fit
  obtain ⟨u228,f224,H228,w224⟩ := write ha (s := s224) H224 (by decide) (by unfold lengthOf;decide)
    0 5 0 (base a+ i) (0) (by change s224.reg 5 + addr 0 = _;rw [ptr,← BitVec.ofNat_add] <;> rfl)
    (rfl) (by unfold Fits;unfold base;omega) (by have := he.seenAligned;unfold base;omega)
    (stateRAM ha (by unfold base;omega) (by unfold base;omega)) (by omega)
    (by intro q hq;unfold Writable Within;unfold Within at hq;unfold base at hq;omega) (by cases shape a <;> decide) (decode224 _ _ H224.board)
  let s228 := {cpuAdvance s224 4 with mem := store64Mem s224.mem (addr (base a+ i)) (addr (0))}
  obtain ⟨u232,f228,H232⟩ := setReg (s := s228) H228 (by decide) (by unfold lengthOf;decide) (addi 5 5 8)
    (by cases shape a <;> decide) (decode228 _ _ H228.board) (retireAddi _ _ H228.agree H228.board _ _ _) rfl
    5 (addr (base a+(i+8))) (by decide) (by
      change cpuPut _ 5 (s228.reg 5 + addr 8) = _
      rw [show s228.reg 5 = addr (base a+ i) from ptr,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨H228.pc,H228.sp,rfl,rfl⟩)
  let s232 := cpuPut (cpuAdvance s228 4) 5 (addr (base a+(i+8)))
  obtain ⟨u236,f232,H236⟩ := setReg (s := s232) H232 (by decide) (by unfold lengthOf;decide) (addi 7 7 (-8))
    (by cases shape a <;> decide) (decode232 _ _ H232.board) (retireAddi _ _ H232.agree H232.board _ _ _) rfl
    7 (addr (8*n)) (by decide) (by
      change cpuPut _ 7 (s232.reg 7 + (-8)) = _
      rw [show s232.reg 7 = addr (8*(n+1)) from cnt,show 8*(n+1) = 8*n+8 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 232) (Event.mk.injEq .. |>.mpr ⟨H232.pc,H232.sp,rfl,rfl⟩)
  let s236 := cpuPut (cpuAdvance s232 4) 7 (addr (8*n))
  have taken236 : s236.pc + ((-12) : BitVec 13).signExtend 64 = pcAt e 224 := by
    rw [show s236.pc = pcAt e 236 from H236.pc,pcAt,BitVec.add_assoc];rfl
  have cpu236 : cpuStep s236 (br 7 0 (-12) .BNE) = {s236 with pc := pcAt e (if n ≠ 0 then 224 else 240)} := by
    have eq : (s236.reg 7 ≠ 0#64) ↔ n ≠ 0 := by
      change addr (8*n) ≠ 0#64 ↔ _
      rw [ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s236.reg 7 ≠ 0#64) then {s236 with pc := s236.pc + ((-12) : BitVec 13).signExtend 64} else cpuAdvance s236 4) = _
    simp only [decide_eq_true_eq,eq,taken236]
    split
    · rfl
    · exact congrArg (fun p => {s236 with pc := p}) (advanceAt (s := s236) H236.pc 4)
  obtain ⟨u240,f236,H240⟩ := branch (s := s236) H236 (by decide) (by unfold lengthOf;decide) (br 7 0 (-12) .BNE)
    (by cases shape a <;> decide) (decode236 _ _ H236.board)
    (retireBne _ s236 H236.agree H236.board 7 0 (-12) (by decide) (H236.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu236 rfl
  generalize pcAt e (if n ≠ 0 then 224 else 240) = pc236 at f236 H240
  let s240 := {s236 with pc := pc236}
  change Ready e (shape a) (if n ≠ 0 then 224 else 240) u240 s240 at H240
  have next := done.word he fit w224
  rw [wipe]
  refine f224.pre (f228.pre (f232.pre (f236.pre ?_)))
  cases n with
  | zero =>
    rw [ite_eq_right (by simp)] at H240
    exact remainder ha he ok fit (by omega) s240 H240 next rfl rem
  | succ n =>
    rw [ite_eq_left (by omega)] at H240
    exact clearLoop ha he ok fit n (i+8) (by omega) (by omega) s240 H240 next rfl rfl rem
termination_by n


private theorem lowBits {n : Nat} (h : n < 2^64) :
    addr n &&& 7#64 = addr (n%8) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,addr_exact h,addr_exact (show n%8 < 2^64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

private theorem maskBits {n : Nat} (h : n < 2^64) :
    addr n &&& (-8#64) = addr (n/8*8) := by
  have mask (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
    (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
  rw [mask,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    addr_exact h,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]

def success (e : Env) (a : Args) :=
  quiet e 152 :: writeLog e 156 (a.seen+8) :: writeLog e 160 (a.seen+16) :: writeLog e 164 (a.seen+24) :: writeLog e 168 (a.seen+32) :: writeLog e 172 (a.seen+40) :: writeLog e 176 (a.seen+48) :: writeLog e 180 (a.seen+56) :: writeLog e 184 (a.seen+64) :: writeLog e 188 (a.seen+72) :: writeLog e 192 (a.seen+80) :: writeLog e 196 (a.seen+88) :: writeLog e 200 (a.seen+96) :: writeLog e 204 (a.seen+104) :: quiet e 208 :: quiet e 212 :: quiet e 216 :: quiet e 220 :: wipe e a 0 (words a)

private theorem headerStep (ha : admitted e m a) (he : Entry m a) (fit : need a ≤ a.extent)
    (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (src : Reg) (off : Nat) (off8 : off%8 = 0) (lo : 8 ≤ off) (hi : off+8 ≤ 112)
    (filled : Filled m a off s.mem) (imm : BitVec 12) (sx : imm.signExtend 64 = addr off)
    (ptr : s.reg 11 = addr a.seen) (value : s.reg src = addr (headerWord a off))
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (publish src 11 imm)) :
    ∃ v t, Fragment e u s v t (writeLog e k (a.seen+off)) ∧ Ready e (shape a) (k+4) v t ∧
      Filled m a (off+8) t.mem ∧ ∀ j, t.reg j = s.reg j := by
  have hb := he.bounds
  have hz := sizes fit
  have hp := parts a
  have hal := he.seenAligned
  have bound : headerWord a off < 2^64 := by
    unfold headerWord;split <;> omega
  obtain ⟨v,fr,rdy,wr⟩ := write ha h even lim src 11 imm (a.seen+off) (headerWord a off)
    (by rw [ptr,sx,← BitVec.ofNat_add]) value (by unfold Fits;omega) (by omega)
    (stateRAM ha (by omega) (by omega)) bound
    (by intro q hq;unfold Writable Within;unfold Within at hq;omega) wide dec
  exact ⟨v,_,fr,rdy,filled.write he fit off8 lo hi wr,fun _ => rfl⟩

set_option maxHeartbeats 5000000 in
private theorem stage152 (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (s152 : CPU) (H152 : Ready e (shape a) 152 u s152) (mem : s152.mem = m)
    (x11 : s152.reg 11 = addr (a.seen))
    (x12 : s152.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x13 : s152.reg 13 = addr (keysAt a))
    (x14 : s152.reg 14 = addr (bitsAt a))
    (x15 : s152.reg 15 = addr (blocksAt a))
    (x16 : s152.reg 16 = addr (rootsAt a))
    (x17 : s152.reg 17 = addr (headersAt a))
    (x7 : s152.reg 7 = addr (a.extent))
    : Runs e m a u s152 (success e a) := by
  have hb := he.bounds
  have hp := parts a
  have hz := sizes fit
  have h8 : Filled m a 8 s152.mem := by rw [mem];exact SeenInit.initial m a
  obtain ⟨u156,f152,H156⟩ := setReg (s := s152) H152 (by decide) (by unfold lengthOf;decide) (addi 6 0 112)
    (by cases shape a <;> decide) (decode152 _ _ H152.board) (retireAddi _ _ H152.agree H152.board _ _ _) rfl
    6 (addr 112) (by decide) (by
      rfl)
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 6 (addr 112)
  obtain ⟨u160,s160,f156,H160,h16,x156r⟩ := headerStep ha he fit (s := s156) H156
    (by decide) (by unfold lengthOf;decide) 13 8 (by decide) (by decide) (by decide) h8 8 rfl
    (x11) (x13) (by cases shape a <;> decide) (decode156 _ _ H156.board)
  obtain ⟨u164,s164,f160,H164,h24,x160r⟩ := headerStep ha he fit (s := s160) H160
    (by decide) (by unfold lengthOf;decide) 0 16 (by decide) (by decide) (by decide) h16 16 rfl
    ((x156r 11).trans (x11)) (rfl) (by cases shape a <;> decide) (decode160 _ _ H160.board)
  obtain ⟨u168,s168,f164,H168,h32,x164r⟩ := headerStep ha he fit (s := s164) H164
    (by decide) (by unfold lengthOf;decide) 14 24 (by decide) (by decide) (by decide) h24 24 rfl
    ((x160r 11).trans ((x156r 11).trans (x11))) ((x160r 14).trans ((x156r 14).trans (x14))) (by cases shape a <;> decide) (decode164 _ _ H164.board)
  obtain ⟨u172,s172,f168,H172,h40,x168r⟩ := headerStep ha he fit (s := s168) H168
    (by decide) (by unfold lengthOf;decide) 0 32 (by decide) (by decide) (by decide) h32 32 rfl
    ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11)))) (rfl) (by cases shape a <;> decide) (decode168 _ _ H168.board)
  obtain ⟨u176,s176,f172,H176,h48,x172r⟩ := headerStep ha he fit (s := s172) H172
    (by decide) (by unfold lengthOf;decide) 15 40 (by decide) (by decide) (by decide) h40 40 rfl
    ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))) ((x168r 15).trans ((x164r 15).trans ((x160r 15).trans ((x156r 15).trans (x15))))) (by cases shape a <;> decide) (decode172 _ _ H172.board)
  obtain ⟨u180,s180,f176,H180,h56,x176r⟩ := headerStep ha he fit (s := s176) H176
    (by decide) (by unfold lengthOf;decide) 0 48 (by decide) (by decide) (by decide) h48 48 rfl
    ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11)))))) (rfl) (by cases shape a <;> decide) (decode176 _ _ H176.board)
  obtain ⟨u184,s184,f180,H184,h64,x180r⟩ := headerStep ha he fit (s := s180) H180
    (by decide) (by unfold lengthOf;decide) 17 56 (by decide) (by decide) (by decide) h56 56 rfl
    ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))))) ((x176r 17).trans ((x172r 17).trans ((x168r 17).trans ((x164r 17).trans ((x160r 17).trans ((x156r 17).trans (x17))))))) (by cases shape a <;> decide) (decode180 _ _ H180.board)
  obtain ⟨u188,s188,f184,H188,h72,x184r⟩ := headerStep ha he fit (s := s184) H184
    (by decide) (by unfold lengthOf;decide) 0 64 (by decide) (by decide) (by decide) h64 64 rfl
    ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11)))))))) (rfl) (by cases shape a <;> decide) (decode184 _ _ H184.board)
  obtain ⟨u192,s192,f188,H192,h80,x188r⟩ := headerStep ha he fit (s := s188) H188
    (by decide) (by unfold lengthOf;decide) 0 72 (by decide) (by decide) (by decide) h72 72 rfl
    ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))))))) (rfl) (by cases shape a <;> decide) (decode188 _ _ H188.board)
  obtain ⟨u196,s196,f192,H196,h88,x192r⟩ := headerStep ha he fit (s := s192) H192
    (by decide) (by unfold lengthOf;decide) 6 80 (by decide) (by decide) (by decide) h80 80 rfl
    ((x188r 11).trans ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11)))))))))) ((x188r 6).trans ((x184r 6).trans ((x180r 6).trans ((x176r 6).trans ((x172r 6).trans ((x168r 6).trans ((x164r 6).trans ((x160r 6).trans ((x156r 6).trans (rfl)))))))))) (by cases shape a <;> decide) (decode192 _ _ H192.board)
  obtain ⟨u200,s200,f196,H200,h96,x196r⟩ := headerStep ha he fit (s := s196) H196
    (by decide) (by unfold lengthOf;decide) 12 88 (by decide) (by decide) (by decide) h88 88 rfl
    ((x192r 11).trans ((x188r 11).trans ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))))))))) ((x192r 12).trans ((x188r 12).trans ((x184r 12).trans ((x180r 12).trans ((x176r 12).trans ((x172r 12).trans ((x168r 12).trans ((x164r 12).trans ((x160r 12).trans ((x156r 12).trans (x12))))))))))) (by cases shape a <;> decide) (decode196 _ _ H196.board)
  obtain ⟨u204,s204,f200,H204,h104,x200r⟩ := headerStep ha he fit (s := s200) H200
    (by decide) (by unfold lengthOf;decide) 16 96 (by decide) (by decide) (by decide) h96 96 rfl
    ((x196r 11).trans ((x192r 11).trans ((x188r 11).trans ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11)))))))))))) ((x196r 16).trans ((x192r 16).trans ((x188r 16).trans ((x184r 16).trans ((x180r 16).trans ((x176r 16).trans ((x172r 16).trans ((x168r 16).trans ((x164r 16).trans ((x160r 16).trans ((x156r 16).trans (x16)))))))))))) (by cases shape a <;> decide) (decode200 _ _ H200.board)
  obtain ⟨u208,s208,f204,H208,h112,x204r⟩ := headerStep ha he fit (s := s204) H204
    (by decide) (by unfold lengthOf;decide) 0 104 (by decide) (by decide) (by decide) h104 104 rfl
    ((x200r 11).trans ((x196r 11).trans ((x192r 11).trans ((x188r 11).trans ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))))))))))) (rfl) (by cases shape a <;> decide) (decode204 _ _ H204.board)
  obtain ⟨u212,f208,H212⟩ := setReg (s := s208) H208 (by decide) (by unfold lengthOf;decide) (addi 5 11 112)
    (by cases shape a <;> decide) (decode208 _ _ H208.board) (retireAddi _ _ H208.agree H208.board _ _ _) rfl
    5 (addr (base a)) (by decide) (by
      change cpuPut _ 5 (s208.reg 11 + addr 112) = _
      rw [show s208.reg 11 = addr a.seen from (x204r 11).trans ((x200r 11).trans ((x196r 11).trans ((x192r 11).trans ((x188r 11).trans ((x184r 11).trans ((x180r 11).trans ((x176r 11).trans ((x172r 11).trans ((x168r 11).trans ((x164r 11).trans ((x160r 11).trans ((x156r 11).trans (x11))))))))))))),← BitVec.ofNat_add];rfl)
    (ev := quiet e 208) (Event.mk.injEq .. |>.mpr ⟨H208.pc,H208.sp,rfl,rfl⟩)
  let s212 := cpuPut (cpuAdvance s208 4) 5 (addr (base a))
  obtain ⟨u216,f212,H216⟩ := setReg (s := s212) H212 (by decide) (by unfold lengthOf;decide) (addi 7 7 (-112))
    (by cases shape a <;> decide) (decode212 _ _ H212.board) (retireAddi _ _ H212.agree H212.board _ _ _) rfl
    7 (addr (bytes a)) (by decide) (by
      change cpuPut _ 7 (s212.reg 7 + (-112)) = _
      rw [show s212.reg 7 = addr a.extent from (x204r 7).trans ((x200r 7).trans ((x196r 7).trans ((x192r 7).trans ((x188r 7).trans ((x184r 7).trans ((x180r 7).trans ((x176r 7).trans ((x172r 7).trans ((x168r 7).trans ((x164r 7).trans ((x160r 7).trans ((x156r 7).trans (x7))))))))))))),show a.extent = bytes a+112 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
    (ev := quiet e 212) (Event.mk.injEq .. |>.mpr ⟨H212.pc,H212.sp,rfl,rfl⟩)
  let s216 := cpuPut (cpuAdvance s212 4) 7 (addr (bytes a))
  obtain ⟨u220,f216,H220⟩ := setReg (s := s216) H216 (by decide) (by unfold lengthOf;decide) (imm 6 7 7 .ANDI)
    (by cases shape a <;> decide) (decode216 _ _ H216.board) (retireAndi _ _ H216.agree H216.board _ _ _) rfl
    6 (addr (tail a)) (by decide) (by
      change cpuPut _ 6 (addr (bytes a) &&& 7#64) = _
      rw [lowBits (by omega)];rfl)
    (ev := quiet e 216) (Event.mk.injEq .. |>.mpr ⟨H216.pc,H216.sp,rfl,rfl⟩)
  let s220 := cpuPut (cpuAdvance s216 4) 6 (addr (tail a))
  obtain ⟨u224,f220,H224⟩ := setReg (s := s220) H220 (by decide) (by unfold lengthOf;decide) (imm 7 7 (-8) .ANDI)
    (by cases shape a <;> decide) (decode220 _ _ H220.board) (retireAndi _ _ H220.agree H220.board _ _ _) rfl
    7 (addr (8*words a)) (by decide) (by
      change cpuPut _ 7 (addr (bytes a) &&& (-8#64)) = _
      rw [maskBits (by omega),Nat.mul_comm 8];rfl)
    (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H220.pc,H220.sp,rfl,rfl⟩)
  let s224 := cpuPut (cpuAdvance s220 4) 7 (addr (8*words a))
  have run : Runs e m a u224 s224 (wipe e a 0 (words a)) := by
    generalize hh : words a = n
    cases n with
    | zero => omega
    | succ n =>
      exact clearLoop ha he ok fit n 0 (by omega) (by decide) s224 H224 (h112.ready he fit) rfl
        (by rw [← hh];rfl) rfl
  exact f152.pre (f156.pre (f160.pre (f164.pre (f168.pre (f172.pre (f176.pre (f180.pre (f184.pre (f188.pre (f192.pre (f196.pre (f200.pre (f204.pre (f208.pre (f212.pre (f216.pre (f220.pre (run))))))))))))))))))

def failure (e : Env) := [quiet e 268,quiet e 272]

def scan (e : Env) (rest : List Event) : Nat → List Event
  | 0 => quiet e 20 :: rest
  | i+1 => quiet e 20 :: quiet e 24 :: quiet e 28 :: scan e rest i

def path144 (e : Env) (a : Args) :=
  readLog e 144 (a.seen) :: quiet e 148 :: (if a.extent < need a then failure e else success e a)

def path132 (e : Env) (a : Args) :=
  readLog e 132 (a.room+24) :: quiet e 136 :: quiet e 140 :: (if 2^64 ≤ need a then failure e else path144 e a)

def path108 (e : Env) (a : Args) :=
  readLog e 108 (a.room+32) :: quiet e 112 :: quiet e 116 :: (if 2^64 ≤ a.roots*128 then failure e else quiet e 120 :: quiet e 124 :: quiet e 128 :: (if 2^64 ≤ headersAt a then failure e else path132 e a))

def path80 (e : Env) (a : Args) :=
  readLog e 80 (a.room+16) :: quiet e 84 :: quiet e 88 :: quiet e 92 :: (if 2^64 ≤ a.blocks*48 then failure e else quiet e 96 :: quiet e 100 :: quiet e 104 :: (if 2^64 ≤ rootsAt a then failure e else path108 e a))

def path32 (e : Env) (a : Args) :=
  quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: readLog e 52 (a.room+8) :: quiet e 56 :: quiet e 60 :: quiet e 64 :: (if 2^64 ≤ a.bits*320 then failure e else quiet e 68 :: quiet e 72 :: quiet e 76 :: (if 2^64 ≤ blocksAt a then failure e else path80 e a))

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.room) :: quiet e 4 :: quiet e 8 :: (if 2^31 ≤ a.keys then failure e else quiet e 12 :: quiet e 16 :: scan e (path32 e a) (loopCount a.keys))
private theorem badPart {a : Args} (ok : valid a) :
    a.bits*320 < 2^64 ∧ blocksAt a < 2^64 ∧ a.blocks*48 < 2^64 ∧ rootsAt a < 2^64 ∧
      a.roots*128 < 2^64 ∧ headersAt a < 2^64 ∧ need a < 2^64 := by
  have b : need a < 2^64 := ok.2
  have hp := parts a
  unfold headersAt rootsAt blocksAt at *
  omega

private theorem slotsBound (k : Nat) (hk : k < 2^31) :
    addr (SeenSize.indexSlots k*4+119) &&& (-8#64) = addr (112 + SeenSize.indexBytes k) := by
  have b := Lantern.Proofs.SeenSize.indexSlots_bound hk
  rw [maskBits (by omega)]
  congr 1
  unfold SeenSize.indexBytes SeenSize.indexStride roundUp8
  omega

private theorem failureRun (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (shape a) 268 u s) (mem : s.mem = m) (bad : ¬valid a ∨ a.extent < need a) :
    Runs e m a u s (failure e) := by
  exact finish ha h (by decide) (by rw [mem];exact reject he bad) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl (decode268 _ _ h.board) (decode272 _)

private theorem stage144 (ha : admitted e m a) (he : Entry m a) (ok : valid a)
    (s144 : CPU) (H144 : Ready e (shape a) 144 u s144) (mem : s144.mem = m)
    (x11 : s144.reg 11 = addr (a.seen))
    (x12 : s144.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x13 : s144.reg 13 = addr (keysAt a))
    (x14 : s144.reg 14 = addr (bitsAt a))
    (x15 : s144.reg 15 = addr (blocksAt a))
    (x16 : s144.reg 16 = addr (rootsAt a))
    (x17 : s144.reg 17 = addr (headersAt a))
    (x5 : s144.reg 5 = addr (need a))
    : Runs e m a u s144 (path144 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path144
  obtain ⟨u148,f144,H148⟩ := read ha (s := s144) H144 (by decide) (by unfold lengthOf;decide)
    11 a.seen 8 0 (by unfold Fits;omega) (by have := he.seenAligned;omega) (stateRAM ha (by omega) (by omega))
    (fun _ h => Or.inr h) 7 (by decide) 0
    (by change s144.reg 11 + addr 0 = _;rw [show s144.reg 11 = addr a.seen from x11,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode144 _ _ H144.board)
  have val144 : u64At s144.mem (a.seen+0) = a.extent := by
    rw [show s144.mem = m from mem];exact he.sizeEq
  rw [val144] at f144 H148
  let s148 := cpuPut (cpuAdvance s144 4) 7 (addr a.extent)
  have taken148 : s148.pc + (120 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s148.pc = pcAt e 148 from H148.pc,pcAt,BitVec.add_assoc];rfl
  have cpu148 : cpuStep s148 (br 7 5 120 .BLTU) = {s148 with pc := pcAt e (if a.extent < need a then 268 else 152)} := by
    have eq : ((s148.reg 7).toNat < (s148.reg 5).toNat) ↔ a.extent < need a := by
      rw [show s148.reg 7 = addr a.extent from rfl,show s148.reg 5 = addr (need a) from x5,
        addr_exact (show a.extent < 2^64 by omega),addr_exact (show need a < 2^64 from ok.2)]
    change (if decide ((s148.reg 7).toNat < (s148.reg 5).toNat) then {s148 with pc := s148.pc + (120 : BitVec 13).signExtend 64} else cpuAdvance s148 4) = _
    simp only [decide_eq_true_eq,eq,taken148]
    split
    · rfl
    · exact congrArg (fun p => {s148 with pc := p}) (advanceAt (s := s148) H148.pc 4)
  obtain ⟨u152,f148,H152⟩ := branch (s := s148) H148 (by decide) (by unfold lengthOf;decide) (br 7 5 120 .BLTU)
    (by cases shape a <;> decide) (decode148 _ _ H148.board)
    (retireBltu _ s148 H148.agree H148.board 7 5 120 (by
      change Sail.BitVec.access (s148.pc + (120 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken148];apply access0_of_mod2
      have := H148.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu148 rfl
  generalize pcAt e (if a.extent < need a then 268 else 152) = pc148 at f148 H152
  let s152 := {s148 with pc := pc148}
  change Ready e (shape a) (if a.extent < need a then 268 else 152) u152 s152 at H152
  refine f144.pre (f148.pre (?_))
  by_cases b148 : a.extent < need a
  · rw [ite_eq_left b148] at H152 ⊢
    exact failureRun ha he H152 mem (Or.inr b148)
  rw [ite_eq_right b148] at H152 ⊢
  exact stage152 ha he ok (Nat.not_lt.mp b148) s152 H152 mem x11 x12 x13 x14 x15 x16 x17 rfl
private theorem stage132 (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : headersAt a < 2^64)
    (s132 : CPU) (H132 : Ready e (shape a) 132 u s132) (mem : s132.mem = m)
    (x10 : s132.reg 10 = addr (a.room))
    (x11 : s132.reg 11 = addr (a.seen))
    (x12 : s132.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x13 : s132.reg 13 = addr (keysAt a))
    (x14 : s132.reg 14 = addr (bitsAt a))
    (x15 : s132.reg 15 = addr (blocksAt a))
    (x16 : s132.reg 16 = addr (rootsAt a))
    (x17 : s132.reg 17 = addr (headersAt a))
    : Runs e m a u s132 (path132 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path132
  obtain ⟨u136,f132,H136⟩ := read ha (s := s132) H132 (by decide) (by unfold lengthOf;decide)
    10 a.room 40 24 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 24
    (by change s132.reg 10 + addr 24 = _;rw [show s132.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode132 _ _ H132.board)
  have val132 : u64At s132.mem (a.room+24) = a.headers := by
    rw [show s132.mem = m from mem];exact he.headersEq
  rw [val132] at f132 H136
  let s136 := cpuPut (cpuAdvance s132 4) 5 (addr a.headers)
  obtain ⟨u140,f136,H140⟩ := setReg (s := s136) H136 (by decide) (by unfold lengthOf;decide) (alu 5 17 5 .ADD)
    (by cases shape a <;> decide) (decode136 _ _ H136.board) (retireAdd _ _ H136.agree H136.board _ _ _) rfl
    5 (addr (need a)) (by decide) (by
      change cpuPut _ 5 (s136.reg 17 + s136.reg 5) = _
      rw [show s136.reg 17 = addr (headersAt a) from x17,show s136.reg 5 = addr (a.headers) from rfl,← BitVec.ofNat_add];rw [show headersAt a + a.headers = need a by omega])
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 5 (addr (need a))
  have taken140 : s140.pc + (128 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s140.pc = pcAt e 140 from H140.pc,pcAt,BitVec.add_assoc];rfl
  have cpu140 : cpuStep s140 (br 5 17 128 .BLTU) = {s140 with pc := pcAt e (if 2^64 ≤ need a then 268 else 144)} := by
    have eq : ((s140.reg 5).toNat < (s140.reg 17).toNat) ↔ 2^64 ≤ need a := by
      rw [show s140.reg 5 = addr (need a) from rfl,show s140.reg 17 = addr (headersAt a) from x17]
      rw [← show headersAt a + a.headers = need a by omega]
      exact Lantern.Proofs.SeenSize.addCarry (x := headersAt a) (y := a.headers) (by omega) (by omega)
    change (if decide ((s140.reg 5).toNat < (s140.reg 17).toNat) then {s140 with pc := s140.pc + (128 : BitVec 13).signExtend 64} else cpuAdvance s140 4) = _
    simp only [decide_eq_true_eq,eq,taken140]
    split
    · rfl
    · exact congrArg (fun p => {s140 with pc := p}) (advanceAt (s := s140) H140.pc 4)
  obtain ⟨u144,f140,H144⟩ := branch (s := s140) H140 (by decide) (by unfold lengthOf;decide) (br 5 17 128 .BLTU)
    (by cases shape a <;> decide) (decode140 _ _ H140.board)
    (retireBltu _ s140 H140.agree H140.board 5 17 128 (by
      change Sail.BitVec.access (s140.pc + (128 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken140];apply access0_of_mod2
      have := H140.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu140 rfl
  generalize pcAt e (if 2^64 ≤ need a then 268 else 144) = pc140 at f140 H144
  let s144 := {s140 with pc := pc140}
  change Ready e (shape a) (if 2^64 ≤ need a then 268 else 144) u144 s144 at H144
  refine f132.pre (f136.pre (f140.pre (?_)))
  by_cases b140 : 2^64 ≤ need a
  · rw [ite_eq_left b140] at H144 ⊢
    exact failureRun ha he H144 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b140] at H144 ⊢
  exact stage144 ha he ⟨small,Nat.lt_of_not_ge b140⟩ s144 H144 mem x11 x12 x13 x14 x15 x16 x17 rfl
private theorem stage108 (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : rootsAt a < 2^64)
    (s108 : CPU) (H108 : Ready e (shape a) 108 u s108) (mem : s108.mem = m)
    (x10 : s108.reg 10 = addr (a.room))
    (x11 : s108.reg 11 = addr (a.seen))
    (x12 : s108.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x13 : s108.reg 13 = addr (keysAt a))
    (x14 : s108.reg 14 = addr (bitsAt a))
    (x15 : s108.reg 15 = addr (blocksAt a))
    (x16 : s108.reg 16 = addr (rootsAt a))
    : Runs e m a u s108 (path108 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path108
  obtain ⟨u112,f108,H112⟩ := read ha (s := s108) H108 (by decide) (by unfold lengthOf;decide)
    10 a.room 40 32 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 32
    (by change s108.reg 10 + addr 32 = _;rw [show s108.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode108 _ _ H108.board)
  have val108 : u64At s108.mem (a.room+32) = a.roots := by
    rw [show s108.mem = m from mem];exact he.rootsEq
  rw [val108] at f108 H112
  let s112 := cpuPut (cpuAdvance s108 4) 5 (addr a.roots)
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (shift 6 5 57 .SRLI)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireSrl _ _ H112.agree H112.board _ _ _) rfl
    6 (addr (a.roots) >>> (57:Nat)) (by decide) (by
      change cpuPut _ 6 (s112.reg 5 >>> (57:Nat)) = _
      rw [show s112.reg 5 = addr (a.roots) from rfl])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 6 (addr (a.roots) >>> (57:Nat))
  have taken116 : s116.pc + (152 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s116.pc = pcAt e 116 from H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu116 : cpuStep s116 (br 6 0 152 .BNE) = {s116 with pc := pcAt e (if 2^64 ≤ a.roots*128 then 268 else 120)} := by
    have eq : (s116.reg 6 ≠ 0#64) ↔ 2^64 ≤ a.roots*128 := by
      change (addr a.roots >>> (57:Nat)) ≠ 0#64 ↔ _
      rw [ne_eq,Lantern.Proofs.SeenSize.highRootTest (by omega)];omega
    change (if decide (s116.reg 6 ≠ 0#64) then {s116 with pc := s116.pc + (152 : BitVec 13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,eq,taken116]
    split
    · rfl
    · exact congrArg (fun p => {s116 with pc := p}) (advanceAt (s := s116) H116.pc 4)
  obtain ⟨u120,f116,H120⟩ := branch (s := s116) H116 (by decide) (by unfold lengthOf;decide) (br 6 0 152 .BNE)
    (by cases shape a <;> decide) (decode116 _ _ H116.board)
    (retireBne _ s116 H116.agree H116.board 6 0 152 (by decide) (H116.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu116 rfl
  generalize pcAt e (if 2^64 ≤ a.roots*128 then 268 else 120) = pc116 at f116 H120
  let s120 := {s116 with pc := pc116}
  change Ready e (shape a) (if 2^64 ≤ a.roots*128 then 268 else 120) u120 s120 at H120
  refine f108.pre (f112.pre (f116.pre (?_)))
  by_cases b116 : 2^64 ≤ a.roots*128
  · rw [ite_eq_left b116] at H120 ⊢
    exact failureRun ha he H120 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b116] at H120 ⊢
  obtain ⟨u124,f120,H124⟩ := setReg (s := s120) H120 (by decide) (by unfold lengthOf;decide) (shift 5 5 7 .SLLI)
    (by cases shape a <;> decide) (decode120 _ _ H120.board) (retireSll _ _ H120.agree H120.board _ _ _) rfl
    5 (addr (a.roots*128)) (by decide) (by
      change cpuPut _ 5 (s120.reg 5 <<< (7:Nat)) = _
      rw [show s120.reg 5 = addr (a.roots) from rfl,Lantern.Proofs.SeenSize.shiftLow] <;> rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 5 (addr (a.roots*128))
  obtain ⟨u128,f124,H128⟩ := setReg (s := s124) H124 (by decide) (by unfold lengthOf;decide) (alu 17 16 5 .ADD)
    (by cases shape a <;> decide) (decode124 _ _ H124.board) (retireAdd _ _ H124.agree H124.board _ _ _) rfl
    17 (addr (headersAt a)) (by decide) (by
      change cpuPut _ 17 (s124.reg 16 + s124.reg 5) = _
      rw [show s124.reg 16 = addr (rootsAt a) from x16,show s124.reg 5 = addr (a.roots*128) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 17 (addr (headersAt a))
  have taken128 : s128.pc + (140 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s128.pc = pcAt e 128 from H128.pc,pcAt,BitVec.add_assoc];rfl
  have cpu128 : cpuStep s128 (br 17 16 140 .BLTU) = {s128 with pc := pcAt e (if 2^64 ≤ headersAt a then 268 else 132)} := by
    have eq : ((s128.reg 17).toNat < (s128.reg 16).toNat) ↔ 2^64 ≤ headersAt a := by
      rw [show s128.reg 17 = addr (headersAt a) from rfl,show s128.reg 16 = addr (rootsAt a) from x16]
      exact Lantern.Proofs.SeenSize.addCarry (x := rootsAt a) (y := a.roots*128) (by omega) (by omega)
    change (if decide ((s128.reg 17).toNat < (s128.reg 16).toNat) then {s128 with pc := s128.pc + (140 : BitVec 13).signExtend 64} else cpuAdvance s128 4) = _
    simp only [decide_eq_true_eq,eq,taken128]
    split
    · rfl
    · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
  obtain ⟨u132,f128,H132⟩ := branch (s := s128) H128 (by decide) (by unfold lengthOf;decide) (br 17 16 140 .BLTU)
    (by cases shape a <;> decide) (decode128 _ _ H128.board)
    (retireBltu _ s128 H128.agree H128.board 17 16 140 (by
      change Sail.BitVec.access (s128.pc + (140 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken128];apply access0_of_mod2
      have := H128.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu128 rfl
  generalize pcAt e (if 2^64 ≤ headersAt a then 268 else 132) = pc128 at f128 H132
  let s132 := {s128 with pc := pc128}
  change Ready e (shape a) (if 2^64 ≤ headersAt a then 268 else 132) u132 s132 at H132
  refine f120.pre (f124.pre (f128.pre (?_)))
  by_cases b128 : 2^64 ≤ headersAt a
  · rw [ite_eq_left b128] at H132 ⊢
    exact failureRun ha he H132 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b128] at H132 ⊢
  exact stage132 ha he small (Nat.lt_of_not_ge b128) s132 H132 mem x10 x11 x12 x13 x14 x15 x16 rfl
private theorem stage80 (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : blocksAt a < 2^64)
    (s80 : CPU) (H80 : Ready e (shape a) 80 u s80) (mem : s80.mem = m)
    (x10 : s80.reg 10 = addr (a.room))
    (x11 : s80.reg 11 = addr (a.seen))
    (x12 : s80.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x13 : s80.reg 13 = addr (keysAt a))
    (x14 : s80.reg 14 = addr (bitsAt a))
    (x15 : s80.reg 15 = addr (blocksAt a))
    : Runs e m a u s80 (path80 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path80
  obtain ⟨u84,f80,H84⟩ := read ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    10 a.room 40 16 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 16
    (by change s80.reg 10 + addr 16 = _;rw [show s80.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode80 _ _ H80.board)
  have val80 : u64At s80.mem (a.room+16) = a.blocks := by
    rw [show s80.mem = m from mem];exact he.blocksEq
  rw [val80] at f80 H84
  let s84 := cpuPut (cpuAdvance s80 4) 5 (addr a.blocks)
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;decide) (addi 6 0 48)
    (by cases shape a <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    6 (addr 48) (by decide) (by
      rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 6 (addr 48)
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (multiply 28 mulhuOp)
    (by cases shape a <;> decide) (decode88 _ _ H88.board) (retireMultiply _ _ H88.agree H88.board _ _) rfl
    28 (addr (a.blocks*48 / 2^64)) (by decide) (by
      change cpuPut _ 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s88.reg 5) (s88.reg 6) .High) = _
      rw [show s88.reg 5 = addr a.blocks from rfl,show s88.reg 6 = addr 48 from rfl,
        lantern_seen_size.mulhuValue _ (by decide) (by omega)])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 28 (addr (a.blocks*48 / 2^64))
  have taken92 : s92.pc + (176 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s92.pc = pcAt e 92 from H92.pc,pcAt,BitVec.add_assoc];rfl
  have cpu92 : cpuStep s92 (br 28 0 176 .BNE) = {s92 with pc := pcAt e (if 2^64 ≤ a.blocks*48 then 268 else 96)} := by
    have eq : (s92.reg 28 ≠ 0#64) ↔ 2^64 ≤ a.blocks*48 := by
      change addr (a.blocks*48/2^64) ≠ 0#64 ↔ _
      rw [ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s92.reg 28 ≠ 0#64) then {s92 with pc := s92.pc + (176 : BitVec 13).signExtend 64} else cpuAdvance s92 4) = _
    simp only [decide_eq_true_eq,eq,taken92]
    split
    · rfl
    · exact congrArg (fun p => {s92 with pc := p}) (advanceAt (s := s92) H92.pc 4)
  obtain ⟨u96,f92,H96⟩ := branch (s := s92) H92 (by decide) (by unfold lengthOf;decide) (br 28 0 176 .BNE)
    (by cases shape a <;> decide) (decode92 _ _ H92.board)
    (retireBne _ s92 H92.agree H92.board 28 0 176 (by decide) (H92.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu92 rfl
  generalize pcAt e (if 2^64 ≤ a.blocks*48 then 268 else 96) = pc92 at f92 H96
  let s96 := {s92 with pc := pc92}
  change Ready e (shape a) (if 2^64 ≤ a.blocks*48 then 268 else 96) u96 s96 at H96
  refine f80.pre (f84.pre (f88.pre (f92.pre (?_))))
  by_cases b92 : 2^64 ≤ a.blocks*48
  · rw [ite_eq_left b92] at H96 ⊢
    exact failureRun ha he H96 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b92] at H96 ⊢
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;decide) (multiply 5 mulOp)
    (by cases shape a <;> decide) (decode96 _ _ H96.board) (retireMultiply _ _ H96.agree H96.board _ _) rfl
    5 (addr (a.blocks*48)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s96.reg 5) (s96.reg 6) .Low) = _
      rw [show s96.reg 5 = addr a.blocks from rfl,show s96.reg 6 = addr 48 from rfl,
        lantern_seen_size.mulValue _ (by decide) (by omega)])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 5 (addr (a.blocks*48))
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (alu 16 15 5 .ADD)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireAdd _ _ H100.agree H100.board _ _ _) rfl
    16 (addr (rootsAt a)) (by decide) (by
      change cpuPut _ 16 (s100.reg 15 + s100.reg 5) = _
      rw [show s100.reg 15 = addr (blocksAt a) from x15,show s100.reg 5 = addr (a.blocks*48) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 16 (addr (rootsAt a))
  have taken104 : s104.pc + (164 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu104 : cpuStep s104 (br 16 15 164 .BLTU) = {s104 with pc := pcAt e (if 2^64 ≤ rootsAt a then 268 else 108)} := by
    have eq : ((s104.reg 16).toNat < (s104.reg 15).toNat) ↔ 2^64 ≤ rootsAt a := by
      rw [show s104.reg 16 = addr (rootsAt a) from rfl,show s104.reg 15 = addr (blocksAt a) from x15]
      exact Lantern.Proofs.SeenSize.addCarry (x := blocksAt a) (y := a.blocks*48) (by omega) (by omega)
    change (if decide ((s104.reg 16).toNat < (s104.reg 15).toNat) then {s104 with pc := s104.pc + (164 : BitVec 13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,eq,taken104]
    split
    · rfl
    · exact congrArg (fun p => {s104 with pc := p}) (advanceAt (s := s104) H104.pc 4)
  obtain ⟨u108,f104,H108⟩ := branch (s := s104) H104 (by decide) (by unfold lengthOf;decide) (br 16 15 164 .BLTU)
    (by cases shape a <;> decide) (decode104 _ _ H104.board)
    (retireBltu _ s104 H104.agree H104.board 16 15 164 (by
      change Sail.BitVec.access (s104.pc + (164 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken104];apply access0_of_mod2
      have := H104.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu104 rfl
  generalize pcAt e (if 2^64 ≤ rootsAt a then 268 else 108) = pc104 at f104 H108
  let s108 := {s104 with pc := pc104}
  change Ready e (shape a) (if 2^64 ≤ rootsAt a then 268 else 108) u108 s108 at H108
  refine f96.pre (f100.pre (f104.pre (?_)))
  by_cases b104 : 2^64 ≤ rootsAt a
  · rw [ite_eq_left b104] at H108 ⊢
    exact failureRun ha he H108 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b104] at H108 ⊢
  exact stage108 ha he small (Nat.lt_of_not_ge b104) s108 H108 mem x10 x11 x12 x13 x14 x15 rfl
private theorem stage32 (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31)
    (s32 : CPU) (H32 : Ready e (shape a) 32 u s32) (mem : s32.mem = m)
    (x10 : s32.reg 10 = addr (a.room))
    (x11 : s32.reg 11 = addr (a.seen))
    (x12 : s32.reg 12 = addr (SeenSize.indexSlots a.keys))
    (x5 : s32.reg 5 = addr (a.keys))
    : Runs e m a u s32 (path32 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path32
  have bound : bitsAt a < 2^64 := Lantern.Proofs.SeenSize.baseBound a.keys small
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (shift 13 12 2 .SLLI)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireSll _ _ H32.agree H32.board _ _ _) rfl
    13 (addr (SeenSize.indexSlots a.keys*4)) (by decide) (by
      change cpuPut _ 13 (s32.reg 12 <<< (2:Nat)) = _
      rw [show s32.reg 12 = addr (SeenSize.indexSlots a.keys) from x12,Lantern.Proofs.SeenSize.shiftLow] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 13 (addr (SeenSize.indexSlots a.keys*4))
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (addi 13 13 119)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    13 (addr (SeenSize.indexSlots a.keys*4+119)) (by decide) (by
      change cpuPut _ 13 (addr (SeenSize.indexSlots a.keys*4) + addr 119) = _
      rw [← BitVec.ofNat_add])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 13 (addr (SeenSize.indexSlots a.keys*4+119))
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (imm 13 13 (-8) .ANDI)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAndi _ _ H40.agree H40.board _ _ _) rfl
    13 (addr (keysAt a)) (by decide) (by
      change cpuPut _ 13 (addr (SeenSize.indexSlots a.keys*4+119) &&& (-8#64)) = _
      rw [slotsBound _ small];rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 13 (addr (keysAt a))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;decide) (shift 5 5 5 .SLLI)
    (by cases shape a <;> decide) (decode44 _ _ H44.board) (retireSll _ _ H44.agree H44.board _ _ _) rfl
    5 (addr (a.keys*32)) (by decide) (by
      change cpuPut _ 5 (s44.reg 5 <<< (5:Nat)) = _
      rw [show s44.reg 5 = addr (a.keys) from x5,Lantern.Proofs.SeenSize.shiftLow] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 5 (addr (a.keys*32))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (alu 14 13 5 .ADD)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    14 (addr (bitsAt a)) (by decide) (by
      change cpuPut _ 14 (addr (keysAt a) + addr (a.keys*32)) = _
      rw [← BitVec.ofNat_add];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 14 (addr (bitsAt a))
  obtain ⟨u56,f52,H56⟩ := read ha (s := s52) H52 (by decide) (by unfold lengthOf;decide)
    10 a.room 40 8 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 8
    (by change s52.reg 10 + addr 8 = _;rw [show s52.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode52 _ _ H52.board)
  have val52 : u64At s52.mem (a.room+8) = a.bits := by
    rw [show s52.mem = m from mem];exact he.bitsEq
  rw [val52] at f52 H56
  let s56 := cpuPut (cpuAdvance s52 4) 5 (addr a.bits)
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (addi 6 0 320)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    6 (addr 320) (by decide) (by
      rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr 320)
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (multiply 28 mulhuOp)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireMultiply _ _ H60.agree H60.board _ _) rfl
    28 (addr (a.bits*320 / 2^64)) (by decide) (by
      change cpuPut _ 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s60.reg 5) (s60.reg 6) .High) = _
      rw [show s60.reg 5 = addr a.bits from rfl,show s60.reg 6 = addr 320 from rfl,
        lantern_seen_size.mulhuValue _ (by decide) (by omega)])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 28 (addr (a.bits*320 / 2^64))
  have taken64 : s64.pc + (204 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
  have cpu64 : cpuStep s64 (br 28 0 204 .BNE) = {s64 with pc := pcAt e (if 2^64 ≤ a.bits*320 then 268 else 68)} := by
    have eq : (s64.reg 28 ≠ 0#64) ↔ 2^64 ≤ a.bits*320 := by
      change addr (a.bits*320/2^64) ≠ 0#64 ↔ _
      rw [ne_eq,addr_zero_iff (by omega)];omega
    change (if decide (s64.reg 28 ≠ 0#64) then {s64 with pc := s64.pc + (204 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [decide_eq_true_eq,eq,taken64]
    split
    · rfl
    · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 28 0 204 .BNE)
    (by cases shape a <;> decide) (decode64 _ _ H64.board)
    (retireBne _ s64 H64.agree H64.board 28 0 204 (by decide) (H64.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu64 rfl
  generalize pcAt e (if 2^64 ≤ a.bits*320 then 268 else 68) = pc64 at f64 H68
  let s68 := {s64 with pc := pc64}
  change Ready e (shape a) (if 2^64 ≤ a.bits*320 then 268 else 68) u68 s68 at H68
  refine f32.pre (f36.pre (f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (f64.pre (?_)))))))))
  by_cases b64 : 2^64 ≤ a.bits*320
  · rw [ite_eq_left b64] at H68 ⊢
    exact failureRun ha he H68 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b64] at H68 ⊢
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (multiply 5 mulOp)
    (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireMultiply _ _ H68.agree H68.board _ _) rfl
    5 (addr (a.bits*320)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s68.reg 5) (s68.reg 6) .Low) = _
      rw [show s68.reg 5 = addr a.bits from rfl,show s68.reg 6 = addr 320 from rfl,
        lantern_seen_size.mulValue _ (by decide) (by omega)])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 5 (addr (a.bits*320))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (alu 15 14 5 .ADD)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireAdd _ _ H72.agree H72.board _ _ _) rfl
    15 (addr (blocksAt a)) (by decide) (by
      change cpuPut _ 15 (s72.reg 14 + s72.reg 5) = _
      rw [show s72.reg 14 = addr (bitsAt a) from rfl,show s72.reg 5 = addr (a.bits*320) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 15 (addr (blocksAt a))
  have taken76 : s76.pc + (192 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu76 : cpuStep s76 (br 15 14 192 .BLTU) = {s76 with pc := pcAt e (if 2^64 ≤ blocksAt a then 268 else 80)} := by
    have eq : ((s76.reg 15).toNat < (s76.reg 14).toNat) ↔ 2^64 ≤ blocksAt a := by
      rw [show s76.reg 15 = addr (blocksAt a) from rfl,show s76.reg 14 = addr (bitsAt a) from rfl]
      exact Lantern.Proofs.SeenSize.addCarry (x := bitsAt a) (y := a.bits*320) (by omega) (by omega)
    change (if decide ((s76.reg 15).toNat < (s76.reg 14).toNat) then {s76 with pc := s76.pc + (192 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken76]
    split
    · rfl
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;decide) (br 15 14 192 .BLTU)
    (by cases shape a <;> decide) (decode76 _ _ H76.board)
    (retireBltu _ s76 H76.agree H76.board 15 14 192 (by
      change Sail.BitVec.access (s76.pc + (192 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken76];apply access0_of_mod2
      have := H76.code.aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)) rfl _ cpu76 rfl
  generalize pcAt e (if 2^64 ≤ blocksAt a then 268 else 80) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if 2^64 ≤ blocksAt a then 268 else 80) u80 s80 at H80
  refine f68.pre (f72.pre (f76.pre (?_)))
  by_cases b76 : 2^64 ≤ blocksAt a
  · rw [ite_eq_left b76] at H80 ⊢
    exact failureRun ha he H80 mem (Or.inl (fun ok => by have hv := badPart ok;omega))
  rw [ite_eq_right b76] at H80 ⊢
  exact stage80 ha he small (Nat.lt_of_not_ge b76) s80 H80 mem x10 x11 x12 rfl rfl rfl
private theorem search {u : SailMachine} (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31)
    (n i : Nat) (len : i+n = loopCount a.keys)
    (s20 : CPU) (H20 : Ready e (shape a) 20 u s20) (mem : s20.mem = m)
    (x10 : s20.reg 10 = addr a.room) (x11 : s20.reg 11 = addr a.seen)
    (x5 : s20.reg 5 = addr a.keys) (x6 : s20.reg 6 = addr (2*a.keys)) (x12 : s20.reg 12 = addr (2^ i)) :
    Runs e m a u s20 (scan e (path32 e a) n) := by
  obtain ⟨lim,eq⟩ := loopCount_spec small
  have hi := Lantern.Proofs.SeenSize.slots_approx_lt (show i ≤ 32 by omega)
  have taken20 : s20.pc + (12 : BitVec 13).signExtend 64 = pcAt e 32 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 12 6 12 .BGEU) = {s20 with pc := pcAt e (if n = 0 then 32 else 24)} := by
    have eq : ((s20.reg 6).toNat ≤ (s20.reg 12).toNat) ↔ n = 0 := by
      rw [x6,x12,addr_exact hi,addr_exact (by omega)]
      by_cases z : n = 0
      · have le := Lantern.Proofs.SeenSize.slots_done eq
        rw [show i = loopCount a.keys by omega];simp [le,z]
      · have lt := Lantern.Proofs.SeenSize.slots_continue eq (show i < loopCount a.keys by omega)
        simp [Nat.not_le.mpr lt,z]
    change (if decide ((s20.reg 6).toNat ≤ (s20.reg 12).toNat) then {s20 with pc := s20.pc + (12 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 12 6 12 .BGEU)
    (by cases shape a <;> decide) (decode20 _ _ H20.board)
    (retireBgeu _ s20 H20.agree H20.board 12 6 12 (by decide) (H20.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu20 rfl
  generalize pcAt e (if n = 0 then 32 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if n = 0 then 32 else 24) u24 s24 at H24
  cases n with
  | zero =>
    rw [ite_eq_left rfl] at H24
    rw [scan]
    exact f20.pre (stage32 ha he small s24 H24 mem x10 x11 (by rw [eq,← len];exact x12) x5)
  | succ n =>
    rw [ite_eq_right (by omega)] at H24
    rw [scan]
    obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;decide) (shift 12 12 1 .SLLI)
      (by cases shape a <;> decide) (decode24 _ _ H24.board) (retireSll _ _ H24.agree H24.board _ _ _) rfl
      12 (addr (2^(i+1))) (by decide) (by
        change cpuPut _ 12 (s24.reg 12 <<< (1:Nat)) = _
        rw [show s24.reg 12 = addr (2^ i) from x12,Lantern.Proofs.SeenSize.shiftLow,Nat.pow_succ 2 i])
      (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
    let s28 := cpuPut (cpuAdvance s24 4) 12 (addr (2^(i+1)))
    have dest : cpuStep s28 jumpBack = {s28 with pc := pcAt e 20} := by
      change {s28 with pc := s28.pc + (-8#21).signExtend 64} = _
      rw [show s28.pc = pcAt e 28 from H28.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨v,f28,h⟩ := branch (s := s28) H28 (by decide) (by unfold lengthOf;decide)
      jumpBack (by cases shape a <;> decide) (decode28 _ _ H28.board)
      (retireJump _ _ H28.agree H28.board (H28.even (by decide) (by unfold lengthOf;decide)))
      rfl 20 dest rfl
    refine f20.pre (f24.pre (f28.pre ?_))
    exact search ha he small n (i+1) (by omega) _ h mem x10 x11 x5 x6 rfl
termination_by n

private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.room) (x11 : s0.reg 11 = addr a.seen) :
    Runs e m a u s0 (footprint e m a) := by
  have hb := he.bounds
  unfold footprint
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 a.room 40 0 he.roomFit (by have := he.roomAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 5 (by decide) 0
    (by change s0.reg 10 + addr 0 = _;rw [show s0.reg 10 = addr a.room from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.room+0) = a.keys := by
    rw [show s0.mem = m from mem];exact he.keysEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.keys)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (shift 6 5 31 .SRLI)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireSrl _ _ H4.agree H4.board _ _ _) rfl
    6 (addr (a.keys) >>> (31:Nat)) (by decide) (by
      change cpuPut _ 6 (s4.reg 5 >>> (31:Nat)) = _
      rw [show s4.reg 5 = addr (a.keys) from rfl])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr (a.keys) >>> (31:Nat))
  have taken8 : s8.pc + (260 : BitVec 13).signExtend 64 = pcAt e 268 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu8 : cpuStep s8 (br 6 0 260 .BNE) = {s8 with pc := pcAt e (if 2^31 ≤ a.keys then 268 else 12)} := by
    have eq : (s8.reg 6 ≠ 0#64) ↔ 2^31 ≤ a.keys := by
      change (addr a.keys >>> (31:Nat)) ≠ 0#64 ↔ _
      rw [ne_eq,Lantern.Proofs.SeenSize.highKeyTest (by omega)];omega
    change (if decide (s8.reg 6 ≠ 0#64) then {s8 with pc := s8.pc + (260 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,eq,taken8]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 6 0 260 .BNE)
    (by cases shape a <;> decide) (decode8 _ _ H8.board)
    (retireBne _ s8 H8.agree H8.board 6 0 260 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu8 rfl
  generalize pcAt e (if 2^31 ≤ a.keys then 268 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e (shape a) (if 2^31 ≤ a.keys then 268 else 12) u12 s12 at H12
  refine f0.pre (f4.pre (f8.pre (?_)))
  by_cases b8 : 2^31 ≤ a.keys
  · rw [ite_eq_left b8] at H12 ⊢
    exact failureRun ha he H12 mem (Or.inl (fun ok => Nat.not_le.mpr ok.1 b8))
  rw [ite_eq_right b8] at H12 ⊢
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (shift 6 5 1 .SLLI)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireSll _ _ H12.agree H12.board _ _ _) rfl
    6 (addr (2*a.keys)) (by decide) (by
      change cpuPut _ 6 (s12.reg 5 <<< (1:Nat)) = _
      rw [show s12.reg 5 = addr a.keys from rfl,Lantern.Proofs.SeenSize.shiftLow,Nat.mul_comm 2])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (2*a.keys))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (addi 12 0 1)
    (by cases shape a <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    12 (addr 1) (by decide) (by
      rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 12 (addr 1)
  refine f12.pre (f16.pre ?_)
  exact search ha he (Nat.lt_of_not_ge b8) (loopCount a.keys) 0 (by omega) s20 H20 mem x10 x11 rfl rfl rfl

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
  have arg1 : s0.reg 11 = addr a.seen := h.argRegs 1 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_seen_init
