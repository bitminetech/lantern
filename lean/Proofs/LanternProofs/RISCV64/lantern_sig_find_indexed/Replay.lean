import LanternProofs.SigFindIndexed
import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_sig_find_indexed.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sig_find_indexed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SigFindIndexed
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.SigFindIndexed
open Lantern.Reference.SigFind (missing)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 2600000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 30 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 31 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 30 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 31 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 30 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 31 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 30 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 31 ∨ dst = 6 ∨ dst = 11)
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
    (small : rd = 5 ∨ rd = 30 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 31 ∨ rd = 6 ∨ rd = 11)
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

set_option maxHeartbeats 2600000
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


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem memWindow (ha : admitted e m a) (_he : Entry m a) {p : Nat}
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
  have loc := c.loc
  have q : addr p = addr a.out + addr (p-a.out) := by
    rw [← BitVec.ofNat_add,show a.out+(p-a.out) = p by omega]
  rw [q];exact ha.2.2.offset (by omega)

variable {i j n : Nat} {tail : List Event}

def itineraryAux (e : Env) (a : Args) : List Block → List Event
  | [] => []
  | .start :: l =>
    readLog e 0 (a.table) :: quiet e 4 :: itineraryAux e a l
  | .test :: l =>
    quiet e 8 :: itineraryAux e a l
  | .count p :: l =>
    readLog e 12 (p+8) :: readLog e 16 (a.query) :: quiet e 20 :: itineraryAux e a l
  | .valid p :: l =>
    readLog e 24 (p) :: quiet e 28 :: quiet e 32 :: itineraryAux e a l
  | .reset :: l =>
    quiet e 36 :: itineraryAux e a l
  | .pair p i :: l =>
    quiet e 40 :: readLog e 44 (p + i + 40) :: quiet e 48 :: readLog e 52 (a.query + i + 8) :: quiet e 56 :: itineraryAux e a l
  | .bump :: l =>
    quiet e 60 :: quiet e 64 :: quiet e 68 :: itineraryAux e a l
  | .beginKeys :: l =>
    quiet e 72 :: itineraryAux e a l
  | .testKey :: l =>
    readLog e 76 (a.query) :: quiet e 80 :: itineraryAux e a l
  | .loadKey j :: l =>
    quiet e 84 :: quiet e 88 :: readLog e 92 (a.indices+8*j) :: quiet e 96 :: quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: itineraryAux e a l
  | .keyWord p j u d :: l => match d with
    | 0 => readLog e 116 (p+48*j+(168+8*0)) :: readLog e 120 (a.validators+128*u+8*0) :: quiet e 124 :: itineraryAux e a l
    | 1 => readLog e 128 (p+48*j+(168+8*1)) :: readLog e 132 (a.validators+128*u+8*1) :: quiet e 136 :: itineraryAux e a l
    | 2 => readLog e 140 (p+48*j+(168+8*2)) :: readLog e 144 (a.validators+128*u+8*2) :: quiet e 148 :: itineraryAux e a l
    | 3 => readLog e 152 (p+48*j+(168+8*3)) :: readLog e 156 (a.validators+128*u+8*3) :: quiet e 160 :: itineraryAux e a l
    | 4 => readLog e 164 (p+48*j+(168+8*4)) :: readLog e 168 (a.validators+128*u+8*4) :: quiet e 172 :: itineraryAux e a l
    | (_+5) => readLog e 176 (p+48*j+(168+8*5)) :: readLog e 180 (a.validators+128*u+8*5) :: quiet e 184 :: itineraryAux e a l
  | .nextKey :: l =>
    quiet e 188 :: quiet e 192 :: itineraryAux e a l
  | .hit p :: l =>
    readLog e 196 (p) :: writeLog e 200 (a.out) :: quiet e 204 :: quiet e 208 :: itineraryAux e a l
  | .skip p :: l =>
    readLog e 212 (p+8) :: quiet e 216 :: quiet e 220 :: quiet e 224 :: quiet e 228 :: quiet e 232 :: quiet e 236 :: itineraryAux e a l
  | .miss :: l =>
    quiet e 240 :: writeLog e 244 (a.out) :: quiet e 248 :: quiet e 252 :: itineraryAux e a l
def footprint (e : Env) (a : Args) := itineraryAux e a (plan a)

section
attribute [local irreducible] u64At SigFind.bytes SigFindIndexed.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ u0 s0, Ready e (shape a) 0 u0 s0 →
    s0.mem = m →
    s0.reg 10 = addr a.table →
    s0.reg 11 = addr a.query →
    s0.reg 12 = addr a.indices →
    s0.reg 13 = addr a.validators →
    s0.reg 14 = addr a.out →
    Runs e m a u0 s0 (itineraryAux e a l)
  | .test p n =>
    ∀ u8 s8, Ready e (shape a) 8 u8 s8 →
    s8.mem = m →
    s8.reg 10 = addr p →
    s8.reg 15 = addr n →
    s8.reg 11 = addr a.query →
    s8.reg 12 = addr a.indices →
    s8.reg 13 = addr a.validators →
    s8.reg 14 = addr a.out →
    Runs e m a u8 s8 (itineraryAux e a l)
  | .count p n =>
    ∀ u12 s12, Ready e (shape a) 12 u12 s12 →
    s12.mem = m →
    s12.reg 10 = addr p →
    s12.reg 15 = addr n →
    s12.reg 11 = addr a.query →
    s12.reg 12 = addr a.indices →
    s12.reg 13 = addr a.validators →
    s12.reg 14 = addr a.out →
    Runs e m a u12 s12 (itineraryAux e a l)
  | .valid p n =>
    ∀ u24 s24, Ready e (shape a) 24 u24 s24 →
    s24.mem = m →
    s24.reg 10 = addr p →
    s24.reg 15 = addr n →
    s24.reg 11 = addr a.query →
    s24.reg 12 = addr a.indices →
    s24.reg 13 = addr a.validators →
    s24.reg 14 = addr a.out →
    Runs e m a u24 s24 (itineraryAux e a l)
  | .reset p n =>
    ∀ u36 s36, Ready e (shape a) 36 u36 s36 →
    s36.mem = m →
    s36.reg 10 = addr p →
    s36.reg 15 = addr n →
    s36.reg 11 = addr a.query →
    s36.reg 12 = addr a.indices →
    s36.reg 13 = addr a.validators →
    s36.reg 14 = addr a.out →
    Runs e m a u36 s36 (itineraryAux e a l)
  | .pair p n i =>
    ∀ u40 s40, Ready e (shape a) 40 u40 s40 →
    s40.mem = m →
    s40.reg 10 = addr p →
    s40.reg 15 = addr n →
    s40.reg 7 = addr i →
    s40.reg 11 = addr a.query →
    s40.reg 12 = addr a.indices →
    s40.reg 13 = addr a.validators →
    s40.reg 14 = addr a.out →
    Runs e m a u40 s40 (itineraryAux e a l)
  | .bump p n i =>
    ∀ u60 s60, Ready e (shape a) 60 u60 s60 →
    s60.mem = m →
    s60.reg 10 = addr p →
    s60.reg 15 = addr n →
    s60.reg 7 = addr i →
    s60.reg 11 = addr a.query →
    s60.reg 12 = addr a.indices →
    s60.reg 13 = addr a.validators →
    s60.reg 14 = addr a.out →
    Runs e m a u60 s60 (itineraryAux e a l)
  | .beginKeys p n =>
    ∀ u72 s72, Ready e (shape a) 72 u72 s72 →
    s72.mem = m →
    s72.reg 10 = addr p →
    s72.reg 15 = addr n →
    s72.reg 11 = addr a.query →
    s72.reg 12 = addr a.indices →
    s72.reg 13 = addr a.validators →
    s72.reg 14 = addr a.out →
    Runs e m a u72 s72 (itineraryAux e a l)
  | .testKey p n j =>
    ∀ u76 s76, Ready e (shape a) 76 u76 s76 →
    s76.mem = m →
    s76.reg 10 = addr p →
    s76.reg 15 = addr n →
    s76.reg 7 = addr j →
    s76.reg 11 = addr a.query →
    s76.reg 12 = addr a.indices →
    s76.reg 13 = addr a.validators →
    s76.reg 14 = addr a.out →
    Runs e m a u76 s76 (itineraryAux e a l)
  | .loadKey p n j =>
    ∀ u84 s84, Ready e (shape a) 84 u84 s84 →
    s84.mem = m →
    s84.reg 10 = addr p →
    s84.reg 15 = addr n →
    s84.reg 7 = addr j →
    s84.reg 11 = addr a.query →
    s84.reg 12 = addr a.indices →
    s84.reg 13 = addr a.validators →
    s84.reg 14 = addr a.out →
    Runs e m a u84 s84 (itineraryAux e a l)
  | .keyWord p n j u 0 =>
    ∀ u116 s116, Ready e (shape a) 116 u116 s116 →
    s116.mem = m →
    s116.reg 10 = addr p →
    s116.reg 15 = addr n →
    s116.reg 7 = addr j →
    s116.reg 28 = addr (a.validators+128*u) →
    s116.reg 29 = addr (p+48*j) →
    s116.reg 11 = addr a.query →
    s116.reg 12 = addr a.indices →
    s116.reg 13 = addr a.validators →
    s116.reg 14 = addr a.out →
    Runs e m a u116 s116 (itineraryAux e a l)
  | .keyWord p n j u 1 =>
    ∀ u128 s128, Ready e (shape a) 128 u128 s128 →
    s128.mem = m →
    s128.reg 10 = addr p →
    s128.reg 15 = addr n →
    s128.reg 7 = addr j →
    s128.reg 28 = addr (a.validators+128*u) →
    s128.reg 29 = addr (p+48*j) →
    s128.reg 11 = addr a.query →
    s128.reg 12 = addr a.indices →
    s128.reg 13 = addr a.validators →
    s128.reg 14 = addr a.out →
    Runs e m a u128 s128 (itineraryAux e a l)
  | .keyWord p n j u 2 =>
    ∀ u140 s140, Ready e (shape a) 140 u140 s140 →
    s140.mem = m →
    s140.reg 10 = addr p →
    s140.reg 15 = addr n →
    s140.reg 7 = addr j →
    s140.reg 28 = addr (a.validators+128*u) →
    s140.reg 29 = addr (p+48*j) →
    s140.reg 11 = addr a.query →
    s140.reg 12 = addr a.indices →
    s140.reg 13 = addr a.validators →
    s140.reg 14 = addr a.out →
    Runs e m a u140 s140 (itineraryAux e a l)
  | .keyWord p n j u 3 =>
    ∀ u152 s152, Ready e (shape a) 152 u152 s152 →
    s152.mem = m →
    s152.reg 10 = addr p →
    s152.reg 15 = addr n →
    s152.reg 7 = addr j →
    s152.reg 28 = addr (a.validators+128*u) →
    s152.reg 29 = addr (p+48*j) →
    s152.reg 11 = addr a.query →
    s152.reg 12 = addr a.indices →
    s152.reg 13 = addr a.validators →
    s152.reg 14 = addr a.out →
    Runs e m a u152 s152 (itineraryAux e a l)
  | .keyWord p n j u 4 =>
    ∀ u164 s164, Ready e (shape a) 164 u164 s164 →
    s164.mem = m →
    s164.reg 10 = addr p →
    s164.reg 15 = addr n →
    s164.reg 7 = addr j →
    s164.reg 28 = addr (a.validators+128*u) →
    s164.reg 29 = addr (p+48*j) →
    s164.reg 11 = addr a.query →
    s164.reg 12 = addr a.indices →
    s164.reg 13 = addr a.validators →
    s164.reg 14 = addr a.out →
    Runs e m a u164 s164 (itineraryAux e a l)
  | .keyWord p n j u (_+5) =>
    ∀ u176 s176, Ready e (shape a) 176 u176 s176 →
    s176.mem = m →
    s176.reg 10 = addr p →
    s176.reg 15 = addr n →
    s176.reg 7 = addr j →
    s176.reg 28 = addr (a.validators+128*u) →
    s176.reg 29 = addr (p+48*j) →
    s176.reg 11 = addr a.query →
    s176.reg 12 = addr a.indices →
    s176.reg 13 = addr a.validators →
    s176.reg 14 = addr a.out →
    Runs e m a u176 s176 (itineraryAux e a l)
  | .nextKey p n j =>
    ∀ u188 s188, Ready e (shape a) 188 u188 s188 →
    s188.mem = m →
    s188.reg 10 = addr p →
    s188.reg 15 = addr n →
    s188.reg 7 = addr j →
    s188.reg 11 = addr a.query →
    s188.reg 12 = addr a.indices →
    s188.reg 13 = addr a.validators →
    s188.reg 14 = addr a.out →
    Runs e m a u188 s188 (itineraryAux e a l)
  | .hit p =>
    ∀ u196 s196, Ready e (shape a) 196 u196 s196 →
    s196.mem = m →
    s196.reg 10 = addr p →
    s196.reg 14 = addr a.out →
    Runs e m a u196 s196 (itineraryAux e a l)
  | .skip p n =>
    ∀ u212 s212, Ready e (shape a) 212 u212 s212 →
    s212.mem = m →
    s212.reg 10 = addr p →
    s212.reg 15 = addr n →
    s212.reg 11 = addr a.query →
    s212.reg 12 = addr a.indices →
    s212.reg 13 = addr a.validators →
    s212.reg 14 = addr a.out →
    Runs e m a u212 s212 (itineraryAux e a l)
  | .miss =>
    ∀ u240 s240, Ready e (shape a) 240 u240 s240 →
    s240.mem = m →
    s240.reg 14 = addr a.out →
    Runs e m a u240 s240 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 168+48*z ≤ n) :
    addr n - addr (168+48*z) = addr (n-(168+48*z)) := by
  have eq : addr (n-(168+48*z)) + addr (168+48*z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem scale (x k : Nat) : addr x <<< k = addr (2^k*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_mul_mod,Nat.mul_comm]

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]




private theorem play_start (ha : admitted e m a) (he : Entry m a) {l : List Block}
    (ih : Follow e m a l (.test (a.table+16) (SigFind.bytes a.rows)))
    : Follow e m a (.start::l) (.start) := by
  intro u0 s0 H0 mem rp rq rb rw ro
  have R0 : Input a (a.table) := usedCell he
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 (a.table) 8 0 R0.fit R0.aligned (memWindow ha he R0) R0.allow 15 (by decide) 0
    (by change s0.reg 10 + addr 0 = _;rw [show s0.reg 10 = addr (a.table) from rp,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have value0 : u64At s0.mem (a.table+0) = SigFind.bytes a.rows := by
    change u64At s0.mem _ = _;rw [mem];exact he.used
  rw [value0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 15 (addr (SigFind.bytes a.rows))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (addi 10 10 16)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    10 (addr (a.table+16)) (by decide) (by
      change cpuPut _ 10 (s4.reg 10 + addr 16) = _;rw [show s4.reg 10 = _ from rp,← BitVec.ofNat_add])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 10 (addr (a.table+16))
  exact f0.pre (f4.pre (ih u8 s8 H8 mem rfl rfl rq rb rw ro))
private theorem play_test (_ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro u8 s8 H8 mem rp rn rq rb rw ro
  have taken8 : s8.pc + (232 : BitVec 13).signExtend 64 = pcAt e 240 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu8 : cpuStep s8 (br 15 0 232 .BEQ) = {s8 with pc := pcAt e (if n = 0 then 240 else 12)} := by
    have eq : (s8.reg 15 = 0#64) ↔ n = 0 := by
      rw [rn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];rfl
    change (if decide (s8.reg 15 = 0#64) then {s8 with pc := s8.pc + (232 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,eq,taken8]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 15 0 232 .BEQ)
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireBeq _ s8 H8.agree H8.board 15 0 232 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl (if n = 0 then 240 else 12) cpu8 rfl

  generalize pcAt e (if n = 0 then 240 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e (shape a) (if n = 0 then 240 else 12) u12 s12 at H12
  refine f8.pre (?_)
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih H12
    exact ih u12 s12 H12 mem ro
  rw [ite_eq_right choice] at ih H12
  exact ih u12 s12 H12 mem rp rn rq rb rw ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys.length then .skip p n else .valid p n))
    : Follow e m a (.count p::l) (.count p n) := by
  intro u12 s12 H12 mem rp rn rq rb rw ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have R12 : Input a (p+8) := cell
  obtain ⟨u16,f12,H16⟩ := read ha (s := s12) H12 (by decide) (by unfold lengthOf;decide)
    10 (p+8) 8 0 R12.fit R12.aligned (memWindow ha he R12) R12.allow 5 (by decide) 8
    (by change s12.reg 10 + addr 8 = _;rw [show s12.reg 10 = addr (p) from rp,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode12 _ _ H12.board)
  have value12 : u64At s12.mem (p+8+0) = k := by
    change u64At s12.mem _ = _;rw [mem];exact readK
  rw [value12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (k))
  have R16 : Input a (a.query) := countCell he
  obtain ⟨u20,f16,H20⟩ := read ha (s := s16) H16 (by decide) (by unfold lengthOf;decide)
    11 (a.query) 8 0 R16.fit R16.aligned (memWindow ha he R16) R16.allow 6 (by decide) 0
    (by change s16.reg 11 + addr 0 = _;rw [show s16.reg 11 = addr (a.query) from rq,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  have value16 : u64At s16.mem (a.query+0) = a.keys.length := by
    change u64At s12.mem _ = _;rw [mem];exact he.count
  rw [value16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr (a.keys.length))
  have taken20 : s20.pc + (192 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 5 6 192 .BNE) = {s20 with pc := pcAt e (if k ≠ a.keys.length then 212 else 24)} := by
    have eq : (s20.reg 5 ≠ s20.reg 6) ↔ k ≠ a.keys.length := by
      exact diffWords hk hq
    change (if decide (s20.reg 5 ≠ s20.reg 6) then {s20 with pc := s20.pc + (192 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 5 6 192 .BNE)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireBne _ s20 H20.agree H20.board 5 6 192 (by decide) (H20.even (by decide) (by unfold lengthOf;decide))) rfl (if k ≠ a.keys.length then 212 else 24) cpu20 rfl

  generalize pcAt e (if k ≠ a.keys.length then 212 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if k ≠ a.keys.length then 212 else 24) u24 s24 at H24
  refine f12.pre (f16.pre (f20.pre (?_)))
  by_cases choice : k ≠ a.keys.length
  · rw [ite_eq_left choice] at ih H24
    exact ih u24 s24 H24 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H24
  exact ih u24 s24 H24 mem rp rn rq rb rw ro

private theorem play_valid (ha : admitted e m a) (he : Entry m a) {p n v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n else .reset p n))
    : Follow e m a (.valid p::l) (.valid p n) := by
  intro u24 s24 H24 mem rp rn rq rb rw ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have R24 : Input a (p) := cell
  obtain ⟨u28,f24,H28⟩ := read ha (s := s24) H24 (by decide) (by unfold lengthOf;decide)
    10 (p) 8 0 R24.fit R24.aligned (memWindow ha he R24) R24.allow 5 (by decide) 0
    (by change s24.reg 10 + addr 0 = _;rw [show s24.reg 10 = addr (p) from rp,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode24 _ _ H24.board)
  have value24 : u64At s24.mem (p+0) = v := by
    change u64At s24.mem _ = _;rw [mem];exact readV
  rw [value24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 5 (addr (v))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (addi 6 0 1)
    (by cases shape a <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    6 (addr 1) (by decide) (by
      rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 6 (addr 1)
  have taken32 : s32.pc + (180 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu32 : cpuStep s32 (br 6 5 180 .BLTU) = {s32 with pc := pcAt e (if 1 < v then 212 else 36)} := by
    have eq : ((s32.reg 6).toNat < (s32.reg 5).toNat) ↔ 1 < v := by
      change 1 < (addr v).toNat ↔ _;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
    change (if decide ((s32.reg 6).toNat < (s32.reg 5).toNat) then {s32 with pc := s32.pc + (180 : BitVec 13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,eq,taken32]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 6 5 180 .BLTU)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireBltu _ s32 H32.agree H32.board 6 5 180 (by
      rw [taken32]
      apply access0_of_mod2
      rw [pcAt,pcNat H32.code (by unfold lengthOf;decide)]
      have := H32.code.aligned
      omega)) rfl (if 1 < v then 212 else 36) cpu32 rfl

  generalize pcAt e (if 1 < v then 212 else 36) = pc32 at f32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e (shape a) (if 1 < v then 212 else 36) u36 s36 at H36
  refine f24.pre (f28.pre (f32.pre (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih H36
    exact ih u36 s36 H36 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H36
  exact ih u36 s36 H36 mem rp rn rq rb rw ro

private theorem play_reset (_ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n 0))
    : Follow e m a (.reset::l) (.reset p n) := by
  intro u36 s36 H36 mem rp rn rq rb rw ro
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (addi 7 0 0)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    7 (addr 0) (by decide) (by
      rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 7 (addr 0)
  exact f36.pre (ih u40 s40 H40 mem rp rn rfl rq rb rw ro)
private theorem play_pair (ha : admitted e m a) (he : Entry m a) {p n i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .bump p n i))
    : Follow e m a (.pair p i::l) (.pair p n i) := by
  intro u40 s40 H40 mem rp rn ri rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (alu 28 10 7 .ADD)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _) rfl
    28 (addr (p + i)) (by decide) (by
      change cpuPut _ 28 (s40.reg 10 + s40.reg 7) = _;rw [rp,ri,← BitVec.ofNat_add])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 28 (addr (p + i))
  have R44 : Input a (p + i + 40) := left
  obtain ⟨u48,f44,H48⟩ := read ha (s := s44) H44 (by decide) (by unfold lengthOf;decide)
    28 (p + i + 40) 8 0 R44.fit R44.aligned (memWindow ha he R44) R44.allow 28 (by decide) 40
    (by change s44.reg 28 + addr 40 = _;rw [show s44.reg 28 = addr (p + i) from rfl,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode44 _ _ H44.board)
  have value44 : u64At s44.mem (p + i + 40+0) = x := by
    change u64At s40.mem _ = _;rw [mem];exact rx
  rw [value44] at f44 H48
  let s48 := cpuPut (cpuAdvance s44 4) 28 (addr (x))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (alu 29 11 7 .ADD)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    29 (addr (a.query + i)) (by decide) (by
      change cpuPut _ 29 (s48.reg 11 + s48.reg 7) = _;rw [show s48.reg 11 = _ from rq,show s48.reg 7 = _ from ri,← BitVec.ofNat_add])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 29 (addr (a.query + i))
  have R52 : Input a (a.query + i + 8) := right
  obtain ⟨u56,f52,H56⟩ := read ha (s := s52) H52 (by decide) (by unfold lengthOf;decide)
    29 (a.query + i + 8) 8 0 R52.fit R52.aligned (memWindow ha he R52) R52.allow 29 (by decide) 8
    (by change s52.reg 29 + addr 8 = _;rw [show s52.reg 29 = addr (a.query + i) from rfl,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode52 _ _ H52.board)
  have value52 : u64At s52.mem (a.query + i + 8+0) = y := by
    change u64At s40.mem _ = _;rw [mem];exact ry
  rw [value52] at f52 H56
  let s56 := cpuPut (cpuAdvance s52 4) 29 (addr (y))
  have taken56 : s56.pc + (156 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s56.pc = pcAt e 56 from H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 28 29 156 .BNE) = {s56 with pc := pcAt e (if x ≠ y then 212 else 60)} := by
    have eq : (s56.reg 28 ≠ s56.reg 29) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s56.reg 28 ≠ s56.reg 29) then {s56 with pc := s56.pc + (156 : BitVec 13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,eq,taken56]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u60,f56,H60⟩ := branch (s := s56) H56 (by decide) (by unfold lengthOf;decide) (br 28 29 156 .BNE)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireBne _ s56 H56.agree H56.board 28 29 156 (by decide) (H56.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 60) cpu56 rfl

  generalize pcAt e (if x ≠ y then 212 else 60) = pc56 at f56 H60
  let s60 := {s56 with pc := pc56}
  change Ready e (shape a) (if x ≠ y then 212 else 60) u60 s60 at H60
  refine f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (?_)))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H60
    exact ih u60 s60 H60 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H60
  exact ih u60 s60 H60 mem rp rn ri rq rb rw ro

private theorem play_bump (_ha : admitted e m a) (_he : Entry m a) {p n i : Nat} {l : List Block}
    (le : i+8 ≤ 128)
    (ih : Follow e m a l (if i+8 < 128 then .pair p n (i+8) else .beginKeys p n))
    : Follow e m a (.bump::l) (.bump p n i) := by
  intro u60 s60 H60 mem rp rn ri rq rb rw ro
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (addi 7 7 8)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    7 (addr (i+8)) (by decide) (by
      change cpuPut _ 7 (s60.reg 7 + addr 8) = _;rw [ri,← BitVec.ofNat_add])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 7 (addr (i+8))
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (addi 6 0 128)
    (by cases shape a <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    6 (addr 128) (by decide) (by
      rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 6 (addr 128)
  have taken68 : s68.pc + (8164 : BitVec 13).signExtend 64 = pcAt e 40 := by
    rw [show s68.pc = pcAt e 68 from H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 7 6 8164 .BLTU) = {s68 with pc := pcAt e (if i+8 < 128 then 40 else 72)} := by
    have eq : ((s68.reg 7).toNat < (s68.reg 6).toNat) ↔ i+8 < 128 := by
      change (addr (i+8)).toNat < 128 ↔ _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s68.reg 7).toNat < (s68.reg 6).toNat) then {s68 with pc := s68.pc + (8164 : BitVec 13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,eq,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u72,f68,H72⟩ := branch (s := s68) H68 (by decide) (by unfold lengthOf;decide) (br 7 6 8164 .BLTU)
    (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireBltu _ s68 H68.agree H68.board 7 6 8164 (by
      rw [taken68]
      apply access0_of_mod2
      rw [pcAt,pcNat H68.code (by unfold lengthOf;decide)]
      have := H68.code.aligned
      omega)) rfl (if i+8 < 128 then 40 else 72) cpu68 rfl

  generalize pcAt e (if i+8 < 128 then 40 else 72) = pc68 at f68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e (shape a) (if i+8 < 128 then 40 else 72) u72 s72 at H72
  refine f60.pre (f64.pre (f68.pre (?_)))
  by_cases choice : i+8 < 128
  · rw [ite_eq_left choice] at ih H72
    exact ih u72 s72 H72 mem rp rn rfl rq rb rw ro
  rw [ite_eq_right choice] at ih H72
  exact ih u72 s72 H72 mem rp rn rq rb rw ro

private theorem play_beginKeys (_ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n 0))
    : Follow e m a (.beginKeys::l) (.beginKeys p n) := by
  intro u72 s72 H72 mem rp rn rq rb rw ro
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (addi 7 0 0)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    7 (addr 0) (by decide) (by
      rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (addr 0)
  exact f72.pre (ih u76 s76 H76 mem rp rn rfl rq rb rw ro)
private theorem play_testKey (ha : admitted e m a) (he : Entry m a) {p n j : Nat} {l : List Block}
    (le : j ≤ a.keys.length)
    (ih : Follow e m a l (if a.keys.length ≤ j then .hit p else .loadKey p n j))
    : Follow e m a (.testKey::l) (.testKey p n j) := by
  intro u76 s76 H76 mem rp rn rj rq rb rw ro
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have R76 : Input a (a.query) := countCell he
  obtain ⟨u80,f76,H80⟩ := read ha (s := s76) H76 (by decide) (by unfold lengthOf;decide)
    11 (a.query) 8 0 R76.fit R76.aligned (memWindow ha he R76) R76.allow 6 (by decide) 0
    (by change s76.reg 11 + addr 0 = _;rw [show s76.reg 11 = addr (a.query) from rq,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode76 _ _ H76.board)
  have value76 : u64At s76.mem (a.query+0) = a.keys.length := by
    change u64At s76.mem _ = _;rw [mem];exact he.count
  rw [value76] at f76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 6 (addr (a.keys.length))
  have taken80 : s80.pc + (116 : BitVec 13).signExtend 64 = pcAt e 196 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu80 : cpuStep s80 (br 7 6 116 .BGEU) = {s80 with pc := pcAt e (if a.keys.length ≤ j then 196 else 84)} := by
    have eq : ((s80.reg 6).toNat ≤ (s80.reg 7).toNat) ↔ a.keys.length ≤ j := by
      change (addr a.keys.length).toNat ≤ (s80.reg 7).toNat ↔ _
      rw [show s80.reg 7 = _ from rj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s80.reg 6).toNat ≤ (s80.reg 7).toNat) then {s80 with pc := s80.pc + (116 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,eq,taken80]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;decide) (br 7 6 116 .BGEU)
    (by cases shape a <;> decide) (decode80 _ _ H80.board) (retireBgeu _ s80 H80.agree H80.board 7 6 116 (by decide) (H80.even (by decide) (by unfold lengthOf;decide))) rfl (if a.keys.length ≤ j then 196 else 84) cpu80 rfl

  generalize pcAt e (if a.keys.length ≤ j then 196 else 84) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e (shape a) (if a.keys.length ≤ j then 196 else 84) u84 s84 at H84
  refine f76.pre (f80.pre (?_))
  by_cases choice : a.keys.length ≤ j
  · rw [ite_eq_left choice] at ih H84
    exact ih u84 s84 H84 mem rp ro
  rw [ite_eq_right choice] at ih H84
  exact ih u84 s84 H84 mem rp rn rj rq rb rw ro

private theorem play_loadKey (ha : admitted e m a) (he : Entry m a) {p n j u : Nat} {l : List Block}
    (cell : Input a (a.indices+8*j)) (readU : u64At m (a.indices+8*j) = u)
    (ih : Follow e m a l (.keyWord p n j u 0))
    : Follow e m a (.loadKey j::l) (.loadKey p n j) := by
  intro u84 s84 H84 mem rp rn rj rq rb rw ro
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;decide) (shift 28 7 3 .SLLI)
    (by cases shape a <;> decide) (decode84 _ _ H84.board) (retireSll _ _ H84.agree H84.board _ _ _) rfl
    28 (addr (8*j)) (by decide) (by
      change cpuPut _ 28 (s84.reg 7 <<< 3) = _;rw [rj,scale])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 28 (addr (8*j))
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (alu 28 12 28 .ADD)
    (by cases shape a <;> decide) (decode88 _ _ H88.board) (retireAdd _ _ H88.agree H88.board _ _ _) rfl
    28 (addr (a.indices+8*j)) (by decide) (by
      change cpuPut _ 28 (s88.reg 12 + addr (8*j)) = _;rw [show s88.reg 12 = _ from rb,← BitVec.ofNat_add])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 28 (addr (a.indices+8*j))
  have R92 : Input a (a.indices+8*j) := cell
  obtain ⟨u96,f92,H96⟩ := read ha (s := s92) H92 (by decide) (by unfold lengthOf;decide)
    28 (a.indices+8*j) 8 0 R92.fit R92.aligned (memWindow ha he R92) R92.allow 28 (by decide) 0
    (by change s92.reg 28 + addr 0 = _;rw [show s92.reg 28 = addr (a.indices+8*j) from rfl,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  have value92 : u64At s92.mem (a.indices+8*j+0) = u := by
    change u64At s84.mem _ = _;rw [mem];exact readU
  rw [value92] at f92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 28 (addr (u))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;decide) (shift 28 28 7 .SLLI)
    (by cases shape a <;> decide) (decode96 _ _ H96.board) (retireSll _ _ H96.agree H96.board _ _ _) rfl
    28 (addr (128*u)) (by decide) (by
      change cpuPut _ 28 (addr u <<< 7) = _;rw [scale])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 28 (addr (128*u))
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (alu 28 13 28 .ADD)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireAdd _ _ H100.agree H100.board _ _ _) rfl
    28 (addr (a.validators+128*u)) (by decide) (by
      change cpuPut _ 28 (s100.reg 13 + addr (128*u)) = _;rw [show s100.reg 13 = _ from rw,← BitVec.ofNat_add])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 28 (addr (a.validators+128*u))
  obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (addi 29 0 48)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    29 (addr 48) (by decide) (by
      rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 29 (addr 48)
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;decide) (product 29 7 29)
    (by cases shape a <;> decide) (decode108 _ _ H108.board) (retireProduct _ _ H108.agree H108.board _ _ _) rfl
    29 (addr (48*j)) (by decide) (by
      change cpuPut _ 29 (mult_to_bits_half (l := 64) .Signed .Signed (s108.reg 7) (addr 48) .Low) = _
      rw [show s108.reg 7 = _ from rj,lantern_initialize_beacon_state_from_eth1_size.mulLowExact,← BitVec.ofNat_mul,Nat.mul_comm j])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 29 (addr (48*j))
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (alu 29 10 29 .ADD)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAdd _ _ H112.agree H112.board _ _ _) rfl
    29 (addr (p+48*j)) (by decide) (by
      change cpuPut _ 29 (s112.reg 10 + addr (48*j)) = _;rw [show s112.reg 10 = _ from rp,← BitVec.ofNat_add])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 29 (addr (p+48*j))
  exact f84.pre (f88.pre (f92.pre (f96.pre (f100.pre (f104.pre (f108.pre (f112.pre (ih u116 s116 H116 mem rp rn rj rfl rfl rq rb rw ro))))))))
private theorem play_key0 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*0))) (right : Input a (a.validators+128*u+8*0))
    (rx : u64At m (p+48*j+(168+8*0)) = x) (ry : u64At m (a.validators+128*u+8*0) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 1))
    : Follow e m a (.keyWord p j u 0::l) (.keyWord p n j u 0) := by
  intro u116 s116 H116 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*0))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*0)
  have R116 : Input a (p+48*j+(168+8*0)) := left
  obtain ⟨u120,f116,H120⟩ := read ha (s := s116) H116 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*0)) 8 0 R116.fit R116.aligned (memWindow ha he R116) R116.allow 5 (by decide) 168
    (by change s116.reg 29 + addr 168 = _;rw [show s116.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode116 _ _ H116.board)
  have value116 : u64At s116.mem (p+48*j+(168+8*0)+0) = x := by
    change u64At s116.mem _ = _;rw [mem];exact rx
  rw [value116] at f116 H120
  let s120 := cpuPut (cpuAdvance s116 4) 5 (addr (x))
  have R120 : Input a (a.validators+128*u+8*0) := right
  obtain ⟨u124,f120,H124⟩ := read ha (s := s120) H120 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*0) 8 0 R120.fit R120.aligned (memWindow ha he R120) R120.allow 6 (by decide) 0
    (by change s120.reg 28 + addr 0 = _;rw [show s120.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode120 _ _ H120.board)
  have value120 : u64At s120.mem (a.validators+128*u+8*0+0) = y := by
    change u64At s116.mem _ = _;rw [mem];exact ry
  rw [value120] at f120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 6 (addr (y))
  have taken124 : s124.pc + (88 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s124.pc = pcAt e 124 from H124.pc,pcAt,BitVec.add_assoc];rfl
  have cpu124 : cpuStep s124 (br 5 6 88 .BNE) = {s124 with pc := pcAt e (if x ≠ y then 212 else 128)} := by
    have eq : (s124.reg 5 ≠ s124.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s124.reg 5 ≠ s124.reg 6) then {s124 with pc := s124.pc + (88 : BitVec 13).signExtend 64} else cpuAdvance s124 4) = _
    simp only [decide_eq_true_eq,eq,taken124]
    split
    · rfl
    · exact congrArg (fun p => {s124 with pc := p}) (advanceAt (s := s124) H124.pc 4)
  obtain ⟨u128,f124,H128⟩ := branch (s := s124) H124 (by decide) (by unfold lengthOf;decide) (br 5 6 88 .BNE)
    (by cases shape a <;> decide) (decode124 _ _ H124.board) (retireBne _ s124 H124.agree H124.board 5 6 88 (by decide) (H124.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 128) cpu124 rfl

  generalize pcAt e (if x ≠ y then 212 else 128) = pc124 at f124 H128
  let s128 := {s124 with pc := pc124}
  change Ready e (shape a) (if x ≠ y then 212 else 128) u128 s128 at H128
  refine f116.pre (f120.pre (f124.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H128
    exact ih u128 s128 H128 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H128
  exact ih u128 s128 H128 mem rp rn rj ru rv rq rb rw ro

private theorem play_key1 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*1))) (right : Input a (a.validators+128*u+8*1))
    (rx : u64At m (p+48*j+(168+8*1)) = x) (ry : u64At m (a.validators+128*u+8*1) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 2))
    : Follow e m a (.keyWord p j u 1::l) (.keyWord p n j u 1) := by
  intro u128 s128 H128 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*1))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*1)
  have R128 : Input a (p+48*j+(168+8*1)) := left
  obtain ⟨u132,f128,H132⟩ := read ha (s := s128) H128 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*1)) 8 0 R128.fit R128.aligned (memWindow ha he R128) R128.allow 5 (by decide) 176
    (by change s128.reg 29 + addr 176 = _;rw [show s128.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode128 _ _ H128.board)
  have value128 : u64At s128.mem (p+48*j+(168+8*1)+0) = x := by
    change u64At s128.mem _ = _;rw [mem];exact rx
  rw [value128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 5 (addr (x))
  have R132 : Input a (a.validators+128*u+8*1) := right
  obtain ⟨u136,f132,H136⟩ := read ha (s := s132) H132 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*1) 8 0 R132.fit R132.aligned (memWindow ha he R132) R132.allow 6 (by decide) 8
    (by change s132.reg 28 + addr 8 = _;rw [show s132.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode132 _ _ H132.board)
  have value132 : u64At s132.mem (a.validators+128*u+8*1+0) = y := by
    change u64At s128.mem _ = _;rw [mem];exact ry
  rw [value132] at f132 H136
  let s136 := cpuPut (cpuAdvance s132 4) 6 (addr (y))
  have taken136 : s136.pc + (76 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s136.pc = pcAt e 136 from H136.pc,pcAt,BitVec.add_assoc];rfl
  have cpu136 : cpuStep s136 (br 5 6 76 .BNE) = {s136 with pc := pcAt e (if x ≠ y then 212 else 140)} := by
    have eq : (s136.reg 5 ≠ s136.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s136.reg 5 ≠ s136.reg 6) then {s136 with pc := s136.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s136 4) = _
    simp only [decide_eq_true_eq,eq,taken136]
    split
    · rfl
    · exact congrArg (fun p => {s136 with pc := p}) (advanceAt (s := s136) H136.pc 4)
  obtain ⟨u140,f136,H140⟩ := branch (s := s136) H136 (by decide) (by unfold lengthOf;decide) (br 5 6 76 .BNE)
    (by cases shape a <;> decide) (decode136 _ _ H136.board) (retireBne _ s136 H136.agree H136.board 5 6 76 (by decide) (H136.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 140) cpu136 rfl

  generalize pcAt e (if x ≠ y then 212 else 140) = pc136 at f136 H140
  let s140 := {s136 with pc := pc136}
  change Ready e (shape a) (if x ≠ y then 212 else 140) u140 s140 at H140
  refine f128.pre (f132.pre (f136.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H140
    exact ih u140 s140 H140 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H140
  exact ih u140 s140 H140 mem rp rn rj ru rv rq rb rw ro

private theorem play_key2 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*2))) (right : Input a (a.validators+128*u+8*2))
    (rx : u64At m (p+48*j+(168+8*2)) = x) (ry : u64At m (a.validators+128*u+8*2) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 3))
    : Follow e m a (.keyWord p j u 2::l) (.keyWord p n j u 2) := by
  intro u140 s140 H140 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*2))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*2)
  have R140 : Input a (p+48*j+(168+8*2)) := left
  obtain ⟨u144,f140,H144⟩ := read ha (s := s140) H140 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*2)) 8 0 R140.fit R140.aligned (memWindow ha he R140) R140.allow 5 (by decide) 184
    (by change s140.reg 29 + addr 184 = _;rw [show s140.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode140 _ _ H140.board)
  have value140 : u64At s140.mem (p+48*j+(168+8*2)+0) = x := by
    change u64At s140.mem _ = _;rw [mem];exact rx
  rw [value140] at f140 H144
  let s144 := cpuPut (cpuAdvance s140 4) 5 (addr (x))
  have R144 : Input a (a.validators+128*u+8*2) := right
  obtain ⟨u148,f144,H148⟩ := read ha (s := s144) H144 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*2) 8 0 R144.fit R144.aligned (memWindow ha he R144) R144.allow 6 (by decide) 16
    (by change s144.reg 28 + addr 16 = _;rw [show s144.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode144 _ _ H144.board)
  have value144 : u64At s144.mem (a.validators+128*u+8*2+0) = y := by
    change u64At s140.mem _ = _;rw [mem];exact ry
  rw [value144] at f144 H148
  let s148 := cpuPut (cpuAdvance s144 4) 6 (addr (y))
  have taken148 : s148.pc + (64 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s148.pc = pcAt e 148 from H148.pc,pcAt,BitVec.add_assoc];rfl
  have cpu148 : cpuStep s148 (br 5 6 64 .BNE) = {s148 with pc := pcAt e (if x ≠ y then 212 else 152)} := by
    have eq : (s148.reg 5 ≠ s148.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s148.reg 5 ≠ s148.reg 6) then {s148 with pc := s148.pc + (64 : BitVec 13).signExtend 64} else cpuAdvance s148 4) = _
    simp only [decide_eq_true_eq,eq,taken148]
    split
    · rfl
    · exact congrArg (fun p => {s148 with pc := p}) (advanceAt (s := s148) H148.pc 4)
  obtain ⟨u152,f148,H152⟩ := branch (s := s148) H148 (by decide) (by unfold lengthOf;decide) (br 5 6 64 .BNE)
    (by cases shape a <;> decide) (decode148 _ _ H148.board) (retireBne _ s148 H148.agree H148.board 5 6 64 (by decide) (H148.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 152) cpu148 rfl

  generalize pcAt e (if x ≠ y then 212 else 152) = pc148 at f148 H152
  let s152 := {s148 with pc := pc148}
  change Ready e (shape a) (if x ≠ y then 212 else 152) u152 s152 at H152
  refine f140.pre (f144.pre (f148.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H152
    exact ih u152 s152 H152 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H152
  exact ih u152 s152 H152 mem rp rn rj ru rv rq rb rw ro

private theorem play_key3 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*3))) (right : Input a (a.validators+128*u+8*3))
    (rx : u64At m (p+48*j+(168+8*3)) = x) (ry : u64At m (a.validators+128*u+8*3) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 4))
    : Follow e m a (.keyWord p j u 3::l) (.keyWord p n j u 3) := by
  intro u152 s152 H152 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*3))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*3)
  have R152 : Input a (p+48*j+(168+8*3)) := left
  obtain ⟨u156,f152,H156⟩ := read ha (s := s152) H152 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*3)) 8 0 R152.fit R152.aligned (memWindow ha he R152) R152.allow 5 (by decide) 192
    (by change s152.reg 29 + addr 192 = _;rw [show s152.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode152 _ _ H152.board)
  have value152 : u64At s152.mem (p+48*j+(168+8*3)+0) = x := by
    change u64At s152.mem _ = _;rw [mem];exact rx
  rw [value152] at f152 H156
  let s156 := cpuPut (cpuAdvance s152 4) 5 (addr (x))
  have R156 : Input a (a.validators+128*u+8*3) := right
  obtain ⟨u160,f156,H160⟩ := read ha (s := s156) H156 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*3) 8 0 R156.fit R156.aligned (memWindow ha he R156) R156.allow 6 (by decide) 24
    (by change s156.reg 28 + addr 24 = _;rw [show s156.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode156 _ _ H156.board)
  have value156 : u64At s156.mem (a.validators+128*u+8*3+0) = y := by
    change u64At s152.mem _ = _;rw [mem];exact ry
  rw [value156] at f156 H160
  let s160 := cpuPut (cpuAdvance s156 4) 6 (addr (y))
  have taken160 : s160.pc + (52 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s160.pc = pcAt e 160 from H160.pc,pcAt,BitVec.add_assoc];rfl
  have cpu160 : cpuStep s160 (br 5 6 52 .BNE) = {s160 with pc := pcAt e (if x ≠ y then 212 else 164)} := by
    have eq : (s160.reg 5 ≠ s160.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s160.reg 5 ≠ s160.reg 6) then {s160 with pc := s160.pc + (52 : BitVec 13).signExtend 64} else cpuAdvance s160 4) = _
    simp only [decide_eq_true_eq,eq,taken160]
    split
    · rfl
    · exact congrArg (fun p => {s160 with pc := p}) (advanceAt (s := s160) H160.pc 4)
  obtain ⟨u164,f160,H164⟩ := branch (s := s160) H160 (by decide) (by unfold lengthOf;decide) (br 5 6 52 .BNE)
    (by cases shape a <;> decide) (decode160 _ _ H160.board) (retireBne _ s160 H160.agree H160.board 5 6 52 (by decide) (H160.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 164) cpu160 rfl

  generalize pcAt e (if x ≠ y then 212 else 164) = pc160 at f160 H164
  let s164 := {s160 with pc := pc160}
  change Ready e (shape a) (if x ≠ y then 212 else 164) u164 s164 at H164
  refine f152.pre (f156.pre (f160.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H164
    exact ih u164 s164 H164 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H164
  exact ih u164 s164 H164 mem rp rn rj ru rv rq rb rw ro

private theorem play_key4 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*4))) (right : Input a (a.validators+128*u+8*4))
    (rx : u64At m (p+48*j+(168+8*4)) = x) (ry : u64At m (a.validators+128*u+8*4) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 5))
    : Follow e m a (.keyWord p j u 4::l) (.keyWord p n j u 4) := by
  intro u164 s164 H164 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*4))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*4)
  have R164 : Input a (p+48*j+(168+8*4)) := left
  obtain ⟨u168,f164,H168⟩ := read ha (s := s164) H164 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*4)) 8 0 R164.fit R164.aligned (memWindow ha he R164) R164.allow 5 (by decide) 200
    (by change s164.reg 29 + addr 200 = _;rw [show s164.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode164 _ _ H164.board)
  have value164 : u64At s164.mem (p+48*j+(168+8*4)+0) = x := by
    change u64At s164.mem _ = _;rw [mem];exact rx
  rw [value164] at f164 H168
  let s168 := cpuPut (cpuAdvance s164 4) 5 (addr (x))
  have R168 : Input a (a.validators+128*u+8*4) := right
  obtain ⟨u172,f168,H172⟩ := read ha (s := s168) H168 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*4) 8 0 R168.fit R168.aligned (memWindow ha he R168) R168.allow 6 (by decide) 32
    (by change s168.reg 28 + addr 32 = _;rw [show s168.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode168 _ _ H168.board)
  have value168 : u64At s168.mem (a.validators+128*u+8*4+0) = y := by
    change u64At s164.mem _ = _;rw [mem];exact ry
  rw [value168] at f168 H172
  let s172 := cpuPut (cpuAdvance s168 4) 6 (addr (y))
  have taken172 : s172.pc + (40 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s172.pc = pcAt e 172 from H172.pc,pcAt,BitVec.add_assoc];rfl
  have cpu172 : cpuStep s172 (br 5 6 40 .BNE) = {s172 with pc := pcAt e (if x ≠ y then 212 else 176)} := by
    have eq : (s172.reg 5 ≠ s172.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s172.reg 5 ≠ s172.reg 6) then {s172 with pc := s172.pc + (40 : BitVec 13).signExtend 64} else cpuAdvance s172 4) = _
    simp only [decide_eq_true_eq,eq,taken172]
    split
    · rfl
    · exact congrArg (fun p => {s172 with pc := p}) (advanceAt (s := s172) H172.pc 4)
  obtain ⟨u176,f172,H176⟩ := branch (s := s172) H172 (by decide) (by unfold lengthOf;decide) (br 5 6 40 .BNE)
    (by cases shape a <;> decide) (decode172 _ _ H172.board) (retireBne _ s172 H172.agree H172.board 5 6 40 (by decide) (H172.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 176) cpu172 rfl

  generalize pcAt e (if x ≠ y then 212 else 176) = pc172 at f172 H176
  let s176 := {s172 with pc := pc172}
  change Ready e (shape a) (if x ≠ y then 212 else 176) u176 s176 at H176
  refine f164.pre (f168.pre (f172.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H176
    exact ih u176 s176 H176 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H176
  exact ih u176 s176 H176 mem rp rn rj ru rv rq rb rw ro

private theorem play_key5 (ha : admitted e m a) (he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*5))) (right : Input a (a.validators+128*u+8*5))
    (rx : u64At m (p+48*j+(168+8*5)) = x) (ry : u64At m (a.validators+128*u+8*5) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .nextKey p n j))
    : Follow e m a (.keyWord p j u 5::l) (.keyWord p n j u 5) := by
  intro u176 s176 H176 mem rp rn rj ru rv rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*5))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*5)
  have R176 : Input a (p+48*j+(168+8*5)) := left
  obtain ⟨u180,f176,H180⟩ := read ha (s := s176) H176 (by decide) (by unfold lengthOf;decide)
    29 (p+48*j+(168+8*5)) 8 0 R176.fit R176.aligned (memWindow ha he R176) R176.allow 5 (by decide) 208
    (by change s176.reg 29 + addr 208 = _;rw [show s176.reg 29 = addr (p+48*j) from rv,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode176 _ _ H176.board)
  have value176 : u64At s176.mem (p+48*j+(168+8*5)+0) = x := by
    change u64At s176.mem _ = _;rw [mem];exact rx
  rw [value176] at f176 H180
  let s180 := cpuPut (cpuAdvance s176 4) 5 (addr (x))
  have R180 : Input a (a.validators+128*u+8*5) := right
  obtain ⟨u184,f180,H184⟩ := read ha (s := s180) H180 (by decide) (by unfold lengthOf;decide)
    28 (a.validators+128*u+8*5) 8 0 R180.fit R180.aligned (memWindow ha he R180) R180.allow 6 (by decide) 40
    (by change s180.reg 28 + addr 40 = _;rw [show s180.reg 28 = addr (a.validators+128*u) from ru,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode180 _ _ H180.board)
  have value180 : u64At s180.mem (a.validators+128*u+8*5+0) = y := by
    change u64At s176.mem _ = _;rw [mem];exact ry
  rw [value180] at f180 H184
  let s184 := cpuPut (cpuAdvance s180 4) 6 (addr (y))
  have taken184 : s184.pc + (28 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s184.pc = pcAt e 184 from H184.pc,pcAt,BitVec.add_assoc];rfl
  have cpu184 : cpuStep s184 (br 5 6 28 .BNE) = {s184 with pc := pcAt e (if x ≠ y then 212 else 188)} := by
    have eq : (s184.reg 5 ≠ s184.reg 6) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s184.reg 5 ≠ s184.reg 6) then {s184 with pc := s184.pc + (28 : BitVec 13).signExtend 64} else cpuAdvance s184 4) = _
    simp only [decide_eq_true_eq,eq,taken184]
    split
    · rfl
    · exact congrArg (fun p => {s184 with pc := p}) (advanceAt (s := s184) H184.pc 4)
  obtain ⟨u188,f184,H188⟩ := branch (s := s184) H184 (by decide) (by unfold lengthOf;decide) (br 5 6 28 .BNE)
    (by cases shape a <;> decide) (decode184 _ _ H184.board) (retireBne _ s184 H184.agree H184.board 5 6 28 (by decide) (H184.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 212 else 188) cpu184 rfl

  generalize pcAt e (if x ≠ y then 212 else 188) = pc184 at f184 H188
  let s188 := {s184 with pc := pc184}
  change Ready e (shape a) (if x ≠ y then 212 else 188) u188 s188 at H188
  refine f176.pre (f180.pre (f184.pre (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H188
    exact ih u188 s188 H188 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih H188
  exact ih u188 s188 H188 mem rp rn rj rq rb rw ro

private theorem play_nextKey (_ha : admitted e m a) (_he : Entry m a) {p n j : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n (j+1)))
    : Follow e m a (.nextKey::l) (.nextKey p n j) := by
  intro u188 s188 H188 mem rp rn rj rq rb rw ro
  obtain ⟨u192,f188,H192⟩ := setReg (s := s188) H188 (by decide) (by unfold lengthOf;decide) (addi 7 7 1)
    (by cases shape a <;> decide) (decode188 _ _ H188.board) (retireAddi _ _ H188.agree H188.board _ _ _) rfl
    7 (addr (j+1)) (by decide) (by
      change cpuPut _ 7 (s188.reg 7 + addr 1) = _;rw [rj,← BitVec.ofNat_add])
    (ev := quiet e 188) (Event.mk.injEq .. |>.mpr ⟨H188.pc,H188.sp,rfl,rfl⟩)
  let s192 := cpuPut (cpuAdvance s188 4) 7 (addr (j+1))
  obtain ⟨u196,f192,H196⟩ := branch (s := s192) H192 (by decide) (by unfold lengthOf;decide) (jump 2097036)
    (by cases shape a <;> decide) (decode192 _ _ H192.board) (retireJump _ _ H192.agree H192.board _ (by decide) (H192.even (by decide) (by unfold lengthOf;decide))) rfl
    76 (by change {s192 with pc := s192.pc + (2097036#21).signExtend 64} = _;rw [show s192.pc = pcAt e 192 from H192.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s196 := {s192 with pc := pcAt e 76}
  exact f188.pre (f192.pre (ih u196 s196 H196 mem rp rn rfl rq rb rw ro))
private theorem play_skip (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k) (le : 168+48*k ≤ n)
    (ih : Follow e m a l (.test (p+(168+48*k)) (n-(168+48*k))))
    : Follow e m a (.skip p::l) (.skip p n) := by
  intro u212 s212 H212 mem rp rn rq rb rw ro
  have R212 : Input a (p+8) := cell
  obtain ⟨u216,f212,H216⟩ := read ha (s := s212) H212 (by decide) (by unfold lengthOf;decide)
    10 (p+8) 8 0 R212.fit R212.aligned (memWindow ha he R212) R212.allow 5 (by decide) 8
    (by change s212.reg 10 + addr 8 = _;rw [show s212.reg 10 = addr (p) from rp,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode212 _ _ H212.board)
  have value212 : u64At s212.mem (p+8+0) = k := by
    change u64At s212.mem _ = _;rw [mem];exact readK
  rw [value212] at f212 H216
  let s216 := cpuPut (cpuAdvance s212 4) 5 (addr (k))
  obtain ⟨u220,f216,H220⟩ := setReg (s := s216) H216 (by decide) (by unfold lengthOf;decide) (addi 6 0 48)
    (by cases shape a <;> decide) (decode216 _ _ H216.board) (retireAddi _ _ H216.agree H216.board _ _ _) rfl
    6 (addr 48) (by decide) (by
      rfl)
    (ev := quiet e 216) (Event.mk.injEq .. |>.mpr ⟨H216.pc,H216.sp,rfl,rfl⟩)
  let s220 := cpuPut (cpuAdvance s216 4) 6 (addr 48)
  obtain ⟨u224,f220,H224⟩ := setReg (s := s220) H220 (by decide) (by unfold lengthOf;decide) (product 6 5 6)
    (by cases shape a <;> decide) (decode220 _ _ H220.board) (retireProduct _ _ H220.agree H220.board _ _ _) rfl
    6 (addr (48*k)) (by decide) (by
      change cpuPut _ 6 (mult_to_bits_half (l := 64) .Signed .Signed (addr k) (addr 48) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,← BitVec.ofNat_mul,Nat.mul_comm k])
    (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H220.pc,H220.sp,rfl,rfl⟩)
  let s224 := cpuPut (cpuAdvance s220 4) 6 (addr (48*k))
  obtain ⟨u228,f224,H228⟩ := setReg (s := s224) H224 (by decide) (by unfold lengthOf;decide) (addi 6 6 168)
    (by cases shape a <;> decide) (decode224 _ _ H224.board) (retireAddi _ _ H224.agree H224.board _ _ _) rfl
    6 (addr (168+48*k)) (by decide) (by
      change cpuPut _ 6 (addr (48*k) + addr 168) = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)])
    (ev := quiet e 224) (Event.mk.injEq .. |>.mpr ⟨H224.pc,H224.sp,rfl,rfl⟩)
  let s228 := cpuPut (cpuAdvance s224 4) 6 (addr (168+48*k))
  obtain ⟨u232,f228,H232⟩ := setReg (s := s228) H228 (by decide) (by unfold lengthOf;decide) (alu 10 10 6 .ADD)
    (by cases shape a <;> decide) (decode228 _ _ H228.board) (retireAdd _ _ H228.agree H228.board _ _ _) rfl
    10 (addr (p+(168+48*k))) (by decide) (by
      change cpuPut _ 10 (s228.reg 10 + addr (168+48*k)) = _;rw [show s228.reg 10 = _ from rp,← BitVec.ofNat_add])
    (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨H228.pc,H228.sp,rfl,rfl⟩)
  let s232 := cpuPut (cpuAdvance s228 4) 10 (addr (p+(168+48*k)))
  obtain ⟨u236,f232,H236⟩ := setReg (s := s232) H232 (by decide) (by unfold lengthOf;decide) (alu 15 15 6 .SUB)
    (by cases shape a <;> decide) (decode232 _ _ H232.board) (retireSub _ _ H232.agree H232.board _ _ _) rfl
    15 (addr (n-(168+48*k))) (by decide) (by
      change cpuPut _ 15 (s232.reg 15 - addr (168+48*k)) = _;rw [show s232.reg 15 = _ from rn,removeSize le])
    (ev := quiet e 232) (Event.mk.injEq .. |>.mpr ⟨H232.pc,H232.sp,rfl,rfl⟩)
  let s236 := cpuPut (cpuAdvance s232 4) 15 (addr (n-(168+48*k)))
  obtain ⟨u240,f236,H240⟩ := branch (s := s236) H236 (by decide) (by unfold lengthOf;decide) (jump 2096924)
    (by cases shape a <;> decide) (decode236 _ _ H236.board) (retireJump _ _ H236.agree H236.board _ (by decide) (H236.even (by decide) (by unfold lengthOf;decide))) rfl
    8 (by change {s236 with pc := s236.pc + (2096924#21).signExtend 64} = _;rw [show s236.pc = pcAt e 236 from H236.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s240 := {s236 with pc := pcAt e 8}
  exact f212.pre (f216.pre (f220.pre (f224.pre (f228.pre (f232.pre (f236.pre (ih u240 s240 H240 mem rfl rfl rq rb rw ro)))))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {p v : Nat}
    (cell : Input a p) (readV : u64At m p = v) (ans : v = SigFindIndexed.ref m a)
    : Follow e m a ([.hit p]) (.hit p) := by
  intro u196 s196 H196 mem rp ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have R196 : Input a (p) := cell
  obtain ⟨u200,f196,H200⟩ := read ha (s := s196) H196 (by decide) (by unfold lengthOf;decide)
    10 (p) 8 0 R196.fit R196.aligned (memWindow ha he R196) R196.allow 5 (by decide) 0
    (by change s196.reg 10 + addr 0 = _;rw [show s196.reg 10 = addr (p) from rp,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode196 _ _ H196.board)
  have value196 : u64At s196.mem (p+0) = v := by
    change u64At s196.mem _ = _;rw [mem];exact readV
  rw [value196] at f196 H200
  let s200 := cpuPut (cpuAdvance s196 4) 5 (addr (v))
  have W200 : Output a (a.out) := outputCell he
  obtain ⟨u204,f200,H204,w200⟩ := write ha (s := s200) H200 (by decide) (by unfold lengthOf;decide)
    5 14 0 (a.out) (v) (by change s200.reg 14 + 0#64 = _;rw [BitVec.add_zero];exact ro) (rfl)
    W200.fit W200.aligned (outRam ha W200) (hv) W200.allow (by cases shape a <;> decide) (decode200 _ _ H200.board)
  let s204 := {cpuAdvance s200 4 with mem := store64Mem s200.mem (addr (a.out)) (addr (v))}
  exact f196.pre (f200.pre (finish ha H204 (by decide : 0 < 2^64) (complete mem ans w200) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode204 _ _ H204.board) (decode208 _)))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFindIndexed.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro u240 s240 H240 mem ro
  obtain ⟨u244,f240,H244⟩ := setReg (s := s240) H240 (by decide) (by unfold lengthOf;decide) (addi 5 0 4095)
    (by cases shape a <;> decide) (decode240 _ _ H240.board) (retireAddi _ _ H240.agree H240.board _ _ _) rfl
    5 (addr missing) (by decide) (by
      change cpuPut _ 5 (0#64 + (4095#12).signExtend 64) = _;exact congrArg (cpuPut (cpuAdvance s240 4) 5) (by decide))
    (ev := quiet e 240) (Event.mk.injEq .. |>.mpr ⟨H240.pc,H240.sp,rfl,rfl⟩)
  let s244 := cpuPut (cpuAdvance s240 4) 5 (addr missing)
  have W244 : Output a (a.out) := outputCell he
  obtain ⟨u248,f244,H248,w244⟩ := write ha (s := s244) H244 (by decide) (by unfold lengthOf;decide)
    5 14 0 (a.out) (missing) (by change s244.reg 14 + 0#64 = _;rw [BitVec.add_zero];exact ro) (rfl)
    W244.fit W244.aligned (outRam ha W244) (by decide) W244.allow (by cases shape a <;> decide) (decode244 _ _ H244.board)
  let s248 := {cpuAdvance s244 4 with mem := store64Mem s244.mem (addr (a.out)) (addr (missing))}
  exact f240.pre (f244.pre (finish ha H248 (by decide : 0 < 2^64) (complete mem ans w244) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode248 _ _ H248.board) (decode252 _)))
private theorem run (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le _ ih => exact play_bump ha he le ih
  | beginKeys _ ih => exact play_beginKeys ha he ih
  | testKey le _ ih => exact play_testKey ha he le ih
  | loadKey cell readU _ ih => exact play_loadKey ha he cell readU ih
  | @keyWord p n j u d x y l small left right rx ry _ ih =>
    have six : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact play_key0 ha he left right rx ry ih
    · exact play_key1 ha he left right rx ry ih
    · exact play_key2 ha he left right rx ry ih
    · exact play_key3 ha he left right rx ry ih
    · exact play_key4 ha he left right rx ry ih
    · exact play_key5 ha he left right rx ry ih
  | nextKey _ ih => exact play_nextKey ha he ih
  | hit cell readV ans => exact play_hit ha he cell readV ans
  | skip cell readK le _ ih => exact play_skip ha he cell readK le ih
  | miss ans => exact play_miss ha he ans
end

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
  have arg0 : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.indices := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.validators := h.argRegs 3 (by simp [argsList])
  have arg4 : s0.reg 14 = addr a.out := h.argRegs 4 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he (legal he).1 m0 s0 H0 mem arg0 arg1 arg2 arg3 arg4
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_sig_find_indexed
