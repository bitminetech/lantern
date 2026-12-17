import LanternProofs.CommitteeKey
import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_committee_key.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_committee_key

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeKey
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.CommitteeKey
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 60000
set_option maxHeartbeats 1400000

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

set_option maxHeartbeats 1400000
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

def saveLog (e : Env) (a : Args) : List Event :=
  writeLog e 132 (dest a 0) :: writeLog e 136 (dest a 1) :: writeLog e 140 (dest a 2) :: writeLog e 144 (dest a 3) :: writeLog e 148 (dest a 4) :: writeLog e 152 (dest a 5) :: writeLog e 156 (dest a 6) :: writeLog e 160 (dest a 7) :: quiet e 164 :: quiet e 168 :: []

def tailLog (e : Env) (a : Args) : List Event :=
  readLog e 116 (a.view+16) :: readLog e 120 (a.view+24) :: readLog e 124 (a.view+32) :: readLog e 128 (a.view+40) :: saveLog e a

def zeroLog (e : Env) (a : Args) : List Event :=
  quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: tailLog e a

def selectedLog (e : Env) (a : Args) : List Event :=
  quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: readLog e 80 (root a+0*8) :: readLog e 84 (root a+1*8) :: readLog e 88 (root a+2*8) :: readLog e 92 (root a+3*8) :: quiet e 96 :: tailLog e a

def ageLog (e : Env) (a : Args) : List Event :=
  quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: if window a.preset < a.current-target a then zeroLog e a else selectedLog e a

def compareLog (e : Env) (a : Args) : List Event :=
  quiet e 44 :: if a.current ≤ target a then zeroLog e a else ageLog e a

def earlyLog (e : Env) (a : Args) : List Event :=
  quiet e 40 :: compareLog e a

def computeLog (e : Env) (a : Args) : List Event :=
  quiet e 28 :: quiet e 32 :: quiet e 36 :: compareLog e a

def checkLog (e : Env) (a : Args) : List Event :=
  quiet e 16 :: quiet e 20 :: quiet e 24 :: if Future a then zeroLog e a else computeLog e a

def footprint (e : Env) (a : Args) : List Event :=
  readLog e 0 (a.epoch) :: readLog e 4 (a.view+48) :: quiet e 8 :: quiet e 12 :: if a.number < 5 then earlyLog e a else checkLog e a

attribute [local irreducible] u64At target
private theorem publishKey (ha : admitted e m a) (he : Entry m a)
    (s132 : CPU) (H132 : Ready e (shape a) 132 u s132) (mem : s132.mem = m)
    (out : s132.reg 12 = addr (a.out))
    (v0 : s132.reg 28 = addr (Lantern.Reference.CommitteeKey.word m a 0))
    (v1 : s132.reg 29 = addr (Lantern.Reference.CommitteeKey.word m a 1))
    (v2 : s132.reg 30 = addr (Lantern.Reference.CommitteeKey.word m a 2))
    (v3 : s132.reg 31 = addr (Lantern.Reference.CommitteeKey.word m a 3))
    (v4 : s132.reg 13 = addr (Lantern.Reference.CommitteeKey.word m a 4))
    (v5 : s132.reg 14 = addr (Lantern.Reference.CommitteeKey.word m a 5))
    (v6 : s132.reg 15 = addr (Lantern.Reference.CommitteeKey.word m a 6))
    (v7 : s132.reg 16 = addr (Lantern.Reference.CommitteeKey.word m a 7))
    : Runs e m a u s132 (saveLog e a) := by
  have c0 : Copied m s132.mem a 0 := by rw [mem];exact empty ..
  have W132 : Output a (dest a 0) := outputCell he 0 (by decide)
  obtain ⟨u136,f132,H136,w132⟩ := write ha (s := s132) H132 (by decide) (by unfold lengthOf;decide)
    28 12 32 (dest a 0) (Lantern.Reference.CommitteeKey.word m a 0) (by change s132.reg 12 + addr 32 = _;rw [out,← BitVec.ofNat_add];rfl) (v0)
    W132.fit W132.aligned (outRam ha W132) (valueBound m a 0) W132.allow (by cases shape a <;> decide) (decode132 _ _ H132.board)
  let s136 := {cpuAdvance s132 4 with mem := store64Mem s132.mem (addr (dest a 0)) (addr (Lantern.Reference.CommitteeKey.word m a 0))}
  have c1 : Copied m s136.mem a 1 := c0.push he (by decide) rfl w132
  have W136 : Output a (dest a 1) := outputCell he 1 (by decide)
  obtain ⟨u140,f136,H140,w136⟩ := write ha (s := s136) H136 (by decide) (by unfold lengthOf;decide)
    29 12 40 (dest a 1) (Lantern.Reference.CommitteeKey.word m a 1) (by change s132.reg 12 + addr 40 = _;rw [out,← BitVec.ofNat_add];rfl) (v1)
    W136.fit W136.aligned (outRam ha W136) (valueBound m a 1) W136.allow (by cases shape a <;> decide) (decode136 _ _ H136.board)
  let s140 := {cpuAdvance s136 4 with mem := store64Mem s136.mem (addr (dest a 1)) (addr (Lantern.Reference.CommitteeKey.word m a 1))}
  have c2 : Copied m s140.mem a 2 := c1.push he (by decide) rfl w136
  have W140 : Output a (dest a 2) := outputCell he 2 (by decide)
  obtain ⟨u144,f140,H144,w140⟩ := write ha (s := s140) H140 (by decide) (by unfold lengthOf;decide)
    30 12 48 (dest a 2) (Lantern.Reference.CommitteeKey.word m a 2) (by change s132.reg 12 + addr 48 = _;rw [out,← BitVec.ofNat_add];rfl) (v2)
    W140.fit W140.aligned (outRam ha W140) (valueBound m a 2) W140.allow (by cases shape a <;> decide) (decode140 _ _ H140.board)
  let s144 := {cpuAdvance s140 4 with mem := store64Mem s140.mem (addr (dest a 2)) (addr (Lantern.Reference.CommitteeKey.word m a 2))}
  have c3 : Copied m s144.mem a 3 := c2.push he (by decide) rfl w140
  have W144 : Output a (dest a 3) := outputCell he 3 (by decide)
  obtain ⟨u148,f144,H148,w144⟩ := write ha (s := s144) H144 (by decide) (by unfold lengthOf;decide)
    31 12 56 (dest a 3) (Lantern.Reference.CommitteeKey.word m a 3) (by change s132.reg 12 + addr 56 = _;rw [out,← BitVec.ofNat_add];rfl) (v3)
    W144.fit W144.aligned (outRam ha W144) (valueBound m a 3) W144.allow (by cases shape a <;> decide) (decode144 _ _ H144.board)
  let s148 := {cpuAdvance s144 4 with mem := store64Mem s144.mem (addr (dest a 3)) (addr (Lantern.Reference.CommitteeKey.word m a 3))}
  have c4 : Copied m s148.mem a 4 := c3.push he (by decide) rfl w144
  have W148 : Output a (dest a 4) := outputCell he 4 (by decide)
  obtain ⟨u152,f148,H152,w148⟩ := write ha (s := s148) H148 (by decide) (by unfold lengthOf;decide)
    13 12 64 (dest a 4) (Lantern.Reference.CommitteeKey.word m a 4) (by change s132.reg 12 + addr 64 = _;rw [out,← BitVec.ofNat_add];rfl) (v4)
    W148.fit W148.aligned (outRam ha W148) (valueBound m a 4) W148.allow (by cases shape a <;> decide) (decode148 _ _ H148.board)
  let s152 := {cpuAdvance s148 4 with mem := store64Mem s148.mem (addr (dest a 4)) (addr (Lantern.Reference.CommitteeKey.word m a 4))}
  have c5 : Copied m s152.mem a 5 := c4.push he (by decide) rfl w148
  have W152 : Output a (dest a 5) := outputCell he 5 (by decide)
  obtain ⟨u156,f152,H156,w152⟩ := write ha (s := s152) H152 (by decide) (by unfold lengthOf;decide)
    14 12 72 (dest a 5) (Lantern.Reference.CommitteeKey.word m a 5) (by change s132.reg 12 + addr 72 = _;rw [out,← BitVec.ofNat_add];rfl) (v5)
    W152.fit W152.aligned (outRam ha W152) (valueBound m a 5) W152.allow (by cases shape a <;> decide) (decode152 _ _ H152.board)
  let s156 := {cpuAdvance s152 4 with mem := store64Mem s152.mem (addr (dest a 5)) (addr (Lantern.Reference.CommitteeKey.word m a 5))}
  have c6 : Copied m s156.mem a 6 := c5.push he (by decide) rfl w152
  have W156 : Output a (dest a 6) := outputCell he 6 (by decide)
  obtain ⟨u160,f156,H160,w156⟩ := write ha (s := s156) H156 (by decide) (by unfold lengthOf;decide)
    15 12 80 (dest a 6) (Lantern.Reference.CommitteeKey.word m a 6) (by change s132.reg 12 + addr 80 = _;rw [out,← BitVec.ofNat_add];rfl) (v6)
    W156.fit W156.aligned (outRam ha W156) (valueBound m a 6) W156.allow (by cases shape a <;> decide) (decode156 _ _ H156.board)
  let s160 := {cpuAdvance s156 4 with mem := store64Mem s156.mem (addr (dest a 6)) (addr (Lantern.Reference.CommitteeKey.word m a 6))}
  have c7 : Copied m s160.mem a 7 := c6.push he (by decide) rfl w156
  have W160 : Output a (dest a 7) := outputCell he 7 (by decide)
  obtain ⟨u164,f160,H164,w160⟩ := write ha (s := s160) H160 (by decide) (by unfold lengthOf;decide)
    16 12 88 (dest a 7) (Lantern.Reference.CommitteeKey.word m a 7) (by change s132.reg 12 + addr 88 = _;rw [out,← BitVec.ofNat_add];rfl) (v7)
    W160.fit W160.aligned (outRam ha W160) (valueBound m a 7) W160.allow (by cases shape a <;> decide) (decode160 _ _ H160.board)
  let s164 := {cpuAdvance s160 4 with mem := store64Mem s160.mem (addr (dest a 7)) (addr (Lantern.Reference.CommitteeKey.word m a 7))}
  have c8 : Copied m s164.mem a 8 := c7.push he (by decide) rfl w160
  exact f132.pre (f136.pre (f140.pre (f144.pre (f148.pre (f152.pre (f156.pre (f160.pre (finish ha H164 (by decide : 0 < 2^64) (c8.finish he) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode164 _ _ H164.board) (decode168 _)))))))))

private theorem genesis (ha : admitted e m a) (he : Entry m a)
    (s116 : CPU) (H116 : Ready e (shape a) 116 u s116) (mem : s116.mem = m)
    (view : s116.reg 10 = addr (a.view))
    (out : s116.reg 12 = addr (a.out))
    (v0 : s116.reg 28 = addr (Lantern.Reference.CommitteeKey.word m a 0))
    (v1 : s116.reg 29 = addr (Lantern.Reference.CommitteeKey.word m a 1))
    (v2 : s116.reg 30 = addr (Lantern.Reference.CommitteeKey.word m a 2))
    (v3 : s116.reg 31 = addr (Lantern.Reference.CommitteeKey.word m a 3))
    : Runs e m a u s116 (tailLog e a) := by
  have R116 : Input a (a.view+16) := fieldCell he 16 (by decide) (by decide)
  obtain ⟨u120,f116,H120⟩ := read ha (s := s116) H116 (by decide) (by unfold lengthOf;decide)
    10 (a.view+16) 8 0 R116.fit R116.aligned (memWindow ha he R116) R116.allow 13 (by decide) 16
    (by change s116.reg 10 + addr 16 = _;rw [view,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode116 _ _ H116.board)
  have value116 : u64At s116.mem (a.view+16+0) = Lantern.Reference.CommitteeKey.word m a 4 := by
    change u64At s116.mem _ = _;rw [mem];exact lastWord m a 0
  rw [value116] at f116 H120
  let s120 := cpuPut (cpuAdvance s116 4) 13 (addr (Lantern.Reference.CommitteeKey.word m a 4))
  have R120 : Input a (a.view+24) := fieldCell he 24 (by decide) (by decide)
  obtain ⟨u124,f120,H124⟩ := read ha (s := s120) H120 (by decide) (by unfold lengthOf;decide)
    10 (a.view+24) 8 0 R120.fit R120.aligned (memWindow ha he R120) R120.allow 14 (by decide) 24
    (by change s116.reg 10 + addr 24 = _;rw [view,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode120 _ _ H120.board)
  have value120 : u64At s120.mem (a.view+24+0) = Lantern.Reference.CommitteeKey.word m a 5 := by
    change u64At s116.mem _ = _;rw [mem];exact lastWord m a 1
  rw [value120] at f120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 14 (addr (Lantern.Reference.CommitteeKey.word m a 5))
  have R124 : Input a (a.view+32) := fieldCell he 32 (by decide) (by decide)
  obtain ⟨u128,f124,H128⟩ := read ha (s := s124) H124 (by decide) (by unfold lengthOf;decide)
    10 (a.view+32) 8 0 R124.fit R124.aligned (memWindow ha he R124) R124.allow 15 (by decide) 32
    (by change s116.reg 10 + addr 32 = _;rw [view,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode124 _ _ H124.board)
  have value124 : u64At s124.mem (a.view+32+0) = Lantern.Reference.CommitteeKey.word m a 6 := by
    change u64At s116.mem _ = _;rw [mem];exact lastWord m a 2
  rw [value124] at f124 H128
  let s128 := cpuPut (cpuAdvance s124 4) 15 (addr (Lantern.Reference.CommitteeKey.word m a 6))
  have R128 : Input a (a.view+40) := fieldCell he 40 (by decide) (by decide)
  obtain ⟨u132,f128,H132⟩ := read ha (s := s128) H128 (by decide) (by unfold lengthOf;decide)
    10 (a.view+40) 8 0 R128.fit R128.aligned (memWindow ha he R128) R128.allow 16 (by decide) 40
    (by change s116.reg 10 + addr 40 = _;rw [view,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode128 _ _ H128.board)
  have value128 : u64At s128.mem (a.view+40+0) = Lantern.Reference.CommitteeKey.word m a 7 := by
    change u64At s116.mem _ = _;rw [mem];exact lastWord m a 3
  rw [value128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 16 (addr (Lantern.Reference.CommitteeKey.word m a 7))
  exact f116.pre (f120.pre (f124.pre (f128.pre (publishKey ha he s132 H132 mem out v0 v1 v2 v3 rfl rfl rfl rfl))))

private theorem noRoot (ha : admitted e m a) (he : Entry m a) (bad : ¬Hit a)
    (s100 : CPU) (H100 : Ready e (shape a) 100 u s100) (mem : s100.mem = m)
    (view : s100.reg 10 = addr (a.view))
    (out : s100.reg 12 = addr (a.out))
    : Runs e m a u s100 (zeroLog e a) := by
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (addi 28 0 0)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    28 (addr (Lantern.Reference.CommitteeKey.word m a 0)) (by decide) (by
      rw [noWord m bad 0 (by decide)];rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 28 (addr (Lantern.Reference.CommitteeKey.word m a 0))
  obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (addi 29 0 0)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    29 (addr (Lantern.Reference.CommitteeKey.word m a 1)) (by decide) (by
      rw [noWord m bad 1 (by decide)];rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 29 (addr (Lantern.Reference.CommitteeKey.word m a 1))
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;decide) (addi 30 0 0)
    (by cases shape a <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    30 (addr (Lantern.Reference.CommitteeKey.word m a 2)) (by decide) (by
      rw [noWord m bad 2 (by decide)];rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 30 (addr (Lantern.Reference.CommitteeKey.word m a 2))
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (addi 31 0 0)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    31 (addr (Lantern.Reference.CommitteeKey.word m a 3)) (by decide) (by
      rw [noWord m bad 3 (by decide)];rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 31 (addr (Lantern.Reference.CommitteeKey.word m a 3))
  exact f100.pre (f104.pre (f108.pre (f112.pre (genesis ha he s116 H116 mem view out rfl rfl rfl rfl))))

private theorem selectRoot (ha : admitted e m a) (he : Entry m a) (ok : Hit a)
    (s64 : CPU) (H64 : Ready e (shape a) 64 u s64) (mem : s64.mem = m)
    (view : s64.reg 10 = addr (a.view))
    (out : s64.reg 12 = addr (a.out))
    (goal : s64.reg 5 = addr (target a))
    (win : s64.reg 7 = addr (window a.preset))
    : Runs e m a u s64 (selectedLog e a) := by
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (addi 7 7 4095)
    (by cases shape a <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    7 (addr (window a.preset - 1)) (by decide) (by
      change cpuPut _ 7 (s64.reg 7 + (-1#64)) = _;rw [win,← maskEq,BitVec.sub_eq_add_neg])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 7 (addr (window a.preset - 1))
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (alu 5 5 7 .AND)
    (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireAnd _ _ H68.agree H68.board _ _ _) rfl
    5 (addr (target a % window a.preset)) (by decide) (by
      change cpuPut _ 5 (s64.reg 5 &&& addr (window a.preset-1)) = _;rw [goal,mask he ok])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 5 (addr (target a % window a.preset))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (shift 5 5 5 .SLLI)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireSll _ _ H72.agree H72.board _ _ _) rfl
    5 (addr (stride a)) (by decide) (by
      change cpuPut _ 5 (addr (target a % window a.preset) <<< 5) = _;rw [scale])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 5 (addr (stride a))
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (alu 5 10 5 .ADD)
    (by cases shape a <;> decide) (decode76 _ _ H76.board) (retireAdd _ _ H76.agree H76.board _ _ _) rfl
    5 (addr (a.view+stride a)) (by decide) (by
      change cpuPut _ 5 (s64.reg 10 + addr (stride a)) = _;rw [view,← BitVec.ofNat_add])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr (a.view+stride a))
  have R80 : Input a (root a+0*8) := rootCell he 0 (by decide)
  obtain ⟨u84,f80,H84⟩ := read ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    5 (root a+0*8) 8 0 R80.fit R80.aligned (memWindow ha he R80) R80.allow 28 (by decide) 184
    (by exact location a 0) (by decide) (by cases shape a <;> decide) (decode80 _ _ H80.board)
  have value80 : u64At s80.mem (root a+0*8+0) = Lantern.Reference.CommitteeKey.word m a 0 := by
    change u64At s64.mem _ = _;rw [mem];exact yesWord m ok 0 (by decide)
  rw [value80] at f80 H84
  let s84 := cpuPut (cpuAdvance s80 4) 28 (addr (Lantern.Reference.CommitteeKey.word m a 0))
  have R84 : Input a (root a+1*8) := rootCell he 1 (by decide)
  obtain ⟨u88,f84,H88⟩ := read ha (s := s84) H84 (by decide) (by unfold lengthOf;decide)
    5 (root a+1*8) 8 0 R84.fit R84.aligned (memWindow ha he R84) R84.allow 29 (by decide) 192
    (by exact location a 1) (by decide) (by cases shape a <;> decide) (decode84 _ _ H84.board)
  have value84 : u64At s84.mem (root a+1*8+0) = Lantern.Reference.CommitteeKey.word m a 1 := by
    change u64At s64.mem _ = _;rw [mem];exact yesWord m ok 1 (by decide)
  rw [value84] at f84 H88
  let s88 := cpuPut (cpuAdvance s84 4) 29 (addr (Lantern.Reference.CommitteeKey.word m a 1))
  have R88 : Input a (root a+2*8) := rootCell he 2 (by decide)
  obtain ⟨u92,f88,H92⟩ := read ha (s := s88) H88 (by decide) (by unfold lengthOf;decide)
    5 (root a+2*8) 8 0 R88.fit R88.aligned (memWindow ha he R88) R88.allow 30 (by decide) 200
    (by exact location a 2) (by decide) (by cases shape a <;> decide) (decode88 _ _ H88.board)
  have value88 : u64At s88.mem (root a+2*8+0) = Lantern.Reference.CommitteeKey.word m a 2 := by
    change u64At s64.mem _ = _;rw [mem];exact yesWord m ok 2 (by decide)
  rw [value88] at f88 H92
  let s92 := cpuPut (cpuAdvance s88 4) 30 (addr (Lantern.Reference.CommitteeKey.word m a 2))
  have R92 : Input a (root a+3*8) := rootCell he 3 (by decide)
  obtain ⟨u96,f92,H96⟩ := read ha (s := s92) H92 (by decide) (by unfold lengthOf;decide)
    5 (root a+3*8) 8 0 R92.fit R92.aligned (memWindow ha he R92) R92.allow 31 (by decide) 208
    (by exact location a 3) (by decide) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  have value92 : u64At s92.mem (root a+3*8+0) = Lantern.Reference.CommitteeKey.word m a 3 := by
    change u64At s64.mem _ = _;rw [mem];exact yesWord m ok 3 (by decide)
  rw [value92] at f92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 31 (addr (Lantern.Reference.CommitteeKey.word m a 3))
  obtain ⟨u100,f96,H100⟩ := branch (s := s96) H96 (by decide) (by unfold lengthOf;decide) (jump 20)
    (by cases shape a <;> decide) (decode96 _ _ H96.board) (retireJump _ _ H96.agree H96.board _ (by decide) (H96.even (by decide) (by unfold lengthOf;decide))) rfl
    116 (by change {s96 with pc := s96.pc + addr 20} = _;rw [show s96.pc = pcAt e 96 from H96.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s100 := {s96 with pc := pcAt e 116}
  exact f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (f84.pre (f88.pre (f92.pre (f96.pre (genesis ha he s100 H100 mem view out rfl rfl rfl rfl)))))))))

private theorem checkAge (ha : admitted e m a) (he : Entry m a) (past : target a < a.current)
    (s48 : CPU) (H48 : Ready e (shape a) 48 u s48) (mem : s48.mem = m)
    (view : s48.reg 10 = addr (a.view))
    (out : s48.reg 12 = addr (a.out))
    (goal : s48.reg 5 = addr (target a))
    (now : s48.reg 6 = addr (a.current))
    : Runs e m a u s48 (ageLog e a) := by
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (alu 6 6 5 .SUB)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireSub _ _ H48.agree H48.board _ _ _) rfl
    6 (addr (a.current-target a)) (by decide) (by
      change cpuPut _ 6 (s48.reg 6 - s48.reg 5) = _;rw [now,goal,age he past])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 6 (addr (a.current-target a))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (addi 7 0 (BitVec.ofNat 12 (window (shape a)/16)))
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    7 (addr (window a.preset/16)) (by decide) (by
      change cpuPut _ 7 (0#64 + (BitVec.ofNat 12 (window a.preset/16)).signExtend 64) = _;rw [BitVec.zero_add];congr 1;cases a.preset <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 7 (addr (window a.preset/16))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold lengthOf;decide) (shift 7 7 4 .SLLI)
    (by cases shape a <;> decide) (decode56 _ _ H56.board) (retireSll _ _ H56.agree H56.board _ _ _) rfl
    7 (addr (window a.preset)) (by decide) (by
      change cpuPut _ 7 (addr (window a.preset/16) <<< 4) = _;congr 1;cases a.preset <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (window a.preset))
  have taken60 : s60.pc + (40 : BitVec 13).signExtend 64 = pcAt e 100 := by
    rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu60 : cpuStep s60 (br 7 6 40 .BLTU) = {s60 with pc := pcAt e (if window a.preset < a.current-target a then 100 else 64)} := by
    have eq : ((s60.reg 7).toNat < (s60.reg 6).toNat) ↔ window a.preset < a.current-target a := by
      change (addr (window a.preset)).toNat < (addr (a.current-target a)).toNat ↔ _
      have := currentBound he
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases a.preset <;> decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s60.reg 7).toNat < (s60.reg 6).toNat) then {s60 with pc := s60.pc + (40 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,eq,taken60]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;decide) (br 7 6 40 .BLTU)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireBltu _ s60 H60.agree H60.board 7 6 40 (by
      rw [taken60]
      apply access0_of_mod2
      rw [pcAt,pcNat H60.code (by unfold lengthOf;decide)]
      have := H60.code.aligned
      omega)) rfl (if window a.preset < a.current-target a then 100 else 64) cpu60 rfl

  generalize pcAt e (if window a.preset < a.current-target a then 100 else 64) = pc60 at f60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e (shape a) (if window a.preset < a.current-target a then 100 else 64) u64 s64 at H64
  refine f48.pre (f52.pre (f56.pre (f60.pre (?_))))
  by_cases choice : window a.preset < a.current-target a
  · rw [ite_eq_left choice] at H64 ⊢
    exact noRoot ha he (fun h => Nat.not_lt_of_ge h.2 choice) s64 H64 mem view out
  rw [ite_eq_right choice] at H64 ⊢
  exact selectRoot ha he ⟨past,Nat.le_of_not_lt choice⟩ s64 H64 mem view out goal rfl

private theorem checkSlot (ha : admitted e m a) (he : Entry m a) (lim : target a ≤ a.current)
    (s44 : CPU) (H44 : Ready e (shape a) 44 u s44) (mem : s44.mem = m)
    (view : s44.reg 10 = addr (a.view))
    (out : s44.reg 12 = addr (a.out))
    (goal : s44.reg 5 = addr (target a))
    (now : s44.reg 6 = addr (a.current))
    : Runs e m a u s44 (compareLog e a) := by
  have taken44 : s44.pc + (56 : BitVec 13).signExtend 64 = pcAt e 100 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 5 6 56 .BGEU) = {s44 with pc := pcAt e (if a.current ≤ target a then 100 else 48)} := by
    have eq : ((s44.reg 6).toNat ≤ (s44.reg 5).toNat) ↔ a.current ≤ target a := by
      have := currentBound he
      rw [now,goal,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s44.reg 6).toNat ≤ (s44.reg 5).toNat) then {s44 with pc := s44.pc + (56 : BitVec 13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,eq,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 5 6 56 .BGEU)
    (by cases shape a <;> decide) (decode44 _ _ H44.board) (retireBgeu _ s44 H44.agree H44.board 5 6 56 (by decide) (H44.even (by decide) (by unfold lengthOf;decide))) rfl (if a.current ≤ target a then 100 else 48) cpu44 rfl

  generalize pcAt e (if a.current ≤ target a then 100 else 48) = pc44 at f44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (shape a) (if a.current ≤ target a then 100 else 48) u48 s48 at H48
  refine f44.pre ?_
  by_cases choice : a.current ≤ target a
  · rw [ite_eq_left choice] at H48 ⊢
    exact noRoot ha he (fun h => Nat.not_le_of_lt h.1 choice) s48 H48 mem view out
  rw [ite_eq_right choice] at H48 ⊢
  exact checkAge ha he (Nat.lt_of_not_ge choice) s48 H48 mem view out goal now

private theorem checkEpoch (ha : admitted e m a) (he : Entry m a) (big : ¬a.number < 5)
    (s16 : CPU) (H16 : Ready e (shape a) 16 u s16) (mem : s16.mem = m)
    (view : s16.reg 10 = addr (a.view))
    (out : s16.reg 12 = addr (a.out))
    (num : s16.reg 5 = addr (a.number))
    (now : s16.reg 6 = addr (a.current))
    : Runs e m a u s16 (checkLog e a) := by
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (addi 5 5 4092)
    (by cases shape a <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    5 (addr (a.number-4)) (by decide) (by
      change cpuPut _ 5 (s16.reg 5 + (-4#64)) = _;rw [num,← subFour he big,BitVec.sub_eq_add_neg])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 5 (addr (a.number-4))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (shift 7 6 (BitVec.ofNat 6 (CommitteeKey.shift (shape a))) .SRLI)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireSrl _ _ H20.agree H20.board _ _ _) rfl
    7 (addr (quarter a)) (by decide) (by
      change cpuPut _ 7 (s16.reg 6 >>> (BitVec.ofNat 6 (CommitteeKey.shift a.preset)).toNat) = _;rw [now,← divide he,show (BitVec.ofNat 6 (CommitteeKey.shift a.preset)).toNat = CommitteeKey.shift a.preset by cases a.preset <;> rfl])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 7 (addr (quarter a))
  have taken24 : s24.pc + (76 : BitVec 13).signExtend 64 = pcAt e 100 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu24 : cpuStep s24 (br 7 5 76 .BLTU) = {s24 with pc := pcAt e (if Future a then 100 else 28)} := by
    have eq : ((s24.reg 7).toNat < (s24.reg 5).toNat) ↔ Future a := by
      change (addr (quarter a)).toNat < (addr (a.number-4)).toNat ↔ _
      have := epochBound he
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (quarterBound he),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      rfl
    change (if decide ((s24.reg 7).toNat < (s24.reg 5).toNat) then {s24 with pc := s24.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,eq,taken24]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u28,f24,H28⟩ := branch (s := s24) H24 (by decide) (by unfold lengthOf;decide) (br 7 5 76 .BLTU)
    (by cases shape a <;> decide) (decode24 _ _ H24.board) (retireBltu _ s24 H24.agree H24.board 7 5 76 (by
      rw [taken24]
      apply access0_of_mod2
      rw [pcAt,pcNat H24.code (by unfold lengthOf;decide)]
      have := H24.code.aligned
      omega)) rfl (if Future a then 100 else 28) cpu24 rfl

  generalize pcAt e (if Future a then 100 else 28) = pc24 at f24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e (shape a) (if Future a then 100 else 28) u28 s28 at H28
  refine f16.pre (f20.pre (f24.pre (?_)))
  by_cases f : Future a
  · rw [ite_eq_left f] at H28 ⊢
    exact noRoot ha he (noFuture f) s28 H28 mem view out
  rw [ite_eq_right f] at H28 ⊢
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (shift 5 5 (BitVec.ofNat 6 (CommitteeKey.shift (shape a))) .SLLI)
    (by cases shape a <;> decide) (decode28 _ _ H28.board) (retireSll _ _ H28.agree H28.board _ _ _) rfl
    5 (addr (a.number-4) <<< CommitteeKey.shift a.preset) (by decide) (by
      change cpuPut _ 5 (addr (a.number-4) <<< (BitVec.ofNat 6 (CommitteeKey.shift a.preset)).toNat) = _;rw [show (BitVec.ofNat 6 (CommitteeKey.shift a.preset)).toNat = CommitteeKey.shift a.preset by cases a.preset <;> rfl])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (addr (a.number-4) <<< CommitteeKey.shift a.preset)
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (addi 5 5 4095)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    5 (addr (target a)) (by decide) (by
      change cpuPut _ 5 ((addr (a.number-4) <<< CommitteeKey.shift a.preset) + (-1#64)) = _;rw [← scaled he big,BitVec.sub_eq_add_neg])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr (target a))
  obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (jump 8)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireJump _ _ H36.agree H36.board _ (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl
    44 (by change {s36 with pc := s36.pc + addr 8} = _;rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s40 := {s36 with pc := pcAt e 44}
  exact f28.pre (f32.pre (f36.pre (checkSlot ha he (before f) s40 H40 mem view out rfl now)))

private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (view : s0.reg 10 = addr (a.view))
    (epoch : s0.reg 11 = addr (a.epoch))
    (out : s0.reg 12 = addr (a.out))
    : Runs e m a u s0 (footprint e a) := by
  have R0 : Input a (a.epoch) := epochCell he
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    11 (a.epoch) 8 0 R0.fit R0.aligned (memWindow ha he R0) R0.allow 5 (by decide) 0
    (by change s0.reg 11 + 0#64 = _;rw [epoch,BitVec.add_zero];rfl) (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have value0 : u64At s0.mem (a.epoch+0) = a.number := by
    change u64At s0.mem _ = _;rw [mem];exact he.numberEq
  rw [value0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (a.number))
  have R4 : Input a (a.view+48) := fieldCell he 48 (by decide) (by decide)
  obtain ⟨u8,f4,H8⟩ := read ha (s := s4) H4 (by decide) (by unfold lengthOf;decide)
    10 (a.view+48) 8 0 R4.fit R4.aligned (memWindow ha he R4) R4.allow 6 (by decide) 48
    (by change s0.reg 10 + addr 48 = _;rw [view,← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode4 _ _ H4.board)
  have value4 : u64At s4.mem (a.view+48+0) = a.current := by
    change u64At s0.mem _ = _;rw [mem];exact he.currentEq
  rw [value4] at f4 H8
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr (a.current))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;decide) (addi 7 0 5)
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    7 (addr 5) (by decide) (by
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 7 (addr 5)
  have taken12 : s12.pc + (28 : BitVec 13).signExtend 64 = pcAt e 40 := by
    rw [show s12.pc = pcAt e 12 from H12.pc,pcAt,BitVec.add_assoc];rfl
  have cpu12 : cpuStep s12 (br 5 7 28 .BLTU) = {s12 with pc := pcAt e (if a.number < 5 then 40 else 16)} := by
    have eq : ((s12.reg 5).toNat < (s12.reg 7).toNat) ↔ a.number < 5 := by
      change (addr a.number).toNat < 5 ↔ _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (epochBound he)]
    change (if decide ((s12.reg 5).toNat < (s12.reg 7).toNat) then {s12 with pc := s12.pc + (28 : BitVec 13).signExtend 64} else cpuAdvance s12 4) = _
    simp only [decide_eq_true_eq,eq,taken12]
    split
    · rfl
    · exact congrArg (fun p => {s12 with pc := p}) (advanceAt (s := s12) H12.pc 4)
  obtain ⟨u16,f12,H16⟩ := branch (s := s12) H12 (by decide) (by unfold lengthOf;decide) (br 5 7 28 .BLTU)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireBltu _ s12 H12.agree H12.board 5 7 28 (by
      rw [taken12]
      apply access0_of_mod2
      rw [pcAt,pcNat H12.code (by unfold lengthOf;decide)]
      have := H12.code.aligned
      omega)) rfl (if a.number < 5 then 40 else 16) cpu12 rfl

  generalize pcAt e (if a.number < 5 then 40 else 16) = pc12 at f12 H16
  let s16 := {s12 with pc := pc12}
  change Ready e (shape a) (if a.number < 5 then 40 else 16) u16 s16 at H16
  refine f0.pre (f4.pre (f8.pre (f12.pre (?_))))
  by_cases lo : a.number < 5
  · rw [ite_eq_left lo] at H16 ⊢
    have H40 : Ready e (shape a) 40 u16 s16 := H16
    let s40 := s16
    obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (addi 5 0 0)
      (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
      5 (addr (target a)) (by decide) (by
        rw [small lo];rfl)
      (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
    let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (target a))
    exact f40.pre (checkSlot ha he (by rw [small lo];omega) s44 H44 mem view out rfl rfl)
  rw [ite_eq_right lo] at H16 ⊢
  exact checkEpoch ha he lo s16 H16 mem view out rfl rfl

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
  have arg0 : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.epoch := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1 arg2
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_committee_key
