import LanternProofs.SigFind
import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_sig_find.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sig_find

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SigFind
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.SigFind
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
    readLog e 12 (p+8) :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (a.query) :: quiet e 32 :: itineraryAux e a l
  | .valid p :: l =>
    readLog e 36 (p) :: quiet e 40 :: quiet e 44 :: itineraryAux e a l
  | .reset :: l =>
    quiet e 48 :: itineraryAux e a l
  | .pair p i :: l =>
    quiet e 52 :: readLog e 56 (p + i + 40) :: quiet e 60 :: readLog e 64 (a.query + i + 8) :: quiet e 68 :: itineraryAux e a l
  | .bump :: l =>
    quiet e 72 :: quiet e 76 :: itineraryAux e a l
  | .hit :: l =>
    writeLog e 80 (a.out) :: quiet e 84 :: quiet e 88 :: itineraryAux e a l
  | .skip :: l =>
    quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: itineraryAux e a l
  | .miss :: l =>
    quiet e 108 :: writeLog e 112 (a.out) :: quiet e 116 :: quiet e 120 :: itineraryAux e a l
def footprint (e : Env) (a : Args) := itineraryAux e a (plan a)

section
attribute [local irreducible] u64At SigFind.bytes SigFind.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ u0 s0, Ready e (shape a) 0 u0 s0 →
    s0.mem = m →
    s0.reg 10 = addr a.table →
    s0.reg 11 = addr a.query →
    s0.reg 12 = addr a.out →
    Runs e m a u0 s0 (itineraryAux e a l)
  | .test p n =>
    ∀ u8 s8, Ready e (shape a) 8 u8 s8 →
    s8.mem = m →
    s8.reg 10 = addr p →
    s8.reg 13 = addr n →
    s8.reg 11 = addr a.query →
    s8.reg 12 = addr a.out →
    Runs e m a u8 s8 (itineraryAux e a l)
  | .count p n =>
    ∀ u12 s12, Ready e (shape a) 12 u12 s12 →
    s12.mem = m →
    s12.reg 10 = addr p →
    s12.reg 13 = addr n →
    s12.reg 11 = addr a.query →
    s12.reg 12 = addr a.out →
    Runs e m a u12 s12 (itineraryAux e a l)
  | .valid p n z =>
    ∀ u36 s36, Ready e (shape a) 36 u36 s36 →
    s36.mem = m →
    s36.reg 10 = addr p →
    s36.reg 13 = addr n →
    s36.reg 15 = addr z →
    s36.reg 11 = addr a.query →
    s36.reg 12 = addr a.out →
    Runs e m a u36 s36 (itineraryAux e a l)
  | .reset p n z v =>
    ∀ u48 s48, Ready e (shape a) 48 u48 s48 →
    s48.mem = m →
    s48.reg 10 = addr p →
    s48.reg 13 = addr n →
    s48.reg 15 = addr z →
    s48.reg 5 = addr v →
    s48.reg 11 = addr a.query →
    s48.reg 12 = addr a.out →
    Runs e m a u48 s48 (itineraryAux e a l)
  | .pair p n z v i =>
    ∀ u52 s52, Ready e (shape a) 52 u52 s52 →
    s52.mem = m →
    s52.reg 10 = addr p →
    s52.reg 13 = addr n →
    s52.reg 15 = addr z →
    s52.reg 5 = addr v →
    s52.reg 7 = addr i →
    s52.reg 11 = addr a.query →
    s52.reg 12 = addr a.out →
    Runs e m a u52 s52 (itineraryAux e a l)
  | .bump p n z v i =>
    ∀ u72 s72, Ready e (shape a) 72 u72 s72 →
    s72.mem = m →
    s72.reg 10 = addr p →
    s72.reg 13 = addr n →
    s72.reg 15 = addr z →
    s72.reg 5 = addr v →
    s72.reg 7 = addr i →
    s72.reg 11 = addr a.query →
    s72.reg 12 = addr a.out →
    Runs e m a u72 s72 (itineraryAux e a l)
  | .hit v =>
    ∀ u80 s80, Ready e (shape a) 80 u80 s80 →
    s80.mem = m →
    s80.reg 5 = addr v →
    s80.reg 12 = addr a.out →
    Runs e m a u80 s80 (itineraryAux e a l)
  | .skip p n z =>
    ∀ u92 s92, Ready e (shape a) 92 u92 s92 →
    s92.mem = m →
    s92.reg 10 = addr p →
    s92.reg 13 = addr n →
    s92.reg 15 = addr z →
    s92.reg 11 = addr a.query →
    s92.reg 12 = addr a.out →
    Runs e m a u92 s92 (itineraryAux e a l)
  | .miss =>
    ∀ u108 s108, Ready e (shape a) 108 u108 s108 →
    s108.mem = m →
    s108.reg 12 = addr a.out →
    Runs e m a u108 s108 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 40+z ≤ n) :
    addr n - addr (40+z) = addr (n-(40+z)) := by
  have eq : addr (n-(40+z)) + addr (40+z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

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
  intro u0 s0 H0 mem rp rq ro
  have R0 : Input a (a.table) := usedCell he
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 (a.table) 8 0 R0.fit R0.aligned (memWindow ha he R0) R0.allow 13 (by decide) 0
    (by change s0.reg 10 + addr 0 = _;rw [rp];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have value0 : u64At s0.mem (a.table+0) = SigFind.bytes a.rows := by
    change u64At s0.mem _ = _;rw [mem];exact he.used
  rw [value0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 13 (addr (SigFind.bytes a.rows))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (addi 10 10 16)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    10 (addr (a.table+16)) (by decide) (by
      change cpuPut _ 10 (s4.reg 10 + addr 16) = _;rw [show s4.reg 10 = _ from rp,← BitVec.ofNat_add])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 10 (addr (a.table+16))
  exact f0.pre (f4.pre (ih u8 s8 H8 mem rfl rfl rq ro))
private theorem play_test (_ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro u8 s8 H8 mem rp rn rq ro
  have taken8 : s8.pc + (100 : BitVec 13).signExtend 64 = pcAt e 108 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu8 : cpuStep s8 (br 13 0 100 .BEQ) = {s8 with pc := pcAt e (if n = 0 then 108 else 12)} := by
    have eq : (s8.reg 13 = 0#64) ↔ n = 0 := by
      rw [rn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];rfl
    change (if decide (s8.reg 13 = 0#64) then {s8 with pc := s8.pc + (100 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,eq,taken8]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 13 0 100 .BEQ)
    (by cases shape a <;> decide) (decode8 _ _ H8.board) (retireBeq _ s8 H8.agree H8.board 13 0 100 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl (if n = 0 then 108 else 12) cpu8 rfl

  generalize pcAt e (if n = 0 then 108 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e (shape a) (if n = 0 then 108 else 12) u12 s12 at H12
  refine f8.pre (?_)
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih H12
    exact ih u12 s12 H12 mem ro
  rw [ite_eq_right choice] at ih H12
  exact ih u12 s12 H12 mem rp rn rq ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys then .skip p n (128+48*k) else .valid p n (128+48*k)))
    : Follow e m a (.count p::l) (.count p n) := by
  intro u12 s12 H12 mem rp rn rq ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have R12 : Input a (p+8) := cell
  obtain ⟨u16,f12,H16⟩ := read ha (s := s12) H12 (by decide) (by unfold lengthOf;decide)
    10 (p+8) 8 0 R12.fit R12.aligned (memWindow ha he R12) R12.allow 14 (by decide) 8
    (by change s12.reg 10 + addr 8 = _;rw [rp];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode12 _ _ H12.board)
  have value12 : u64At s12.mem (p+8+0) = k := by
    change u64At s12.mem _ = _;rw [mem];exact readK
  rw [value12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 14 (addr (k))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (addi 15 0 48)
    (by cases shape a <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    15 (addr 48) (by decide) (by
      rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 15 (addr 48)
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (product 15 14 15)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireProduct _ _ H20.agree H20.board _ _ _) rfl
    15 (addr (48*k)) (by decide) (by
      change cpuPut _ 15 (mult_to_bits_half (l := 64) .Signed .Signed (addr k) (addr 48) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,← BitVec.ofNat_mul,Nat.mul_comm k])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 15 (addr (48*k))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;decide) (addi 15 15 128)
    (by cases shape a <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    15 (addr (128+48*k)) (by decide) (by
      change cpuPut _ 15 (addr (48*k) + addr 128) = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 15 (addr (128+48*k))
  have R28 : Input a (a.query) := countCell he
  obtain ⟨u32,f28,H32⟩ := read ha (s := s28) H28 (by decide) (by unfold lengthOf;decide)
    11 (a.query) 8 0 R28.fit R28.aligned (memWindow ha he R28) R28.allow 16 (by decide) 0
    (by change s28.reg 11 + addr 0 = _;rw [show s28.reg 11 = _ from rq];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode28 _ _ H28.board)
  have value28 : u64At s28.mem (a.query+0) = a.keys := by
    change u64At s12.mem _ = _;rw [mem];exact he.count
  rw [value28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 16 (addr (a.keys))
  have taken32 : s32.pc + (60 : BitVec 13).signExtend 64 = pcAt e 92 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu32 : cpuStep s32 (br 14 16 60 .BNE) = {s32 with pc := pcAt e (if k ≠ a.keys then 92 else 36)} := by
    have eq : (s32.reg 14 ≠ s32.reg 16) ↔ k ≠ a.keys := by
      exact diffWords hk hq
    change (if decide (s32.reg 14 ≠ s32.reg 16) then {s32 with pc := s32.pc + (60 : BitVec 13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,eq,taken32]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 14 16 60 .BNE)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireBne _ s32 H32.agree H32.board 14 16 60 (by decide) (H32.even (by decide) (by unfold lengthOf;decide))) rfl (if k ≠ a.keys then 92 else 36) cpu32 rfl

  generalize pcAt e (if k ≠ a.keys then 92 else 36) = pc32 at f32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e (shape a) (if k ≠ a.keys then 92 else 36) u36 s36 at H36
  refine f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (?_))))))
  by_cases choice : k ≠ a.keys
  · rw [ite_eq_left choice] at ih H36
    exact ih u36 s36 H36 mem rp rn rfl rq ro
  rw [ite_eq_right choice] at ih H36
  exact ih u36 s36 H36 mem rp rn rfl rq ro

private theorem play_valid (ha : admitted e m a) (he : Entry m a) {p n z v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n z else .reset p n z v))
    : Follow e m a (.valid p::l) (.valid p n z) := by
  intro u36 s36 H36 mem rp rn rz rq ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have R36 : Input a (p) := cell
  obtain ⟨u40,f36,H40⟩ := read ha (s := s36) H36 (by decide) (by unfold lengthOf;decide)
    10 (p) 8 0 R36.fit R36.aligned (memWindow ha he R36) R36.allow 5 (by decide) 0
    (by change s36.reg 10 + addr 0 = _;rw [rp];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode36 _ _ H36.board)
  have value36 : u64At s36.mem (p+0) = v := by
    change u64At s36.mem _ = _;rw [mem];exact readV
  rw [value36] at f36 H40
  let s40 := cpuPut (cpuAdvance s36 4) 5 (addr (v))
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (addi 6 0 1)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    6 (addr 1) (by decide) (by
      rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 6 (addr 1)
  have taken44 : s44.pc + (48 : BitVec 13).signExtend 64 = pcAt e 92 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 6 5 48 .BLTU) = {s44 with pc := pcAt e (if 1 < v then 92 else 48)} := by
    have eq : ((s44.reg 6).toNat < (s44.reg 5).toNat) ↔ 1 < v := by
      change 1 < (addr v).toNat ↔ _;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
    change (if decide ((s44.reg 6).toNat < (s44.reg 5).toNat) then {s44 with pc := s44.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,eq,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 6 5 48 .BLTU)
    (by cases shape a <;> decide) (decode44 _ _ H44.board) (retireBltu _ s44 H44.agree H44.board 6 5 48 (by
      rw [taken44]
      apply access0_of_mod2
      rw [pcAt,pcNat H44.code (by unfold lengthOf;decide)]
      have := H44.code.aligned
      omega)) rfl (if 1 < v then 92 else 48) cpu44 rfl

  generalize pcAt e (if 1 < v then 92 else 48) = pc44 at f44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (shape a) (if 1 < v then 92 else 48) u48 s48 at H48
  refine f36.pre (f40.pre (f44.pre (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih H48
    exact ih u48 s48 H48 mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih H48
  exact ih u48 s48 H48 mem rp rn rz rfl rq ro

private theorem play_reset (_ha : admitted e m a) (_he : Entry m a) {p n z v : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n z v 0))
    : Follow e m a (.reset::l) (.reset p n z v) := by
  intro u48 s48 H48 mem rp rn rz rv rq ro
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (addi 7 0 0)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    7 (addr 0) (by decide) (by
      rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 7 (addr 0)
  exact f48.pre (ih u52 s52 H52 mem rp rn rz rv rfl rq ro)
private theorem play_pair (ha : admitted e m a) (he : Entry m a) {p n z v i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n z else .bump p n z v i))
    : Follow e m a (.pair p i::l) (.pair p n z v i) := by
  intro u52 s52 H52 mem rp rn rz rv ri rq ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 28 10 7 .ADD)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    28 (addr (p + i)) (by decide) (by
      change cpuPut _ 28 (s52.reg 10 + s52.reg 7) = _;rw [rp,ri,← BitVec.ofNat_add])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 28 (addr (p + i))
  have R56 : Input a (p + i + 40) := left
  obtain ⟨u60,f56,H60⟩ := read ha (s := s56) H56 (by decide) (by unfold lengthOf;decide)
    28 (p + i + 40) 8 0 R56.fit R56.aligned (memWindow ha he R56) R56.allow 28 (by decide) 40
    (by change s56.reg 28 + addr 40 = _;rw [show s56.reg 28 = addr (p + i) from rfl];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode56 _ _ H56.board)
  have value56 : u64At s56.mem (p + i + 40+0) = x := by
    change u64At s52.mem _ = _;rw [mem];exact rx
  rw [value56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 28 (addr (x))
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (alu 29 11 7 .ADD)
    (by cases shape a <;> decide) (decode60 _ _ H60.board) (retireAdd _ _ H60.agree H60.board _ _ _) rfl
    29 (addr (a.query + i)) (by decide) (by
      change cpuPut _ 29 (s60.reg 11 + s60.reg 7) = _;rw [show s60.reg 11 = _ from rq,show s60.reg 7 = _ from ri,← BitVec.ofNat_add])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 29 (addr (a.query + i))
  have R64 : Input a (a.query + i + 8) := right
  obtain ⟨u68,f64,H68⟩ := read ha (s := s64) H64 (by decide) (by unfold lengthOf;decide)
    29 (a.query + i + 8) 8 0 R64.fit R64.aligned (memWindow ha he R64) R64.allow 29 (by decide) 8
    (by change s64.reg 29 + addr 8 = _;rw [show s64.reg 29 = addr (a.query + i) from rfl];rw [← BitVec.ofNat_add]) (by decide) (by cases shape a <;> decide) (decode64 _ _ H64.board)
  have value64 : u64At s64.mem (a.query + i + 8+0) = y := by
    change u64At s52.mem _ = _;rw [mem];exact ry
  rw [value64] at f64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 29 (addr (y))
  have taken68 : s68.pc + (24 : BitVec 13).signExtend 64 = pcAt e 92 := by
    rw [show s68.pc = pcAt e 68 from H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 28 29 24 .BNE) = {s68 with pc := pcAt e (if x ≠ y then 92 else 72)} := by
    have eq : (s68.reg 28 ≠ s68.reg 29) ↔ x ≠ y := by
      exact diffWords hx hy
    change (if decide (s68.reg 28 ≠ s68.reg 29) then {s68 with pc := s68.pc + (24 : BitVec 13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,eq,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u72,f68,H72⟩ := branch (s := s68) H68 (by decide) (by unfold lengthOf;decide) (br 28 29 24 .BNE)
    (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireBne _ s68 H68.agree H68.board 28 29 24 (by decide) (H68.even (by decide) (by unfold lengthOf;decide))) rfl (if x ≠ y then 92 else 72) cpu68 rfl

  generalize pcAt e (if x ≠ y then 92 else 72) = pc68 at f68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e (shape a) (if x ≠ y then 92 else 72) u72 s72 at H72
  refine f52.pre (f56.pre (f60.pre (f64.pre (f68.pre (?_)))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih H72
    exact ih u72 s72 H72 mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih H72
  exact ih u72 s72 H72 mem rp rn rz rv ri rq ro

private theorem play_bump (_ha : admitted e m a) (_he : Entry m a) {p n z v i : Nat} {l : List Block}
    (le : i+8 ≤ z) (bound : z < 2^64)
    (ih : Follow e m a l (if i+8 < z then .pair p n z v (i+8) else .hit v))
    : Follow e m a (.bump::l) (.bump p n z v i) := by
  intro u72 s72 H72 mem rp rn rz rv ri rq ro
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (addi 7 7 8)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    7 (addr (i+8)) (by decide) (by
      change cpuPut _ 7 (s72.reg 7 + addr 8) = _;rw [ri,← BitVec.ofNat_add])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (addr (i+8))
  have taken76 : s76.pc + (8168 : BitVec 13).signExtend 64 = pcAt e 52 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu76 : cpuStep s76 (br 7 15 8168 .BLTU) = {s76 with pc := pcAt e (if i+8 < z then 52 else 80)} := by
    have eq : ((s76.reg 7).toNat < (s76.reg 15).toNat) ↔ i+8 < z := by
      change (addr (i+8)).toNat < (s76.reg 15).toNat ↔ _
      rw [show s76.reg 15 = _ from rz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    change (if decide ((s76.reg 7).toNat < (s76.reg 15).toNat) then {s76 with pc := s76.pc + (8168 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken76]
    split
    · rfl
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;decide) (br 7 15 8168 .BLTU)
    (by cases shape a <;> decide) (decode76 _ _ H76.board) (retireBltu _ s76 H76.agree H76.board 7 15 8168 (by
      rw [taken76]
      apply access0_of_mod2
      rw [pcAt,pcNat H76.code (by unfold lengthOf;decide)]
      have := H76.code.aligned
      omega)) rfl (if i+8 < z then 52 else 80) cpu76 rfl

  generalize pcAt e (if i+8 < z then 52 else 80) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if i+8 < z then 52 else 80) u80 s80 at H80
  refine f72.pre (f76.pre (?_))
  by_cases choice : i+8 < z
  · rw [ite_eq_left choice] at ih H80
    exact ih u80 s80 H80 mem rp rn rz rv rfl rq ro
  rw [ite_eq_right choice] at ih H80
  exact ih u80 s80 H80 mem rv ro

private theorem play_skip (_ha : admitted e m a) (_he : Entry m a) {p n z : Nat} {l : List Block}
    (le : 40+z ≤ n)
    (ih : Follow e m a l (.test (p+(40+z)) (n-(40+z))))
    : Follow e m a (.skip::l) (.skip p n z) := by
  intro u92 s92 H92 mem rp rn rz rq ro
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;decide) (addi 15 15 40)
    (by cases shape a <;> decide) (decode92 _ _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    15 (addr (40+z)) (by decide) (by
      change cpuPut _ 15 (s92.reg 15 + addr 40) = _;rw [rz,← BitVec.ofNat_add,Nat.add_comm z])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 15 (addr (40+z))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;decide) (alu 10 10 15 .ADD)
    (by cases shape a <;> decide) (decode96 _ _ H96.board) (retireAdd _ _ H96.agree H96.board _ _ _) rfl
    10 (addr (p+(40+z))) (by decide) (by
      change cpuPut _ 10 (s96.reg 10 + addr (40+z)) = _;rw [show s96.reg 10 = _ from rp,← BitVec.ofNat_add])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 10 (addr (p+(40+z)))
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (alu 13 13 15 .SUB)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireSub _ _ H100.agree H100.board _ _ _) rfl
    13 (addr (n-(40+z))) (by decide) (by
      change cpuPut _ 13 (s100.reg 13 - addr (40+z)) = _;rw [show s100.reg 13 = _ from rn,removeSize le])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 13 (addr (n-(40+z)))
  obtain ⟨u108,f104,H108⟩ := branch (s := s104) H104 (by decide) (by unfold lengthOf;decide) (jump 2097056)
    (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireJump _ _ H104.agree H104.board _ (by decide) (H104.even (by decide) (by unfold lengthOf;decide))) rfl
    8 (by change {s104 with pc := s104.pc + (2097056#21).signExtend 64} = _;rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s108 := {s104 with pc := pcAt e 8}
  exact f92.pre (f96.pre (f100.pre (f104.pre (ih u108 s108 H108 mem rfl rfl rq ro))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {v : Nat}
    (bound : v < 2^64) (ans : v = SigFind.ref m a)
    : Follow e m a ([.hit]) (.hit v) := by
  intro u80 s80 H80 mem rv ro
  have W80 : Output a (a.out) := outputCell he
  obtain ⟨u84,f80,H84,w80⟩ := write ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    5 12 0 (a.out) (v) (by change s80.reg 12 + 0#64 = _;rw [BitVec.add_zero];exact ro) (rv)
    W80.fit W80.aligned (outRam ha W80) (bound) W80.allow (by cases shape a <;> decide) (decode80 _ _ H80.board)
  let s84 := {cpuAdvance s80 4 with mem := store64Mem s80.mem (addr (a.out)) (addr (v))}
  exact f80.pre (finish ha H84 (by decide : 0 < 2^64) (complete mem ans w80) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode84 _ _ H84.board) (decode88 _))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFind.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro u108 s108 H108 mem ro
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;decide) (addi 5 0 4095)
    (by cases shape a <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    5 (addr missing) (by decide) (by
      change cpuPut _ 5 (0#64 + (4095#12).signExtend 64) = _;exact congrArg (cpuPut (cpuAdvance s108 4) 5) (by decide))
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 5 (addr missing)
  have W112 : Output a (a.out) := outputCell he
  obtain ⟨u116,f112,H116,w112⟩ := write ha (s := s112) H112 (by decide) (by unfold lengthOf;decide)
    5 12 0 (a.out) (missing) (by change s112.reg 12 + 0#64 = _;rw [BitVec.add_zero];exact ro) (rfl)
    W112.fit W112.aligned (outRam ha W112) (by decide) W112.allow (by cases shape a <;> decide) (decode112 _ _ H112.board)
  let s116 := {cpuAdvance s112 4 with mem := store64Mem s112.mem (addr (a.out)) (addr (missing))}
  exact f108.pre (f112.pre (finish ha H116 (by decide : 0 < 2^64) (complete mem ans w112) (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode116 _ _ H116.board) (decode120 _)))
private theorem run (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le bound _ ih => exact play_bump ha he le bound ih
  | hit bound ans => exact play_hit ha he bound ans
  | skip le _ ih => exact play_skip ha he le ih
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
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he (legal he).1 m0 s0 H0 mem arg0 arg1 arg2
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_sig_find
