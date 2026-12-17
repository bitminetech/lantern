import LanternReference.EpochReset
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_should_build_on_full.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_should_build_on_full

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShouldBuildOnFull
open Lantern.Proofs.ShouldBuildOnFull
open Lantern.Reference.EpochReset (Write)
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

open lantern_seen_size (imm)

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]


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

def failure (e : Env) := [quiet e 56,quiet e 60]
def last (e : Env) (a : Args) := [writeLog e 44 a.out,quiet e 48,quiet e 52]
def votePath (e : Env) (a : Args) :=
  readLog e 24 (a.view+24) :: readLog e 28 (a.view+32) ::
  quiet e 32 :: quiet e 36 :: quiet e 40 :: last e a
def request (e : Env) (a : Args) :=
  readLog e 12 (a.view+8) :: readLog e 16 (a.view+16) :: quiet e 20 ::
    if nextSlot a ≠ a.requested.toNat then last e a else votePath e a
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.view :: quiet e 4 :: quiet e 8 ::
    if 2^64 ≤ nextSlot a then failure e else request e a

private theorem publishResult (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (h : Ready e (shape a) 44 u s) (mem : s.mem = m)
    (out : s.reg 11 = addr a.out) (val : s.reg 7 = addr (flag a).toNat) :
    Runs e m a u s (last e a) := by
  obtain ⟨v,fr,ready,w⟩ := write ha h (by decide) (by unfold lengthOf;decide) 7 11 0 a.out (flag a).toNat
    (by rw [out];exact BitVec.add_zero _) val he.outFit he.outAligned ha.2.2.2 (flag_lt a) (fun _ hq => hq)
    (by cases shape a <;> decide) (decode44 _ _ h.board)
  have post : Post m a 0 (store64Mem s.mem (addr a.out) (addr (flag a).toNat)) := by
    refine accepted good w.holds.2 ?_
    rw [← mem];exact w.frame
  exact fr.pre (finish ha ready (by decide : 0 < 2^64) post (by decide) (by unfold lengthOf;decide)
    (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
    (decode48 _ _ ready.board) (decode52 _))

private theorem stage24 (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (s24 : CPU) (H24 : Ready e (shape a) 24 u s24) (mem : s24.mem = m)
    (x10 : s24.reg 10 = addr a.view) (x11 : s24.reg 11 = addr a.out)
    (val : s24.reg 7 = addr a.full.toNat) (same : nextSlot a = a.requested.toNat) :
    Runs e m a u s24 (votePath e a) := by
  unfold votePath
  obtain ⟨u28,f24,H28⟩ := read ha (s := s24) H24 (by decide) (by unfold lengthOf;decide)
    10 a.view 40 24 he.viewFit (by have := he.viewAligned;omega) ha.2.2.1
    (fun _ h => h) 28 (by decide) 24
    (by change s24.reg 10 + addr 24 = _;rw [show s24.reg 10 = addr a.view from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode24 _ _ H24.board)
  have val24 : u64At s24.mem (a.view+24) = a.late.toNat := by
    rw [show s24.mem = m from mem];exact he.lateEq
  rw [val24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 28 (addr a.late.toNat)
  obtain ⟨u32,f28,H32⟩ := read ha (s := s28) H28 (by decide) (by unfold lengthOf;decide)
    10 a.view 40 32 he.viewFit (by have := he.viewAligned;omega) ha.2.2.1
    (fun _ h => h) 29 (by decide) 32
    (by change s28.reg 10 + addr 32 = _;rw [show s28.reg 10 = addr a.view from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode28 _ _ H28.board)
  have val28 : u64At s28.mem (a.view+32) = a.missing.toNat := by
    rw [show s28.mem = m from mem];exact he.missingEq
  rw [val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 29 (addr a.missing.toNat)
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (alu 28 28 29 .OR)
    (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireOR _ _ H32.agree H32.board _ _ _) rfl
    28 ((addr a.late.toNat ||| addr a.missing.toNat)) (by decide) (by
      rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 28 ((addr a.late.toNat ||| addr a.missing.toNat))
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (imm 28 28 1 .XORI)
    (by cases shape a <;> decide) (decode36 _ _ H36.board) (retireXORI _ _ H36.agree H36.board _ _ _) rfl
    28 ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64) (by decide) (by
      rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 28 ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (alu 7 7 28 .AND)
    (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAND _ _ H40.agree H40.board _ _ _) rfl
    7 (addr (flag a).toNat) (by decide) (by
      change cpuPut _ 7 (s40.reg 7 &&& ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64)) = _
      rw [show s40.reg 7 = addr a.full.toNat from val,both a same])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 7 (addr (flag a).toNat)
  exact f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (publishResult ha he good H44 mem x11 rfl)))))

private theorem stage12 (ha : admitted e m a) (he : Entry m a) (good : nextSlot a < 2^64)
    (s12 : CPU) (H12 : Ready e (shape a) 12 u s12) (mem : s12.mem = m)
    (x10 : s12.reg 10 = addr a.view) (x11 : s12.reg 11 = addr a.out)
    (val : s12.reg 5 = addr (nextSlot a)) :
    Runs e m a u s12 (request e a) := by
  unfold request
  obtain ⟨u16,f12,H16⟩ := read ha (s := s12) H12 (by decide) (by unfold lengthOf;decide)
    10 a.view 40 8 he.viewFit (by have := he.viewAligned;omega) ha.2.2.1
    (fun _ h => h) 6 (by decide) 8
    (by change s12.reg 10 + addr 8 = _;rw [show s12.reg 10 = addr a.view from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode12 _ _ H12.board)
  have val12 : u64At s12.mem (a.view+8) = a.requested.toNat := by
    rw [show s12.mem = m from mem];exact he.requestedEq
  rw [val12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr a.requested.toNat)
  obtain ⟨u20,f16,H20⟩ := read ha (s := s16) H16 (by decide) (by unfold lengthOf;decide)
    10 a.view 40 16 he.viewFit (by have := he.viewAligned;omega) ha.2.2.1
    (fun _ h => h) 7 (by decide) 16
    (by change s16.reg 10 + addr 16 = _;rw [show s16.reg 10 = addr a.view from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  have val16 : u64At s16.mem (a.view+16) = a.full.toNat := by
    rw [show s16.mem = m from mem];exact he.fullEq
  rw [val16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 7 (addr a.full.toNat)
  have taken20 : s20.pc + (24 : BitVec 13).signExtend 64 = pcAt e 44 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 5 6 24 .BNE) = {s20 with pc := pcAt e (if nextSlot a ≠ a.requested.toNat then 44 else 24)} := by
    have eq : (s20.reg 5 ≠ s20.reg 6) ↔ nextSlot a ≠ a.requested.toNat := by
      rw [show s20.reg 5 = addr (nextSlot a) from val,
        show s20.reg 6 = addr a.requested.toNat from rfl,ne_eq,natEq _ _ good (fits a).2]
    change (if decide (s20.reg 5 ≠ s20.reg 6) then {s20 with pc := s20.pc + (24 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 5 6 24 .BNE)
    (by cases shape a <;> decide) (decode20 _ _ H20.board)
    (retireBne _ s20 H20.agree H20.board 5 6 24 (by decide) (H20.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu20 rfl
  generalize pcAt e (if nextSlot a ≠ a.requested.toNat then 44 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if nextSlot a ≠ a.requested.toNat then 44 else 24) u24 s24 at H24
  refine f12.pre (f16.pre (f20.pre ?_))
  by_cases take : nextSlot a ≠ a.requested.toNat
  · rw [ite_eq_left take] at H24 ⊢
    exact publishResult ha he good H24 mem x11 (other a take)
  rw [ite_eq_right take] at H24 ⊢
  exact stage24 ha he good s24 H24 mem x10 x11 rfl (by omega)

private theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.view) (x11 : s0.reg 11 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by
  unfold footprint
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 a.view 40 0 he.viewFit (by have := he.viewAligned;omega) ha.2.2.1
    (fun _ h => h) 5 (by decide) 0
    (by change s0.reg 10 + addr 0 = _;rw [show s0.reg 10 = addr a.view from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.view+0) = a.head.toNat := by
    rw [show s0.mem = m from mem];exact he.headEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.head.toNat)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (addi 5 5 1)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    5 (addr (nextSlot a)) (by decide) (by
      exact congrArg (cpuPut (cpuAdvance s4 4) 5) (BitVec.ofNat_add a.head.toNat 1).symm)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (nextSlot a))
  have taken8 : s8.pc + (48 : BitVec 13).signExtend 64 = pcAt e 56 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu8 : cpuStep s8 (br 5 0 48 .BEQ) = {s8 with pc := pcAt e (if 2^64 ≤ nextSlot a then 56 else 12)} := by
    have eq : (s8.reg 5 = 0#64) ↔ 2^64 ≤ nextSlot a := by
      change addr (nextSlot a) = 0#64 ↔ _
      have hx := (fits a).1
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat]
      change nextSlot a % 2^64 = 0 ↔ _
      unfold nextSlot;omega
    change (if decide (s8.reg 5 = 0#64) then {s8 with pc := s8.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,eq,taken8]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 5 0 48 .BEQ)
    (by cases shape a <;> decide) (decode8 _ _ H8.board)
    (retireBeq _ s8 H8.agree H8.board 5 0 48 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu8 rfl
  generalize pcAt e (if 2^64 ≤ nextSlot a then 56 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e (shape a) (if 2^64 ≤ nextSlot a then 56 else 12) u12 s12 at H12
  refine f0.pre (f4.pre (f8.pre ?_))
  by_cases take : 2^64 ≤ nextSlot a
  · rw [ite_eq_left take] at H12 ⊢
    have post : Post m a 4 s12.mem := by rw [show s12.mem = m from mem];exact reject m take
    exact finish ha H12 (by decide : 4 < 2^64) post (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl
      (decode56 _ _ H12.board) (decode60 _)
  rw [ite_eq_right take] at H12 ⊢
  exact stage12 ha he (by omega) s12 H12 mem x10 x11 rfl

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
  have arg0 : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := run ha he s0 H0 mem arg0 arg1
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_should_build_on_full
