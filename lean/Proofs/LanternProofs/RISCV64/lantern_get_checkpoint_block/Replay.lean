import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_get_checkpoint_block.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_checkpoint_block

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetCheckpointBlock
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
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
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At m (p + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 17 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 17 ∧ r ≠ 28 ∧ r ≠ 29) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 196) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 196)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 17 → r ≠ 28 → r ≠ 29 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 196)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 17 ∨ dst = 28 ∨ dst = 29)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 196)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 17 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.shape (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 196)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.shape (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed a.shape e.canRead e.base post := by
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


private theorem close (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+2 ≤ 196) (room : k+4 ≤ 196 ∨ k%4 = 2)
    (wide : isRVC (half p k) = true) (dec : Dec16 p u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc room returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 196)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 4000000
private theorem finish (ha : admitted e m a) (h : Ready e p 192 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 192,quiet e 194] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 192 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode192 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 194 v b := by
    refine ⟨advanceAt (s := s) (i := 192) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 192) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode194 _ _ bd))


private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ 196)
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


private theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]


private theorem regMem (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := m} : CPU).reg r = s.reg r := rfl

def finishLog (e : Env) (a : Args) (i : Nat) :=
  [readLog e 160 (row a i),readLog e 164 (row a i+8),readLog e 168 (row a i+16),
   readLog e 172 (row a i+24),writeLog e 176 a.out,writeLog e 180 (a.out+8),
   writeLog e 184 (a.out+16),writeLog e 188 (a.out+24),quiet e 192,quiet e 194]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    {s160 : CPU} (H160 : Ready e a.shape 160 u s160) (mem160 : s160.mem = m) (i : Nat)
    (live : i < a.size) (ptr : s160.reg 15 = addr (row a i)) (_cp : s160.reg 12 = addr a.slot)
    (hit : ref m a = (0,some i)) :
    Runs e m a u s160 (finishLog e a i) := by
  have fit := bounds he live
  have fitOut := he.outFits
  unfold Fits at fitOut
  obtain ⟨u160,step160,H164⟩ := read (s := s160) ha H160 (by decide) (by decide)
    15 a.store a.extent (offset a i+0) mem160 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    14 (by omega) 0 (by
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode160 _ _ H160.board)
  rw [← Nat.add_assoc] at step160 H164
  let s164 := cpuPut (cpuAdvance s160 4) 14 (addr (u64At m (row a i+0)))
  have mem164 : s164.mem = m := by simp only [s164,cpuPut_mem,cpuAdvance_mem,mem160]
  have v164_14 : s164.reg 14 = addr (u64At m (row a i+0)) := putSelf _ _ _ _ (by decide)
  have v164_15 : s164.reg 15 = addr (row a i) := (putOther s160 4 14 15 _ (by decide)).trans ptr
  obtain ⟨u164,step164,H168⟩ := read (s := s164) ha H164 (by decide) (by decide)
    15 a.store a.extent (offset a i+8) mem164 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 8 (by
      rw [v164_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode164 _ _ H164.board)
  rw [← Nat.add_assoc] at step164 H168
  let s168 := cpuPut (cpuAdvance s164 4) 6 (addr (u64At m (row a i+8)))
  have mem168 : s168.mem = m := by simp only [s168,cpuPut_mem,cpuAdvance_mem,mem164]
  have v168_14 : s168.reg 14 = addr (u64At m (row a i+0)) := (putOther s164 4 6 14 _ (by decide)).trans v164_14
  have v168_6 : s168.reg 6 = addr (u64At m (row a i+8)) := putSelf _ _ _ _ (by decide)
  have v168_15 : s168.reg 15 = addr (row a i) := (putOther s164 4 6 15 _ (by decide)).trans v164_15
  obtain ⟨u168,step168,H172⟩ := read (s := s168) ha H168 (by decide) (by decide)
    15 a.store a.extent (offset a i+16) mem168 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 16 (by
      rw [v168_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode168 _ _ H168.board)
  rw [← Nat.add_assoc] at step168 H172
  let s172 := cpuPut (cpuAdvance s168 4) 7 (addr (u64At m (row a i+16)))
  have mem172 : s172.mem = m := by simp only [s172,cpuPut_mem,cpuAdvance_mem,mem168]
  have v172_14 : s172.reg 14 = addr (u64At m (row a i+0)) := (putOther s168 4 7 14 _ (by decide)).trans v168_14
  have v172_6 : s172.reg 6 = addr (u64At m (row a i+8)) := (putOther s168 4 7 6 _ (by decide)).trans v168_6
  have v172_7 : s172.reg 7 = addr (u64At m (row a i+16)) := putSelf _ _ _ _ (by decide)
  have v172_15 : s172.reg 15 = addr (row a i) := (putOther s168 4 7 15 _ (by decide)).trans v168_15
  obtain ⟨u172,step172,H176⟩ := read (s := s172) ha H172 (by decide) (by decide)
    15 a.store a.extent (offset a i+24) mem172 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by omega) 24 (by
      rw [v172_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode172 _ _ H172.board)
  rw [← Nat.add_assoc] at step172 H176
  let s176 := cpuPut (cpuAdvance s172 4) 28 (addr (u64At m (row a i+24)))
  have mem176 : s176.mem = m := by simp only [s176,cpuPut_mem,cpuAdvance_mem,mem172]
  have v176_14 : s176.reg 14 = addr (u64At m (row a i+0)) := (putOther s172 4 28 14 _ (by decide)).trans v172_14
  have v176_6 : s176.reg 6 = addr (u64At m (row a i+8)) := (putOther s172 4 28 6 _ (by decide)).trans v172_6
  have v176_7 : s176.reg 7 = addr (u64At m (row a i+16)) := (putOther s172 4 28 7 _ (by decide)).trans v172_7
  have v176_28 : s176.reg 28 = addr (u64At m (row a i+24)) := putSelf _ _ _ _ (by decide)

  have out : s176.reg 13 = addr a.out :=
    (H176.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨u176,step176,H180,w0⟩ := write ha (s := s176) H176 (by decide) (by decide)
    14 13 0 (a.out+0) (u64At m (row a i+0))
    (by simp only [regMem,out] <;> exact (BitVec.ofNat_add ..).symm) (by simpa only [regMem] using v176_14)
    (by unfold Fits;omega) (by have := he.outAligned;omega)
    (by rw [show addr (a.out+0) = addr a.out + addr 0 from BitVec.ofNat_add ..]
        exact ha.2.2.2.2.2.offset (by decide : 0+8 ≤ 32))
    (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
    (by cases a.shape <;> decide) (decode176 _ _ H176.board)
  let s180 := {cpuAdvance s176 4 with mem := store64Mem s176.mem (addr (a.out+0)) (addr (u64At m (row a i+0)))}
  obtain ⟨u180,step180,H184,w1⟩ := write ha (s := s180) H180 (by decide) (by decide)
    6 13 8 (a.out+8) (u64At m (row a i+8))
    (by simp only [regMem,out,s180] <;> exact (BitVec.ofNat_add ..).symm) (by simpa only [regMem,s180] using v176_6)
    (by unfold Fits;omega) (by have := he.outAligned;omega)
    (by rw [show addr (a.out+8) = addr a.out + addr 8 from BitVec.ofNat_add ..]
        exact ha.2.2.2.2.2.offset (by decide : 8+8 ≤ 32))
    (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
    (by cases a.shape <;> decide) (decode180 _ _ H180.board)
  let s184 := {cpuAdvance s180 4 with mem := store64Mem s180.mem (addr (a.out+8)) (addr (u64At m (row a i+8)))}
  obtain ⟨u184,step184,H188,w2⟩ := write ha (s := s184) H184 (by decide) (by decide)
    7 13 16 (a.out+16) (u64At m (row a i+16))
    (by simp only [regMem,out,s180,s184] <;> exact (BitVec.ofNat_add ..).symm) (by simpa only [regMem,s180,s184] using v176_7)
    (by unfold Fits;omega) (by have := he.outAligned;omega)
    (by rw [show addr (a.out+16) = addr a.out + addr 16 from BitVec.ofNat_add ..]
        exact ha.2.2.2.2.2.offset (by decide : 16+8 ≤ 32))
    (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
    (by cases a.shape <;> decide) (decode184 _ _ H184.board)
  let s188 := {cpuAdvance s184 4 with mem := store64Mem s184.mem (addr (a.out+16)) (addr (u64At m (row a i+16)))}
  obtain ⟨u188,step188,H192,w3⟩ := write ha (s := s188) H188 (by decide) (by decide)
    28 13 24 (a.out+24) (u64At m (row a i+24))
    (by simp only [regMem,out,s180,s184,s188] <;> exact (BitVec.ofNat_add ..).symm) (by simpa only [regMem,s180,s184,s188] using v176_28)
    (by unfold Fits;omega) (by have := he.outAligned;omega)
    (by rw [show addr (a.out+24) = addr a.out + addr 24 from BitVec.ofNat_add ..]
        exact ha.2.2.2.2.2.offset (by decide : 24+8 ≤ 32))
    (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
    (by cases a.shape <;> decide) (decode188 _ _ H188.board)
  let s192 := {cpuAdvance s188 4 with mem := store64Mem s188.mem (addr (a.out+24)) (addr (u64At m (row a i+24)))}

  have transport {p n f} (w : Write s176.mem p n f) : Write m p n f := mem176 ▸ w
  have done := finish ha (s := s192) H192 (postHit he hit (transport w0) w1 w2 w3)
  exact step160.pre (step164.pre (step168.pre (step172.pre (step176.pre (step180.pre (step184.pre (step188.pre (done))))))))

def missLog (e : Env) := [quiet e 144, quiet e 148]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 136 (row a i+80) :: quiet e 140 :: (if parent m a i = missing then missLog e else tail)


def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 120 :: quiet e 124 :: readLog e 128 (row a i+64) ::
      quiet e 132 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

private theorem readNat (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,readNat]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.shape 120 u s → s.mem = m →
    s.reg 11 = addr i → s.reg 12 = addr a.slot → s.reg 29 = addr (scaled m a) →
    s.reg 16 = addr (a.store+start) → s.reg 14 = addr a.shape.bytes → s.reg 5 = -1#64 →
    Runs e m a u s (walkLog e m a fuel i)

private theorem descend (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s136 : CPU} (H136 : Ready e a.shape 136 u s136) (mem : s136.mem = m) (ptr : s136.reg 15 = addr (row a i))
    (slot : s136.reg 29 = addr (scaled m a)) (base : s136.reg 16 = addr (a.store+start))
    (strideReg : s136.reg 14 = addr a.shape.bytes) (sentinel : s136.reg 5 = -1#64)
    (status : s136.reg 12 = addr a.slot) :
    Runs e m a u s136 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  obtain ⟨u136,step136,H140⟩ := read (s := s136) ha H136 (by decide) (by decide)
    15 a.store a.extent (offset a i+80) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    11 (by omega) 80 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 80 = addr (row a i + 80) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode136 _ _ H136.board)
  let s140 := cpuPut (cpuAdvance s136 4) 11 (addr (u64At m (a.store+(offset a i+80))))
  have val : s140.reg 11 = addr (parent m a i) := by
    simp only [s140,putSelf _ _ _ _ (by decide : (11 : Reg) ≠ 0),parent,row,Nat.add_assoc]
  have far : s140.reg 5 = -1#64 := by simp (config := {decide := true}) only [s140, putSelf, putOther, regPC, sentinel]
  have flag140 : s140.reg 11 ≠ s140.reg 5 ↔ parent m a i ≠ missing := by
    rw [val,far];simp only [ne_eq,parentEq]
  have taken140 : s140.pc + (8172#13).signExtend 64 = pcAt e 120 := by
    rw [H140.pc,pcAt,BitVec.add_assoc];rfl
  have cpu140 : cpuStep s140 (br 11 5 8172 .BNE) = {s140 with pc := pcAt e (if parent m a i ≠ missing then 120 else 144)} := by
    change (if decide (s140.reg 11 ≠ s140.reg 5) then {s140 with pc := s140.pc + (8172#13).signExtend 64} else cpuAdvance s140 4) = _
    simp only [decide_eq_true_eq,flag140,taken140]
    split
    · rfl
    · exact congrArg (fun p => {s140 with pc := p}) (advanceAt (s := s140) H140.pc 4)
  obtain ⟨u140,step140,H144⟩ := branch (s := s140) H140 (by decide) (by decide) (br 11 5 8172 .BNE) (by cases a.shape <;> decide) (decode140 _ _ H140.board)
    (retireBne _ s140 H140.agree H140.board 11 5 8172 (by decide) (H140.even (by decide) (by decide))) rfl
    _ cpu140 rfl
  generalize pcAt e (if parent m a i ≠ missing then 120 else 144) = pc140 at step140 H144
  let s144 := {s140 with pc := pc140}
  change Ready e a.shape (if parent m a i ≠ missing then 120 else 144) u140 s144 at H144
  by_cases lost : parent m a i = missing
  case neg =>
    rw [ite_eq_left lost] at H144
    simp only [ite_eq_right lost]
    have rest := go lost H144 mem
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
    exact step136.pre (step140.pre (rest))

  rw [ite_eq_right (fun h => h lost)] at H144
  simp only [ite_eq_left lost]
  obtain ⟨u144,step144,H148⟩ := setReg (s := s144) H144 (by decide) (by decide) (addi 10 0 33)
    (by cases a.shape <;> decide) (decode144 _ _ H144.board) (retireAddi _ _ H144.agree H144.board _ _ _) rfl
    10 (33#64) (by decide) rfl
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 10 (33#64)
  have rest := closeWide ha H148 (by
    rw [show s148.reg 10 = 33#64 from putSelf _ _ _ _ (by decide),show s148.mem = m from mem]
    exact postError he (bad lost)) (by decide) (by decide) (by cases a.shape <;> decide) (decode148 _ _ H148.board)
  exact step136.pre (step140.pre (step144.pre (rest)))

private theorem inspect (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro u120 s120 H120 mem idx status slot base strideReg sentinel
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  obtain ⟨u120,step120,H124⟩ := setReg (s := s120) H120 (by decide) (by decide) (mulInst)
    (by cases a.shape <;> decide) (decode120 _ _ H120.board) (retireMul _ _ H120.agree H120.board) rfl
    15 (addr i * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s120 4) 15 (mult_to_bits_half (l := 64) .Signed .Signed (s120.reg 11) (s120.reg 14) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,idx,strideReg])
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 15 (addr i * addr a.shape.bytes)
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by cases a.shape <;> decide) (decode124 _ _ H124.board) (retireAdd _ _ H124.agree H124.board _ _ _) rfl
    15 (addr (row a i)) (by decide) (by
      change cpuPut _ 15 (s124.reg 16 + s124.reg 15) = _
      simp (config := {decide := true}) only [s124,putSelf,putOther,base,rowAddr])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 15 (addr (row a i))
  have ptr : s128.reg 15 = addr (row a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u128,step128,H132⟩ := read (s := s128) ha H128 (by decide) (by decide)
    15 a.store a.extent (offset a i+64) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 64 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 64 = addr (row a i + 64) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode128 _ _ H128.board)
  let s132 := cpuPut (cpuAdvance s128 4) 6 (addr (u64At m (a.store+(offset a i+64))))
  have val : s132.reg 6 = addr (height m a i) := by
    simp only [s132,putSelf _ _ _ _ (by decide : (6 : Reg) ≠ 0),height,row,Nat.add_assoc]
  have sl : s132.reg 29 = addr (scaled m a) := by simp (config := {decide := true}) only [s132, s128, s124, putSelf, putOther, regPC, slot]
  have flag132 : (s132.reg 6).toNat ≤ (s132.reg 29).toNat ↔ height m a i ≤ scaled m a := by
    rw [val,sl,height,readNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok)]
  have taken132 : s132.pc + (28#13).signExtend 64 = pcAt e 160 := by
    rw [H132.pc,pcAt,BitVec.add_assoc];rfl
  have cpu132 : cpuStep s132 (br 29 6 28 .BGEU) = {s132 with pc := pcAt e (if height m a i ≤ scaled m a then 160 else 136)} := by
    change (if decide ((s132.reg 6).toNat ≤ (s132.reg 29).toNat) then {s132 with pc := s132.pc + (28#13).signExtend 64} else cpuAdvance s132 4) = _
    simp only [decide_eq_true_eq,flag132,taken132]
    split
    · rfl
    · exact congrArg (fun p => {s132 with pc := p}) (advanceAt (s := s132) H132.pc 4)
  obtain ⟨u132,step132,H136⟩ := branch (s := s132) H132 (by decide) (by decide) (br 29 6 28 .BGEU) (by cases a.shape <;> decide) (decode132 _ _ H132.board)
    (retireBgeu _ s132 H132.agree H132.board 29 6 28 (by decide) (H132.even (by decide) (by decide))) rfl
    _ cpu132 rfl
  generalize pcAt e (if height m a i ≤ scaled m a then 160 else 136) = pc132 at step132 H136
  let s136 := {s132 with pc := pc132}
  change Ready e a.shape (if height m a i ≤ scaled m a then 160 else 136) u132 s136 at H136
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at H136
    simp only [ite_eq_left stop] at correct ⊢
    have rest := commit ha he H136 mem i live
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, ptr]) (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, status]) (by rw [success ok,correct])
    rw [row,Nat.add_assoc]
    exact step120.pre (step124.pre (step128.pre (step132.pre (rest))))

  rw [ite_eq_right stop] at H136
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend ha he fuel i live (go stop) (fun h => by rw [success ok,correct,ite_eq_left h]) H136 mem
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s136,s132,s128,s124,putSelf,putOther,regPC,status])
  rw [row,Nat.add_assoc]
  exact step120.pre (step124.pre (step128.pre (step132.pre (rest))))

private theorem loop (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok ha he fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro u s h
    exact ih (parent m a i) (by omega) (by omega)
      (by rw [correct,walk,ite_eq_right stop,ite_eq_right present]) h


def scanTail (e : Env) (a : Args) (i : Nat) (rest : List Event) :=
  quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 ::
    readLog e 52 (row a i) :: readLog e 56 a.node :: quiet e 60 ::
    readLog e 64 (row a i+8) :: readLog e 68 (a.node+8) :: quiet e 72 :: quiet e 76 ::
    readLog e 80 (row a i+16) :: readLog e 84 (a.node+16) :: quiet e 88 :: quiet e 92 ::
    readLog e 96 (row a i+24) :: readLog e 100 (a.node+24) :: quiet e 104 :: quiet e 108 ::
    quiet e 112 :: rest

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Event
  | 0 => quiet e 36 :: missLog e
  | i+1 => scanTail e a i (if mask m a i = 0 then quiet e 116 :: walkLog e m a a.size i
      else scan e m a i)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: quiet e 4 :: quiet e 8 :: quiet e 12 ::
    (if high m a ≠ 0 then [quiet e 152, quiet e 156] else
     readLog e 16 (a.store+264) :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
       readLog e 32 (a.store+272) :: scan e m a a.size)

private def Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.shape 36 u s → s.mem = m →
    s.reg 17 = addr n → s.reg 11 = addr a.node → s.reg 12 = addr a.slot →
    s.reg 29 = addr (scaled m a) → s.reg 16 = addr (a.store+start) →
    s.reg 14 = addr a.shape.bytes → s.reg 5 = -1#64 →
    Runs e m a u s (scan e m a n)

private theorem finishRow (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a)
    (i : Nat) (live : i < a.size)
    (yes : mask m a i = 0 → answer m a = walk m a a.size i)
    (no : mask m a i ≠ 0 → Prefix e m a i)
    {s112 : CPU} (H112 : Ready e a.shape 112 u s112) (mem112 : s112.mem = m)
    (v112_28 : s112.reg 28 = mask m a i)
    (v112_17 : s112.reg 17 = addr i)
    (v112_11 : s112.reg 11 = addr a.node)
    (v112_12 : s112.reg 12 = addr a.slot)
    (v112_29 : s112.reg 29 = addr (scaled m a))
    (v112_16 : s112.reg 16 = addr (a.store+start))
    (v112_14 : s112.reg 14 = addr a.shape.bytes)
    (v112_5 : s112.reg 5 = -1#64) :
    Runs e m a u s112 (quiet e 112 :: (if mask m a i = 0 then quiet e 116 :: walkLog e m a a.size i
      else scan e m a i)) := by
  have flag112 : s112.reg 28 ≠ s112.reg 0 ↔ mask m a i ≠ 0 := by
    rw [show s112.reg 28 = mask m a i from v112_28, show s112.reg 0 = 0#64 from rfl];rfl
  have taken112 : s112.pc + (8116#13).signExtend 64 = pcAt e 36 := by
    rw [H112.pc,pcAt,BitVec.add_assoc];rfl
  have cpu112 : cpuStep s112 (br 28 0 8116 .BNE) =
      {s112 with pc := pcAt e (if mask m a i ≠ 0 then 36 else 116)} := by
    change (if decide (s112.reg 28 ≠ s112.reg 0) then {s112 with pc := s112.pc + (8116#13).signExtend 64} else cpuAdvance s112 4) = _
    simp only [decide_eq_true_eq,flag112,taken112]
    split
    · rfl
    · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) H112.pc 4)
  obtain ⟨u112,step112,H116⟩ := branch (s := s112) H112 (by decide) (by decide) (br 28 0 8116 .BNE)
    (by cases a.shape <;> decide) (decode112 _ _ H112.board)
    (retireBne _ s112 H112.agree H112.board 28 0 8116 (by decide) (H112.even (by decide) (by decide))) rfl _ cpu112 rfl
  generalize pcAt e (if mask m a i ≠ 0 then 36 else 116) = pc112 at step112 H116
  let s116 := {s112 with pc := pc112}
  change Ready e a.shape (if mask m a i ≠ 0 then 36 else 116) u112 s116 at H116
  by_cases hit : mask m a i = 0
  case neg =>
    rw [ite_eq_left hit] at H116
    rw [ite_eq_right hit]
    have rest := no hit H116 mem112 ((regPC s112 pc112 17).trans v112_17)
      ((regPC s112 pc112 11).trans v112_11)
      ((regPC s112 pc112 12).trans v112_12)
      ((regPC s112 pc112 29).trans v112_29)
      ((regPC s112 pc112 16).trans v112_16)
      ((regPC s112 pc112 14).trans v112_14)
      ((regPC s112 pc112 5).trans v112_5)
    exact step112.pre rest
  rw [ite_eq_right (fun h => h hit)] at H116
  rw [ite_eq_left hit]
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (addi 11 17 0)
    (by cases a.shape <;> decide) (decode116 _ _ H116.board) (retireAddi _ _ H116.agree H116.board _ _ _) rfl
    11 (addr i) (by decide) (by
      change cpuPut _ 11 (s116.reg 17 + 0#64) = _
      rw [show s116.reg 17 = addr i from (regPC s112 pc112 17).trans v112_17,BitVec.add_zero])
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  have mem120 : (cpuPut (cpuAdvance s116 4) 11 (addr i)).mem = m := by
    rw [cpuPut_mem,cpuAdvance_mem];exact mem112
  have rest := loop ok ha he a.size i live live (yes hit) H120 mem120
    (putSelf _ _ _ _ (by decide))
    ((putOther s116 4 11 12 _ (by decide)).trans ((regPC s112 pc112 12).trans v112_12))
    ((putOther s116 4 11 29 _ (by decide)).trans ((regPC s112 pc112 29).trans v112_29))
    ((putOther s116 4 11 16 _ (by decide)).trans ((regPC s112 pc112 16).trans v112_16))
    ((putOther s116 4 11 14 _ (by decide)).trans ((regPC s112 pc112 14).trans v112_14))
    ((putOther s116 4 11 5 _ (by decide)).trans ((regPC s112 pc112 5).trans v112_5))
  exact step112.pre (step116.pre rest)


private theorem checkRow (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a)
    (i : Nat) (live : i < a.size)
    (yes : mask m a i = 0 → answer m a = walk m a a.size i)
    (no : mask m a i ≠ 0 → Prefix e m a i) :
    Prefix e m a (i+1) := by
  intro u36 s36 H36 mem count key cp slot base strideReg sentinel
  have fit := bounds he live
  have nz : s36.reg 17 ≠ s36.reg 0 := by
    rw [count,show s36.reg 0 = 0#64 from rfl,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt live (sizeBound he))]
    simp
  have cpu36 : cpuStep s36 (br 17 0 108 .BEQ) = {s36 with pc := pcAt e 40} := by
    change (if decide (s36.reg 17 = s36.reg 0) then {s36 with pc := s36.pc + (108#13).signExtend 64} else cpuAdvance s36 4) = _
    rw [ite_eq_right (by rw [decide_eq_true_eq];exact nz)]
    exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
  obtain ⟨u36,step36,H40⟩ := branch (s := s36) H36 (by decide) (by decide) (br 17 0 108 .BEQ)
    (by cases a.shape <;> decide) (decode36 _ _ H36.board)
    (retireBeq _ s36 H36.agree H36.board 17 0 108 (by decide) (H36.even (by decide) (by decide))) rfl _ cpu36 rfl
  let s40 := {s36 with pc := pcAt e 40}
  have mem40 : s40.mem = m := mem
  have keep17 : s40.reg 17 = addr (i+1) := count
  have keep11 : s40.reg 11 = addr a.node := key
  have keep12 : s40.reg 12 = addr a.slot := cp
  have keep29 : s40.reg 29 = addr (scaled m a) := slot
  have keep16 : s40.reg 16 = addr (a.store+start) := base
  have keep14 : s40.reg 14 = addr a.shape.bytes := strideReg
  have keep5 : s40.reg 5 = -1#64 := sentinel
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (addi 17 17 4095)
    (by cases a.shape <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    17 (addr i) (by decide) (by
      change cpuPut _ 17 (s40.reg 17 + (-1#64)) = _
      rw [keep17]; apply congrArg (cpuPut (cpuAdvance s40 4) 17);simp [addr,BitVec.ofNat_add];bv_omega)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 17 (addr i)
  have mem44 : s44.mem = m := by simp only [s44,cpuPut_mem,cpuAdvance_mem,mem40]
  have v44_17 : s44.reg 17 = addr i := putSelf _ _ _ _ (by decide)
  have v44_11 : s44.reg 11 = addr a.node := (putOther s40 4 17 11 _ (by decide)).trans keep11
  have v44_12 : s44.reg 12 = addr a.slot := (putOther s40 4 17 12 _ (by decide)).trans keep12
  have v44_29 : s44.reg 29 = addr (scaled m a) := (putOther s40 4 17 29 _ (by decide)).trans keep29
  have v44_16 : s44.reg 16 = addr (a.store+start) := (putOther s40 4 17 16 _ (by decide)).trans keep16
  have v44_14 : s44.reg 14 = addr a.shape.bytes := (putOther s40 4 17 14 _ (by decide)).trans keep14
  have v44_5 : s44.reg 5 = -1#64 := (putOther s40 4 17 5 _ (by decide)).trans keep5
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (cursor)
    (by cases a.shape <;> decide) (decode44 _ _ H44.board) (retireCursor _ _ H44.agree H44.board) rfl
    15 (addr i * addr a.shape.bytes) (by decide) (by
      change cpuPut _ 15 (mult_to_bits_half (l := 64) .Signed .Signed (s44.reg 17) (s44.reg 14) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,v44_17,v44_14])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 15 (addr i * addr a.shape.bytes)
  have mem48 : s48.mem = m := by simp only [s48,cpuPut_mem,cpuAdvance_mem,mem44]
  have v48_17 : s48.reg 17 = addr i := (putOther s44 4 15 17 _ (by decide)).trans v44_17
  have v48_11 : s48.reg 11 = addr a.node := (putOther s44 4 15 11 _ (by decide)).trans v44_11
  have v48_12 : s48.reg 12 = addr a.slot := (putOther s44 4 15 12 _ (by decide)).trans v44_12
  have v48_29 : s48.reg 29 = addr (scaled m a) := (putOther s44 4 15 29 _ (by decide)).trans v44_29
  have v48_16 : s48.reg 16 = addr (a.store+start) := (putOther s44 4 15 16 _ (by decide)).trans v44_16
  have v48_14 : s48.reg 14 = addr a.shape.bytes := (putOther s44 4 15 14 _ (by decide)).trans v44_14
  have v48_5 : s48.reg 5 = -1#64 := (putOther s44 4 15 5 _ (by decide)).trans v44_5
  have v48_15 : s48.reg 15 = addr i * addr a.shape.bytes := putSelf _ _ _ _ (by decide)
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by cases a.shape <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    15 (addr (row a i)) (by decide) (by
      change cpuPut _ 15 (s48.reg 16 + s48.reg 15) = _
      rw [v48_16,v48_15,rowAddr])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 15 (addr (row a i))
  have mem52 : s52.mem = m := by simp only [s52,cpuPut_mem,cpuAdvance_mem,mem48]
  have v52_17 : s52.reg 17 = addr i := (putOther s48 4 15 17 _ (by decide)).trans v48_17
  have v52_11 : s52.reg 11 = addr a.node := (putOther s48 4 15 11 _ (by decide)).trans v48_11
  have v52_12 : s52.reg 12 = addr a.slot := (putOther s48 4 15 12 _ (by decide)).trans v48_12
  have v52_29 : s52.reg 29 = addr (scaled m a) := (putOther s48 4 15 29 _ (by decide)).trans v48_29
  have v52_16 : s52.reg 16 = addr (a.store+start) := (putOther s48 4 15 16 _ (by decide)).trans v48_16
  have v52_14 : s52.reg 14 = addr a.shape.bytes := (putOther s48 4 15 14 _ (by decide)).trans v48_14
  have v52_5 : s52.reg 5 = -1#64 := (putOther s48 4 15 5 _ (by decide)).trans v48_5
  have v52_15 : s52.reg 15 = addr (row a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u52,step52,H56⟩ := read (s := s52) ha H52 (by decide) (by decide)
    15 a.store a.extent (offset a i+0) mem52 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by omega) 0 (by
      rw [v52_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode52 _ _ H52.board)
  rw [← Nat.add_assoc] at step52 H56
  let s56 := cpuPut (cpuAdvance s52 4) 28 (addr (u64At m (row a i+0)))
  have mem56 : s56.mem = m := by simp only [s56,cpuPut_mem,cpuAdvance_mem,mem52]
  have v56_28 : s56.reg 28 = addr (u64At m (row a i+0)) := putSelf _ _ _ _ (by decide)
  have v56_17 : s56.reg 17 = addr i := (putOther s52 4 28 17 _ (by decide)).trans v52_17
  have v56_11 : s56.reg 11 = addr a.node := (putOther s52 4 28 11 _ (by decide)).trans v52_11
  have v56_12 : s56.reg 12 = addr a.slot := (putOther s52 4 28 12 _ (by decide)).trans v52_12
  have v56_29 : s56.reg 29 = addr (scaled m a) := (putOther s52 4 28 29 _ (by decide)).trans v52_29
  have v56_16 : s56.reg 16 = addr (a.store+start) := (putOther s52 4 28 16 _ (by decide)).trans v52_16
  have v56_14 : s56.reg 14 = addr a.shape.bytes := (putOther s52 4 28 14 _ (by decide)).trans v52_14
  have v56_5 : s56.reg 5 = -1#64 := (putOther s52 4 28 5 _ (by decide)).trans v52_5
  have v56_15 : s56.reg 15 = addr (row a i) := (putOther s52 4 28 15 _ (by decide)).trans v52_15
  obtain ⟨u56,step56,H60⟩ := read (s := s56) ha H56 (by decide) (by decide)
    11 a.node 32 0 mem56 he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    6 (by omega) 0 (by
      rw [v56_11];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode56 _ _ H56.board)
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr (u64At m (a.node+0)))
  have mem60 : s60.mem = m := by simp only [s60,cpuPut_mem,cpuAdvance_mem,mem56]
  have v60_6 : s60.reg 6 = addr (u64At m (a.node+0)) := putSelf _ _ _ _ (by decide)
  have v60_28 : s60.reg 28 = addr (u64At m (row a i+0)) := (putOther s56 4 6 28 _ (by decide)).trans v56_28
  have v60_17 : s60.reg 17 = addr i := (putOther s56 4 6 17 _ (by decide)).trans v56_17
  have v60_11 : s60.reg 11 = addr a.node := (putOther s56 4 6 11 _ (by decide)).trans v56_11
  have v60_12 : s60.reg 12 = addr a.slot := (putOther s56 4 6 12 _ (by decide)).trans v56_12
  have v60_29 : s60.reg 29 = addr (scaled m a) := (putOther s56 4 6 29 _ (by decide)).trans v56_29
  have v60_16 : s60.reg 16 = addr (a.store+start) := (putOther s56 4 6 16 _ (by decide)).trans v56_16
  have v60_14 : s60.reg 14 = addr a.shape.bytes := (putOther s56 4 6 14 _ (by decide)).trans v56_14
  have v60_5 : s60.reg 5 = -1#64 := (putOther s56 4 6 5 _ (by decide)).trans v56_5
  have v60_15 : s60.reg 15 = addr (row a i) := (putOther s56 4 6 15 _ (by decide)).trans v56_15
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (alu 28 28 6 .XOR)
    (by cases a.shape <;> decide) (decode60 _ _ H60.board) (retireXor _ _ H60.agree H60.board 28) rfl
    28 (diff m a i 0) (by decide) (by
      change cpuPut _ 28 (s60.reg 28 ^^^ s60.reg 6) = _
      rw [v60_28,v60_6];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 28 (diff m a i 0)
  have mem64 : s64.mem = m := by simp only [s64,cpuPut_mem,cpuAdvance_mem,mem60]
  have v64_28 : s64.reg 28 = diff m a i 0 := putSelf _ _ _ _ (by decide)
  have v64_17 : s64.reg 17 = addr i := (putOther s60 4 28 17 _ (by decide)).trans v60_17
  have v64_11 : s64.reg 11 = addr a.node := (putOther s60 4 28 11 _ (by decide)).trans v60_11
  have v64_12 : s64.reg 12 = addr a.slot := (putOther s60 4 28 12 _ (by decide)).trans v60_12
  have v64_29 : s64.reg 29 = addr (scaled m a) := (putOther s60 4 28 29 _ (by decide)).trans v60_29
  have v64_16 : s64.reg 16 = addr (a.store+start) := (putOther s60 4 28 16 _ (by decide)).trans v60_16
  have v64_14 : s64.reg 14 = addr a.shape.bytes := (putOther s60 4 28 14 _ (by decide)).trans v60_14
  have v64_5 : s64.reg 5 = -1#64 := (putOther s60 4 28 5 _ (by decide)).trans v60_5
  have v64_15 : s64.reg 15 = addr (row a i) := (putOther s60 4 28 15 _ (by decide)).trans v60_15
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by decide)
    15 a.store a.extent (offset a i+8) mem64 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 8 (by
      rw [v64_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode64 _ _ H64.board)
  rw [← Nat.add_assoc] at step64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 7 (addr (u64At m (row a i+8)))
  have mem68 : s68.mem = m := by simp only [s68,cpuPut_mem,cpuAdvance_mem,mem64]
  have v68_7 : s68.reg 7 = addr (u64At m (row a i+8)) := putSelf _ _ _ _ (by decide)
  have v68_28 : s68.reg 28 = diff m a i 0 := (putOther s64 4 7 28 _ (by decide)).trans v64_28
  have v68_17 : s68.reg 17 = addr i := (putOther s64 4 7 17 _ (by decide)).trans v64_17
  have v68_11 : s68.reg 11 = addr a.node := (putOther s64 4 7 11 _ (by decide)).trans v64_11
  have v68_12 : s68.reg 12 = addr a.slot := (putOther s64 4 7 12 _ (by decide)).trans v64_12
  have v68_29 : s68.reg 29 = addr (scaled m a) := (putOther s64 4 7 29 _ (by decide)).trans v64_29
  have v68_16 : s68.reg 16 = addr (a.store+start) := (putOther s64 4 7 16 _ (by decide)).trans v64_16
  have v68_14 : s68.reg 14 = addr a.shape.bytes := (putOther s64 4 7 14 _ (by decide)).trans v64_14
  have v68_5 : s68.reg 5 = -1#64 := (putOther s64 4 7 5 _ (by decide)).trans v64_5
  have v68_15 : s68.reg 15 = addr (row a i) := (putOther s64 4 7 15 _ (by decide)).trans v64_15
  obtain ⟨u68,step68,H72⟩ := read (s := s68) ha H68 (by decide) (by decide)
    11 a.node 32 8 mem68 he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    6 (by omega) 8 (by
      rw [v68_11];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode68 _ _ H68.board)
  let s72 := cpuPut (cpuAdvance s68 4) 6 (addr (u64At m (a.node+8)))
  have mem72 : s72.mem = m := by simp only [s72,cpuPut_mem,cpuAdvance_mem,mem68]
  have v72_6 : s72.reg 6 = addr (u64At m (a.node+8)) := putSelf _ _ _ _ (by decide)
  have v72_28 : s72.reg 28 = diff m a i 0 := (putOther s68 4 6 28 _ (by decide)).trans v68_28
  have v72_7 : s72.reg 7 = addr (u64At m (row a i+8)) := (putOther s68 4 6 7 _ (by decide)).trans v68_7
  have v72_17 : s72.reg 17 = addr i := (putOther s68 4 6 17 _ (by decide)).trans v68_17
  have v72_11 : s72.reg 11 = addr a.node := (putOther s68 4 6 11 _ (by decide)).trans v68_11
  have v72_12 : s72.reg 12 = addr a.slot := (putOther s68 4 6 12 _ (by decide)).trans v68_12
  have v72_29 : s72.reg 29 = addr (scaled m a) := (putOther s68 4 6 29 _ (by decide)).trans v68_29
  have v72_16 : s72.reg 16 = addr (a.store+start) := (putOther s68 4 6 16 _ (by decide)).trans v68_16
  have v72_14 : s72.reg 14 = addr a.shape.bytes := (putOther s68 4 6 14 _ (by decide)).trans v68_14
  have v72_5 : s72.reg 5 = -1#64 := (putOther s68 4 6 5 _ (by decide)).trans v68_5
  have v72_15 : s72.reg 15 = addr (row a i) := (putOther s68 4 6 15 _ (by decide)).trans v68_15
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode72 _ _ H72.board) (retireXor _ _ H72.agree H72.board 7) rfl
    7 (diff m a i 8) (by decide) (by
      change cpuPut _ 7 (s72.reg 7 ^^^ s72.reg 6) = _
      rw [v72_7,v72_6];rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (diff m a i 8)
  have mem76 : s76.mem = m := by simp only [s76,cpuPut_mem,cpuAdvance_mem,mem72]
  have v76_7 : s76.reg 7 = diff m a i 8 := putSelf _ _ _ _ (by decide)
  have v76_28 : s76.reg 28 = diff m a i 0 := (putOther s72 4 7 28 _ (by decide)).trans v72_28
  have v76_17 : s76.reg 17 = addr i := (putOther s72 4 7 17 _ (by decide)).trans v72_17
  have v76_11 : s76.reg 11 = addr a.node := (putOther s72 4 7 11 _ (by decide)).trans v72_11
  have v76_12 : s76.reg 12 = addr a.slot := (putOther s72 4 7 12 _ (by decide)).trans v72_12
  have v76_29 : s76.reg 29 = addr (scaled m a) := (putOther s72 4 7 29 _ (by decide)).trans v72_29
  have v76_16 : s76.reg 16 = addr (a.store+start) := (putOther s72 4 7 16 _ (by decide)).trans v72_16
  have v76_14 : s76.reg 14 = addr a.shape.bytes := (putOther s72 4 7 14 _ (by decide)).trans v72_14
  have v76_5 : s76.reg 5 = -1#64 := (putOther s72 4 7 5 _ (by decide)).trans v72_5
  have v76_15 : s76.reg 15 = addr (row a i) := (putOther s72 4 7 15 _ (by decide)).trans v72_15
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (alu 28 28 7 .OR)
    (by cases a.shape <;> decide) (decode76 _ _ H76.board) (retireOr _ _ H76.agree H76.board) rfl
    28 ((diff m a i 0 ||| diff m a i 8)) (by decide) (by
      change cpuPut _ 28 (s76.reg 28 ||| s76.reg 7) = _
      rw [v76_28,v76_7])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 28 ((diff m a i 0 ||| diff m a i 8))
  have mem80 : s80.mem = m := by simp only [s80,cpuPut_mem,cpuAdvance_mem,mem76]
  have v80_28 : s80.reg 28 = (diff m a i 0 ||| diff m a i 8) := putSelf _ _ _ _ (by decide)
  have v80_17 : s80.reg 17 = addr i := (putOther s76 4 28 17 _ (by decide)).trans v76_17
  have v80_11 : s80.reg 11 = addr a.node := (putOther s76 4 28 11 _ (by decide)).trans v76_11
  have v80_12 : s80.reg 12 = addr a.slot := (putOther s76 4 28 12 _ (by decide)).trans v76_12
  have v80_29 : s80.reg 29 = addr (scaled m a) := (putOther s76 4 28 29 _ (by decide)).trans v76_29
  have v80_16 : s80.reg 16 = addr (a.store+start) := (putOther s76 4 28 16 _ (by decide)).trans v76_16
  have v80_14 : s80.reg 14 = addr a.shape.bytes := (putOther s76 4 28 14 _ (by decide)).trans v76_14
  have v80_5 : s80.reg 5 = -1#64 := (putOther s76 4 28 5 _ (by decide)).trans v76_5
  have v80_15 : s80.reg 15 = addr (row a i) := (putOther s76 4 28 15 _ (by decide)).trans v76_15
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by decide)
    15 a.store a.extent (offset a i+16) mem80 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 16 (by
      rw [v80_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode80 _ _ H80.board)
  rw [← Nat.add_assoc] at step80 H84
  let s84 := cpuPut (cpuAdvance s80 4) 7 (addr (u64At m (row a i+16)))
  have mem84 : s84.mem = m := by simp only [s84,cpuPut_mem,cpuAdvance_mem,mem80]
  have v84_7 : s84.reg 7 = addr (u64At m (row a i+16)) := putSelf _ _ _ _ (by decide)
  have v84_28 : s84.reg 28 = (diff m a i 0 ||| diff m a i 8) := (putOther s80 4 7 28 _ (by decide)).trans v80_28
  have v84_17 : s84.reg 17 = addr i := (putOther s80 4 7 17 _ (by decide)).trans v80_17
  have v84_11 : s84.reg 11 = addr a.node := (putOther s80 4 7 11 _ (by decide)).trans v80_11
  have v84_12 : s84.reg 12 = addr a.slot := (putOther s80 4 7 12 _ (by decide)).trans v80_12
  have v84_29 : s84.reg 29 = addr (scaled m a) := (putOther s80 4 7 29 _ (by decide)).trans v80_29
  have v84_16 : s84.reg 16 = addr (a.store+start) := (putOther s80 4 7 16 _ (by decide)).trans v80_16
  have v84_14 : s84.reg 14 = addr a.shape.bytes := (putOther s80 4 7 14 _ (by decide)).trans v80_14
  have v84_5 : s84.reg 5 = -1#64 := (putOther s80 4 7 5 _ (by decide)).trans v80_5
  have v84_15 : s84.reg 15 = addr (row a i) := (putOther s80 4 7 15 _ (by decide)).trans v80_15
  obtain ⟨u84,step84,H88⟩ := read (s := s84) ha H84 (by decide) (by decide)
    11 a.node 32 16 mem84 he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    6 (by omega) 16 (by
      rw [v84_11];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode84 _ _ H84.board)
  let s88 := cpuPut (cpuAdvance s84 4) 6 (addr (u64At m (a.node+16)))
  have mem88 : s88.mem = m := by simp only [s88,cpuPut_mem,cpuAdvance_mem,mem84]
  have v88_6 : s88.reg 6 = addr (u64At m (a.node+16)) := putSelf _ _ _ _ (by decide)
  have v88_28 : s88.reg 28 = (diff m a i 0 ||| diff m a i 8) := (putOther s84 4 6 28 _ (by decide)).trans v84_28
  have v88_7 : s88.reg 7 = addr (u64At m (row a i+16)) := (putOther s84 4 6 7 _ (by decide)).trans v84_7
  have v88_17 : s88.reg 17 = addr i := (putOther s84 4 6 17 _ (by decide)).trans v84_17
  have v88_11 : s88.reg 11 = addr a.node := (putOther s84 4 6 11 _ (by decide)).trans v84_11
  have v88_12 : s88.reg 12 = addr a.slot := (putOther s84 4 6 12 _ (by decide)).trans v84_12
  have v88_29 : s88.reg 29 = addr (scaled m a) := (putOther s84 4 6 29 _ (by decide)).trans v84_29
  have v88_16 : s88.reg 16 = addr (a.store+start) := (putOther s84 4 6 16 _ (by decide)).trans v84_16
  have v88_14 : s88.reg 14 = addr a.shape.bytes := (putOther s84 4 6 14 _ (by decide)).trans v84_14
  have v88_5 : s88.reg 5 = -1#64 := (putOther s84 4 6 5 _ (by decide)).trans v84_5
  have v88_15 : s88.reg 15 = addr (row a i) := (putOther s84 4 6 15 _ (by decide)).trans v84_15
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode88 _ _ H88.board) (retireXor _ _ H88.agree H88.board 7) rfl
    7 (diff m a i 16) (by decide) (by
      change cpuPut _ 7 (s88.reg 7 ^^^ s88.reg 6) = _
      rw [v88_7,v88_6];rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 7 (diff m a i 16)
  have mem92 : s92.mem = m := by simp only [s92,cpuPut_mem,cpuAdvance_mem,mem88]
  have v92_7 : s92.reg 7 = diff m a i 16 := putSelf _ _ _ _ (by decide)
  have v92_28 : s92.reg 28 = (diff m a i 0 ||| diff m a i 8) := (putOther s88 4 7 28 _ (by decide)).trans v88_28
  have v92_17 : s92.reg 17 = addr i := (putOther s88 4 7 17 _ (by decide)).trans v88_17
  have v92_11 : s92.reg 11 = addr a.node := (putOther s88 4 7 11 _ (by decide)).trans v88_11
  have v92_12 : s92.reg 12 = addr a.slot := (putOther s88 4 7 12 _ (by decide)).trans v88_12
  have v92_29 : s92.reg 29 = addr (scaled m a) := (putOther s88 4 7 29 _ (by decide)).trans v88_29
  have v92_16 : s92.reg 16 = addr (a.store+start) := (putOther s88 4 7 16 _ (by decide)).trans v88_16
  have v92_14 : s92.reg 14 = addr a.shape.bytes := (putOther s88 4 7 14 _ (by decide)).trans v88_14
  have v92_5 : s92.reg 5 = -1#64 := (putOther s88 4 7 5 _ (by decide)).trans v88_5
  have v92_15 : s92.reg 15 = addr (row a i) := (putOther s88 4 7 15 _ (by decide)).trans v88_15
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide) (alu 28 28 7 .OR)
    (by cases a.shape <;> decide) (decode92 _ _ H92.board) (retireOr _ _ H92.agree H92.board) rfl
    28 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16)) (by decide) (by
      change cpuPut _ 28 (s92.reg 28 ||| s92.reg 7) = _
      rw [v92_28,v92_7])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 28 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
  have mem96 : s96.mem = m := by simp only [s96,cpuPut_mem,cpuAdvance_mem,mem92]
  have v96_28 : s96.reg 28 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := putSelf _ _ _ _ (by decide)
  have v96_17 : s96.reg 17 = addr i := (putOther s92 4 28 17 _ (by decide)).trans v92_17
  have v96_11 : s96.reg 11 = addr a.node := (putOther s92 4 28 11 _ (by decide)).trans v92_11
  have v96_12 : s96.reg 12 = addr a.slot := (putOther s92 4 28 12 _ (by decide)).trans v92_12
  have v96_29 : s96.reg 29 = addr (scaled m a) := (putOther s92 4 28 29 _ (by decide)).trans v92_29
  have v96_16 : s96.reg 16 = addr (a.store+start) := (putOther s92 4 28 16 _ (by decide)).trans v92_16
  have v96_14 : s96.reg 14 = addr a.shape.bytes := (putOther s92 4 28 14 _ (by decide)).trans v92_14
  have v96_5 : s96.reg 5 = -1#64 := (putOther s92 4 28 5 _ (by decide)).trans v92_5
  have v96_15 : s96.reg 15 = addr (row a i) := (putOther s92 4 28 15 _ (by decide)).trans v92_15
  obtain ⟨u96,step96,H100⟩ := read (s := s96) ha H96 (by decide) (by decide)
    15 a.store a.extent (offset a i+24) mem96 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 24 (by
      rw [v96_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode96 _ _ H96.board)
  rw [← Nat.add_assoc] at step96 H100
  let s100 := cpuPut (cpuAdvance s96 4) 7 (addr (u64At m (row a i+24)))
  have mem100 : s100.mem = m := by simp only [s100,cpuPut_mem,cpuAdvance_mem,mem96]
  have v100_7 : s100.reg 7 = addr (u64At m (row a i+24)) := putSelf _ _ _ _ (by decide)
  have v100_28 : s100.reg 28 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s96 4 7 28 _ (by decide)).trans v96_28
  have v100_17 : s100.reg 17 = addr i := (putOther s96 4 7 17 _ (by decide)).trans v96_17
  have v100_11 : s100.reg 11 = addr a.node := (putOther s96 4 7 11 _ (by decide)).trans v96_11
  have v100_12 : s100.reg 12 = addr a.slot := (putOther s96 4 7 12 _ (by decide)).trans v96_12
  have v100_29 : s100.reg 29 = addr (scaled m a) := (putOther s96 4 7 29 _ (by decide)).trans v96_29
  have v100_16 : s100.reg 16 = addr (a.store+start) := (putOther s96 4 7 16 _ (by decide)).trans v96_16
  have v100_14 : s100.reg 14 = addr a.shape.bytes := (putOther s96 4 7 14 _ (by decide)).trans v96_14
  have v100_5 : s100.reg 5 = -1#64 := (putOther s96 4 7 5 _ (by decide)).trans v96_5
  obtain ⟨u100,step100,H104⟩ := read (s := s100) ha H100 (by decide) (by decide)
    11 a.node 32 24 mem100 he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    6 (by omega) 24 (by
      rw [v100_11];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode100 _ _ H100.board)
  let s104 := cpuPut (cpuAdvance s100 4) 6 (addr (u64At m (a.node+24)))
  have mem104 : s104.mem = m := by simp only [s104,cpuPut_mem,cpuAdvance_mem,mem100]
  have v104_6 : s104.reg 6 = addr (u64At m (a.node+24)) := putSelf _ _ _ _ (by decide)
  have v104_28 : s104.reg 28 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s100 4 6 28 _ (by decide)).trans v100_28
  have v104_7 : s104.reg 7 = addr (u64At m (row a i+24)) := (putOther s100 4 6 7 _ (by decide)).trans v100_7
  have v104_17 : s104.reg 17 = addr i := (putOther s100 4 6 17 _ (by decide)).trans v100_17
  have v104_11 : s104.reg 11 = addr a.node := (putOther s100 4 6 11 _ (by decide)).trans v100_11
  have v104_12 : s104.reg 12 = addr a.slot := (putOther s100 4 6 12 _ (by decide)).trans v100_12
  have v104_29 : s104.reg 29 = addr (scaled m a) := (putOther s100 4 6 29 _ (by decide)).trans v100_29
  have v104_16 : s104.reg 16 = addr (a.store+start) := (putOther s100 4 6 16 _ (by decide)).trans v100_16
  have v104_14 : s104.reg 14 = addr a.shape.bytes := (putOther s100 4 6 14 _ (by decide)).trans v100_14
  have v104_5 : s104.reg 5 = -1#64 := (putOther s100 4 6 5 _ (by decide)).trans v100_5
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode104 _ _ H104.board) (retireXor _ _ H104.agree H104.board 7) rfl
    7 (diff m a i 24) (by decide) (by
      change cpuPut _ 7 (s104.reg 7 ^^^ s104.reg 6) = _
      rw [v104_7,v104_6];rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 7 (diff m a i 24)
  have mem108 : s108.mem = m := by simp only [s108,cpuPut_mem,cpuAdvance_mem,mem104]
  have v108_7 : s108.reg 7 = diff m a i 24 := putSelf _ _ _ _ (by decide)
  have v108_28 : s108.reg 28 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s104 4 7 28 _ (by decide)).trans v104_28
  have v108_17 : s108.reg 17 = addr i := (putOther s104 4 7 17 _ (by decide)).trans v104_17
  have v108_11 : s108.reg 11 = addr a.node := (putOther s104 4 7 11 _ (by decide)).trans v104_11
  have v108_12 : s108.reg 12 = addr a.slot := (putOther s104 4 7 12 _ (by decide)).trans v104_12
  have v108_29 : s108.reg 29 = addr (scaled m a) := (putOther s104 4 7 29 _ (by decide)).trans v104_29
  have v108_16 : s108.reg 16 = addr (a.store+start) := (putOther s104 4 7 16 _ (by decide)).trans v104_16
  have v108_14 : s108.reg 14 = addr a.shape.bytes := (putOther s104 4 7 14 _ (by decide)).trans v104_14
  have v108_5 : s108.reg 5 = -1#64 := (putOther s104 4 7 5 _ (by decide)).trans v104_5
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (alu 28 28 7 .OR)
    (by cases a.shape <;> decide) (decode108 _ _ H108.board) (retireOr _ _ H108.agree H108.board) rfl
    28 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24)) (by decide) (by
      change cpuPut _ 28 (s108.reg 28 ||| s108.reg 7) = _
      rw [v108_28,v108_7])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 28 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
  have mem112 : s112.mem = m := by simp only [s112,cpuPut_mem,cpuAdvance_mem,mem108]
  have v112_28 : s112.reg 28 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := putSelf _ _ _ _ (by decide)
  have v112_17 : s112.reg 17 = addr i := (putOther s108 4 28 17 _ (by decide)).trans v108_17
  have v112_11 : s112.reg 11 = addr a.node := (putOther s108 4 28 11 _ (by decide)).trans v108_11
  have v112_12 : s112.reg 12 = addr a.slot := (putOther s108 4 28 12 _ (by decide)).trans v108_12
  have v112_29 : s112.reg 29 = addr (scaled m a) := (putOther s108 4 28 29 _ (by decide)).trans v108_29
  have v112_16 : s112.reg 16 = addr (a.store+start) := (putOther s108 4 28 16 _ (by decide)).trans v108_16
  have v112_14 : s112.reg 14 = addr a.shape.bytes := (putOther s108 4 28 14 _ (by decide)).trans v108_14
  have v112_5 : s112.reg 5 = -1#64 := (putOther s108 4 28 5 _ (by decide)).trans v108_5

  have rest := finishRow ok ha he i live yes no H112 mem112 v112_28 v112_17 v112_11 v112_12
    v112_29 v112_16 v112_14 v112_5
  rw [scan]
  exact step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (rest)))))))))))))))))))

private theorem search (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a)
    (n : Nat) (cap : n ≤ a.size)
    (correct : lookup m a a.size = lookup m a n) : Prefix e m a n := by
  induction n with
  | zero =>
    intro u36 s36 H36 mem count _ _ _ _ _ _
    have cpu36 : cpuStep s36 (br 17 0 108 .BEQ) = {s36 with pc := pcAt e 144} := by
      change (if decide (s36.reg 17 = s36.reg 0) then {s36 with pc := s36.pc + (108#13).signExtend 64} else cpuAdvance s36 4) = _
      rw [ite_eq_left (by rw [count];rfl),H36.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u36,step36,H144⟩ := branch (s := s36) H36 (by decide) (by decide) (br 17 0 108 .BEQ)
      (by cases a.shape <;> decide) (decode36 _ _ H36.board)
      (retireBeq _ s36 H36.agree H36.board 17 0 108 (by decide) (H36.even (by decide) (by decide))) rfl _ cpu36 rfl
    let s144 := {s36 with pc := pcAt e 144}
    obtain ⟨u144,step144,H148⟩ := setReg (s := s144) H144 (by decide) (by decide) (addi 10 0 33)
      (by cases a.shape <;> decide) (decode144 _ _ H144.board) (retireAddi _ _ H144.agree H144.board _ _ _) rfl
      10 (33#64) (by decide) rfl
      (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
    let s148 := cpuPut (cpuAdvance s144 4) 10 (33#64)
    have rest := closeWide ha H148 (by
      rw [show s148.reg 10 = 33#64 from putSelf _ _ _ _ (by decide),show s148.mem = m from mem]
      exact postError he (by rw [success ok,answer,correct];rfl)) (by decide) (by decide) (by cases a.shape <;> decide) (decode148 _ _ H148.board)

    exact step36.pre (step144.pre rest)
  | succ i ih =>
    apply checkRow ok ha he i cap
    · intro yes
      rw [answer,correct,lookup,ite_eq_left ((maskEq ..).mp yes)]
      rfl
    · intro no
      exact ih (by omega) (by rw [correct,lookup,ite_eq_right (mt (maskEq ..).mpr no)])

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
  have code : Placed a.shape e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.shape 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have fit := he.room
  unfold offset start at fit
  have arg0 : s0.reg 10 = addr a.store := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.node := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.slot := h.argRegs 2 (by simp [argsList])

  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    12 a.slot 8 0 mem he.slotFit he.slotAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    28 (by decide) 0 ((BitVec.add_zero _).trans arg2)
    (by decide) (by cases a.shape <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 28 (addr (target m a))
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide)
    (shift 29 28 (BitVec.ofNat 6 (amount a.shape)) .SLLI)
    (by cases a.shape <;> decide) (decode4 _ _ H4.board) (retireSll _ _ H4.agree H4.board _ _ _) rfl
    29 (addr (scaled m a)) (by decide) (by
      change cpuPut _ 29 (s4.reg 28 <<< (BitVec.ofNat 6 (amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s4 4) 29)
      rw [show s4.reg 28 = addr (target m a) from putSelf _ _ _ _ (by decide),
        show (BitVec.ofNat 6 (amount a.shape)).toNat = amount a.shape by cases a.shape <;> rfl,amountEq]
      apply BitVec.eq_of_toNat_eq
      simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
        Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 29 (addr (scaled m a))
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide)
    (shift 28 28 (BitVec.ofNat 6 (64 - amount a.shape)) .SRLI)
    (by cases a.shape <;> decide) (decode8 _ _ H8.board) (retireSrl _ _ H8.agree H8.board _ _ _) rfl
    28 (addr (high m a)) (by decide) (by
      change cpuPut _ 28 (s8.reg 28 >>> (BitVec.ofNat 6 (64 - amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s8 4) 28)
      have eq : s8.reg 28 = addr (target m a) := by
        simp (config := {decide := true}) only [s8,s4,putSelf,putOther]
      rw [eq,show (BitVec.ofNat 6 (64 - amount a.shape)).toNat = 64 - amount a.shape by cases a.shape <;> rfl,
        amountEq,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hi,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 28 (addr (high m a))
  have flag12 : s12.reg 28 ≠ s12.reg 0 ↔ high m a ≠ 0 := by
    rw [show s12.reg 28 = addr (high m a) from putSelf _ _ _ _ (by decide),
        show s12.reg 0 = 0#64 from rfl, ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
    rfl
  have taken12 : s12.pc + (140#13).signExtend 64 = pcAt e 152 := by
    rw [H12.pc,pcAt,BitVec.add_assoc];rfl
  have cpu12 : cpuStep s12 (br 28 0 140 .BNE) = {s12 with pc := pcAt e (if high m a ≠ 0 then 152 else 16)} := by
    change (if decide (s12.reg 28 ≠ s12.reg 0) then {s12 with pc := s12.pc + (140#13).signExtend 64} else cpuAdvance s12 4) = _
    simp only [decide_eq_true_eq,flag12,taken12]
    split
    · rfl
    · exact congrArg (fun p => {s12 with pc := p}) (advanceAt (s := s12) H12.pc 4)
  obtain ⟨u12,step12,H16⟩ := branch (s := s12) H12 (by decide) (by decide) (br 28 0 140 .BNE)
    (by cases a.shape <;> decide) (decode12 _ _ H12.board)
    (retireBne _ s12 H12.agree H12.board 28 0 140 (by decide) (H12.even (by decide) (by decide))) rfl _ cpu12 rfl
  generalize pcAt e (if high m a ≠ 0 then 152 else 16) = pc12 at step12 H16
  let s16 := {s12 with pc := pc12}
  change Ready e a.shape (if high m a ≠ 0 then 152 else 16) u12 s16 at H16
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H16
    obtain ⟨u152,step152,H156⟩ := setReg (s := s16) H16 (by decide) (by decide) (addi 10 0 4)
      (by cases a.shape <;> decide) (decode152 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
      10 (4#64) (by decide) rfl
      (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let s156 := cpuPut (cpuAdvance s16 4) 10 (4#64)
    have rest := closeWide ha H156 (by
      rw [show s156.reg 10 = 4#64 from putSelf _ _ _ _ (by decide),show s156.mem = m from mem]
      exact postError he (overflow ok)) (by decide) (by decide) (by cases a.shape <;> decide) (decode156 _ _ H156.board)
    have whole := step0.pre (step4.pre (step8.pre (step12.pre (step152.pre rest))))
    obtain ⟨out,walk,ret,sys,post⟩ := whole
    exact ⟨⟨out,by rw [footprint,ite_eq_left ok];exact walk,⟨ret,sys⟩,post.1,post.2⟩⟩
  rw [ite_eq_right (fun h => h ok)] at H16
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    10 a.store a.extent 264 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    16 (by omega) 264 (by
      rw [show s16.reg 10 = addr a.store by simp (config := {decide := true}) only [s16,s12,s8,s4,regPC,putOther,arg0]];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 16 (addr (u64At m (a.store+264)))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.shape <;> decide) (decode20 _ _ H20.board) (retireAdd _ _ H20.agree H20.board _ _ _) rfl
    16 (addr (a.store + start)) (by decide) (by
      change cpuPut _ 16 (s20.reg 10 + s20.reg 16) = _
      simp (config := {decide := true}) only [s20,s16,s12,s8,s4,regPC,putSelf,putOther,arg0,he.blocks,BitVec.ofNat_add])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 16 (addr (a.store + start))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    14 (addr a.shape.bytes) (by decide) (by
      change cpuPut _ 14 (s24.reg 0 + _) = _
      rw [show s24.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.shape <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 14 (addr a.shape.bytes)
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 5 0 4095)
    (by cases a.shape <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    5 (-1#64) (by decide) (by
      change cpuPut _ 5 (s28.reg 0 + _) = _
      rw [show s28.reg 0 = 0#64 from rfl,BitVec.zero_add]
      rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (-1#64)

  obtain ⟨u32,step32,H36⟩ := read (s := s32) ha H32 (by decide) (by decide)
    10 a.store a.extent 272 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    17 (by omega) 272 (by
      rw [show s32.reg 10 = addr a.store by simp (config := {decide := true}) only [s32,s28,s24,s20,s16,s12,s8,s4,regPC,putOther,arg0]];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode32 _ _ H32.board)
  let s36 := cpuPut (cpuAdvance s32 4) 17 (addr (u64At m (a.store+272)))
  have rest := search ok ha he a.size (Nat.le_refl _) rfl H36 mem
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg1,arg2,he.count] <;> rfl)
  have whole := step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
  obtain ⟨out,walk,ret,sys,post⟩ := whole
  exact ⟨⟨out,by rw [footprint,ite_eq_right (fun h => h ok)];exact walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_checkpoint_block
