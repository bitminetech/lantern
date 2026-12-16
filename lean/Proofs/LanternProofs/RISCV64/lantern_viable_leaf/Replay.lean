import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_viable_leaf.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_viable_leaf

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ViableLeaf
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → r ≠ 17 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 248) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 248)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 248)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 28 ∨ dst = 29 ∨ dst = 17)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 h32
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 h32)

private theorem read (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 248)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 28 ∨ rd = 29 ∨ rd = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 248)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 248) (room : k+4 ≤ 248 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 248)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 1800000
private theorem finish (ha : admitted e m a) (h : Ready e p 244 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 244,quiet e 246] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 244 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode244 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 246 v b := by
    refine ⟨advanceAt (s := s) (i := 244) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5 u6
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5 u6)
  have frag : Fragment e u s v b (quiet e 244) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode246 _ _ bd))


private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ 248)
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


private theorem joinBit (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (addr (CheckpointIs.matchesRoot m a i) ||| (if target m a = 0 then 1 else 0)) &&& addr (gate m a)
      = addr (matchesRoot m a i) := by
  have b := CheckpointIs.flagBound m a i
  have hb : CheckpointIs.matchesRoot m a i = 0 ∨ CheckpointIs.matchesRoot m a i = 1 := by omega
  unfold matchesRoot combine
  rcases gateBit m a with g | g <;> rcases hb with t | t <;> rw [g,t] <;> split <;> rfl

def finishLog (e : Env) (a : Args) (i : Nat) :=
  [readLog e 160 (row a i), readLog e 164 (a.slot+8), quiet e 168,
   readLog e 172 (row a i+8),readLog e 176 (a.slot+16),quiet e 180,quiet e 184,
   readLog e 188 (row a i+16),readLog e 192 (a.slot+24),quiet e 196,quiet e 200,
   readLog e 204 (row a i+24),readLog e 208 (a.slot+32),quiet e 212,quiet e 216,
   quiet e 220,readLog e 224 a.slot,quiet e 228,quiet e 232,quiet e 236,writeLog e 240 a.out,quiet e 244,quiet e 246]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    {s160 : CPU} (H160 : Ready e a.shape 160 u s160) (mem160 : s160.mem = m) (i : Nat)
    (live : i < a.size) (ptr : s160.reg 15 = addr (row a i)) (cp : s160.reg 12 = addr a.slot) (jg : s160.reg 17 = addr (gate m a))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a u s160 (finishLog e a i) := by
  have fit := bounds he live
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
  have v164_12 : s164.reg 12 = addr a.slot := (putOther s160 4 14 12 _ (by decide)).trans cp
  obtain ⟨u164,step164,H168⟩ := read (s := s164) ha H164 (by decide) (by decide)
    12 a.slot 40 8 mem164 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    6 (by omega) 8 (by
      rw [v164_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode164 _ _ H164.board)
  let s168 := cpuPut (cpuAdvance s164 4) 6 (addr (u64At m (a.slot+8)))
  have mem168 : s168.mem = m := by simp only [s168,cpuPut_mem,cpuAdvance_mem,mem164]
  have v168_6 : s168.reg 6 = addr (u64At m (a.slot+8)) := putSelf _ _ _ _ (by decide)
  have v168_14 : s168.reg 14 = addr (u64At m (row a i+0)) := (putOther s164 4 6 14 _ (by decide)).trans v164_14
  have v168_15 : s168.reg 15 = addr (row a i) := (putOther s164 4 6 15 _ (by decide)).trans v164_15
  have v168_12 : s168.reg 12 = addr a.slot := (putOther s164 4 6 12 _ (by decide)).trans v164_12
  obtain ⟨u168,step168,H172⟩ := setReg (s := s168) H168 (by decide) (by decide) (alu 14 14 6 .XOR)
    (by cases a.shape <;> decide) (decode168 _ _ H168.board) (retireXor _ _ H168.agree H168.board 14) rfl
    14 (diff m a i 0) (by decide) (by
      change cpuPut _ 14 (s168.reg 14 ^^^ s168.reg 6) = _
      rw [v168_14,v168_6];rfl)
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s168 4) 14 (diff m a i 0)
  have mem172 : s172.mem = m := by simp only [s172,cpuPut_mem,cpuAdvance_mem,mem168]
  have v172_14 : s172.reg 14 = diff m a i 0 := putSelf _ _ _ _ (by decide)
  have v172_15 : s172.reg 15 = addr (row a i) := (putOther s168 4 14 15 _ (by decide)).trans v168_15
  have v172_12 : s172.reg 12 = addr a.slot := (putOther s168 4 14 12 _ (by decide)).trans v168_12
  obtain ⟨u172,step172,H176⟩ := read (s := s172) ha H172 (by decide) (by decide)
    15 a.store a.extent (offset a i+8) mem172 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 8 (by
      rw [v172_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode172 _ _ H172.board)
  rw [← Nat.add_assoc] at step172 H176
  let s176 := cpuPut (cpuAdvance s172 4) 7 (addr (u64At m (row a i+8)))
  have mem176 : s176.mem = m := by simp only [s176,cpuPut_mem,cpuAdvance_mem,mem172]
  have v176_7 : s176.reg 7 = addr (u64At m (row a i+8)) := putSelf _ _ _ _ (by decide)
  have v176_14 : s176.reg 14 = diff m a i 0 := (putOther s172 4 7 14 _ (by decide)).trans v172_14
  have v176_15 : s176.reg 15 = addr (row a i) := (putOther s172 4 7 15 _ (by decide)).trans v172_15
  have v176_12 : s176.reg 12 = addr a.slot := (putOther s172 4 7 12 _ (by decide)).trans v172_12
  obtain ⟨u176,step176,H180⟩ := read (s := s176) ha H176 (by decide) (by decide)
    12 a.slot 40 16 mem176 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    6 (by omega) 16 (by
      rw [v176_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode176 _ _ H176.board)
  let s180 := cpuPut (cpuAdvance s176 4) 6 (addr (u64At m (a.slot+16)))
  have mem180 : s180.mem = m := by simp only [s180,cpuPut_mem,cpuAdvance_mem,mem176]
  have v180_6 : s180.reg 6 = addr (u64At m (a.slot+16)) := putSelf _ _ _ _ (by decide)
  have v180_14 : s180.reg 14 = diff m a i 0 := (putOther s176 4 6 14 _ (by decide)).trans v176_14
  have v180_7 : s180.reg 7 = addr (u64At m (row a i+8)) := (putOther s176 4 6 7 _ (by decide)).trans v176_7
  have v180_15 : s180.reg 15 = addr (row a i) := (putOther s176 4 6 15 _ (by decide)).trans v176_15
  have v180_12 : s180.reg 12 = addr a.slot := (putOther s176 4 6 12 _ (by decide)).trans v176_12
  obtain ⟨u180,step180,H184⟩ := setReg (s := s180) H180 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode180 _ _ H180.board) (retireXor _ _ H180.agree H180.board 7) rfl
    7 (diff m a i 8) (by decide) (by
      change cpuPut _ 7 (s180.reg 7 ^^^ s180.reg 6) = _
      rw [v180_7,v180_6];rfl)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  let s184 := cpuPut (cpuAdvance s180 4) 7 (diff m a i 8)
  have mem184 : s184.mem = m := by simp only [s184,cpuPut_mem,cpuAdvance_mem,mem180]
  have v184_7 : s184.reg 7 = diff m a i 8 := putSelf _ _ _ _ (by decide)
  have v184_14 : s184.reg 14 = diff m a i 0 := (putOther s180 4 7 14 _ (by decide)).trans v180_14
  have v184_15 : s184.reg 15 = addr (row a i) := (putOther s180 4 7 15 _ (by decide)).trans v180_15
  have v184_12 : s184.reg 12 = addr a.slot := (putOther s180 4 7 12 _ (by decide)).trans v180_12
  obtain ⟨u184,step184,H188⟩ := setReg (s := s184) H184 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode184 _ _ H184.board) (retireOr _ _ H184.agree H184.board) rfl
    14 ((diff m a i 0 ||| diff m a i 8)) (by decide) (by
      change cpuPut _ 14 (s184.reg 14 ||| s184.reg 7) = _
      rw [v184_14,v184_7])
    (ev := quiet e 184) (Event.mk.injEq .. |>.mpr ⟨H184.pc,H184.sp,rfl,rfl⟩)
  let s188 := cpuPut (cpuAdvance s184 4) 14 ((diff m a i 0 ||| diff m a i 8))
  have mem188 : s188.mem = m := by simp only [s188,cpuPut_mem,cpuAdvance_mem,mem184]
  have v188_14 : s188.reg 14 = (diff m a i 0 ||| diff m a i 8) := putSelf _ _ _ _ (by decide)
  have v188_15 : s188.reg 15 = addr (row a i) := (putOther s184 4 14 15 _ (by decide)).trans v184_15
  have v188_12 : s188.reg 12 = addr a.slot := (putOther s184 4 14 12 _ (by decide)).trans v184_12
  obtain ⟨u188,step188,H192⟩ := read (s := s188) ha H188 (by decide) (by decide)
    15 a.store a.extent (offset a i+16) mem188 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 16 (by
      rw [v188_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode188 _ _ H188.board)
  rw [← Nat.add_assoc] at step188 H192
  let s192 := cpuPut (cpuAdvance s188 4) 7 (addr (u64At m (row a i+16)))
  have mem192 : s192.mem = m := by simp only [s192,cpuPut_mem,cpuAdvance_mem,mem188]
  have v192_7 : s192.reg 7 = addr (u64At m (row a i+16)) := putSelf _ _ _ _ (by decide)
  have v192_14 : s192.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s188 4 7 14 _ (by decide)).trans v188_14
  have v192_15 : s192.reg 15 = addr (row a i) := (putOther s188 4 7 15 _ (by decide)).trans v188_15
  have v192_12 : s192.reg 12 = addr a.slot := (putOther s188 4 7 12 _ (by decide)).trans v188_12
  obtain ⟨u192,step192,H196⟩ := read (s := s192) ha H192 (by decide) (by decide)
    12 a.slot 40 24 mem192 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    6 (by omega) 24 (by
      rw [v192_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode192 _ _ H192.board)
  let s196 := cpuPut (cpuAdvance s192 4) 6 (addr (u64At m (a.slot+24)))
  have mem196 : s196.mem = m := by simp only [s196,cpuPut_mem,cpuAdvance_mem,mem192]
  have v196_6 : s196.reg 6 = addr (u64At m (a.slot+24)) := putSelf _ _ _ _ (by decide)
  have v196_14 : s196.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s192 4 6 14 _ (by decide)).trans v192_14
  have v196_7 : s196.reg 7 = addr (u64At m (row a i+16)) := (putOther s192 4 6 7 _ (by decide)).trans v192_7
  have v196_15 : s196.reg 15 = addr (row a i) := (putOther s192 4 6 15 _ (by decide)).trans v192_15
  have v196_12 : s196.reg 12 = addr a.slot := (putOther s192 4 6 12 _ (by decide)).trans v192_12
  obtain ⟨u196,step196,H200⟩ := setReg (s := s196) H196 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode196 _ _ H196.board) (retireXor _ _ H196.agree H196.board 7) rfl
    7 (diff m a i 16) (by decide) (by
      change cpuPut _ 7 (s196.reg 7 ^^^ s196.reg 6) = _
      rw [v196_7,v196_6];rfl)
    (ev := quiet e 196) (Event.mk.injEq .. |>.mpr ⟨H196.pc,H196.sp,rfl,rfl⟩)
  let s200 := cpuPut (cpuAdvance s196 4) 7 (diff m a i 16)
  have mem200 : s200.mem = m := by simp only [s200,cpuPut_mem,cpuAdvance_mem,mem196]
  have v200_7 : s200.reg 7 = diff m a i 16 := putSelf _ _ _ _ (by decide)
  have v200_14 : s200.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s196 4 7 14 _ (by decide)).trans v196_14
  have v200_15 : s200.reg 15 = addr (row a i) := (putOther s196 4 7 15 _ (by decide)).trans v196_15
  have v200_12 : s200.reg 12 = addr a.slot := (putOther s196 4 7 12 _ (by decide)).trans v196_12
  obtain ⟨u200,step200,H204⟩ := setReg (s := s200) H200 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode200 _ _ H200.board) (retireOr _ _ H200.agree H200.board) rfl
    14 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16)) (by decide) (by
      change cpuPut _ 14 (s200.reg 14 ||| s200.reg 7) = _
      rw [v200_14,v200_7])
    (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
  let s204 := cpuPut (cpuAdvance s200 4) 14 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
  have mem204 : s204.mem = m := by simp only [s204,cpuPut_mem,cpuAdvance_mem,mem200]
  have v204_14 : s204.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := putSelf _ _ _ _ (by decide)
  have v204_15 : s204.reg 15 = addr (row a i) := (putOther s200 4 14 15 _ (by decide)).trans v200_15
  have v204_12 : s204.reg 12 = addr a.slot := (putOther s200 4 14 12 _ (by decide)).trans v200_12
  obtain ⟨u204,step204,H208⟩ := read (s := s204) ha H204 (by decide) (by decide)
    15 a.store a.extent (offset a i+24) mem204 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 24 (by
      rw [v204_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode204 _ _ H204.board)
  rw [← Nat.add_assoc] at step204 H208
  let s208 := cpuPut (cpuAdvance s204 4) 7 (addr (u64At m (row a i+24)))
  have mem208 : s208.mem = m := by simp only [s208,cpuPut_mem,cpuAdvance_mem,mem204]
  have v208_7 : s208.reg 7 = addr (u64At m (row a i+24)) := putSelf _ _ _ _ (by decide)
  have v208_14 : s208.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s204 4 7 14 _ (by decide)).trans v204_14
  have v208_12 : s208.reg 12 = addr a.slot := (putOther s204 4 7 12 _ (by decide)).trans v204_12
  obtain ⟨u208,step208,H212⟩ := read (s := s208) ha H208 (by decide) (by decide)
    12 a.slot 40 32 mem208 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    6 (by omega) 32 (by
      rw [v208_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode208 _ _ H208.board)
  let s212 := cpuPut (cpuAdvance s208 4) 6 (addr (u64At m (a.slot+32)))
  have mem212 : s212.mem = m := by simp only [s212,cpuPut_mem,cpuAdvance_mem,mem208]
  have v212_6 : s212.reg 6 = addr (u64At m (a.slot+32)) := putSelf _ _ _ _ (by decide)
  have v212_14 : s212.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s208 4 6 14 _ (by decide)).trans v208_14
  have v212_7 : s212.reg 7 = addr (u64At m (row a i+24)) := (putOther s208 4 6 7 _ (by decide)).trans v208_7
  obtain ⟨u212,step212,H216⟩ := setReg (s := s212) H212 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode212 _ _ H212.board) (retireXor _ _ H212.agree H212.board 7) rfl
    7 (diff m a i 24) (by decide) (by
      change cpuPut _ 7 (s212.reg 7 ^^^ s212.reg 6) = _
      rw [v212_7,v212_6];rfl)
    (ev := quiet e 212) (Event.mk.injEq .. |>.mpr ⟨H212.pc,H212.sp,rfl,rfl⟩)
  let s216 := cpuPut (cpuAdvance s212 4) 7 (diff m a i 24)
  have mem216 : s216.mem = m := by simp only [s216,cpuPut_mem,cpuAdvance_mem,mem212]
  have v216_7 : s216.reg 7 = diff m a i 24 := putSelf _ _ _ _ (by decide)
  have v216_14 : s216.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s212 4 7 14 _ (by decide)).trans v212_14
  obtain ⟨u216,step216,H220⟩ := setReg (s := s216) H216 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode216 _ _ H216.board) (retireOr _ _ H216.agree H216.board) rfl
    14 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24)) (by decide) (by
      change cpuPut _ 14 (s216.reg 14 ||| s216.reg 7) = _
      rw [v216_14,v216_7])
    (ev := quiet e 216) (Event.mk.injEq .. |>.mpr ⟨H216.pc,H216.sp,rfl,rfl⟩)
  let s220 := cpuPut (cpuAdvance s216 4) 14 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
  have mem220 : s220.mem = m := by simp only [s220,cpuPut_mem,cpuAdvance_mem,mem216]
  have v220_14 : s220.reg 14 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := putSelf _ _ _ _ (by decide)

  have isZero : (s220.reg 14).toNat < (1#64).toNat ↔ mask m a i = 0 := by
    rw [show s220.reg 14 = mask m a i from v220_14,← BitVec.toNat_inj]
    change _ < 1 ↔ _ = 0
    omega
  obtain ⟨u220,step220,H224⟩ := setReg (s := s220) H220 (by decide) (by decide) (flagOp)
    (by cases a.shape <;> decide) (decode220 _ _ H220.board) (retireFlag _ _ H220.agree H220.board) rfl
    14 (addr (CheckpointIs.matchesRoot m a i)) (by decide) (by
      change cpuPut _ 14 (if (s220.reg 14).toNat < (1#64).toNat then 1 else 0) = _
      simp only [isZero]; exact congrArg (cpuPut (cpuAdvance s220 4) 14) (flag m a i))
    (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H220.pc,H220.sp,rfl,rfl⟩)
  let s224 := cpuPut (cpuAdvance s220 4) 14 (addr (CheckpointIs.matchesRoot m a i))
  have mem224 : s224.mem = m := by simp only [s224,cpuPut_mem,cpuAdvance_mem,mem220]
  have v224_14 : s224.reg 14 = addr (CheckpointIs.matchesRoot m a i) := putSelf _ _ _ _ (by decide)

  have j160_12 := cp
  have j164_12 : s164.reg 12 = addr a.slot := (putOther s160 4 14 12 _ (by decide)).trans j160_12
  have j168_12 : s168.reg 12 = addr a.slot := (putOther s164 4 6 12 _ (by decide)).trans j164_12
  have j172_12 : s172.reg 12 = addr a.slot := (putOther s168 4 14 12 _ (by decide)).trans j168_12
  have j176_12 : s176.reg 12 = addr a.slot := (putOther s172 4 7 12 _ (by decide)).trans j172_12
  have j180_12 : s180.reg 12 = addr a.slot := (putOther s176 4 6 12 _ (by decide)).trans j176_12
  have j184_12 : s184.reg 12 = addr a.slot := (putOther s180 4 7 12 _ (by decide)).trans j180_12
  have j188_12 : s188.reg 12 = addr a.slot := (putOther s184 4 14 12 _ (by decide)).trans j184_12
  have j192_12 : s192.reg 12 = addr a.slot := (putOther s188 4 7 12 _ (by decide)).trans j188_12
  have j196_12 : s196.reg 12 = addr a.slot := (putOther s192 4 6 12 _ (by decide)).trans j192_12
  have j200_12 : s200.reg 12 = addr a.slot := (putOther s196 4 7 12 _ (by decide)).trans j196_12
  have j204_12 : s204.reg 12 = addr a.slot := (putOther s200 4 14 12 _ (by decide)).trans j200_12
  have j208_12 : s208.reg 12 = addr a.slot := (putOther s204 4 7 12 _ (by decide)).trans j204_12
  have j212_12 : s212.reg 12 = addr a.slot := (putOther s208 4 6 12 _ (by decide)).trans j208_12
  have j216_12 : s216.reg 12 = addr a.slot := (putOther s212 4 7 12 _ (by decide)).trans j212_12
  have j220_12 : s220.reg 12 = addr a.slot := (putOther s216 4 14 12 _ (by decide)).trans j216_12
  have j224_12 : s224.reg 12 = addr a.slot := (putOther s220 4 14 12 _ (by decide)).trans j220_12
  have j160_17 := jg
  have j164_17 : s164.reg 17 = addr (gate m a) := (putOther s160 4 14 17 _ (by decide)).trans j160_17
  have j168_17 : s168.reg 17 = addr (gate m a) := (putOther s164 4 6 17 _ (by decide)).trans j164_17
  have j172_17 : s172.reg 17 = addr (gate m a) := (putOther s168 4 14 17 _ (by decide)).trans j168_17
  have j176_17 : s176.reg 17 = addr (gate m a) := (putOther s172 4 7 17 _ (by decide)).trans j172_17
  have j180_17 : s180.reg 17 = addr (gate m a) := (putOther s176 4 6 17 _ (by decide)).trans j176_17
  have j184_17 : s184.reg 17 = addr (gate m a) := (putOther s180 4 7 17 _ (by decide)).trans j180_17
  have j188_17 : s188.reg 17 = addr (gate m a) := (putOther s184 4 14 17 _ (by decide)).trans j184_17
  have j192_17 : s192.reg 17 = addr (gate m a) := (putOther s188 4 7 17 _ (by decide)).trans j188_17
  have j196_17 : s196.reg 17 = addr (gate m a) := (putOther s192 4 6 17 _ (by decide)).trans j192_17
  have j200_17 : s200.reg 17 = addr (gate m a) := (putOther s196 4 7 17 _ (by decide)).trans j196_17
  have j204_17 : s204.reg 17 = addr (gate m a) := (putOther s200 4 14 17 _ (by decide)).trans j200_17
  have j208_17 : s208.reg 17 = addr (gate m a) := (putOther s204 4 7 17 _ (by decide)).trans j204_17
  have j212_17 : s212.reg 17 = addr (gate m a) := (putOther s208 4 6 17 _ (by decide)).trans j208_17
  have j216_17 : s216.reg 17 = addr (gate m a) := (putOther s212 4 7 17 _ (by decide)).trans j212_17
  have j220_17 : s220.reg 17 = addr (gate m a) := (putOther s216 4 14 17 _ (by decide)).trans j216_17
  have j224_17 : s224.reg 17 = addr (gate m a) := (putOther s220 4 14 17 _ (by decide)).trans j220_17
  obtain ⟨u224,step224,H228⟩ := read (s := s224) ha H224 (by decide) (by decide)
    12 a.slot 40 0 mem224 he.slotFit he.slotAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    6 (by decide) 0 ((BitVec.add_zero _).trans j224_12)
    (by decide) (by cases a.shape <;> decide) (decode224 _ _ H224.board)
  let s228 := cpuPut (cpuAdvance s224 4) 6 (addr (target m a))
  have z : (s228.reg 6).toNat < (1#64).toNat ↔ target m a = 0 := by
    rw [show s228.reg 6 = addr (target m a) from putSelf _ _ _ _ (by decide),
      wordNat (show target m a < 2^64 from SeenSize.u64At_lt ..)]
    change _ < 1 ↔ _
    omega
  obtain ⟨u228,step228,H232⟩ := setReg (s := s228) H228 (by decide) (by decide) (genesisOp)
    (by cases a.shape <;> decide) (decode228 _ _ H228.board) (retireGenesis _ _ H228.agree H228.board ) rfl
    6 (if target m a = 0 then 1 else 0) (by decide) (by change cpuPut _ 6 (if (s228.reg 6).toNat < (1#64).toNat then 1 else 0) = _;simp only [z])
    (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨H228.pc,H228.sp,rfl,rfl⟩)
  let s232 := cpuPut (cpuAdvance s228 4) 6 (if target m a = 0 then 1 else 0)
  obtain ⟨u232,step232,H236⟩ := setReg (s := s232) H232 (by decide) (by decide) (alu 14 14 6 .OR)
    (by cases a.shape <;> decide) (decode232 _ _ H232.board) (retireEither _ _ H232.agree H232.board ) rfl
    14 (addr (CheckpointIs.matchesRoot m a i) ||| (if target m a = 0 then 1 else 0)) (by decide) (by change cpuPut _ 14 (s232.reg 14 ||| s232.reg 6) = _;simp (config := {decide := true}) only [s232, s228, putOther, putSelf, regPC, v224_14] <;> rfl)
    (ev := quiet e 232) (Event.mk.injEq .. |>.mpr ⟨H232.pc,H232.sp,rfl,rfl⟩)
  let s236 := cpuPut (cpuAdvance s232 4) 14 (addr (CheckpointIs.matchesRoot m a i) ||| (if target m a = 0 then 1 else 0))
  obtain ⟨u236,step236,H240⟩ := setReg (s := s236) H236 (by decide) (by decide) (alu 14 14 17 .AND)
    (by cases a.shape <;> decide) (decode236 _ _ H236.board) (retireBoth _ _ H236.agree H236.board ) rfl
    14 (addr (matchesRoot m a i)) (by decide) (by change cpuPut _ 14 (s236.reg 14 &&& s236.reg 17) = _;simp (config := {decide := true}) only [s236, s232, s228, putOther, putSelf, regPC, j224_17, joinBit] <;> rfl)
    (ev := quiet e 236) (Event.mk.injEq .. |>.mpr ⟨H236.pc,H236.sp,rfl,rfl⟩)
  let s240 := cpuPut (cpuAdvance s236 4) 14 (addr (matchesRoot m a i))
  have mem240 : s240.mem = m := by simp only [s240,s236,s232,s228,cpuPut_mem,cpuAdvance_mem,mem224]
  have v240_14 : s240.reg 14 = addr (matchesRoot m a i) := putSelf _ _ _ _ (by decide)
  have out : s240.reg 13 = addr a.out :=
    (H240.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨v,st240,B,w⟩ := write ha H240 (by decide) (by decide) 14 13 0 a.out (matchesRoot m a i)
    ((BitVec.add_zero _).trans out) v240_14 he.outFits he.outAligned ha.2.2.2.2.2.1
    (by have := flagBound m a i;omega) (fun _ h => h)
    (by cases a.shape <;> decide) (decode240 _ _ H240.board)
  have transport {p n f} (w : Write s240.mem p n f) : Write m p n f := mem240 ▸ w
  have done := st240.pre (finish ha B (postHit he hit (transport w)))
  exact step160.pre (step164.pre (step168.pre (step172.pre (step176.pre (step180.pre (step184.pre (step188.pre (step192.pre (step196.pre (step200.pre (step204.pre (step208.pre (step212.pre (step216.pre (step220.pre (step224.pre (step228.pre (step232.pre (step236.pre (done))))))))))))))))))))
def missLog (e : Env) := [quiet e 144, quiet e 148]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 136 (row a i+80) :: quiet e 140 :: (if parent m a i = missing then missLog e else tail)


def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 120 :: quiet e 124 :: readLog e 128 (row a i+64) ::
      quiet e 132 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def tailLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 84 a.slot :: quiet e 88 :: quiet e 92 :: quiet e 96 ::
    (if high m a ≠ 0 then [quiet e 152, quiet e 156] else
     readLog e 100 (a.store+264) :: quiet e 104 :: readLog e 108 a.node ::
       quiet e 112 :: quiet e 116 :: walkLog e m a a.size (index m a))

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
    s.reg 16 = addr (a.store+start) → s.reg 14 = addr a.shape.bytes → s.reg 5 = -1#64 → s.reg 17 = addr (gate m a) →
    Runs e m a u s (walkLog e m a fuel i)

private theorem descend (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s136 : CPU} (H136 : Ready e a.shape 136 u s136) (mem : s136.mem = m) (ptr : s136.reg 15 = addr (row a i))
    (slot : s136.reg 29 = addr (scaled m a)) (base : s136.reg 16 = addr (a.store+start))
    (strideReg : s136.reg 14 = addr a.shape.bytes) (sentinel : s136.reg 5 = -1#64)
    (status : s136.reg 12 = addr a.slot) (jg : s136.reg 17 = addr (gate m a)) :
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
      (by simp (config := {decide := true}) only [s144, s140, putOther, putSelf, regPC, jg] <;> rfl)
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

private theorem inspect (ok : high m a = 0 ∧ eligible m a ≠ none) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro u120 s120 H120 mem idx status slot base strideReg sentinel jg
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
    rw [val,sl,height,readNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok.1)]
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
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, ptr]) (by simp (config := {decide := true}) only [s136, s132, s128, s124, putSelf, putOther, regPC, status]) (by simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, jg] <;> rfl) (by rw [success ok,correct])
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
      (by simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, jg] <;> rfl)
  rw [row,Nat.add_assoc]
  exact step120.pre (step124.pre (step128.pre (step132.pre (rest))))

private theorem loop (ok : high m a = 0 ∧ eligible m a ≠ none) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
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


private theorem enter (ha : admitted e m a) (he : Entry m a) (good : eligible m a ≠ none)
    {s84 : CPU} (H84 : Ready e a.shape 84 u s84) (mem : s84.mem = m)
    (arg0 : s84.reg 10 = addr a.store) (arg1 : s84.reg 11 = addr a.node)
    (arg2 : s84.reg 12 = addr a.slot) (jg : s84.reg 17 = addr (gate m a)) :
    Runs e m a u s84 (tailLog e m a) := by
  have fit := bounds he he.current
  unfold offset start at fit

  obtain ⟨u84,step84,H88⟩ := read (s := s84) ha H84 (by decide) (by decide)
    12 a.slot 40 0 mem he.slotFit he.slotAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
    28 (by decide) 0 ((BitVec.add_zero _).trans arg2)
    (by decide) (by cases a.shape <;> decide) (decode84 _ _ H84.board)
  let s88 := cpuPut (cpuAdvance s84 4) 28 (addr (target m a))
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide)
    (shift 29 28 (BitVec.ofNat 6 (amount a.shape)) .SLLI)
    (by cases a.shape <;> decide) (decode88 _ _ H88.board) (retireSll _ _ H88.agree H88.board _ _ _) rfl
    29 (addr (scaled m a)) (by decide) (by
      change cpuPut _ 29 (s88.reg 28 <<< (BitVec.ofNat 6 (amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s88 4) 29)
      rw [show s88.reg 28 = addr (target m a) from putSelf _ _ _ _ (by decide),
        show (BitVec.ofNat 6 (amount a.shape)).toNat = amount a.shape by cases a.shape <;> rfl,amountEq]
      apply BitVec.eq_of_toNat_eq
      simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
        Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 29 (addr (scaled m a))
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide)
    (shift 28 28 (BitVec.ofNat 6 (64 - amount a.shape)) .SRLI)
    (by cases a.shape <;> decide) (decode92 _ _ H92.board) (retireSrl _ _ H92.agree H92.board _ _ _) rfl
    28 (addr (high m a)) (by decide) (by
      change cpuPut _ 28 (s92.reg 28 >>> (BitVec.ofNat 6 (64 - amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s92 4) 28)
      have eq : s92.reg 28 = addr (target m a) := by
        simp (config := {decide := true}) only [s92,s88,putSelf,putOther]
      rw [eq,show (BitVec.ofNat 6 (64 - amount a.shape)).toNat = 64 - amount a.shape by cases a.shape <;> rfl,
        amountEq,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hi,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
      rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 28 (addr (high m a))
  have flag96 : s96.reg 28 ≠ s96.reg 0 ↔ high m a ≠ 0 := by
    rw [show s96.reg 28 = addr (high m a) from putSelf _ _ _ _ (by decide),
        show s96.reg 0 = 0#64 from rfl, ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
    rfl
  have taken96 : s96.pc + (56#13).signExtend 64 = pcAt e 152 := by
    rw [H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 28 0 56 .BNE) = {s96 with pc := pcAt e (if high m a ≠ 0 then 152 else 100)} := by
    change (if decide (s96.reg 28 ≠ s96.reg 0) then {s96 with pc := s96.pc + (56#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by decide) (br 28 0 56 .BNE)
    (by cases a.shape <;> decide) (decode96 _ _ H96.board)
    (retireBne _ s96 H96.agree H96.board 28 0 56 (by decide) (H96.even (by decide) (by decide))) rfl _ cpu96 rfl
  generalize pcAt e (if high m a ≠ 0 then 152 else 100) = pc96 at step96 H100
  let s100 := {s96 with pc := pc96}
  change Ready e a.shape (if high m a ≠ 0 then 152 else 100) u96 s100 at H100
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H100
    obtain ⟨u152,step152,H156⟩ := setReg (s := s100) H100 (by decide) (by decide) (addi 10 0 4)
      (by cases a.shape <;> decide) (decode152 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
      10 (4#64) (by decide) rfl
      (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
    let s156 := cpuPut (cpuAdvance s100 4) 10 (4#64)
    have rest := closeWide ha H156 (by
      rw [show s156.reg 10 = 4#64 from putSelf _ _ _ _ (by decide),show s156.mem = m from mem]
      exact postError he (overflow ok)) (by decide) (by decide) (by cases a.shape <;> decide) (decode156 _ _ H156.board)
    have whole := step84.pre (step88.pre (step92.pre (step96.pre (step152.pre rest))))
    rw [tailLog,ite_eq_left ok];exact whole
  rw [ite_eq_right (fun h => h ok)] at H100
  obtain ⟨u100,step100,H104⟩ := read (s := s100) ha H100 (by decide) (by decide)
    10 a.store a.extent 264 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    16 (by omega) 264 (by
      rw [show s100.reg 10 = addr a.store by simp (config := {decide := true}) only [s100,s96,s92,s88,regPC,putOther,arg0]];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode100 _ _ H100.board)
  let s104 := cpuPut (cpuAdvance s100 4) 16 (addr (u64At m (a.store+264)))
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.shape <;> decide) (decode104 _ _ H104.board) (retireAdd _ _ H104.agree H104.board _ _ _) rfl
    16 (addr (a.store + start)) (by decide) (by
      change cpuPut _ 16 (s104.reg 10 + s104.reg 16) = _
      simp (config := {decide := true}) only [s104,s100,s96,s92,s88,regPC,putSelf,putOther,arg0,he.blocks,BitVec.ofNat_add])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 16 (addr (a.store + start))
  obtain ⟨u108,step108,H112⟩ := read (s := s108) ha H108 (by decide) (by decide)
    11 a.node 8 0 mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    11 (by omega) 0 (by
      simp (config := {decide := true}) only [s108, s104, s100, s96,s92,s88,putSelf, putOther, regPC, arg1]
      exact BitVec.add_zero _)
    (by decide) (by cases a.shape <;> decide) (decode108 _ _ H108.board)
  let s112 := cpuPut (cpuAdvance s108 4) 11 (addr (u64At m (a.node+0)))
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    14 (addr a.shape.bytes) (by decide) (by
      change cpuPut _ 14 (s112.reg 0 + _) = _
      rw [show s112.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.shape <;> rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 14 (addr a.shape.bytes)
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (addi 5 0 4095)
    (by cases a.shape <;> decide) (decode116 _ _ H116.board) (retireAddi _ _ H116.agree H116.board _ _ _) rfl
    5 (-1#64) (by decide) (by
      change cpuPut _ 5 (s116.reg 0 + _) = _
      rw [show s116.reg 0 = 0#64 from rfl,BitVec.zero_add]
      rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 5 (-1#64)
  have rest := loop ⟨ok,good⟩ ha he a.size _ he.current he.current rfl H120 mem
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120,s116,s112,s108,s104,s100,s96,s92,s88,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s120, s116, s112, s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, jg] <;> rfl)
  have whole := step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (step116.pre (rest)))))))))
  rw [tailLog,ite_eq_right (fun h => h ok)];exact whole
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



def finishCheck (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 80 :: tailLog e m a

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 48 :: readLog e 52 (a.store+24) :: quiet e 56 ::
    (if justified m a = 0 then finishCheck e m a else
    quiet e 60 ::
    (if source m a = justified m a then finishCheck e m a else
      quiet e 64 :: quiet e 68 ::
      (if ¬ source m a + 2 < 2^64 then [quiet e 152,quiet e 156] else
        quiet e 72 ::
        (if now m a ≤ source m a + 2 then finishCheck e m a else quiet e 76 :: finishCheck e m a))))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.epoch :: readLog e 4 a.node :: readLog e 8 (a.store+264) ::
  quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: readLog e 28 (row a (index m a)+64) ::
  quiet e 32 :: readLog e 36 (row a (index m a)+88) :: quiet e 40 ::
  (if now m a ≤ blockEpoch m a then checkLog e m a
   else readLog e 44 (row a (index m a)+128) :: checkLog e m a)

private theorem passed (ha : admitted e m a) (he : Entry m a)
    {s80 : CPU} (H80 : Ready e a.shape 80 u s80) (mem : s80.mem = m)
    (base : s80.reg 10 = addr a.store) (node : s80.reg 11 = addr a.node)
    (v : Nat) (val : s80.reg 17 = addr v) (eq : eligible m a = some v) :
    Runs e m a u s80 (finishCheck e m a) := by
  obtain ⟨u80,step80,H84⟩ := setReg (s := s80) H80 (by decide) (by decide) (addi 12 10 64)
    (by cases a.shape <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    12 (addr a.slot) (by decide) (by change cpuPut _ 12 (s80.reg 10 + addr 64) = _;rw [base,he.finalized,← BitVec.ofNat_add])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 12 (addr a.slot)
  exact step80.pre (enter ha he (by rw [eq];simp) H84 mem
    ((putOther _ _ _ _ _ (by decide)).trans base)
    ((putOther _ _ _ _ _ (by decide)).trans node) (putSelf _ _ _ _ (by decide))
    (by simp (config := {decide := true}) only [s84,putOther,val,gate,eq] <;> rfl))

private theorem wrap (x : Nat) (lt : x < 2^64) :
    (addr (x+2)).toNat < (addr x).toNat ↔ ¬ x + 2 < 2^64 := by
  rw [wordNat lt,BitVec.toNat_ofNat]
  omega

private theorem checkVote (ha : admitted e m a) (he : Entry m a)
    {s48 : CPU} (H48 : Ready e a.shape 48 u s48) (mem : s48.mem = m)
    (base : s48.reg 10 = addr a.store) (node : s48.reg 11 = addr a.node)
    (vote : s48.reg 7 = addr (source m a)) (cur : s48.reg 28 = addr (now m a)) :
    Runs e m a u s48 (checkLog e m a) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have lt := sourceLt m a
  have jl : justified m a < 2^64 := SeenSize.u64At_lt ..
  have cl : now m a < 2^64 := SeenSize.u64At_lt ..
  unfold checkLog
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (addi 17 0 1)
    (by cases a.shape <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    17 (addr 1) (by decide) (rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 17 (addr 1)
  obtain ⟨u52,step52,H56⟩ := read (s := s52) ha H52 (by decide) (by decide)
    10 a.store a.extent 24 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 24 (by change s52.reg 10 + addr 24 = _;simp (config := {decide := true}) only [s52, putOther, putSelf, regPC, base, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.shape <;> decide) (decode52 _ _ H52.board)
  let s56 := cpuPut (cpuAdvance s52 4) 6 (addr (justified m a))
  have flag56 : s56.reg 6 = s56.reg 0 ↔ justified m a = 0 := by
    rw [show s56.reg 0 = 0#64 from rfl,show s56.reg 6 = addr (justified m a) from putSelf _ _ _ _ (by decide),← BitVec.toNat_inj,wordNat jl];rfl
  have taken56 : s56.pc + (24#13).signExtend 64 = pcAt e 80 := by
    rw [show s56.pc = pcAt e 56 from H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 6 0 24 .BEQ) = {s56 with pc := pcAt e (if justified m a = 0 then 80 else 60)} := by
    change (if decide (s56.reg 6 = s56.reg 0) then {s56 with pc := s56.pc + (24#13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,flag56,taken56]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u56,step56,H60⟩ := branch (s := s56) H56 (by decide) (by decide) (br 6 0 24 .BEQ)
    (by cases a.shape <;> decide) (decode56 _ _ H56.board)
    (retireBeq _ s56 H56.agree H56.board 6 0 24 (by decide) (H56.even (by decide) (by decide))) rfl _ cpu56 rfl
  generalize pcAt e (if justified m a = 0 then 80 else 60) = pc56 at step56 H60
  let s60 := {s56 with pc := pc56}
  change Ready e a.shape (if justified m a = 0 then 80 else 60) u56 s60 at H60
  by_cases h56 : justified m a = 0
  case pos =>
    rw [ite_eq_left h56] at H60 ⊢
    have rest := passed ha he H60 mem
      (by simp (config := {decide := true}) only [s60, s56, s52, putOther, putSelf, regPC, base] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, putOther, putSelf, regPC, node] <;> rfl)
      1 (by simp (config := {decide := true}) only [s60, s56, s52, putOther, putSelf, regPC] <;> rfl) (by rw [eligible,check,ite_eq_left h56])
    exact step48.pre (step52.pre (step56.pre (rest)))
  rw [ite_eq_right h56] at H60 ⊢
  have flag60 : s60.reg 7 = s60.reg 6 ↔ source m a = justified m a := by
    simp (config := {decide := true}) only [s60, s56, s52, putOther, putSelf, regPC, vote, ← BitVec.toNat_inj, wordNat jl, wordNat lt] <;> rfl
  have taken60 : s60.pc + (20#13).signExtend 64 = pcAt e 80 := by
    rw [H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu60 : cpuStep s60 (br 7 6 20 .BEQ) = {s60 with pc := pcAt e (if source m a = justified m a then 80 else 64)} := by
    change (if decide (s60.reg 7 = s60.reg 6) then {s60 with pc := s60.pc + (20#13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,flag60,taken60]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 7 6 20 .BEQ)
    (by cases a.shape <;> decide) (decode60 _ _ H60.board)
    (retireBeq _ s60 H60.agree H60.board 7 6 20 (by decide) (H60.even (by decide) (by decide))) rfl _ cpu60 rfl
  generalize pcAt e (if source m a = justified m a then 80 else 64) = pc60 at step60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e a.shape (if source m a = justified m a then 80 else 64) u60 s64 at H64
  by_cases h60 : source m a = justified m a
  case pos =>
    rw [ite_eq_left h60] at H64 ⊢
    have rest := passed ha he H64 mem
      (by simp (config := {decide := true}) only [s64, s60, s56, s52, putOther, putSelf, regPC, base] <;> rfl) (by simp (config := {decide := true}) only [s64, s60, s56, s52, putOther, putSelf, regPC, node] <;> rfl)
      1 (by simp (config := {decide := true}) only [s64, s60, s56, s52, putOther, putSelf, regPC] <;> rfl) (by rw [eligible,check,ite_eq_right h56,ite_eq_left h60])
    exact step48.pre (step52.pre (step56.pre (step60.pre (rest))))
  rw [ite_eq_right h60] at H64 ⊢
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (addi 6 7 2)
    (by cases a.shape <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    6 (addr (source m a+2)) (by decide) (by change cpuPut _ 6 (s64.reg 7 + addr 2) = _;simp (config := {decide := true}) only [s64, s60, s56, s52, putOther, putSelf, regPC, vote, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 6 (addr (source m a+2))
  have flag68 : (s68.reg 6).toNat < (s68.reg 7).toNat ↔ ¬ source m a + 2 < 2^64 := by
    simp (config := {decide := true}) only [s68, s64, s60, s56, s52, putOther, putSelf, regPC, vote, wrap _ lt] <;> rfl
  have taken68 : s68.pc + (84#13).signExtend 64 = pcAt e 152 := by
    rw [H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 6 7 84 .BLTU) = {s68 with pc := pcAt e (if ¬ source m a + 2 < 2^64 then 152 else 72)} := by
    change (if decide ((s68.reg 6).toNat < (s68.reg 7).toNat) then {s68 with pc := s68.pc + (84#13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,flag68,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 6 7 84 .BLTU)
    (by cases a.shape <;> decide) (decode68 _ _ H68.board)
    (retireBltu _ s68 H68.agree H68.board 6 7 (84#13) (by apply access0_of_mod2;rw [taken68,pcAt,pcNat H68.code (by decide)];have := H68.code.aligned;omega)) rfl _ cpu68 rfl
  generalize pcAt e (if ¬ source m a + 2 < 2^64 then 152 else 72) = pc68 at step68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e a.shape (if ¬ source m a + 2 < 2^64 then 152 else 72) u68 s72 at H72
  by_cases h68 : ¬ source m a + 2 < 2^64
  case pos =>
    rw [ite_eq_left h68] at H72 ⊢
    obtain ⟨u152,step152,H156⟩ := setReg (s := s72) H72 (by decide) (by decide) (addi 10 0 4)
      (by cases a.shape <;> decide) (decode152 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
      10 (4#64) (by decide) rfl
      (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
    let s156 := cpuPut (cpuAdvance s72 4) 10 (4#64)
    have rest := closeWide ha H156 (by
      rw [show s156.reg 10 = 4#64 from putSelf _ _ _ _ (by decide),show s156.mem = m from mem]
      exact postError he (early (by rw [eligible,check,ite_eq_right h56,ite_eq_right h60,ite_eq_right h68])))
      (by decide) (by decide) (by cases a.shape <;> decide) (decode156 _ _ H156.board)
    exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step152.pre rest))))))
  rw [ite_eq_right h68] at H72 ⊢
  have fits := Classical.byContradiction h68
  have flag72 : (s72.reg 28).toNat ≤ (s72.reg 6).toNat ↔ now m a ≤ source m a + 2 := by
    simp (config := {decide := true}) only [s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC, cur, wordNat cl, wordNat fits] <;> rfl
  have taken72 : s72.pc + (8#13).signExtend 64 = pcAt e 80 := by
    rw [H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu72 : cpuStep s72 (br 6 28 8 .BGEU) = {s72 with pc := pcAt e (if now m a ≤ source m a + 2 then 80 else 76)} := by
    change (if decide ((s72.reg 28).toNat ≤ (s72.reg 6).toNat) then {s72 with pc := s72.pc + (8#13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,flag72,taken72]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u72,step72,H76⟩ := branch (s := s72) H72 (by decide) (by decide) (br 6 28 8 .BGEU)
    (by cases a.shape <;> decide) (decode72 _ _ H72.board)
    (retireBgeu _ s72 H72.agree H72.board 6 28 8 (by decide) (H72.even (by decide) (by decide))) rfl _ cpu72 rfl
  generalize pcAt e (if now m a ≤ source m a + 2 then 80 else 76) = pc72 at step72 H76
  let s76 := {s72 with pc := pc72}
  change Ready e a.shape (if now m a ≤ source m a + 2 then 80 else 76) u72 s76 at H76
  by_cases h72 : now m a ≤ source m a + 2
  case pos =>
    rw [ite_eq_left h72] at H76 ⊢
    have rest := passed ha he H76 mem
      (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC, base] <;> rfl) (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC, node] <;> rfl)
      1 (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC] <;> rfl) (by rw [eligible,check,ite_eq_right h56,ite_eq_right h60,ite_eq_left fits,ite_eq_left h72])
    exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (rest)))))))
  rw [ite_eq_right h72] at H76 ⊢
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (addi 17 0 0)
    (by cases a.shape <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    17 (addr 0) (by decide) (rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 17 (addr 0)
  have rest := passed ha he H80 mem
    (by simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC, base] <;> rfl) (by simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, s56, s52, putOther, putSelf, regPC, node] <;> rfl) 0
    (putSelf _ _ _ _ (by decide))
    (by rw [eligible,check,ite_eq_right h56,ite_eq_right h60,ite_eq_left fits,ite_eq_right h72])
  exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (rest))))))))

private theorem chooseSource (ha : admitted e m a) (he : Entry m a)
    {s40 : CPU} (H40 : Ready e a.shape 40 u s40) (mem : s40.mem = m)
    (arg0 : s40.reg 10 = addr a.store) (arg1 : s40.reg 11 = addr a.node)
    (curReg : s40.reg 28 = addr (now m a)) (blockReg : s40.reg 6 = addr (blockEpoch m a))
    (realReg : s40.reg 7 = addr (realized m a)) (ptr : s40.reg 15 = addr (row a (index m a))) :
    Runs e m a u s40 (quiet e 40 ::
      (if now m a ≤ blockEpoch m a then checkLog e m a else
        readLog e 44 (row a (index m a)+128) :: checkLog e m a)) := by
  have room := bounds he he.current
  have cl : now m a < 2^64 := SeenSize.u64At_lt ..
  have flag40 : (s40.reg 28).toNat ≤ (s40.reg 6).toNat ↔ now m a ≤ blockEpoch m a := by
    rw [curReg,blockReg,wordNat cl,wordNat (blockLt m a)]
  have taken40 : s40.pc + (8#13).signExtend 64 = pcAt e 48 := by
    rw [show s40.pc = pcAt e 40 from H40.pc,pcAt,BitVec.add_assoc];rfl
  have cpu40 : cpuStep s40 (br 6 28 8 .BGEU) = {s40 with pc := pcAt e (if now m a ≤ blockEpoch m a then 48 else 44)} := by
    change (if decide ((s40.reg 28).toNat ≤ (s40.reg 6).toNat) then {s40 with pc := s40.pc + (8#13).signExtend 64} else cpuAdvance s40 4) = _
    simp only [decide_eq_true_eq,flag40,taken40]
    split
    · rfl
    · exact congrArg (fun p => {s40 with pc := p}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u40,step40,H44⟩ := branch (s := s40) H40 (by decide) (by decide) (br 6 28 8 .BGEU)
    (by cases a.shape <;> decide) (decode40 _ _ H40.board)
    (retireBgeu _ s40 H40.agree H40.board 6 28 8 (by decide) (H40.even (by decide) (by decide))) rfl _ cpu40 rfl
  generalize pcAt e (if now m a ≤ blockEpoch m a then 48 else 44) = pc40 at step40 H44
  let s44 := {s40 with pc := pc40}
  change Ready e a.shape (if now m a ≤ blockEpoch m a then 48 else 44) u40 s44 at H44
  by_cases cur : now m a ≤ blockEpoch m a
  case pos =>
    rw [ite_eq_left cur] at H44
    have rest := checkVote ha he H44 mem
      (by simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, arg0] <;> rfl) (by simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, arg1] <;> rfl)
      (by rw [source,ite_eq_right (Nat.not_lt.mpr cur)];simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, realReg] <;> rfl) (by simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, curReg] <;> rfl)
    rw [ite_eq_left cur];exact step40.pre (rest)

  rw [ite_eq_right cur] at H44
  obtain ⟨u44,step44,H48⟩ := read (s := s44) ha H44 (by decide) (by decide)
    15 a.store a.extent (offset a (index m a)+128) mem he.storeFit
    (by have := he.storeAligned;have := aligned a (index m a);omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 128 (by change s44.reg 15 + addr 128 = _;simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add, row, Nat.add_assoc] <;> rfl)
    (by decide) (by cases a.shape <;> decide) (decode44 _ _ H44.board)
  let s48 := cpuPut (cpuAdvance s44 4) 7 (addr (pulled m a))
  rw [← Nat.add_assoc] at step44 H48
  have rest := checkVote ha he H48 mem
    (by simp (config := {decide := true}) only [s48, s44, putOther, putSelf, regPC, arg0] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, putOther, putSelf, regPC, arg1] <;> rfl)
    (by rw [source,ite_eq_left (Nat.lt_of_not_ge cur)];simp (config := {decide := true}) only [s48, s44, putOther, putSelf, regPC, realReg] <;> rfl) (by simp (config := {decide := true}) only [s48, s44, putOther, putSelf, regPC, curReg] <;> rfl)
  rw [ite_eq_right cur];exact step40.pre (step44.pre (rest))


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

  have H0 : Ready e a.shape 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have fit := bounds he he.current
  unfold offset start at fit
  have arg0 : s0.reg 10 = addr a.store := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.node := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.epoch := h.argRegs 2 (by simp [argsList])
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    12 a.epoch 8 0 mem he.epochFit he.epochAligned ha.2.2.2.2.2.2 (fun _ h => Or.inr (Or.inr (Or.inr (h))))
    28 (by omega) 0 (by exact (BitVec.add_zero _).trans arg2)
    (by decide) (by cases a.shape <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 28 (addr (now m a))
  obtain ⟨u4,step4,H8⟩ := read (s := s4) ha H4 (by decide) (by decide)
    11 a.node 8 0 mem he.nodeFit he.nodeAligned ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    5 (by omega) 0 (by exact (BitVec.add_zero _).trans ((putOther _ _ _ _ _ (by decide)).trans arg1))
    (by decide) (by cases a.shape <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (index m a))
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    10 a.store a.extent 264 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    16 (by omega) 264 (by change s8.reg 10 + addr 264 = _;simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.shape <;> decide) (decode8 _ _ H8.board)
  let s12 := cpuPut (cpuAdvance s8 4) 16 (addr (u64At m (a.store+264)))
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.shape <;> decide) (decode12 _ _ H12.board) (retireAdd _ _ H12.agree H12.board _ _ _) rfl
    16 (addr (a.store+start)) (by decide) (by change cpuPut _ 16 (s12.reg 10 + s12.reg 16) = _;simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, arg0, he.blocks, BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 16 (addr (a.store+start))
  obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    14 (addr a.shape.bytes) (by decide) (by change cpuPut _ 14 (0#64 + (BitVec.ofNat 12 a.shape.bytes).signExtend 64) = _;cases a.shape <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 14 (addr a.shape.bytes)
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (preMul)
    (by cases a.shape <;> decide) (decode20 _ _ H20.board) (retirePreMul _ _ H20.agree H20.board ) rfl
    15 (addr (index m a) * addr a.shape.bytes) (by decide) (by change cpuPut (cpuAdvance s20 4) 15 (mult_to_bits_half (l := 64) .Signed .Signed (s20.reg 5) (s20.reg 14) .Low) = _;rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact];simp (config := {decide := true}) only [s20, s16, s12, s8, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 15 (addr (index m a) * addr a.shape.bytes)
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by cases a.shape <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    15 (addr (row a (index m a))) (by decide) (by change cpuPut _ 15 (s24.reg 16 + s24.reg 15) = _;simp (config := {decide := true}) only [s24, s20, s16, putOther, putSelf, regPC, rowAddr] <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 15 (addr (row a (index m a)))
  have room := bounds he he.current
  obtain ⟨u28,step28,H32⟩ := read (s := s28) ha H28 (by decide) (by decide)
    15 a.store a.extent (offset a (index m a)+64) mem he.storeFit
    (by have := he.storeAligned;have := aligned a (index m a);omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 64 (by change s28.reg 15 + addr 64 = _;simp (config := {decide := true}) only [s28, putOther, putSelf, regPC, ← BitVec.ofNat_add, row, Nat.add_assoc] <;> rfl)
    (by decide) (by cases a.shape <;> decide) (decode28 _ _ H28.board)
  let s32 := cpuPut (cpuAdvance s28 4) 6 (addr (height m a (index m a)))
  rw [← Nat.add_assoc] at step28 H32
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (shift 6 6 (BitVec.ofNat 6 (amount a.shape)) .SRLI)
    (by cases a.shape <;> decide) (decode32 _ _ H32.board) (retireSrl _ _ H32.agree H32.board _ _ _) rfl
    6 (addr (blockEpoch m a)) (by decide) (by
      change cpuPut _ 6 (s32.reg 6 >>> (BitVec.ofNat 6 (amount a.shape)).toNat) = _
      have eq : amount a.shape = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by
        rw [amountEq];cases a.preset <;> rfl
      rw [show (BitVec.ofNat 6 (amount a.shape)).toNat = amount a.shape by cases a.shape <;> rfl,eq,
        show s32.reg 6 = addr (height m a (index m a)) from putSelf _ _ _ _ (by decide),blockShift])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 6 (addr (blockEpoch m a))
  obtain ⟨u36,step36,H40⟩ := read (s := s36) ha H36 (by decide) (by decide)
    15 a.store a.extent (offset a (index m a)+88) mem he.storeFit
    (by have := he.storeAligned;have := aligned a (index m a);omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 88 (by change s36.reg 15 + addr 88 = _;simp (config := {decide := true}) only [s36, s32, s28, putOther, putSelf, regPC, ← BitVec.ofNat_add, row, Nat.add_assoc] <;> rfl)
    (by decide) (by cases a.shape <;> decide) (decode36 _ _ H36.board)
  let s40 := cpuPut (cpuAdvance s36 4) 7 (addr (realized m a))
  rw [← Nat.add_assoc] at step36 H40
  have rest := chooseSource ha he H40 mem
    (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [s40, s36, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [s40, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [s40, s36, s32, s28, putOther, putSelf, regPC, arg0, arg1] <;> rfl)
  obtain ⟨out,walk,ret,sys,post⟩ := step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (rest))))))))))
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_viable_leaf
