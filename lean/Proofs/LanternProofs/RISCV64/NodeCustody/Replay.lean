import LanternProofs.RISCV64.NodeCustody.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeCustody

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeCustody
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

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


private structure Ready (e : Env) (p : Preset) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Preset}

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 182) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 182)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 182)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst = 28 ∨ dst = 29 ∨ dst = 30 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h28 h29 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h28 h29 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 182)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 182)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.preset (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed a.preset e.canRead e.base post := by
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 182) (room : k+4 ≤ 184 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 182)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 210000
private theorem finish160 (ha : admitted e m a) (h : Ready e p 160 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 160,quiet e 162] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 160 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode160 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 162 v b := by
    refine ⟨advanceAt (s := s) (i := 160) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 160) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode162 _ _ bd))


private theorem finish168 (ha : admitted e m a) (h : Ready e p 168 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 168,quiet e 170] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 168 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode168 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 170 v b := by
    refine ⟨advanceAt (s := s) (i := 168) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 168) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode170 _ _ bd))


private theorem finish172 (ha : admitted e m a) (h : Ready e p 172 u s) (ok : Post m a 4 s.mem) :
    Runs e m a u s [quiet e 172,quiet e 174] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 4 (by decide)
  have step := step16 h.agree h.board h.code 172 (by decide) (by decide) h.pc (by decide)
    (cStatus 4) (by cases p <;> decide) (decode172 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 4
  have eq : cpuStep s (cStatus 4) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 4)) at ag
  rw [eq] at ag
  have B : Ready e p 174 v b := by
    refine ⟨advanceAt (s := s) (i := 172) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 4 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 172) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode174 _ _ bd))



def overflowLog (e : Env) := [quiet e 172,quiet e 174]
def invalidLog (e : Env) := [quiet e 176,quiet e 180]
def finishLog (e : Env) (a : Args) := [writeLog e 156 a.out,quiet e 160,quiet e 162]
def emptyLog (e : Env) (a : Args) := [writeLog e 164 a.out,quiet e 168,quiet e 170]
def capLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  quiet e 148 :: (if max (b / divisor m a) (least m a) ≤ groups m a then finishLog e a
    else quiet e 152 :: finishLog e a)
def lowerLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  quiet e 140 :: (if least m a ≤ b / divisor m a then capLog e m a b
    else quiet e 144 :: capLog e m a b)
def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) (l : Bool) :=
  quiet e 116 :: (if l then readLog e 120 (a.node+1024) :: readLog e 124 (a.node+1112) :: quiet e 128 ::
      (if divisor m a = 0 then invalidLog e
    else quiet e 132 :: readLog e 136 (a.node+1104) :: lowerLog e m a b) else emptyLog e a)

def advanceLog (e : Env) (tail : List Event) := quiet e 104 :: quiet e 108 :: quiet e 112 ::
      tail

def bodyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i b : Nat)
    (next : List Event) (live : List Event) (inc : List Event) :=
  readLog e 64 (proposer a i+8) :: quiet e 68 :: (if active m a i then
    quiet e 72 :: readLog e 76 (proposer a i+0) :: quiet e 80 ::
      (if index m a i < a.size then
      quiet e 84 :: quiet e 88 :: readLog e 92 (row a (index m a i)+80) ::
      quiet e 96 :: quiet e 100 :: (if b+balance m a (index m a i) < 2^64 then inc else overflowLog e)
      else live)
    else next)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → Bool → List Event
  | _, 0, b, l => quiet e 60 :: endLog e m a b l
  | i, n+1, b, l => quiet e 60 :: bodyLog e m a i b
      (advanceLog e (walkLog e m a (i+1) n b l))
      (advanceLog e (walkLog e m a (i+1) n b true))
      (advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.epoch) :: quiet e 4 :: quiet e 8 ::
      quiet e 12 :: readLog e 16 (a.node+4248) :: readLog e 20 (a.node+4240) ::
      quiet e 24 :: quiet e 28 :: quiet e 32 ::
      quiet e 36 :: readLog e 40 (a.state+(validatorsOffset a.preset+8)) :: readLog e 44 (a.state+validatorsOffset a.preset) ::
      quiet e 48 :: quiet e 52 :: quiet e 56 ::
      walkLog e m a 0 a.count 0 false

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem commit156 (ha : admitted e m a) (he : Entry m a) (v : Nat) (bound : v < 2^64) {s156 : CPU} (H156 : Ready e a.preset 156 u s156) (mem : s156.mem = m)
    (value : s156.reg 16 = addr v)
    (correct : Answer.ok v = decode (ref m a)) : Runs e m a u s156 (finishLog e a) := by
  have ptr : s156.reg 13 = addr a.out :=
    (H156.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨v',frag,B,w⟩ := write ha H156 (by decide) (by decide) 16 13 0 a.out v
    ((BitVec.add_zero _).trans ptr) value he.outFits he.outAligned
    ha.2.2.2.2.2 bound (fun _ hx => hx) (by cases a.preset <;> decide) (decode156 _ _ H156.board)
  have transport {p n f} (w : Write s156.mem p n f) : Write m p n f := mem ▸ w
  have wt := transport w
  exact frag.pre (finish160 ha B (by
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,wt.holds⟩,wt.frame⟩))

private theorem commit164 (ha : admitted e m a) (he : Entry m a) {s164 : CPU} (H164 : Ready e a.preset 164 u s164) (mem : s164.mem = m)

    (correct : Answer.ok 0 = decode (ref m a)) : Runs e m a u s164 (emptyLog e a) := by
  have ptr : s164.reg 13 = addr a.out :=
    (H164.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨v',frag,B,w⟩ := write ha H164 (by decide) (by decide) 0 13 0 a.out 0
    ((BitVec.add_zero _).trans ptr) rfl he.outFits he.outAligned
    ha.2.2.2.2.2 (by decide) (fun _ hx => hx) (by cases a.preset <;> decide) (decode164 _ _ H164.board)
  have transport {p n f} (w : Write s164.mem p n f) : Write m p n f := mem ▸ w
  have wt := transport w
  exact frag.pre (finish168 ha B (by
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,wt.holds⟩,wt.frame⟩))

private theorem invalid (ha : admitted e m a) {s176 : CPU} (H176 : Ready e a.preset 176 u s176) (mem : s176.mem = m)
    (correct : Answer.invalid = decode (ref m a)) : Runs e m a u s176 (invalidLog e) := by
  obtain ⟨u176,step176,H180⟩ := setReg (s := s176) H176 (by decide) (by decide) (addi 10 0 60)
    (by cases a.preset <;> decide) (decode176 _ _ H176.board) (retireAddi _ _ H176.agree H176.board _ _ _) rfl
    10 (60) (by decide) rfl
    (ev := quiet e 176) (Event.mk.injEq .. |>.mpr ⟨H176.pc,H176.sp,rfl,rfl⟩)
  let s180 := cpuPut (cpuAdvance s176 4) 10 (60)
  have ok : Post m a (s180.reg 10).toNat s180.mem := by
    change Post m a 60 s176.mem
    rw [mem]
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  exact step176.pre (close ha H180 ok (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode180 _ _ H180.board))

private theorem cap (ha : admitted e m a) (he : Entry m a) (b : Nat) (bound : b < 2^64)
    {s148 : CPU} (H148 : Ready e a.preset 148 u s148) (mem : s148.mem = m) (high : s148.reg 15 = addr (groups m a))
    (correct : Answer.ok (clamp m a b) = decode (ref m a))
    (value : s148.reg 16 = addr (max (b / divisor m a) (least m a))) :
    Runs e m a u s148 (capLog e m a b) := by
  have mn : (addr (max (b / divisor m a) (least m a))).toNat = max (b / divisor m a) (least m a) := by
    rw [Nat.max_def]
    split
    · exact NodeWindow.word ..
    · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) bound)
  unfold capLog
  have flag148 : (s148.reg 16).toNat ≤ (s148.reg 15).toNat ↔ max (b / divisor m a) (least m a) ≤ groups m a := by
    rw [high,value,mn,groups,NodeWindow.word]
  have taken148 : s148.pc + (8#13).signExtend 64 = pcAt e 156 := by
    rw [H148.pc,pcAt,BitVec.add_assoc];rfl
  have cpu148 : cpuStep s148 (br 15 16 8 .BGEU) = {s148 with pc := pcAt e (if max (b / divisor m a) (least m a) ≤ groups m a then 156 else 152)} := by
    change (if decide ((s148.reg 16).toNat ≤ (s148.reg 15).toNat) then {s148 with pc := s148.pc + (8#13).signExtend 64} else cpuAdvance s148 4) = _
    simp only [decide_eq_true_eq,flag148,taken148]
    split
    · rfl
    · exact congrArg (fun p => {s148 with pc := p}) (advanceAt (s := s148) H148.pc 4)
  obtain ⟨u148,step148,H152⟩ := branch (s := s148) H148 (by decide) (by decide) (br 15 16 8 .BGEU) (by cases a.preset <;> decide) (decode148 _ _ H148.board)
    (retireBgeu _ s148 H148.agree H148.board 15 16 8 (by decide) (H148.even (by decide) (by decide))) rfl
    _ cpu148 rfl
  generalize pcAt e (if max (b / divisor m a) (least m a) ≤ groups m a then 156 else 152) = pc148 at step148 H152
  let s152 := {s148 with pc := pc148}
  change Ready e a.preset (if max (b / divisor m a) (least m a) ≤ groups m a then 156 else 152) u148 s152 at H152
  by_cases cmp : max (b / divisor m a) (least m a) ≤ groups m a
  case pos =>
    rw [ite_eq_left cmp] at H152
    simp only [ite_eq_left cmp]
    exact step148.pre (commit156 ha he (clamp m a b) (clampBound m a b) H152 mem (by
      change s148.reg 16 = _
      rw [value,clamp,Nat.min_eq_left cmp]) correct)
  rw [ite_eq_right cmp] at H152
  simp only [ite_eq_right cmp]
  obtain ⟨u152,step152,H156⟩ := setReg (s := s152) H152 (by decide) (by decide) (addi 16 15 0)
    (by cases a.preset <;> decide) (decode152 _ _ H152.board) (retireAddi _ _ H152.agree H152.board _ _ _) rfl
    16 (addr (groups m a)) (by decide) (by
      change cpuPut _ 16 (s152.reg 15 + 0#64) = _
      rw [BitVec.add_zero,show s152.reg 15 = addr (groups m a) from high])
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 16 (addr (groups m a))
  exact step148.pre (step152.pre (commit156 ha he (clamp m a b) (clampBound m a b) H156 mem (by
    rw [clamp,Nat.min_eq_right (by omega)]
    exact putSelf _ _ _ _ (by decide)) correct))

private theorem lower (ha : admitted e m a) (he : Entry m a) (b : Nat) (bound : b < 2^64)
    {s140 : CPU} (H140 : Ready e a.preset 140 u s140) (mem : s140.mem = m) (high : s140.reg 15 = addr (groups m a))
    (correct : Answer.ok (clamp m a b) = decode (ref m a))
    (value : s140.reg 16 = addr (b / divisor m a)) (low : s140.reg 14 = addr (least m a)) :
    Runs e m a u s140 (lowerLog e m a b) := by
  have dn : (addr (b / divisor m a)).toNat = b / divisor m a :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) bound)
  unfold lowerLog
  have flag140 : (s140.reg 14).toNat ≤ (s140.reg 16).toNat ↔ least m a ≤ b / divisor m a := by
    rw [low,value,dn,least,NodeWindow.word]
  have taken140 : s140.pc + (8#13).signExtend 64 = pcAt e 148 := by
    rw [H140.pc,pcAt,BitVec.add_assoc];rfl
  have cpu140 : cpuStep s140 (br 16 14 8 .BGEU) = {s140 with pc := pcAt e (if least m a ≤ b / divisor m a then 148 else 144)} := by
    change (if decide ((s140.reg 14).toNat ≤ (s140.reg 16).toNat) then {s140 with pc := s140.pc + (8#13).signExtend 64} else cpuAdvance s140 4) = _
    simp only [decide_eq_true_eq,flag140,taken140]
    split
    · rfl
    · exact congrArg (fun p => {s140 with pc := p}) (advanceAt (s := s140) H140.pc 4)
  obtain ⟨u140,step140,H144⟩ := branch (s := s140) H140 (by decide) (by decide) (br 16 14 8 .BGEU) (by cases a.preset <;> decide) (decode140 _ _ H140.board)
    (retireBgeu _ s140 H140.agree H140.board 16 14 8 (by decide) (H140.even (by decide) (by decide))) rfl
    _ cpu140 rfl
  generalize pcAt e (if least m a ≤ b / divisor m a then 148 else 144) = pc140 at step140 H144
  let s144 := {s140 with pc := pc140}
  change Ready e a.preset (if least m a ≤ b / divisor m a then 148 else 144) u140 s144 at H144
  by_cases cmp : least m a ≤ b / divisor m a
  case pos =>
    rw [ite_eq_left cmp] at H144
    simp only [ite_eq_left cmp]
    exact step140.pre (cap ha he b bound H144 mem high correct (by
      rw [Nat.max_eq_left cmp];exact value))
  rw [ite_eq_right cmp] at H144
  simp only [ite_eq_right cmp]
  obtain ⟨u144,step144,H148⟩ := setReg (s := s144) H144 (by decide) (by decide) (addi 16 14 0)
    (by cases a.preset <;> decide) (decode144 _ _ H144.board) (retireAddi _ _ H144.agree H144.board _ _ _) rfl
    16 (addr (least m a)) (by decide) (by
      change cpuPut _ 16 (s144.reg 14 + 0#64) = _
      rw [BitVec.add_zero,show s144.reg 14 = addr (least m a) from low])
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 16 (addr (least m a))
  exact step140.pre (step144.pre (cap ha he b bound H148 mem (by
    exact (putOther s144 4 16 15 _ (by decide)).trans high) correct (by
    rw [Nat.max_eq_right (Nat.le_of_not_ge cmp)]
    exact putSelf _ _ _ _ (by decide))))

private theorem divideExit (ha : admitted e m a) (he : Entry m a) (b : Nat) (bound : b < 2^64)
    {s120 : CPU} (H120 : Ready e a.preset 120 u s120) (mem : s120.mem = m) (total : s120.reg 30 = addr b)
    (correct : (if divisor m a = 0 then Answer.invalid else .ok (clamp m a b)) = decode (ref m a)) :
    Runs e m a u s120 (readLog e 120 (a.node+1024) :: readLog e 124 (a.node+1112) :: quiet e 128 ::
      (if divisor m a = 0 then invalidLog e else quiet e 132 :: readLog e 136 (a.node+1104) :: lowerLog e m a b)) := by
  obtain ⟨u120,step120,H124⟩ := read (s := s120) ha H120 (by decide) (by decide)
    11 a.node a.nodeBytes (1024) mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    15 (by have := he.pRoom;have := he.pHeader;omega) 1024 (by
      have v : s120.reg 11 = addr a.node := (H120.unchanged 11 (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList]))
      rw [v,show addr (a.node+1024) = addr a.node + addr 1024 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode120 _ _ H120.board)
  let s124 := cpuPut (cpuAdvance s120 4) 15 (addr (u64At m (a.node+1024)))
  obtain ⟨u124,step124,H128⟩ := read (s := s124) ha H124 (by decide) (by decide)
    11 a.node a.nodeBytes (1112) mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    14 (by have := he.pRoom;have := he.pHeader;omega) 1112 (by
      have v : s124.reg 11 = addr a.node := (H124.unchanged 11 (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList]))
      rw [v,show addr (a.node+1112) = addr a.node + addr 1112 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode124 _ _ H124.board)
  let s128 := cpuPut (cpuAdvance s124 4) 14 (addr (u64At m (a.node+1112)))
  have divreg : s128.reg 14 = addr (divisor m a) := putSelf _ _ _ _ (by decide)
  have zero : s128.reg 0 = 0 := rfl
  have dv : (addr (divisor m a)).toNat = divisor m a := NodeWindow.word ..
  have flag128 : s128.reg 14 = s128.reg 0 ↔ divisor m a = 0 := by
    rw [divreg,zero,← BitVec.toNat_inj,dv];rfl
  have taken128 : s128.pc + (48#13).signExtend 64 = pcAt e 176 := by
    rw [H128.pc,pcAt,BitVec.add_assoc];rfl
  have cpu128 : cpuStep s128 (br 14 0 48 .BEQ) = {s128 with pc := pcAt e (if divisor m a = 0 then 176 else 132)} := by
    change (if decide (s128.reg 14 = s128.reg 0) then {s128 with pc := s128.pc + (48#13).signExtend 64} else cpuAdvance s128 4) = _
    simp only [decide_eq_true_eq,flag128,taken128]
    split
    · rfl
    · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
  obtain ⟨u128,step128,H132⟩ := branch (s := s128) H128 (by decide) (by decide) (br 14 0 48 .BEQ) (by cases a.preset <;> decide) (decode128 _ _ H128.board)
    (retireBeq _ s128 H128.agree H128.board 14 0 48 (by decide) (H128.even (by decide) (by decide))) rfl
    _ cpu128 rfl
  generalize pcAt e (if divisor m a = 0 then 176 else 132) = pc128 at step128 H132
  let s132 := {s128 with pc := pc128}
  change Ready e a.preset (if divisor m a = 0 then 176 else 132) u128 s132 at H132
  by_cases z : divisor m a = 0
  case pos =>
    rw [ite_eq_left z] at H132 correct
    simp only [ite_eq_left z]
    exact step120.pre (step124.pre (step128.pre (invalid ha H132 mem correct)))
  rw [ite_eq_right z] at H132 correct
  simp only [ite_eq_right z]
  have nz : s132.reg 14 ≠ 0#64 := fun h => z (flag128.mp h)
  have num : s132.reg 30 = addr b := by
    simp (config := {decide := true}) only [s132, s128, s124, putSelf, putOther, regPC, total]
  have bn : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  obtain ⟨u132,step132,H136⟩ := setReg (s := s132) H132 (by decide) (by decide) (divide)
    (by cases a.preset <;> decide) (decode132 _ _ H132.board) (retireDiv _ _ H132.agree H132.board nz) rfl
    16 (addr (b / divisor m a)) (by decide) (by
      change cpuPut _ 16 (addr ((s132.reg 30).toNat / (s132.reg 14).toNat)) = _
      rw [num,bn,show (s132.reg 14).toNat = divisor m a from congrArg BitVec.toNat divreg |>.trans dv])
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 16 (addr (b / divisor m a))
  obtain ⟨u136,step136,H140⟩ := read (s := s136) ha H136 (by decide) (by decide)
    11 a.node a.nodeBytes (1104) mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    14 (by have := he.pRoom;have := he.pHeader;omega) 1104 (by
      have v : s136.reg 11 = addr a.node := (H136.unchanged 11 (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList]))
      rw [v,show addr (a.node+1104) = addr a.node + addr 1104 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode136 _ _ H136.board)
  let s140 := cpuPut (cpuAdvance s136 4) 14 (addr (u64At m (a.node+1104)))
  have rest := lower ha he b bound H140 mem (by
    simp (config := {decide := true}) only [s140, s136, s132, s128, s124, putSelf, putOther, regPC, groups]) correct (by simp (config := {decide := true}) only [s140, s136, putSelf, putOther, regPC]) (by simp (config := {decide := true}) only [s140, putSelf, putOther, regPC, least])
  exact step120.pre (step124.pre (step128.pre (step132.pre (step136.pre (rest)))))


def bit (l : Bool) : Addr := if l then 1 else 0

private theorem finishScan (ha : admitted e m a) (he : Entry m a) (b : Nat) (l : Bool) (bound : b < 2^64)
    {s116 : CPU} (H116 : Ready e a.preset 116 u s116) (mem : s116.mem = m) (total : s116.reg 30 = addr b) (flag : s116.reg 31 = bit l)
    (correct : finish m a b l = decode (ref m a)) :
    Runs e m a u s116 (endLog e m a b l) := by
  have flag116 : s116.reg 31 = s116.reg 0 ↔ l = false := by
    rw [flag,show s116.reg 0 = 0 from rfl];cases l <;> decide
  have taken116 : s116.pc + (48#13).signExtend 64 = pcAt e 164 := by
    rw [H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu116 : cpuStep s116 (br 31 0 48 .BEQ) = {s116 with pc := pcAt e (if l = false then 164 else 120)} := by
    change (if decide (s116.reg 31 = s116.reg 0) then {s116 with pc := s116.pc + (48#13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,flag116,taken116]
    split
    · rfl
    · exact congrArg (fun p => {s116 with pc := p}) (advanceAt (s := s116) H116.pc 4)
  obtain ⟨u116,step116,H120⟩ := branch (s := s116) H116 (by decide) (by decide) (br 31 0 48 .BEQ) (by cases a.preset <;> decide) (decode116 _ _ H116.board)
    (retireBeq _ s116 H116.agree H116.board 31 0 48 (by decide) (H116.even (by decide) (by decide))) rfl
    _ cpu116 rfl
  generalize pcAt e (if l = false then 164 else 120) = pc116 at step116 H120
  let s120 := {s116 with pc := pc116}
  change Ready e a.preset (if l = false then 164 else 120) u116 s120 at H120
  cases l <;> simp only [endLog,finish,Bool.false_eq_true,ite_true,ite_false] at correct H120 ⊢
  · exact step116.pre (commit164 ha he H120 mem correct)
  · exact step116.pre (divideExit ha he b bound H120 mem total correct)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n b : Nat) (l : Bool) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.preset 60 u s → s.mem = m →
    s.reg 5 = addr (u64At m a.epoch) → s.reg 6 = addr (proposer a i) → s.reg 7 = addr n →
    s.reg 28 = addr (a.state+a.validators) → s.reg 29 = addr a.size →
    s.reg 30 = addr b → s.reg 31 = bit l → scan m a i n b l = decode (ref m a) →
    Runs e m a u s (walkLog e m a i n b l)

private theorem advance (i n b : Nat) (l : Bool)
    (next : Chain e m a (i+1) n b l)
    {s104 : CPU} (H104 : Ready e a.preset 104 u s104) (mem : s104.mem = m)
    (epoch : s104.reg 5 = addr (u64At m a.epoch)) (prop : s104.reg 6 = addr (proposer a i))
    (left : s104.reg 7 = addr (n+1)) (rows : s104.reg 28 = addr (a.state+a.validators))
    (size : s104.reg 29 = addr a.size) (total : s104.reg 30 = addr b) (flag : s104.reg 31 = bit l)
    (correct : scan m a (i+1) n b l = decode (ref m a)) :
    Runs e m a u s104 (advanceLog e (walkLog e m a (i+1) n b l)) := by
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (addi 6 6 136)
    (by cases a.preset <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    6 (addr (proposer a (i+1))) (by decide) (by
      change cpuPut _ 6 (s104.reg 6 + 136#64) = _
      rw [prop,show proposer a (i+1) = proposer a i + 136 by unfold proposer;omega,
        show addr (proposer a i + 136) = addr (proposer a i) + 136#64 from BitVec.ofNat_add ..])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 6 (addr (proposer a (i+1)))
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 7 7 4095)
    (by cases a.preset <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    7 (addr n) (by decide) (by
      change cpuPut _ 7 (s108.reg 7 + (-1#64)) = _
      have x : s108.reg 7 = addr (n+1) := (putOther _ _ _ _ _ (by decide)).trans left
      rw [x,show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..,BitVec.add_assoc,show 1#64 + -1#64 = 0#64 from rfl,BitVec.add_zero])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 7 (addr n)
  have flag112 : s112.reg 0 = s112.reg 0 ↔ True := by
    simp
  have taken112 : s112.pc + (8140#13).signExtend 64 = pcAt e 60 := by
    rw [H112.pc,pcAt,BitVec.add_assoc];rfl
  have cpu112 : cpuStep s112 (br 0 0 8140 .BEQ) = {s112 with pc := pcAt e (if True then 60 else 116)} := by
    change (if decide (s112.reg 0 = s112.reg 0) then {s112 with pc := s112.pc + (8140#13).signExtend 64} else cpuAdvance s112 4) = _
    simp only [decide_eq_true_eq,flag112,taken112]
    split
    · rfl
    · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) H112.pc 4)
  obtain ⟨u112,step112,H116⟩ := branch (s := s112) H112 (by decide) (by decide) (br 0 0 8140 .BEQ) (by cases a.preset <;> decide) (decode112 _ _ H112.board)
    (retireBeq _ s112 H112.agree H112.board 0 0 8140 (by decide) (H112.even (by decide) (by decide))) rfl
    _ cpu112 rfl
  generalize pcAt e (if True then 60 else 116) = pc112 at step112 H116
  let s116 := {s112 with pc := pc112}
  change Ready e a.preset (if True then 60 else 116) u112 s116 at H116
  rw [ite_true] at H116
  have rest := next H116 mem
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, size] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, putSelf, putOther, regPC, flag] <;> rfl) correct
  exact step104.pre (step108.pre (step112.pre (rest)))

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem carryTest {b v : Nat} (hb : b < 2^64) (hv : v < 2^64) :
    (addr (b+v)).toNat < (addr v).toNat ↔ ¬ b+v < 2^64 := by
  simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
  by_cases small : b+v < 2^64
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^64 ≤ b+v),
        Nat.mod_eq_of_lt (by omega : b+v-2^64 < 2^64)]
    omega

private theorem includeBalance (ha : admitted e m a) (he : Entry m a) (i n b : Nat)
    (bound : b < 2^64) (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    {s84 : CPU} (H84 : Ready e a.preset 84 u s84) (mem : s84.mem = m)
    (epoch : s84.reg 5 = addr (u64At m a.epoch)) (prop : s84.reg 6 = addr (proposer a i))
    (left : s84.reg 7 = addr (n+1)) (rows : s84.reg 28 = addr (a.state+a.validators))
    (size : s84.reg 29 = addr a.size) (total : s84.reg 30 = addr b) (flag : s84.reg 31 = bit true)
    (idx : s84.reg 14 = addr (index m a i)) (inside : index m a i < a.size)
    (correct : (if b+balance m a (index m a i) < 2^64 then scan m a (i+1) n (b+balance m a (index m a i)) true
      else Answer.overflow) = decode (ref m a)) :
    Runs e m a u s84 (quiet e 84 :: quiet e 88 :: readLog e 92 (row a (index m a i)+80) ::
      quiet e 96 :: quiet e 100 :: (if b+balance m a (index m a i) < 2^64 then advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true) else overflowLog e)) := by
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (shift 14 14 7 .SLLI)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) (retireSll _ _ H84.agree H84.board _ _ _) rfl
    14 (addr (index m a i*128)) (by decide) (by
      change cpuPut _ 14 (s84.reg 14 <<< (7 : Nat)) = _
      rw [idx,BitVec.shiftLeft_eq_mul_twoPow]
      exact congrArg (cpuPut _ _) (BitVec.ofNat_mul ..).symm)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 14 (addr (index m a i*128))
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (alu 14 28 14 .ADD)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) (retireAdd _ _ H88.agree H88.board _ _ _) rfl
    14 (addr (row a (index m a i))) (by decide) (by
      change cpuPut _ 14 (s88.reg 28 + s88.reg 14) = _
      simp (config := {decide := true}) only [s88,putSelf,putOther,rows,← BitVec.ofNat_add,row])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 14 (addr (row a (index m a i)))
  obtain ⟨u92,step92,H96⟩ := read (s := s92) ha H92 (by decide) (by decide)
    14 a.state a.stateBytes (a.validators + index m a i*128+80) mem he.stateFit
    (by have := he.stateAligned;have := he.vAlign;omega) ha.2.2.1 (fun _ h => Or.inl h)
    14 (by have := he.vRoom;have := he.vHeader;omega) 80 (by
      have rowPtr : s92.reg 14 = addr (row a (index m a i)) := putSelf _ _ _ _ (by decide)
      rw [rowPtr,show (80 : BitVec 12).signExtend 64 = addr 80 from rfl,← BitVec.ofNat_add]
      simp only [row,Nat.add_assoc])
    (by decide) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
  have location92 : a.state+(a.validators + index m a i*128+80) = row a (index m a i)+80 := by
    simp only [proposer,row,Nat.add_assoc]
  rw [location92] at step92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 14 (addr (u64At m (row a (index m a i)+80)))
  have bv : s96.reg 14 = addr (balance m a (index m a i)) := putSelf _ _ _ _ (by decide)
  have old : s96.reg 30 = addr b := by simp (config := {decide := true}) only [s96, s92, s88, putSelf, putOther, regPC, total]
  obtain ⟨u96,step96,H100⟩ := setReg (s := s96) H96 (by decide) (by decide) (alu 30 30 14 .ADD)
    (by cases a.preset <;> decide) (decode96 _ _ H96.board) (retireAdd _ _ H96.agree H96.board _ _ _) rfl
    30 (addr (b+balance m a (index m a i))) (by decide) (by
      change cpuPut _ 30 (s96.reg 30 + s96.reg 14) = _
      rw [old,bv,← BitVec.ofNat_add])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 30 (addr (b+balance m a (index m a i)))
  have flag100 : (s100.reg 30).toNat < (s100.reg 14).toNat ↔ ¬ b+balance m a (index m a i) < 2^64 := by
    simp (config := {decide := true}) only [s100,putSelf,putOther,bv]
    exact carryTest bound (SeenSize.u64At_lt ..)
  have taken100 : s100.pc + (72#13).signExtend 64 = pcAt e 172 := by
    rw [H100.pc,pcAt,BitVec.add_assoc];rfl
  have cpu100 : cpuStep s100 (br 30 14 72 .BLTU) = {s100 with pc := pcAt e (if ¬ b+balance m a (index m a i) < 2^64 then 172 else 104)} := by
    change (if decide ((s100.reg 30).toNat < (s100.reg 14).toNat) then {s100 with pc := s100.pc + (72#13).signExtend 64} else cpuAdvance s100 4) = _
    simp only [decide_eq_true_eq,flag100,taken100]
    split
    · rfl
    · exact congrArg (fun p => {s100 with pc := p}) (advanceAt (s := s100) H100.pc 4)
  obtain ⟨u100,step100,H104⟩ := branch (s := s100) H100 (by decide) (by decide) (br 30 14 72 .BLTU) (by cases a.preset <;> decide) (decode100 _ _ H100.board)
    (retireBltu _ s100 H100.agree H100.board 30 14 72 (by
      apply access0_of_mod2
      change (s100.pc + (72#13).signExtend 64).toNat % 2 = 0
      rw [taken100,pcAt,pcNat H100.code (by decide)]
      have := H100.code.aligned
      omega)) rfl
    _ cpu100 rfl
  generalize pcAt e (if ¬ b+balance m a (index m a i) < 2^64 then 172 else 104) = pc100 at step100 H104
  let s104 := {s100 with pc := pc100}
  change Ready e a.preset (if ¬ b+balance m a (index m a i) < 2^64 then 172 else 104) u100 s104 at H104
  by_cases ok : b+balance m a (index m a i) < 2^64
  case neg =>
    rw [ite_eq_left ok] at H104
    simp only [ite_eq_right ok] at correct ⊢
    have post : Post m a 4 s104.mem := by
      change Post m a 4 s84.mem
      rw [mem]
      unfold Post result
      rw [← correct]
      exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
    exact step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (finish172 ha H104 post)))))

  rw [ite_eq_right (fun h => h ok)] at H104
  simp only [ite_eq_left ok] at correct ⊢
  have rest := advance i n _ true (next _ ok true) H104 mem
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, size] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, total] <;> rfl)
      (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, regPC, flag] <;> rfl) correct
  exact step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (rest)))))

private theorem inspect (ha : admitted e m a) (he : Entry m a) (i n b : Nat) (l : Bool)
    (bound : b < 2^64) (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    {s64 : CPU} (H64 : Ready e a.preset 64 u s64) (mem : s64.mem = m)
    (epoch : s64.reg 5 = addr (u64At m a.epoch)) (prop : s64.reg 6 = addr (proposer a i))
    (left : s64.reg 7 = addr (n+1)) (rows : s64.reg 28 = addr (a.state+a.validators))
    (size : s64.reg 29 = addr a.size) (total : s64.reg 30 = addr b) (flag : s64.reg 31 = bit l)
    (lt : i < a.count) (correct : scan m a i (n+1) b l = decode (ref m a)) :
    Runs e m a u s64 (bodyLog e m a i b (advanceLog e (walkLog e m a (i+1) n (b) l)) (advanceLog e (walkLog e m a (i+1) n (b) true)) (advanceLog e (walkLog e m a (i+1) n (b+balance m a (index m a i)) true))) := by
  unfold bodyLog
  rw [more m a i n b l bound] at correct
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by decide)
    6 a.node a.nodeBytes (a.proposers + i*136+8) mem he.nodeFit
    (by have := he.nodeAligned;have := he.pAlign;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    14 (by have := he.pRoom;have := he.pHeader;omega) 8 (by
      have p : s64.reg 6 = addr (proposer a i) := by exact prop
      rw [p,show (8 : BitVec 12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add]
      simp only [proposer,Nat.add_assoc])
    (by decide) (by cases a.preset <;> decide) (decode64 _ _ H64.board)
  have location64 : a.node+(a.proposers + i*136+8) = proposer a i+8 := by
    simp only [proposer,row,Nat.add_assoc]
  rw [location64] at step64 H68
  let s68 := cpuPut (cpuAdvance s64 4) 14 (addr (u64At m (proposer a i+8)))
  have flag68 : (s68.reg 14).toNat ≤ (s68.reg 5).toNat ↔ ¬ active m a i := by
    simp (config := {decide := true}) only [s68, putSelf, putOther, regPC, epoch, NodeWindow.word, active, Nat.not_lt]
  have taken68 : s68.pc + (36#13).signExtend 64 = pcAt e 104 := by
    rw [H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 5 14 36 .BGEU) = {s68 with pc := pcAt e (if ¬ active m a i then 104 else 72)} := by
    change (if decide ((s68.reg 14).toNat ≤ (s68.reg 5).toNat) then {s68 with pc := s68.pc + (36#13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,flag68,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 5 14 36 .BGEU) (by cases a.preset <;> decide) (decode68 _ _ H68.board)
    (retireBgeu _ s68 H68.agree H68.board 5 14 36 (by decide) (H68.even (by decide) (by decide))) rfl
    _ cpu68 rfl
  generalize pcAt e (if ¬ active m a i then 104 else 72) = pc68 at step68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e a.preset (if ¬ active m a i then 104 else 72) u68 s72 at H72
  by_cases ok72 : active m a i
  case neg =>
    rw [ite_eq_left ok72] at H72
    simp only [ite_eq_right ok72] at correct ⊢
    have rest := advance i n b l (next _ bound l) H72 mem
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, epoch] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, prop] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, rows] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, size] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, total] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, putSelf, putOther, regPC, flag] <;> rfl) correct
    exact step64.pre (step68.pre (rest))

  rw [ite_eq_right (fun h => h ok72)] at H72
  simp only [ite_eq_left ok72] at correct ⊢
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (addi 31 0 1)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    31 (1) (by decide) rfl
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 31 (1)
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by decide)
    6 a.node a.nodeBytes (a.proposers + i*136+0) mem he.nodeFit
    (by have := he.nodeAligned;have := he.pAlign;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    14 (by have := he.pRoom;have := he.pHeader;omega) 0 (by
      have p : s76.reg 6 = addr (proposer a i) := by simp (config := {decide := true}) only [s76, s72, s68, putSelf, putOther, regPC, prop]
      rw [p,show (0 : BitVec 12).signExtend 64 = addr 0 from rfl,← BitVec.ofNat_add]
      simp only [proposer,Nat.add_assoc])
    (by decide) (by cases a.preset <;> decide) (decode76 _ _ H76.board)
  have location76 : a.node+(a.proposers + i*136+0) = proposer a i+0 := by
    simp only [proposer,row,Nat.add_assoc]
  rw [location76] at step76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 14 (addr (u64At m (proposer a i+0)))
  have idreg : s80.reg 14 = addr (index m a i) := putSelf _ _ _ _ (by decide)
  have sz : s80.reg 29 = addr a.size := by simp (config := {decide := true}) only [s80, s76, s72, s68, putSelf, putOther, regPC, size]
  have szn : (addr a.size).toNat = a.size := by rw [← he.vSize,NodeWindow.word]
  have flag80 : (s80.reg 29).toNat ≤ (s80.reg 14).toNat ↔ ¬ index m a i < a.size := by
    rw [sz,szn,idreg,Nat.not_lt,index,NodeWindow.word]
  have taken80 : s80.pc + (24#13).signExtend 64 = pcAt e 104 := by
    rw [H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu80 : cpuStep s80 (br 14 29 24 .BGEU) = {s80 with pc := pcAt e (if ¬ index m a i < a.size then 104 else 84)} := by
    change (if decide ((s80.reg 29).toNat ≤ (s80.reg 14).toNat) then {s80 with pc := s80.pc + (24#13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,flag80,taken80]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u80,step80,H84⟩ := branch (s := s80) H80 (by decide) (by decide) (br 14 29 24 .BGEU) (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retireBgeu _ s80 H80.agree H80.board 14 29 24 (by decide) (H80.even (by decide) (by decide))) rfl
    _ cpu80 rfl
  generalize pcAt e (if ¬ index m a i < a.size then 104 else 84) = pc80 at step80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e a.preset (if ¬ index m a i < a.size then 104 else 84) u80 s84 at H84
  by_cases ok84 : index m a i < a.size
  case neg =>
    rw [ite_eq_left ok84] at H84
    simp only [ite_eq_right ok84] at correct ⊢
    have rest := advance i n b true (next _ bound true) H84 mem
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, epoch] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, prop] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, rows] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, size] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, total] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, flag] <;> rfl) correct
    exact step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (rest)))))

  rw [ite_eq_right (fun h => h ok84)] at H84
  simp only [ite_eq_left ok84] at correct ⊢
  have rest := includeBalance ha he i n b bound next H84 mem
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, prop] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, rows] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, size] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, total] <;> rfl)
      (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, putSelf, putOther, regPC, flag] <;> rfl) idreg ok84 correct
  exact step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (rest)))))

private theorem loop (ha : admitted e m a) (he : Entry m a) (i n b : Nat) (l : Bool)
    (fit : i+n ≤ a.count) (bound : b < 2^64) : Chain e m a i n b l := by
  induction n generalizing i b l with
  | zero =>
    intro u s60 H60 mem epoch prop left rows size total flag correct
    rw [empty _ _ _ _ _ bound] at correct
    rw [walkLog]
    have flag60 : s60.reg 7 = s60.reg 0 ↔ True := by
      rw [left,show s60.reg 0 = 0 from rfl];decide
    have taken60 : s60.pc + (56#13).signExtend 64 = pcAt e 116 := by
      rw [H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu60 : cpuStep s60 (br 7 0 56 .BEQ) = {s60 with pc := pcAt e (if True then 116 else 64)} := by
      change (if decide (s60.reg 7 = s60.reg 0) then {s60 with pc := s60.pc + (56#13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,flag60,taken60]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 7 0 56 .BEQ) (by cases a.preset <;> decide) (decode60 _ _ H60.board)
      (retireBeq _ s60 H60.agree H60.board 7 0 56 (by decide) (H60.even (by decide) (by decide))) rfl
      _ cpu60 rfl
    generalize pcAt e (if True then 116 else 64) = pc60 at step60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e a.preset (if True then 116 else 64) u60 s64 at H64
    rw [ite_true] at H64
    exact step60.pre (finishScan ha he b l bound H64 mem total flag correct)
  | succ n ih =>
    intro u s60 H60 mem epoch prop left rows size total flag correct
    have small : n+1 < 2^64 := by have := countBound he;omega
    rw [walkLog]
    have flag60 : s60.reg 7 = s60.reg 0 ↔ False := by
      rw [left,show s60.reg 0 = 0 from rfl,← BitVec.toNat_inj,
        show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt small]
      change (n+1=0) ↔ False
      simp
    have taken60 : s60.pc + (56#13).signExtend 64 = pcAt e 116 := by
      rw [H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu60 : cpuStep s60 (br 7 0 56 .BEQ) = {s60 with pc := pcAt e (if False then 116 else 64)} := by
      change (if decide (s60.reg 7 = s60.reg 0) then {s60 with pc := s60.pc + (56#13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,flag60,taken60]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 7 0 56 .BEQ) (by cases a.preset <;> decide) (decode60 _ _ H60.board)
      (retireBeq _ s60 H60.agree H60.board 7 0 56 (by decide) (H60.even (by decide) (by decide))) rfl
      _ cpu60 rfl
    generalize pcAt e (if False then 116 else 64) = pc60 at step60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e a.preset (if False then 116 else 64) u60 s64 at H64
    rw [ite_false] at H64
    exact step60.pre (inspect ha he i n b l bound (fun v h l => ih (i+1) v l (by omega) h)
      H64 mem epoch prop left rows size total flag (by omega) correct)


private def page (p : Preset) : Nat := if p == .mainnet then 524288 else 4096

set_option maxHeartbeats 210000
structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

private theorem stateSetup (ha : admitted e m a) (he : Entry m a) {s28 : CPU} (H28 : Ready e a.preset 28 u s28) (mem : s28.mem = m)
    (state : s28.reg 10 = addr a.state) (epoch : s28.reg 5 = addr (u64At m a.epoch))
    (prop : s28.reg 6 = addr (proposer a 0)) (cnt : s28.reg 7 = addr a.count) :
    Runs e m a u s28 (quiet e 28 :: quiet e 32 :: quiet e 36 ::
      readLog e 40 (a.state+(validatorsOffset a.preset+8)) :: readLog e 44 (a.state+validatorsOffset a.preset) :: quiet e 48 ::
      quiet e 52 :: quiet e 56 :: walkLog e m a 0 a.count 0 false) := by
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 28 0 (shiftPart a.preset))
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    28 ((shiftPart a.preset).signExtend 64) (by decide) (by
      change cpuPut _ 28 (s28.reg 0 + _) = _
      rw [show s28.reg 0 = 0#64 from rfl,BitVec.zero_add])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 28 ((shiftPart a.preset).signExtend 64)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (shift 28 28 12 .SLLI)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireSll _ _ H32.agree H32.board _ _ _) rfl
    28 (addr (page a.preset)) (by decide) (by
      change cpuPut _ 28 (s32.reg 28 <<< (12 : Nat)) = _
      rw [show s32.reg 28 = (shiftPart a.preset).signExtend 64 from putSelf _ _ _ _ (by decide)]
      cases a.preset <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 28 (addr (page a.preset))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _) rfl
    28 (addr (a.state+page a.preset)) (by decide) (by
      change cpuPut _ 28 (s36.reg 10 + s36.reg 28) = _
      have root : s36.reg 10 = addr a.state := by simp (config := {decide := true}) only [s36, s32, putSelf, putOther, regPC, state]
      have off : s36.reg 28 = addr (page a.preset) := by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC]
      rw [root,off,← BitVec.ofNat_add])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 28 (addr (a.state+page a.preset))
  obtain ⟨u40,step40,H44⟩ := read (s := s40) ha H40 (by decide) (by decide)
    28 a.state a.stateBytes ((validatorsOffset a.preset+8)) mem he.stateFit
    (by have := he.stateAligned;cases a.preset <;> simp only [validatorsOffset,GetTotalBalance.validatorsOffset] <;> omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := he.vRoom;have := he.vHeader;omega) 304 (by
      have p : s40.reg 28 = addr (a.state+page a.preset) := by simp (config := {decide := true}) only [s40, s36, s32, putSelf, putOther, regPC]
      rw [p,show (304 : BitVec 12).signExtend 64 = addr 304 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
      cases a.preset <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode40 _ _ H40.board)
  let s44 := cpuPut (cpuAdvance s40 4) 29 (addr (u64At m (a.state+(validatorsOffset a.preset+8))))
  obtain ⟨u44,step44,H48⟩ := read (s := s44) ha H44 (by decide) (by decide)
    28 a.state a.stateBytes (validatorsOffset a.preset) mem he.stateFit
    (by have := he.stateAligned;cases a.preset <;> simp only [validatorsOffset,GetTotalBalance.validatorsOffset] <;> omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := he.vRoom;have := he.vHeader;omega) 296 (by
      have p : s44.reg 28 = addr (a.state+page a.preset) := by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC]
      rw [p,show (296 : BitVec 12).signExtend 64 = addr 296 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
      cases a.preset <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode44 _ _ H44.board)
  let s48 := cpuPut (cpuAdvance s44 4) 28 (addr (u64At m (a.state+validatorsOffset a.preset)))
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    28 (addr (a.state+a.validators)) (by decide) (by
      change cpuPut _ 28 (s48.reg 10 + s48.reg 28) = _
      have root : s48.reg 10 = addr a.state := by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putSelf, putOther, regPC, state]
      have off : s48.reg 28 = addr (a.validators) := by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, he.vOffset]
      rw [root,off,← BitVec.ofNat_add])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 28 (addr (a.state+a.validators))
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (addi 30 0 0)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    30 (0) (by decide) rfl
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 30 (0)
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 31 0 0)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    31 (0) (by decide) rfl
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 31 (0)
  have last := loop ha he 0 a.count 0 false (by omega) (by decide) H60 mem
    (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, putSelf, putOther, regPC, epoch])
    (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, putSelf, putOther, regPC, prop])
    (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, putSelf, putOther, regPC, cnt])
    (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC])
    (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, he.vSize])
    (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s60, putSelf, putOther, regPC, bit] <;> rfl)
    (ref_eq m a).symm
  exact step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (last))))))))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    12 a.epoch 8 (0) mem he.epochFit
    (by have := he.epochAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    5 (by decide) 0 (by
      have v : s0.reg 12 = addr a.epoch := (H0.unchanged 12 (by decide)).trans
        (ha.2.1.argRegs 2 (by simp [argsList]))
      rw [v,show addr (a.epoch+0) = addr a.epoch + addr 0 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  rw [Nat.add_zero] at H4 step0
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.epoch)))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 6 0 1)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    6 (1) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (1)
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (shift 6 6 12 .SLLI)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireSll _ _ H8.agree H8.board _ _ _) rfl
    6 (addr 4096) (by decide) rfl
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr 4096)
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (alu 6 11 6 .ADD)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireAdd _ _ H12.agree H12.board _ _ _) rfl
    6 (addr (a.node+4096)) (by decide) (by
      change cpuPut _ 6 (s12.reg 11 + s12.reg 6) = _
      have root : s12.reg 11 = addr a.node :=
        by simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC] <;> exact ha.2.1.argRegs 1 (by simp [argsList])
      have off : s12.reg 6 = addr (4096) := by simp (config := {decide := true}) only [s12, putSelf, putOther, regPC]
      rw [root,off,← BitVec.ofNat_add])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (a.node+4096))
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    6 a.node a.nodeBytes (4248) mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    7 (by have := he.pRoom;have := he.pHeader;omega) 152 (by
      have p : s16.reg 6 = addr (a.node+4096) := by simp (config := {decide := true}) only [s16, s12, s8, s4, putSelf, putOther, regPC]
      rw [p,show (152 : BitVec 12).signExtend 64 = addr 152 from rfl,← BitVec.ofNat_add,Nat.add_assoc])
    (by decide) (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 7 (addr (u64At m (a.node+4248)))
  obtain ⟨u20,step20,H24⟩ := read (s := s20) ha H20 (by decide) (by decide)
    6 a.node a.nodeBytes (4240) mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    6 (by have := he.pRoom;have := he.pHeader;omega) 144 (by
      have p : s20.reg 6 = addr (a.node+4096) := by simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putSelf, putOther, regPC]
      rw [p,show (144 : BitVec 12).signExtend 64 = addr 144 from rfl,← BitVec.ofNat_add,Nat.add_assoc])
    (by decide) (by cases a.preset <;> decide) (decode20 _ _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr (u64At m (a.node+4240)))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (alu 6 11 6 .ADD)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    6 (addr (a.node+a.proposers)) (by decide) (by
      change cpuPut _ 6 (s24.reg 11 + s24.reg 6) = _
      have root : s24.reg 11 = addr a.node :=
        by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC] <;> exact ha.2.1.argRegs 1 (by simp [argsList])
      have off : s24.reg 6 = addr (a.proposers) := by simp (config := {decide := true}) only [s24, putSelf, putOther, regPC, he.pOffset]
      rw [root,off,← BitVec.ofNat_add])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 6 (addr (a.node+a.proposers))
  have last := stateSetup ha he H28 mem
    (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC];exact h.argRegs 0 (by simp [argsList]))
    (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC])
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, proposer, Nat.zero_mul, Nat.add_zero])
    (by simp (config := {decide := true}) only [s28, s24, s20, putSelf, putOther, regPC, he.pCount])
  obtain ⟨out,walk,ret,sys,ok⟩ :=
    step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (last)))))))
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeCustody
