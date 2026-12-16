import LanternProofs.RISCV64.NodeServing.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeServing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeServing
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 80 ∨ off = 88) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ptr : s.reg base + imm.signExtend 64 = addr (p + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [input, immEq]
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


private structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q) ∧
    ScalarBoard f.sail ∧ StateAgrees e.canRead f.sail f.cpu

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

private theorem Ready.unchanged (h : Ready e k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 29 ∧ r ≠ 28) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 116) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 116)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 116)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 116)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 80 ∨ off = 88)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ 116) (room : k+4 ≤ 116 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,bd,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc room returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok.1,ok.2,bd,ag⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 116)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish96 (ha : admitted e m a) (h : Ready e 100 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 100,quiet e 102] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 100 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode100 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 102 v b := by
    refine ⟨advanceAt (s := s) (i := 100) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y)
  have frag : Fragment e u s v b (quiet e 100) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode102 _ bd))


private theorem commit96 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 96 u s) (mem : s.mem = m) (value : s.reg 5 = addr (ref m a))
    (hv : ref m a < 2^64) :
    Runs e m a u s [writeLog e 96 a.out,quiet e 100,quiet e 102] := by
  have ptr : s.reg 13 + (0#12).signExtend 64 = addr a.out :=
    (BitVec.add_zero _).trans ((h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList])))
  let post := store64Mem s.mem (addr a.out) (addr (ref m a))
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := he.outFits
  have aligned : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have rt : Retired e.canRead u s 4 publish :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 5 13 0
      (ptr.symm ▸ ha.2.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13 + (0#12).signExtend 64) (s.reg 5) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 96 a.out :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within a.out 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ w hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode96 _ h.board)
    rt rfl cpu obs (j := 100) (advanceAt (s := s) (i := 96) h.pc 4) code h.saved
  exact frag.pre (finish96 ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)

private theorem finish108 (ha : admitted e m a) (h : Ready e 112 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 112,quiet e 114] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 112 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode112 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 114 v b := by
    refine ⟨advanceAt (s := s) (i := 112) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y)
  have frag : Fragment e u s v b (quiet e 112) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode114 _ bd))


private theorem commit108 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 108 u s) (mem : s.mem = m) (value : s.reg 5 = addr (ref m a))
    (hv : ref m a < 2^64) :
    Runs e m a u s [writeLog e 108 a.out,quiet e 112,quiet e 114] := by
  have ptr : s.reg 13 + (0#12).signExtend 64 = addr a.out :=
    (BitVec.add_zero _).trans ((h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList])))
  let post := store64Mem s.mem (addr a.out) (addr (ref m a))
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := he.outFits
  have aligned : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have rt : Retired e.canRead u s 4 publish :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 5 13 0
      (ptr.symm ▸ ha.2.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13 + (0#12).signExtend 64) (s.reg 5) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 108 a.out :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within a.out 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ w hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode108 _ h.board)
    rt rfl cpu obs (j := 112) (advanceAt (s := s) (i := 108) h.pc 4) code h.saved
  exact frag.pre (finish108 ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)



def done (e : Env) (a : Args) (k : Nat) : List Event :=
  [quiet e k, writeLog e (k+4) a.out, quiet e (k+8),quiet e (k+10)]

def probe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :
    Nat → Nat → List Event
  | _, 0 => quiet e 48 :: tail
  | j, k+1 =>
    quiet e 48 :: quiet e 52 :: quiet e 56 :: readLog e 60 (item a i j) :: quiet e 64 ::
    (if u64At m (item a i j) = key m a then done e a 104 else
      quiet e 68 :: quiet e 72 :: probe e m a i tail (j+1) k)

def advance (e : Env) (a : Args) (tail : List Event) :=
  readLog e 76 (a.layout+24) :: quiet e 80 :: quiet e 84 :: quiet e 88 :: tail

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 12 a.layout :: quiet e 16 :: done e a 92
  | i, n+1 =>
    let tail := advance e a (scan e m a (i+1) n)
    readLog e 12 a.layout :: quiet e 16 :: readLog e 20 (atIndex a i+32) ::
      quiet e 24 :: quiet e 28 :: quiet e 32 ::
      (if active m a i then
        readLog e 36 (atIndex a i+40) :: readLog e 40 (atIndex a i+80) :: quiet e 44 ::
        probe e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 4 a.key :: quiet e 8 ::
    (if key m a = 0 then done e a 92 else scan e m a 0 a.count)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ {u : SailMachine} {s : CPU}, Ready e 12 u s → s.mem = m → s.reg 5 = addr i →
    s.reg 10 = addr (atIndex a i) → s.reg 6 = addr (key m a) →
    search m a i n = ref m a → Runs e m a u s (scan e m a i n)

private theorem layoutPtr (ha : admitted e m a) (h : Ready e k u s) :
    s.reg 11 = addr a.layout :=
  (h.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))

private theorem result0 (ha : admitted e m a) (he : Entry m a)
    {s92 : CPU} (H92 : Ready e 92 u s92) (mem : s92.mem = m) (ok : 0 = ref m a) :
    Runs e m a u s92 (done e a 92) := by
  obtain ⟨u92,step92,H96⟩ := setReg H92 (by decide) (by decide) (addi 5 0 0)
    (by decide) (decode92 _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    5 0 (by decide) rfl
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 5 0
  have val : s96.reg 5 = addr (ref m a) := by
    rw [← ok]
    exact putSelf s92 4 5 0 (by decide)
  exact step92.pre (commit96 ha he H96 mem val (bound m a))

private theorem result1 (ha : admitted e m a) (he : Entry m a)
    {s104 : CPU} (H104 : Ready e 104 u s104) (mem : s104.mem = m) (ok : 1 = ref m a) :
    Runs e m a u s104 (done e a 104) := by
  obtain ⟨u104,step104,H108⟩ := setReg H104 (by decide) (by decide) (addi 5 0 1)
    (by decide) (decode104 _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    5 1 (by decide) rfl
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 5 1
  have val : s108.reg 5 = addr (ref m a) := by
    rw [← ok]
    exact putSelf s104 4 5 1 (by decide)
  exact step104.pre (commit108 ha he H108 mem val (bound m a))

private theorem advanceRow (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s76 : CPU} (H76 : Ready e 76 u s76) (mem : s76.mem = m) (ix : s76.reg 5 = addr i) (row : s76.reg 10 = addr (atIndex a i))
    (id : s76.reg 6 = addr (key m a)) (ok : search m a (i+1) n = ref m a) :
    Runs e m a u s76 (advance e a (scan e m a (i+1) n)) := by
  have layout := layoutPtr ha H76
  obtain ⟨u76,step76,H80⟩ := read ha H76 (by decide) (by decide) 11 a.layout 32
    (by exact layout) mem he.layoutFit he.layoutAligned ha.2.2.2.1 (fun _ w => Or.inr (Or.inl w)) 7 24
    (by decide) (by decide) (by decide) (by decide) (decode76 _ H76.board)
  let s80 := cpuPut (cpuAdvance s76 4) 7 (addr (u64At m (a.layout+24)))
  obtain ⟨u80,step80,H84⟩ := setReg H80 (by decide) (by decide) (alu 10 10 7 .ADD)
    (by decide) (decode80 _ H80.board) (retireAdd _ _ H80.agree H80.board _ _ _) rfl
    10 (addr (atIndex a (i+1))) (by decide) (by
      change cpuPut (cpuAdvance s80 4) 10 (s80.reg 10 + s80.reg 7) = _
      simp (config := {decide := true}) only [s80, putSelf, putOther, row, he.strideEq, ← BitVec.ofNat_add, nextIndex])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 10 (addr (atIndex a (i+1)))
  obtain ⟨u84,step84,H88⟩ := setReg H84 (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode84 _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    5 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s84 4) 5 (s84.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s84, s80, putSelf, putOther, ix, ← BitVec.ofNat_add])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 5 (addr (i+1))
  have jump88 := branch H88 (by decide) (by decide) (br 5 0 8116 .BNE)
    (by decide) (decode88 _ H88.board)
    (retireBne _ _ H88.agree H88.board 5 0 8116 (by decide) (H88.even (by decide) (by decide))) rfl
  have index : s88.reg 5 = addr (i+1) := putSelf s84 4 5 _ (by decide)
  have test : s88.reg 5 ≠ s88.reg 0 := by
    rw [index]
    intro eq
    have e0 := congrArg BitVec.toNat eq
    change (addr (i+1)).toNat = 0 at e0
    have := countBound he
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)] at e0
    omega
  have cpu88 : cpuStep s88 (br 5 0 8116 .BNE) = {s88 with pc := pcAt e 12} := by
    change (if decide (s88.reg 5 ≠ s88.reg 0) then {s88 with pc := s88.pc + (8116#13).signExtend 64} else cpuAdvance s88 4) = _
    rw [ite_eq_left (decide_eq_true test)]
    have target : s88.pc + (8116#13).signExtend 64 = pcAt e 12 := by
      rw [H88.pc,pcAt,BitVec.add_assoc];rfl
    rw [target]
  obtain ⟨v88,step88,H12⟩ := jump88 12 cpu88 rfl
  have ptr : s88.reg 10 = addr (atIndex a (i+1)) := by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther]
  have keyEq : s88.reg 6 = addr (key m a) := by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, id]
  have last := next H12 mem index ptr keyEq ok
  exact step76.pre (step80.pre (step84.pre (step88.pre (last))))


private def InnerChain (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i n j k : Nat) : Prop :=
  ∀ {u : SailMachine} {s : CPU}, Ready e 48 u s → s.mem = m → s.reg 5 = addr i →
    s.reg 10 = addr (atIndex a i) → s.reg 6 = addr (key m a) → s.reg 28 = addr j →
    s.reg 29 = addr (limit m a i) →
    inner m a i j k (search m a (i+1) n) = ref m a →
    Runs e m a u s (probe e m a i (advance e a (scan e m a (i+1) n)) j k)

private theorem compareId (ha : admitted e m a) (he : Entry m a)
    (i n j k : Nat) (lt : i < a.count) (act : active m a i)
    (hj : j < limit m a i) (next : InnerChain e m a i n (j+1) k)
    {s52 : CPU} (H52 : Ready e 52 u s52) (mem : s52.mem = m)
    (ix : s52.reg 5 = addr i) (row : s52.reg 10 = addr (atIndex a i))
    (id : s52.reg 6 = addr (key m a))
    (cur : s52.reg 28 = addr j) (stop : s52.reg 29 = addr (limit m a i))
    (ok : inner m a i j (k+1) (search m a (i+1) n) = ref m a) :
    Runs e m a u s52 (quiet e 52 :: quiet e 56 :: readLog e 60 (item a i j) :: quiet e 64 ::
    (if u64At m (item a i j) = key m a then done e a 104 else quiet e 68 :: quiet e 72 ::
      probe e m a i (advance e a (scan e m a (i+1) n)) (j+1) k)) := by
  have space := fitItem he lt act hj
  have fits : Fits (atIndex a i + j*8) 96 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have aligned : (atIndex a i + j*8) % 8 = 0 := by
    simp [Nat.add_mod,alignedAt he]
  have win : RAMWindow (addr (atIndex a i + j*8)) 96 := by
    rw [atIndex,Nat.add_assoc,show addr (a.table + (i*a.stride+j*8)) =
      addr a.table + addr (i*a.stride+j*8) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by omega)
  have allow (q) (hq : Within (atIndex a i + j*8) 96 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  have scaled : addr j <<< (3 : Nat) = addr (j*8) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  obtain ⟨u52,step52,H56⟩ := setReg H52 (by decide) (by decide) (shift 7 28 3 .SLLI)
    (by decide) (decode52 _ H52.board) (retireSll _ _ H52.agree H52.board _ _ _) rfl
    7 (addr (j*8)) (by decide) (by
      change cpuPut (cpuAdvance s52 4) 7 (s52.reg 28 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, cur, scaled])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 7 (addr (j*8))
  obtain ⟨u56,step56,H60⟩ := setReg H56 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by decide) (decode56 _ H56.board) (retireAdd _ _ H56.agree H56.board _ _ _) rfl
    7 (addr (atIndex a i + j*8)) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 7 (s56.reg 10 + s56.reg 7) = _
      simp (config := {decide := true}) only [s56, putSelf, putOther, row, ← BitVec.ofNat_add])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (atIndex a i + j*8))

  have target : s60.reg 7 = addr (atIndex a i + j*8) := putSelf s56 4 7 _ (by decide)
  obtain ⟨u60,step60,H64⟩ := read ha H60 (by decide) (by decide) 7 (atIndex a i + j*8) 96
    (by exact target) mem fits aligned win allow 7 88
    (by decide) (by decide) (by decide) (by decide) (decode60 _ H60.board)
  let s64 := cpuPut (cpuAdvance s60 4) 7 (addr (u64At m ((atIndex a i + j*8)+88)))
  have jump64 := branch H64 (by decide) (by decide) (br 7 6 40 .BEQ)
    (by decide) (decode64 _ H64.board)
    (retireBeq _ _ H64.agree H64.board 7 6 40 (by decide) (H64.even (by decide) (by decide))) rfl
  have test : s64.reg 7 = s64.reg 6 ↔ u64At m (item a i j) = key m a := by
    simp (config := {decide := true}) only [s64, s60, s56, putSelf, putOther, id]
    rw [← BitVec.toNat_inj,Lantern.Reference.NodeServing.word,key,Lantern.Reference.NodeServing.word]
    rfl
  rw [innerMore] at ok
  by_cases found : u64At m (item a i j) = key m a
  · rw [ite_eq_left found] at ok ⊢
    have cpu64 : cpuStep s64 (br 7 6 40 .BEQ) = {s64 with pc := pcAt e 104} := by
      change (if decide (s64.reg 7 = s64.reg 6) then {s64 with pc := s64.pc + (40#13).signExtend 64} else cpuAdvance s64 4) = _
      rw [ite_eq_left (decide_eq_true (test.mpr found))]
      have target : s64.pc + (40#13).signExtend 64 = pcAt e 104 := by
        rw [H64.pc,pcAt,BitVec.add_assoc];rfl
      rw [target]
    obtain ⟨v64,step64,H104⟩ := jump64 104 cpu64 rfl
    have last := result1 ha he H104 mem ok
    exact step52.pre (step56.pre (step60.pre (step64.pre (last))))

  rw [ite_eq_right found] at ok ⊢
  have cpu64 : cpuStep s64 (br 7 6 40 .BEQ) = {s64 with pc := pcAt e 68} := by
    change (if decide (s64.reg 7 = s64.reg 6) then {s64 with pc := s64.pc + (40#13).signExtend 64} else cpuAdvance s64 4) = _
    rw [ite_eq_right (by simp only [decide_eq_true_eq];exact (mt test.mp found))]
    have pc := advanceAt (s := s64) (i := 64) H64.pc 4
    change {s64 with pc := (cpuAdvance s64 4).pc} = _
    rw [pc];rfl
  obtain ⟨v64,step64,H68⟩ := jump64 68 cpu64 rfl
  let s68 := {s64 with pc := pcAt e 68}
  have atJ : s68.reg 28 = addr j := by
    change s64.reg 28 = _
    simp (config := {decide := true}) only [s64,s60,s56,putOther,cur]
  obtain ⟨u68,step68,H72⟩ := setReg H68 (by decide) (by decide) (addi 28 28 1)
    (by decide) (decode68 _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    28 (addr (j+1)) (by decide) (by
      change cpuPut (cpuAdvance s68 4) 28 (s68.reg 28 + addr 1) = _
      simp (config := {decide := true}) only [putSelf, putOther, atJ, ← BitVec.ofNat_add];rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 28 (addr (j+1))
  have jump72 := branch H72 (by decide) (by decide) (br 28 0 8168 .BNE)
    (by decide) (decode72 _ H72.board)
    (retireBne _ _ H72.agree H72.board 28 0 8168 (by decide) (H72.even (by decide) (by decide))) rfl
  have index : s72.reg 28 = addr (j+1) := putSelf s68 4 28 _ (by decide)
  have test72 : s72.reg 28 ≠ s72.reg 0 := by
    rw [index]
    intro eq
    have e0 := congrArg BitVec.toNat eq
    change (addr (j+1)).toNat = 0 at e0
    have := limitBound m a i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1 < 2^64)] at e0
    omega
  have cpu72 : cpuStep s72 (br 28 0 8168 .BNE) = {s72 with pc := pcAt e 48} := by
    change (if decide (s72.reg 28 ≠ s72.reg 0) then {s72 with pc := s72.pc + (8168#13).signExtend 64} else cpuAdvance s72 4) = _
    rw [ite_eq_left (decide_eq_true test72)]
    have target : s72.pc + (8168#13).signExtend 64 = pcAt e 48 := by
      rw [H72.pc,pcAt,BitVec.add_assoc];rfl
    rw [target]
  obtain ⟨v72,step72,H48⟩ := jump72 48 cpu72 rfl
  have ix72 : s72.reg 5 = addr i := by
    rw [show s72.reg 5 = s64.reg 5 from putOther s68 4 28 5 _ (by decide)]
    simp (config := {decide := true}) only [s64, s60, s56, putSelf, putOther, ix]
  have row72 : s72.reg 10 = addr (atIndex a i) := by
    rw [show s72.reg 10 = s64.reg 10 from putOther s68 4 28 10 _ (by decide)]
    simp (config := {decide := true}) only [s64, s60, s56, putSelf, putOther, row]
  have id72 : s72.reg 6 = addr (key m a) := by
    rw [show s72.reg 6 = s64.reg 6 from putOther s68 4 28 6 _ (by decide)]
    simp (config := {decide := true}) only [s64, s60, s56, putSelf, putOther, id]
  have stop72 : s72.reg 29 = addr (limit m a i) := by
    rw [show s72.reg 29 = s64.reg 29 from putOther s68 4 28 29 _ (by decide)]
    simp (config := {decide := true}) only [s64, s60, s56, putSelf, putOther, stop]
  have last := next H48 mem ix72 row72 id72 index stop72 ok
  exact step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (last))))))


private theorem scanList (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (act : active m a i) (next : Chain e m a (i+1) n)
    (k j : Nat) (range : k = limit m a i - j) (small : j < 2^64) : InnerChain e m a i n j k := by
  induction k generalizing j <;> (
    intro u s48 H48 mem ix row id cur stop ok
    have jump48 := branch H48 (by decide) (by decide) (br 28 29 28 .BGEU)
      (by decide) (decode48 _ H48.board)
      (retireBgeu _ _ H48.agree H48.board 28 29 28 (by decide) (H48.even (by decide) (by decide))) rfl
    have test : (s48.reg 29).toNat ≤ (s48.reg 28).toNat ↔ limit m a i ≤ j := by
      rw [cur,stop,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (limitBound _ _ _)])
  · have ge := test.mpr (by omega)
    have cpu48 : cpuStep s48 (br 28 29 28 .BGEU) = {s48 with pc := pcAt e 76} := by
      change (if decide ((s48.reg 29).toNat ≤ (s48.reg 28).toNat) then {s48 with pc := s48.pc + (28#13).signExtend 64} else cpuAdvance s48 4) = _
      rw [ite_eq_left (decide_eq_true ge)]
      have target : s48.pc + (28#13).signExtend 64 = pcAt e 76 := by
        rw [H48.pc,pcAt,BitVec.add_assoc];rfl
      rw [target]
    obtain ⟨v48,step48,H76⟩ := jump48 76 cpu48 rfl
    exact step48.pre (advanceRow ha he i n lt next H76 mem ix row id ok)
  · rename_i k ih
    have ltj : j < limit m a i := by omega
    have ge := mt test.mp (Nat.not_le.mpr ltj)
    have cpu48 : cpuStep s48 (br 28 29 28 .BGEU) = {s48 with pc := pcAt e 52} := by
      change (if decide ((s48.reg 29).toNat ≤ (s48.reg 28).toNat) then {s48 with pc := s48.pc + (28#13).signExtend 64} else cpuAdvance s48 4) = _
      rw [ite_eq_right (by simp only [decide_eq_true_eq];exact ge)]
      have pc := advanceAt (s := s48) (i := 48) H48.pc 4
      change {s48 with pc := (cpuAdvance s48 4).pc} = _
      rw [pc];rfl
    obtain ⟨v48,step48,H52⟩ := jump48 52 cpu48 rfl
    have recNext : InnerChain e m a i n (j+1) k := ih (j+1) (by omega) (by have := limitBound m a i;omega)
    exact step48.pre (compareId ha he i n j k lt act ltj recNext H52 mem ix row id cur stop ok)

private theorem beginList (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (act : active m a i) (next : Chain e m a (i+1) n)
    {s36 : CPU} (H36 : Ready e 36 u s36) (mem : s36.mem = m)
    (ix : s36.reg 5 = addr i) (row : s36.reg 10 = addr (atIndex a i))
    (id : s36.reg 6 = addr (key m a))
    (ok : inner m a i (first m a i) (limit m a i - first m a i) (search m a (i+1) n) = ref m a) :
    Runs e m a u s36 (readLog e 36 (atIndex a i+40) :: readLog e 40 (atIndex a i+80) :: quiet e 44 ::
        probe e m a i (advance e a (scan e m a (i+1) n)) (first m a i) (limit m a i - first m a i)) := by
  have space := fitAt he lt
  have fits : Fits (atIndex a i) 88 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 88 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset space
  have allow (q) (hq : Within (atIndex a i) 88 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  obtain ⟨u36,step36,H40⟩ := read ha H36 (by decide) (by decide) 10 (atIndex a i) 88
    (by exact row) mem fits (alignedAt he i) win allow 28 40
    (by decide) (by decide) (by decide) (by decide) (decode36 _ H36.board)
  let s40 := cpuPut (cpuAdvance s36 4) 28 (addr (u64At m ((atIndex a i)+40)))
  obtain ⟨u40,step40,H44⟩ := read ha H40 (by decide) (by decide) 10 (atIndex a i) 88
    (by simp (config := {decide := true}) only [s40, putSelf, putOther, row]) mem fits (alignedAt he i) win allow 29 80
    (by decide) (by decide) (by decide) (by decide) (decode40 _ H40.board)
  let s44 := cpuPut (cpuAdvance s40 4) 29 (addr (u64At m ((atIndex a i)+80)))
  obtain ⟨u44,step44,H48⟩ := setReg H44 (by decide) (by decide) (shift 29 29 3 .SRLI)
    (by decide) (decode44 _ H44.board) (retireSrl _ _ H44.agree H44.board _ _ _) rfl
    29 (addr (limit m a i)) (by decide) (by
      change cpuPut (cpuAdvance s44 4) 29 (s44.reg 29 >>> (3 : Nat)) = _
      simp (config := {decide := true}) only [s44, s40, putSelf, putOther]
      rw [← limitShift];rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 29 (addr (limit m a i))
  have last := scanList ha he i n lt act next _ (first m a i) rfl (SeenSize.u64At_lt _ _) H48 mem
    (by simp (config := {decide := true}) only [s48, s44, s40, putSelf, putOther, ix]) (by simp (config := {decide := true}) only [s48, s44, s40, putSelf, putOther, row])
    (by simp (config := {decide := true}) only [s48, s44, s40, putSelf, putOther, id]) (by simp (config := {decide := true}) only [s48, s44, s40, putSelf, putOther] <;> rfl)
    (putSelf s44 4 29 _ (by decide)) ok
  exact step36.pre (step40.pre (step44.pre (last)))

private theorem inspect (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s20 : CPU} (H20 : Ready e 20 u s20) (mem : s20.mem = m)
    (ix : s20.reg 5 = addr i) (row : s20.reg 10 = addr (atIndex a i))
    (id : s20.reg 6 = addr (key m a))
    (ok : search m a i (n+1) = ref m a) :
    let tail := advance e a (scan e m a (i+1) n)
    Runs e m a u s20 (readLog e 20 (atIndex a i+32) ::
      quiet e 24 :: quiet e 28 :: quiet e 32 ::
      (if active m a i then
        readLog e 36 (atIndex a i+40) :: readLog e 40 (atIndex a i+80) :: quiet e 44 ::
        probe e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)) := by
  intro tail
  have space := fitAt he lt
  have fits : Fits (atIndex a i) 88 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 88 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset space
  have allow (q) (hq : Within (atIndex a i) 88 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  obtain ⟨u20,step20,H24⟩ := read ha H20 (by decide) (by decide) 10 (atIndex a i) 88
    (by exact row) mem fits (alignedAt he i) win allow 7 32
    (by decide) (by decide) (by decide) (by decide) (decode20 _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 7 (addr (u64At m ((atIndex a i)+32)))
  obtain ⟨u24,step24,H28⟩ := setReg H24 (by decide) (by decide) (addi 7 7 4093)
    (by decide) (decode24 _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    7 (addr (state m a i) - 3#64) (by decide) (by
      change cpuPut (cpuAdvance s24 4) 7 (s24.reg 7 + (4093#12).signExtend 64) = _
      simp (config := {decide := true}) only [s24, putSelf, putOther]
      rw [BitVec.sub_eq_add_neg];rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (state m a i) - 3#64)
  obtain ⟨u28,step28,H32⟩ := setReg H28 (by decide) (by decide) (addi 28 0 2)
    (by decide) (decode28 _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    28 2 (by decide) rfl
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 28 2
  have jump32 := branch H32 (by decide) (by decide) (br 7 28 44 .BGEU)
    (by decide) (decode32 _ H32.board)
    (retireBgeu _ _ H32.agree H32.board 7 28 44 (by decide) (H32.even (by decide) (by decide))) rfl
  have ix32 : s32.reg 5 = addr i := by simp (config := {decide := true}) only [s32, s28, s24, putSelf, putOther, ix]
  have row32 : s32.reg 10 = addr (atIndex a i) := by simp (config := {decide := true}) only [s32, s28, s24, putSelf, putOther, row]
  have id32 : s32.reg 6 = addr (key m a) := by simp (config := {decide := true}) only [s32, s28, s24, putSelf, putOther, id]
  have test : ¬(s32.reg 28).toNat ≤ (s32.reg 7).toNat ↔ active m a i := by
    simp (config := {decide := true}) only [s32, s28, s24, putSelf, putOther, Nat.not_le]
    exact activeCmp m a i
  rw [more] at ok
  by_cases act : active m a i
  · rw [ite_eq_left act] at ok ⊢
    have cpu32 : cpuStep s32 (br 7 28 44 .BGEU) = {s32 with pc := pcAt e 36} := by
      change (if decide ((s32.reg 28).toNat ≤ (s32.reg 7).toNat) then {s32 with pc := s32.pc + (44#13).signExtend 64} else cpuAdvance s32 4) = _
      rw [ite_eq_right (by simp only [decide_eq_true_eq];exact (test.mpr act))]
      have pc := advanceAt (s := s32) (i := 32) H32.pc 4
      change {s32 with pc := (cpuAdvance s32 4).pc} = _
      rw [pc];rfl
    obtain ⟨v32,step32,H36⟩ := jump32 36 cpu32 rfl
    have last := beginList ha he i n lt act next H36 mem ix32 row32 id32 ok
    exact step20.pre (step24.pre (step28.pre (step32.pre (last))))

  rw [ite_eq_right act] at ok ⊢
  have skip : (s32.reg 28).toNat ≤ (s32.reg 7).toNat := Classical.byContradiction (mt test.mp act)
  have cpu32 : cpuStep s32 (br 7 28 44 .BGEU) = {s32 with pc := pcAt e 76} := by
    change (if decide ((s32.reg 28).toNat ≤ (s32.reg 7).toNat) then {s32 with pc := s32.pc + (44#13).signExtend 64} else cpuAdvance s32 4) = _
    rw [ite_eq_left (decide_eq_true skip)]
    have target : s32.pc + (44#13).signExtend 64 = pcAt e 76 := by
      rw [H32.pc,pcAt,BitVec.add_assoc];rfl
    rw [target]
  obtain ⟨v32,step32,H76⟩ := jump32 76 cpu32 rfl
  have last := advanceRow ha he i n lt next H76 mem ix32 row32 id32 ok
  exact step20.pre (step24.pre (step28.pre (step32.pre (last))))


private theorem loop (ha : admitted e m a) (he : Entry m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i <;> (
    intro u s12 H12 mem ix row id ok
    have layout := layoutPtr ha H12
    obtain ⟨u12,step12,H16⟩ := read ha H12 (by decide) (by decide) 11 a.layout 32
      (by exact layout) mem he.layoutFit he.layoutAligned ha.2.2.2.1 (fun _ w => Or.inr (Or.inl w)) 7 0
      (by decide) (by decide) (by decide) (by decide) (decode12 _ H12.board)
    let s16 := cpuPut (cpuAdvance s12 4) 7 (addr (u64At m (a.layout+0)))
    have jump16 := branch H16 (by decide) (by decide) (br 5 7 76 .BGEU)
      (by decide) (decode16 _ H16.board)
      (retireBgeu _ _ H16.agree H16.board 5 7 76 (by decide) (H16.even (by decide) (by decide))) rfl
    have lim : s16.reg 7 = addr a.count := by rw [← he.countEq];exact putSelf s12 4 7 _ (by decide)
    have index : s16.reg 5 = addr i := (putOther s12 4 7 _ _ (by decide)).trans ix
    have ptr : s16.reg 10 = addr (atIndex a i) := (putOther s12 4 7 _ _ (by decide)).trans row
    have keyEq : s16.reg 6 = addr (key m a) := (putOther s12 4 7 _ _ (by decide)).trans id
    have test : (s16.reg 7).toNat ≤ (s16.reg 5).toNat ↔ a.count ≤ i := by
      have bd := countBound he
      rw [lim,index,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,
        Nat.mod_eq_of_lt (by omega : i < 2^64)])
  · have ge := test.mpr (by omega)
    have cpu16 : cpuStep s16 (br 5 7 76 .BGEU) = {s16 with pc := pcAt e 92} := by
      change (if decide ((s16.reg 7).toNat ≤ (s16.reg 5).toNat) then {s16 with pc := s16.pc + (76#13).signExtend 64} else cpuAdvance s16 4) = _
      rw [ite_eq_left (decide_eq_true ge)]
      have target : s16.pc + (76#13).signExtend 64 = pcAt e 92 := by
        rw [H16.pc,pcAt,BitVec.add_assoc];rfl
      rw [target]
    obtain ⟨v16,step16,H92⟩ := jump16 92 cpu16 rfl
    exact step12.pre (step16.pre (result0 ha he H92 mem ok))
  · rename_i n ih
    have ge := mt test.mp (by omega)
    have cpu16 : cpuStep s16 (br 5 7 76 .BGEU) = {s16 with pc := pcAt e 20} := by
      change (if decide ((s16.reg 7).toNat ≤ (s16.reg 5).toNat) then {s16 with pc := s16.pc + (76#13).signExtend 64} else cpuAdvance s16 4) = _
      rw [ite_eq_right (by simp only [decide_eq_true_eq];exact ge)]
      have pc := advanceAt (s := s16) (i := 16) H16.pc 4
      change {s16 with pc := (cpuAdvance s16 4).pc} = _
      rw [pc];rfl
    obtain ⟨v16,step16,H20⟩ := jump16 20 cpu16 rfl
    exact step12.pre (step16.pre (inspect ha he i n (by omega) (ih (i+1) (by omega))
      H20 mem index ptr keyEq ok))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q
  board : ScalarBoard final.sail
  agreement : StateAgrees e.canRead final.sail final.cpu

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have idPtr : s0.reg 12 = addr a.key := h.argRegs 2 (by simp [argsList])
  obtain ⟨u0,step0,H4⟩ := setReg H0 (by decide) (by decide) (addi 5 0 0)
    (by decide) (decode0 _ H0.board) (retireAddi _ _ H0.agree H0.board _ _ _) rfl
    5 0 (by decide) rfl
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 5 0
  obtain ⟨u4,step4,H8⟩ := read ha H4 (by decide) (by decide) 12 a.key 8
    (by simp (config := {decide := true}) only [s4, putSelf, putOther, idPtr]) mem he.keyFit he.keyAligned ha.2.2.2.2.1 (fun _ w => Or.inr (Or.inr w)) 6 0
    (by decide) (by decide) (by decide) (by decide) (decode4 _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr (u64At m (a.key+0)))
  have jump8 := branch H8 (by decide) (by decide) (br 6 0 84 .BEQ)
    (by decide) (decode8 _ H8.board)
    (retireBeq _ _ H8.agree H8.board 6 0 84 (by decide) (H8.even (by decide) (by decide))) rfl
  have id : s8.reg 6 = addr (key m a) := putSelf s4 4 6 _ (by decide)
  have test : s8.reg 6 = s8.reg 0 ↔ key m a = 0 := by
    rw [id,← BitVec.toNat_inj,key,Lantern.Reference.NodeServing.word]
    rfl
  have run : Runs e m a m0 s0 (footprint e m a) := by
    rw [footprint]
    by_cases zero : key m a = 0
    · rw [ite_eq_left zero]
      have cpu8 : cpuStep s8 (br 6 0 84 .BEQ) = {s8 with pc := pcAt e 92} := by
        change (if decide (s8.reg 6 = s8.reg 0) then {s8 with pc := s8.pc + (84#13).signExtend 64} else cpuAdvance s8 4) = _
        rw [ite_eq_left (decide_eq_true (test.mpr zero))]
        have target : s8.pc + (84#13).signExtend 64 = pcAt e 92 := by
          rw [H8.pc,pcAt,BitVec.add_assoc];rfl
        rw [target]
      obtain ⟨v8,step8,H92⟩ := jump8 92 cpu8 rfl
      have last := result0 ha he H92 mem (by rw [ref_eq,ite_eq_left zero])
      exact step0.pre (step4.pre (step8.pre (last)))

    rw [ite_eq_right zero]
    have cpu8 : cpuStep s8 (br 6 0 84 .BEQ) = {s8 with pc := pcAt e 12} := by
      change (if decide (s8.reg 6 = s8.reg 0) then {s8 with pc := s8.pc + (84#13).signExtend 64} else cpuAdvance s8 4) = _
      rw [ite_eq_right (by simp only [decide_eq_true_eq];exact (mt test.mp zero))]
      have pc := advanceAt (s := s8) (i := 8) H8.pc 4
      change {s8 with pc := (cpuAdvance s8 4).pc} = _
      rw [pc];rfl
    obtain ⟨v8,step8,H12⟩ := jump8 12 cpu8 rfl
    have ptr : s8.reg 10 = addr (atIndex a 0) := by
      simp (config := {decide := true}) only [s8,s4,putOther,atIndex,Nat.zero_mul,Nat.add_zero]
      exact h.argRegs 0 (by simp [argsList])
    have ix : s8.reg 5 = addr 0 := by
      simp (config := {decide := true}) only [s8,s4,putOther,putSelf]
    have last := loop ha he a.count 0 (Nat.zero_add _) H12 mem ix ptr id (by rw [ref_eq,ite_eq_right zero])
    exact step0.pre (step4.pre (step8.pre (last)))

  obtain ⟨f,hw,ret,sys,w,frame,bd,ag⟩ := run
  exact ⟨⟨f,hw,⟨ret,sys⟩,w,frame,bd,ag⟩⟩

end Lantern.Proofs.RISCV64.NodeServing
