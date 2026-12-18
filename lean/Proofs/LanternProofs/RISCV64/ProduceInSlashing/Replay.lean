import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.ProduceInSlashing.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceInSlashing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceInSlashing
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
open lantern_store_size (retireBne retireBltu retireAdd alu)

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
BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 →  s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ ScalarBoard f.sail ∧ StateAgrees e.canRead f.sail f.cpu ∧
    contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)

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
    (hr : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16) : s.reg r = e.cpu.reg r := by
  obtain ⟨n5,n6,n7,n10,n29,n28,n11,n13,n14,n15,n16⟩ := hr
  exact h.saved r n5 n6 n7 n10 n29 n28 n11 n13 n14 n15 n16

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 136) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 11 ∨ dst = 13 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 136)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 80 ∨ off = 88)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 10)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ 136) (room : k+4 ≤ 136 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,bd,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc room returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,bd,ag,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish128 (ha : admitted e m a) (h : Ready e 132 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 132,quiet e 134] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 132 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode132 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 134 v b := by
    refine ⟨advanceAt (s := s) (i := 132) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y w11 w13 w14 w15 w16
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y w11 w13 w14 w15 w16)
  have frag : Fragment e u s v b (quiet e 132) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode134 _ bd))


private theorem commit128 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 128 u s) (mem : s.mem = m) (value : s.reg 5 = addr (ref m a))
    (hv : ref m a < 2^64) :
    Runs e m a u s [writeLog e 128 a.out,quiet e 132,quiet e 134] := by
  have ptr : s.reg 12 + (0#12).signExtend 64 = addr a.out :=
    (BitVec.add_zero _).trans ((h.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList])))
  let post := store64Mem s.mem (addr a.out) (addr (ref m a))
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := he.outFits
  have aligned : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have rt : Retired e.canRead u s 4 publish :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 5 12 0
      (ptr.symm ▸ ha.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12 + (0#12).signExtend 64) (s.reg 5) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 128 a.out :=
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
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode128 _ h.board)
    rt rfl cpu obs (j := 132) (advanceAt (s := s) (i := 128) h.pc 4) code h.saved
  exact frag.pre (finish128 ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)


def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩
def finishLog (e : Env) (a : Args) := [writeLog e 128 a.out,quiet e 132,quiet e 134]


def missLog (e : Env) (a : Args) : List Event :=
  quiet e 124 :: finishLog e a

def hitLog (e : Env) (a : Args) : List Event :=
  quiet e 96 :: quiet e 116 :: quiet e 120 :: finishLog e a

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) : Nat → Nat → List Event
  | _, 0 => quiet e 56 :: quiet e 60 :: missLog e a
  | d, n+1 => quiet e 56 :: quiet e 60 :: quiet e 64 :: shortLog e 68 (base a+d) :: shortLog e 72 (base a+d+4) ::
    quiet e 76 :: quiet e 80 :: quiet e 84 ::
    (if value m a d = needle m a then tail else
      quiet e 88 :: quiet e 92 :: walkLog e m a tail (d+8) n)

def beginLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (start n : Nat) : List Event :=
  quiet e 40 :: quiet e 44 :: shortLog e 48 (base a+start) ::
    quiet e 52 :: walkLog e m a tail (start+228) n

def secondLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  quiet e 96 :: quiet e 100 :: quiet e 104 :: quiet e 108 ::
    quiet e 112 :: beginLog e m a (hitLog e a) (mid a) a.second

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 (a.index) :: readLog e 4 (a.record+8) :: quiet e 8 ::
    quiet e 12 :: quiet e 16 :: shortLog e 20 (base a) ::
    shortLog e 24 (base a+4) :: quiet e 28 :: quiet e 32 ::
    quiet e 36 :: beginLog e m a (secondLog e m a) 8 a.first


private theorem natWord (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem equalWord (m : Lantern.Reference.Memory) (a : Args) (d : Nat) :
    addr (value m a d) = addr (needle m a) ↔ value m a d = needle m a := by
  rw [← BitVec.toNat_inj,value,needle,natWord,natWord]

private def Found (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) : Prop :=
  ∀ u s, Ready e 96 u s → s.mem = m →
    s.reg 10 = addr (needle m a) →
    s.reg 11 = addr (base a) →
    s.reg 15 = addr (flag) →
    s.reg 5 = addr (total a) →
    s.reg 7 = addr (mid a) →
    Runs e m a u s (tail)

private def Loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) (d n : Nat) : Prop :=
  ∀ u s, Ready e 56 u s → s.mem = m →
    s.reg 10 = addr (needle m a) →
    s.reg 11 = addr (base a) →
    s.reg 15 = addr (flag) →
    s.reg 5 = addr (total a) →
    s.reg 7 = addr (mid a) →
    s.reg 14 = addr (d) →
    s.reg 13 = addr (d+8*n) →
    Runs e m a u s (walkLog e m a tail d n)

private def Begin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) (start n : Nat) : Prop :=
  ∀ u s, Ready e 40 u s → s.mem = m →
    s.reg 10 = addr (needle m a) →
    s.reg 11 = addr (base a) →
    s.reg 15 = addr (flag) →
    s.reg 5 = addr (total a) →
    s.reg 7 = addr (mid a) →
    s.reg 16 = addr (start) →
    s.reg 13 = addr (start+228+8*n) →
    Runs e m a u s (beginLog e m a tail start n)


private theorem loadShort (ha : admitted e m a) (he : Entry m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 136) (mem : s.mem = m)
    (rd rs : Reg) (imm : BitVec 12) (p : Nat) (ptr : s.reg rs + imm.signExtend 64 = addr p)
    (fit : a.record ≤ p ∧ p+4 ≤ a.record + extent a) (al : p % 4 = 0)
    (small : rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (lwu rd rs imm)) :
    let t := cpuPut (cpuAdvance s 4) rd (addr (u32At m p))
    ∃ v, Fragment e u s v t (shortLog e k p) ∧ Ready e (k+4) v t := by
  have hf := he.recordFit
  unfold Fits at hf
  have win : RAMWindow (s.reg rs + imm.signExtend 64) 4 := by
    rw [ptr,show addr p = addr a.record + addr (p-a.record) by rw [← BitVec.ofNat_add];congr 1;omega]
    exact ha.2.2.2.1.offset (by omega)
  have aligned : (s.reg rs + imm.signExtend 64).toNat % 4 = 0 := by
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  have perm : canReadSpan e.canRead (s.reg rs + imm.signExtend 64) 4 = true := by
    rw [ptr]
    apply bytePermissions
    intro j hj
    apply ha.2.1.readPerm
    apply Or.inr
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+j < 2^64)]
    omega
  have rt : Retired e.canRead u s 4 (lwu rd rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs rd imm win aligned perm
  apply setReg h even lim _ wide dec rt rfl rd _ (by rcases small with rfl|rfl|rfl|rfl <;> decide)
  · change cpuPut _ _ ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr,mem]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat m p (by unfold Fits;omega),BitVec.toNat_ofNat]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 4]) ptr,rfl⟩

private theorem failSearch (ha : admitted e m a) (he : Entry m a) (eq : ref m a = 0)
    {s124 : CPU} (H124 : Ready e 124 u s124) (mem : s124.mem = m) :
    Runs e m a u s124 (missLog e a) := by
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (addi 5 0 0)
    (by decide) (decode124 _ H124.board) (retireAddi _ _ H124.agree H124.board _ _ _) rfl
    5 (0#64) (by decide) rfl
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 5 (0#64)
  exact step124.pre (commit128 ha he H128 mem (by
    rw [eq];exact putSelf s124 4 5 0 (by decide)) (bound ..))

private theorem succeed (ha : admitted e m a) (he : Entry m a) (eq : ref m a = 1) :
    Found e m a 1 (hitLog e a) := by
  intro initial s96 H96 mem nd buf tag len cut
  have flag96 : s96.reg 15 ≠ s96.reg 0 ↔ True := by
    rw [tag,show s96.reg 0 = 0#64 from rfl];decide
  have taken96 : s96.pc + (20#13).signExtend 64 = pcAt e 116 := by
    rw [H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 15 0 20 .BNE) = {s96 with pc := pcAt e (if True then 116 else 100)} := by
    change (if decide (s96.reg 15 ≠ s96.reg 0) then {s96 with pc := s96.pc + (20#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by decide) (br 15 0 20 .BNE) (by decide) (decode96 _ H96.board)
    (retireBne _ s96 H96.agree H96.board 15 0 20 (by decide) (H96.even (by decide) (by decide))) rfl
    _ cpu96 rfl
  generalize pcAt e (if True then 116 else 100) = pc96 at step96 H100
  let s100 := {s96 with pc := pc96}
  change Ready e (if True then 116 else 100) u96 s100 at H100
  let s116 := s100
  have H116 : Ready e 116 u96 s116 := H100
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (addi 5 0 1)
    (by decide) (decode116 _ H116.board) (retireAddi _ _ H116.agree H116.board _ _ _) rfl
    5 (1#64) (by decide) rfl
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 5 (1#64)
  obtain ⟨u120,step120,H124⟩ := branch H120 (by decide) (by decide) (jump 8) (by decide)
    (decode120 _ H120.board) (retireJump _ _ H120.agree H120.board _ (by decide)
      (H120.even (by decide) (by decide))) rfl 128 (by
        change {s120 with pc := s120.pc + _} = _
        rw [H120.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s124 := {s120 with pc := pcAt e 128}
  exact step96.pre (step116.pre (step120.pre (commit128 ha he H124 mem (by
    rw [eq];exact putSelf s116 4 5 1 (by decide)) (bound ..))))

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem joinWords (m : Lantern.Reference.Memory) (p : Nat) :
    addr (u32At m p) ||| (addr (u32At m (p+4)) <<< (32 : Nat)) = addr (u64At m p) := by
  have low : u32At m p < 2^32 := GetMaxPayloadGasLimit.readLE_lt m p 4
  have high : u32At m (p+4) < 2^32 := GetMaxPayloadGasLimit.readLE_lt m (p+4) 4
  have eq : u64At m p = 2^32 * u32At m (p+4) + u32At m p := by
    simp only [u64At,u32At,readLE,Nat.add_assoc,Nat.reduceAdd]
    omega
  have fit := SeenSize.u64At_lt m p
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : u32At m (p+4) < 2^64),
    Nat.mod_eq_of_lt (by omega : u32At m p < 2^64),Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (by omega : u32At m (p+4) * 2^32 < 2^64),Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt low,eq]

private theorem loop (ha : admitted e m a) (he : Entry m a)
    (flag : Nat) (tail : List Event) (d n : Nat)
    (fit : d+8*n ≤ total a) (aligned : d % 4 = 0)
    (yes : scan m a d n = true → Found e m a flag tail)
    (no : scan m a d n = false → ref m a = 0) :
    Loop e m a flag tail d n := by
  have cap := he.small
  induction n generalizing d with
  | zero =>
    intro initial s56 H56 mem nd buf tag len cut cur hi
    have miss := no rfl
    rw [walkLog]
    obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 28 14 8)
      (by decide) (decode56 _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
      28 (addr (d+8)) (by decide) (by
        change cpuPut (cpuAdvance s56 4) 28 (s56.reg 14 + (8#12).signExtend 64) = _
        rw [cur,show (8#12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add])
      (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
    let s60 := cpuPut (cpuAdvance s56 4) 28 (addr (d+8))
    have flag60 : (s60.reg 13).toNat < (s60.reg 28).toNat ↔ True := by
      simp (config := {decide := true}) only [s60, putSelf, putOther, regPC, hi]
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64),
        Nat.mod_eq_of_lt (by omega : d+8*0 < 2^64)]
      simp <;> omega
    have taken60 : s60.pc + (64#13).signExtend 64 = pcAt e 124 := by
      rw [H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu60 : cpuStep s60 (br 13 28 64 .BLTU) = {s60 with pc := pcAt e (if True then 124 else 64)} := by
      change (if decide ((s60.reg 13).toNat < (s60.reg 28).toNat) then {s60 with pc := s60.pc + (64#13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,flag60,taken60]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 13 28 64 .BLTU) (by decide) (decode60 _ H60.board)
      (retireBltu _ s60 H60.agree H60.board 13 28 64 (by
        apply access0_of_mod2
        change (s60.pc + (64#13).signExtend 64).toNat % 2 = 0
        rw [taken60,pcAt,pcNat H60.code (by decide)]
        have := H60.code.aligned
        omega)) rfl
      _ cpu60 rfl
    generalize pcAt e (if True then 124 else 64) = pc60 at step60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (if True then 124 else 64) u60 s64 at H64
    exact step56.pre (step60.pre (failSearch ha he miss H64 mem))

  | succ n ih =>
    have next : ∀ (h : value m a d ≠ needle m a),
        Loop e m a flag tail (d+8) n := by
      intro h
      apply ih (d+8) (by omega) (by omega)
      · intro eq;apply yes;rw [scan,ite_eq_right h,eq]
      · intro eq;apply no;rw [scan,ite_eq_right h,eq]
    have found (eq : value m a d = needle m a) := yes (by rw [scan,ite_eq_left eq])
    intro initial s56 H56 mem nd buf tag len cut cur hi
    rw [walkLog]
    obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 28 14 8)
      (by decide) (decode56 _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
      28 (addr (d+8)) (by decide) (by
        change cpuPut (cpuAdvance s56 4) 28 (s56.reg 14 + (8#12).signExtend 64) = _
        rw [cur,show (8#12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add])
      (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
    let s60 := cpuPut (cpuAdvance s56 4) 28 (addr (d+8))
    have flag60 : (s60.reg 13).toNat < (s60.reg 28).toNat ↔ False := by
      simp (config := {decide := true}) only [s60, putSelf, putOther, regPC, hi]
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64),
        Nat.mod_eq_of_lt (by omega : d+8*(n+1) < 2^64)]
      simp <;> omega
    have taken60 : s60.pc + (64#13).signExtend 64 = pcAt e 124 := by
      rw [H60.pc,pcAt,BitVec.add_assoc];rfl
    have cpu60 : cpuStep s60 (br 13 28 64 .BLTU) = {s60 with pc := pcAt e (if False then 124 else 64)} := by
      change (if decide ((s60.reg 13).toNat < (s60.reg 28).toNat) then {s60 with pc := s60.pc + (64#13).signExtend 64} else cpuAdvance s60 4) = _
      simp only [decide_eq_true_eq,flag60,taken60]
      split
      · rfl
      · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
    obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 13 28 64 .BLTU) (by decide) (decode60 _ H60.board)
      (retireBltu _ s60 H60.agree H60.board 13 28 64 (by
        apply access0_of_mod2
        change (s60.pc + (64#13).signExtend 64).toNat % 2 = 0
        rw [taken60,pcAt,pcNat H60.code (by decide)]
        have := H60.code.aligned
        omega)) rfl
      _ cpu60 rfl
    generalize pcAt e (if False then 124 else 64) = pc60 at step60 H64
    let s64 := {s60 with pc := pc60}
    change Ready e (if False then 124 else 64) u60 s64 at H64
    obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (alu 28 11 14 .ADD)
      (by decide) (decode64 _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
      28 (addr (base a+d)) (by decide) (by
        change cpuPut (cpuAdvance s64 4) 28 (s64.reg 11 + s64.reg 14) = _
        simp (config := {decide := true}) only [s64, s60, putSelf, putOther, regPC, buf, cur, ← BitVec.ofNat_add])
      (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
    let s68 := cpuPut (cpuAdvance s64 4) 28 (addr (base a+d))
    obtain ⟨u68,step68,H72⟩ := loadShort ha he H68 (by decide) (by decide) mem
      29 28 0 (base a+d) (by
        change s68.reg 28 + addr 0 = _
        simp (config := {decide := true}) only [s68, s64, s60, putSelf, putOther, regPC, show addr 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl)
      (by unfold base extent;omega) (by have := he.recordAligned;unfold base;omega)
      (by decide) (by decide) (decode68 _ H68.board)
    let s72 := cpuPut (cpuAdvance s68 4) 29 (addr (u32At m (base a+d)))
    obtain ⟨u72,step72,H76⟩ := loadShort ha he H72 (by decide) (by decide) mem
      28 28 4 (base a+d+4) (by
        change s72.reg 28 + addr 4 = _
        simp (config := {decide := true}) only [s72, s68, s64, s60, putSelf, putOther, regPC, show (4#12).signExtend 64 = addr 4 from rfl, ← BitVec.ofNat_add] <;> rfl)
      (by unfold base extent;omega) (by have := he.recordAligned;unfold base;omega)
      (by decide) (by decide) (decode72 _ H72.board)
    let s76 := cpuPut (cpuAdvance s72 4) 28 (addr (u32At m (base a+d+4)))
    obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (shift 28 28 32 .SLLI)
      (by decide) (decode76 _ H76.board) (retireSll _ _ H76.agree H76.board _ _ _) rfl
      28 (addr (u32At m (base a+d+4)) <<< (32 : Nat)) (by decide) (by
        change cpuPut (cpuAdvance s76 4) 28 (s76.reg 28 <<< (32 : Nat)) = _
        simp (config := {decide := true}) only [s76, putSelf, putOther, regPC])
      (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
    let s80 := cpuPut (cpuAdvance s76 4) 28 (addr (u32At m (base a+d+4)) <<< (32 : Nat))
    obtain ⟨u80,step80,H84⟩ := setReg (s := s80) H80 (by decide) (by decide) (alu 29 29 28 .OR)
      (by decide) (decode80 _ H80.board) (NodeEth1Period.retireOr _ _ H80.agree H80.board _ _ _) rfl
      29 (addr (value m a d)) (by decide) (by
        change cpuPut (cpuAdvance s80 4) 29 (s80.reg 29 ||| s80.reg 28) = _
        simp (config := {decide := true}) only [s80, s76, s72, putSelf, putOther, regPC, joinWords, value])
      (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
    let s84 := cpuPut (cpuAdvance s80 4) 29 (addr (value m a d))
    have flag84 : s84.reg 29 = s84.reg 10 ↔ value m a d = needle m a := by
      simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, equalWord]
    have taken84 : s84.pc + (12#13).signExtend 64 = pcAt e 96 := by
      rw [H84.pc,pcAt,BitVec.add_assoc];rfl
    have cpu84 : cpuStep s84 (br 29 10 12 .BEQ) = {s84 with pc := pcAt e (if value m a d = needle m a then 96 else 88)} := by
      change (if decide (s84.reg 29 = s84.reg 10) then {s84 with pc := s84.pc + (12#13).signExtend 64} else cpuAdvance s84 4) = _
      simp only [decide_eq_true_eq,flag84,taken84]
      split
      · rfl
      · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
    obtain ⟨u84,step84,H88⟩ := branch (s := s84) H84 (by decide) (by decide) (br 29 10 12 .BEQ) (by decide) (decode84 _ H84.board)
      (retireBeq _ s84 H84.agree H84.board 29 10 12 (by decide) (H84.even (by decide) (by decide))) rfl
      _ cpu84 rfl
    generalize pcAt e (if value m a d = needle m a then 96 else 88) = pc84 at step84 H88
    let s88 := {s84 with pc := pc84}
    change Ready e (if value m a d = needle m a then 96 else 88) u84 s88 at H88
    by_cases eq : value m a d = needle m a
    case pos =>
      simp only [ite_eq_left eq] at H88 ⊢
      have rest := found eq _ _ H88 mem
        (by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut] <;> rfl)
      exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (rest))))))))

    simp only [ite_eq_right eq] at H88 ⊢
    obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (addi 14 14 8)
      (by decide) (decode88 _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
      14 (addr (d+8)) (by decide) (by
        change cpuPut (cpuAdvance s88 4) 14 (s88.reg 14 + addr 8) = _
        simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, cur, ← BitVec.ofNat_add])
      (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
    let s92 := cpuPut (cpuAdvance s88 4) 14 (addr (d+8))
    obtain ⟨u92,step92,H96⟩ := branch H92 (by decide) (by decide) (jump (-36)) (by decide)
      (decode92 _ H92.board) (retireJump _ _ H92.agree H92.board _ (by decide)
        (H92.even (by decide) (by decide))) rfl 56 (by
          change {s92 with pc := s92.pc + _} = _
          rw [H92.pc,pcAt,BitVec.add_assoc];rfl) rfl
    let s96 := {s92 with pc := pcAt e 56}
    have endEq : d+8+8*n = d+8*(n+1) := by omega
    have rest := next eq _ _ H96 mem
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
    exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (rest))))))))))


private theorem beginSearch (ha : admitted e m a) (he : Entry m a)
    (flag : Nat) (tail : List Event) (start n : Nat)
    (fit : (start+228)+8*n ≤ total a) (aligned : start % 4 = 0)
    (offset : u32At m (base a+start) = 228)
    (yes : scan m a (start+228) n = true → Found e m a flag tail)
    (no : scan m a (start+228) n = false → ref m a = 0) :
    Begin e m a flag tail start n := by
  have cap := he.small
  intro initial s40 H40 mem nd buf tag len cut lo hi
  have flag40 : (s40.reg 13).toNat ≤ (s40.reg 16).toNat ↔ False := by
    rw [lo,hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : start < 2^64),Nat.mod_eq_of_lt (by omega : start+228+8*n < 2^64)]
    simp <;> omega
  have taken40 : s40.pc + (84#13).signExtend 64 = pcAt e 124 := by
    rw [H40.pc,pcAt,BitVec.add_assoc];rfl
  have cpu40 : cpuStep s40 (br 16 13 84 .BGEU) = {s40 with pc := pcAt e (if False then 124 else 44)} := by
    change (if decide ((s40.reg 13).toNat ≤ (s40.reg 16).toNat) then {s40 with pc := s40.pc + (84#13).signExtend 64} else cpuAdvance s40 4) = _
    simp only [decide_eq_true_eq,flag40,taken40]
    split
    · rfl
    · exact congrArg (fun p => {s40 with pc := p}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u40,step40,H44⟩ := branch (s := s40) H40 (by decide) (by decide) (br 16 13 84 .BGEU) (by decide) (decode40 _ H40.board)
    (retireBgeu _ s40 H40.agree H40.board 16 13 84 (by decide) (H40.even (by decide) (by decide))) rfl
    _ cpu40 rfl
  generalize pcAt e (if False then 124 else 44) = pc40 at step40 H44
  let s44 := {s40 with pc := pc40}
  change Ready e (if False then 124 else 44) u40 s44 at H44
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (alu 28 11 16 .ADD)
    (by decide) (decode44 _ H44.board) (retireAdd _ _ H44.agree H44.board _ _ _) rfl
    28 (addr (base a+start)) (by decide) (by
      change cpuPut (cpuAdvance s44 4) 28 (s44.reg 11 + s44.reg 16) = _
      simp (config := {decide := true}) only [s44, putSelf, putOther, regPC, buf, lo, offset, ← BitVec.ofNat_add])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 28 (addr (base a+start))
  obtain ⟨u48,step48,H52⟩ := loadShort ha he H48 (by decide) (by decide) mem
    28 28 0 (base a+start) (by
      change s48.reg 28 + addr 0 = _
      simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, show addr 0 = 0#64 from rfl, BitVec.add_zero])
    (by unfold base extent;omega) (by have := he.recordAligned;unfold base;omega)
    (by decide) (by decide) (decode48 _ H48.board)
  let s52 := cpuPut (cpuAdvance s48 4) 28 (addr (u32At m (base a+start)))
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (alu 14 16 28 .ADD)
    (by decide) (decode52 _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    14 (addr (start+228)) (by decide) (by
      change cpuPut (cpuAdvance s52 4) 14 (s52.reg 16 + s52.reg 28) = _
      simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, buf, lo, offset, ← BitVec.ofNat_add])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 14 (addr (start+228))
  have rest := loop ha he flag tail (start+228) n fit (by omega) yes no _ _ H56 mem
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, nd, buf, tag, len, cut, hi] <;> rfl)
  exact step40.pre (step44.pre (step48.pre (step52.pre (rest))))

private theorem later (ha : admitted e m a) (he : Entry m a) (first : scan m a 236 a.first = true) :
    Found e m a 0 (secondLog e m a) := by
  have b : Begin e m a 1 (hitLog e a) (mid a) a.second := by
    apply beginSearch ha he _ _ _ _ (by unfold total;omega) (layout he).2.2.2.1 he.data2
    · intro h
      apply succeed ha he
      simp only [ref,first,h,ite_true]
    · intro h
      simp only [ref,first,h,Bool.false_eq_true,ite_true,ite_false]
  intro initial s96 H96 mem nd buf tag len cut
  have flag96 : s96.reg 15 ≠ s96.reg 0 ↔ False := by
    rw [tag,show s96.reg 0 = 0#64 from rfl];decide
  have taken96 : s96.pc + (20#13).signExtend 64 = pcAt e 116 := by
    rw [H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 15 0 20 .BNE) = {s96 with pc := pcAt e (if False then 116 else 100)} := by
    change (if decide (s96.reg 15 ≠ s96.reg 0) then {s96 with pc := s96.pc + (20#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by decide) (br 15 0 20 .BNE) (by decide) (decode96 _ H96.board)
    (retireBne _ s96 H96.agree H96.board 15 0 20 (by decide) (H96.even (by decide) (by decide))) rfl
    _ cpu96 rfl
  generalize pcAt e (if False then 116 else 100) = pc96 at step96 H100
  let s100 := {s96 with pc := pc96}
  change Ready e (if False then 116 else 100) u96 s100 at H100
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (addi 15 0 1)
    (by decide) (decode100 _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    15 (1#64) (by decide) rfl
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 15 (1#64)
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (addi 16 7 0)
    (by decide) (decode104 _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    16 (addr (mid a)) (by decide) (by
      change cpuPut (cpuAdvance s104 4) 16 (s104.reg 7 + 0#64) = _
      simp (config := {decide := true}) only [s104, putSelf, putOther, regPC, BitVec.add_zero, s100, cut])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 16 (addr (mid a))
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 13 5 0)
    (by decide) (decode108 _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    13 (addr (total a)) (by decide) (by
      change cpuPut (cpuAdvance s108 4) 13 (s108.reg 5 + 0#64) = _
      simp (config := {decide := true}) only [s108, putSelf, putOther, regPC, BitVec.add_zero, s104, s100, len])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 13 (addr (total a))
  obtain ⟨u112,step112,H116⟩ := branch H112 (by decide) (by decide) (jump (-72)) (by decide)
    (decode112 _ H112.board) (retireJump _ _ H112.agree H112.board _ (by decide)
      (H112.even (by decide) (by decide))) rfl 40 (by
        change {s112 with pc := s112.pc + _} = _
        rw [H112.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s116 := {s112 with pc := pcAt e 40}
  have rest := b _ _ H116 mem
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, putSelf, putOther, regPC, nd, buf, tag, len, cut, total] <;> rfl)
  exact step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (rest)))))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  boardEnd : ScalarBoard final.sail
  agreesEnd : StateAgrees e.canRead final.sail final.cpu
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have cap := he.small
  have fit := layout he
  have b : Begin e m a 0 (secondLog e m a) 8 a.first := by
    apply beginSearch ha he _ _ _ _ (by unfold total mid;omega) (by decide) he.data1
    · exact later ha he
    · intro h
      simp only [ref,h,Bool.false_eq_true,ite_false]
  have idx : s0.reg 10 = addr a.index := h.argRegs 0 (by simp [argsList])
  have recPtr : s0.reg 11 = addr a.record := h.argRegs 1 (by simp [argsList])
  obtain ⟨u0,step0,H4⟩ := read ha H0 (by decide) (by decide) 10 a.index 8 idx mem he.indexFit
    he.indexAligned ha.2.2.1 (fun _ w => Or.inl w) 10 0 (by decide) (by decide) (by decide) (by decide) (decode0 _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 10 (addr (needle m a))
  obtain ⟨u4,step4,H8⟩ := read ha H4 (by decide) (by decide) 11 a.record (extent a)
    (by simp (config := {decide := true}) only [s4,putOther,recPtr]) mem he.recordFit
    he.recordAligned ha.2.2.2.1 (fun _ w => Or.inr w) 5 8 (by unfold extent;omega) (by decide) (by decide)
    (by decide) (decode4 _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (u64At m (a.record+8)))
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (addi 11 11 16)
    (by decide) (decode8 _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    11 (addr (base a)) (by decide) (by
      change cpuPut (cpuAdvance s8 4) 11 (s8.reg 11 + addr 16) = _
      simp (config := {decide := true}) only [s8, s4, putSelf, putOther, regPC, recPtr, base, ← BitVec.ofNat_add])
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 11 (addr (base a))
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (addi 6 0 8)
    (by decide) (decode12 _ H12.board) (retireAddi _ _ H12.agree H12.board _ _ _) rfl
    6 (8#64) (by decide) rfl
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (8#64)
  have flag16 : (s16.reg 5).toNat < (s16.reg 6).toNat ↔ False := by
    simp (config := {decide := true}) only [s16, s12, s8, s4, putSelf, putOther, regPC, he.length]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : total a < 2^64)]
    change total a < 8 ↔ False
    simp <;> omega
  have taken16 : s16.pc + (108#13).signExtend 64 = pcAt e 124 := by
    rw [H16.pc,pcAt,BitVec.add_assoc];rfl
  have cpu16 : cpuStep s16 (br 5 6 108 .BLTU) = {s16 with pc := pcAt e (if False then 124 else 20)} := by
    change (if decide ((s16.reg 5).toNat < (s16.reg 6).toNat) then {s16 with pc := s16.pc + (108#13).signExtend 64} else cpuAdvance s16 4) = _
    simp only [decide_eq_true_eq,flag16,taken16]
    split
    · rfl
    · exact congrArg (fun p => {s16 with pc := p}) (advanceAt (s := s16) H16.pc 4)
  obtain ⟨u16,step16,H20⟩ := branch (s := s16) H16 (by decide) (by decide) (br 5 6 108 .BLTU) (by decide) (decode16 _ H16.board)
    (retireBltu _ s16 H16.agree H16.board 5 6 108 (by
      apply access0_of_mod2
      change (s16.pc + (108#13).signExtend 64).toNat % 2 = 0
      rw [taken16,pcAt,pcNat H16.code (by decide)]
      have := H16.code.aligned
      omega)) rfl
    _ cpu16 rfl
  generalize pcAt e (if False then 124 else 20) = pc16 at step16 H20
  let s20 := {s16 with pc := pc16}
  change Ready e (if False then 124 else 20) u16 s20 at H20
  obtain ⟨u20,step20,H24⟩ := loadShort ha he H20 (by decide) (by decide) mem
    6 11 0 (base a) (by
      change s20.reg 11 + addr 0 = _
      simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putSelf, putOther, regPC, show addr 0 = 0#64 from rfl, BitVec.add_zero])
    (by unfold base extent;omega) (by have := he.recordAligned;unfold base;omega)
    (by decide) (by decide) (decode20 _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr (u32At m (base a)))
  obtain ⟨u24,step24,H28⟩ := loadShort ha he H24 (by decide) (by decide) mem
    7 11 4 (base a+4) (by
      change s24.reg 11 + addr 4 = _
      simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, ← BitVec.ofNat_add])
    (by unfold base extent;omega) (by have := he.recordAligned;unfold base;omega)
    (by decide) (by decide) (decode24 _ H24.board)
  let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (u32At m (base a+4)))
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 16 6 0)
    (by decide) (decode28 _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    16 (addr 8) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 16 (s28.reg 6 + 0#64) = _
      simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, BitVec.add_zero, s24, he.off1])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 16 (addr 8)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 13 7 0)
    (by decide) (decode32 _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    13 (addr (mid a)) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 13 (s32.reg 7 + 0#64) = _
      simp (config := {decide := true}) only [s32, putSelf, putOther, regPC, BitVec.add_zero, s28, he.off2])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 13 (addr (mid a))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (addi 15 0 0)
    (by decide) (decode36 _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    15 (0#64) (by decide) rfl
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 15 (0#64)
  have rest := b _ _ H40 mem
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.off1, he.off2, he.length, mid] <;> rfl)
  have run := step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (rest))))))))))

  obtain ⟨f,hw,ret,sys,bd,ag,w,frame⟩ := run
  exact ⟨⟨f,hw,⟨ret,sys⟩,bd,ag,w,frame⟩⟩

end Lantern.Proofs.RISCV64.ProduceInSlashing
