import LanternProofs.RISCV64.NodeEth1Period.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeEth1Period

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Period
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl <;> rfl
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


private structure Ready (e : Env) (p : Preset) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 13 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Preset}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 28) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 112) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 112)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 13 → r ≠ 28 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 112)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 13 ∨ dst = 28)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28)

private theorem read (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 112)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 112)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 112) (room : k+4 ≤ 112 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 112)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish (ha : admitted e m a) (h : Ready e p 108 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 108,quiet e 110] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 108 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode108 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 110 v b := by
    refine ⟨advanceAt (s := s) (i := 108) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y)
  have frag : Fragment e u s v b (quiet e 108) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode110 _ _ bd))


theorem mulhu_product (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
    exact h
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [Sail.BitVec.toNatInt, to_bits_truncate, Sail.get_slice_int,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hmul_int : Int.ofNat x.toNat * Int.ofNat y.toNat = Int.ofNat (x.toNat * y.toNat) := rfl
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1 = 64 := by decide
  rw [hmul_int, hexp129, hexp128, hexp64]
  have hmod129 : Int.ofNat (x.toNat * y.toNat) % ↑(2 ^ 129 : Nat) = Int.ofNat (x.toNat * y.toNat) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
  rw [hmod129, show (Int.ofNat (x.toNat * y.toNat)).toNat = x.toNat * y.toNat from rfl,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hdiv64 : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hdiv64, Nat.mod_eq_of_lt hdiv64]


theorem mul_product (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x * y := by
  have eq : x * y = BitVec.ofInt 64 (x.toInt * y.toInt) := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_setWidth]
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [hexp129, hexp128, hexp64]

  have dvd : (↑(2 ^ 64 : Nat) : Int) ∣ ↑(2 ^ 129 : Nat) := by decide
  have eq' := Int.emod_emod_of_dvd (x.toInt * y.toInt) dvd
  have nn : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  omega


def tailLog (e : Env) (a : Args) := [writeLog e 104 a.out,quiet e 108,quiet e 110]

def safe (m : Lantern.Reference.Memory) (a : Args) := total m a < 2^64
instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (safe m a) :=
  inferInstanceAs (Decidable (total m a < 2^64))

def divideLog (e : Env) (a : Args) :=
  quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: quiet e 88 :: quiet e 92 :: quiet e 96 :: quiet e 100 :: tailLog e a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: readLog e 4 a.duration :: readLog e 8 a.genesis ::
  quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 ::
  quiet e 36 :: quiet e 40 :: quiet e 44 ::
  (if safe m a then divideLog e a else [quiet e 110])

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 104 u s) (mem : s.mem = m) (ok : safe m a)
    (ptr : s.reg 13 = addr a.out) (val : s.reg 5 = pick m a) :
    Runs e m a u s (tailLog e a) := by
  obtain ⟨v,step104,B,w⟩ := write ha h (by decide) (by decide) 5 13 0 a.out (pick m a).toNat
    ((BitVec.add_zero _).trans ptr) (by rw [val];simp [addr]) he.outFits he.outAligned
    ha.2.2.2.2.2 (pick m a).isLt (fun _ hx => hx) (by cases a.preset <;> decide) (decode104 _ _ h.board)
  have transport {p n f} (w : Write s.mem p n f) : Write m p n f := mem ▸ w
  exact step104.pre (finish ha B (post ok (transport w)))

private theorem divide92 {s92 : CPU} (ha : admitted e m a) (he : Entry m a)
    (H92 : Ready e a.preset 92 u s92) (mem : s92.mem = m) (ok : safe m a)
    (ptr : s92.reg 13 = addr a.out) (time : s92.reg 5 = sum m a) (digit : s92.reg 7 = magic) :
    Runs e m a u s92 (quiet e 92 :: quiet e 96 :: quiet e 100 :: tailLog e a) := by
  obtain ⟨u92,step92,H96⟩ := setReg H92 (by decide) (by decide) (shift 5 5 3 .SRLI)
    (by cases a.preset <;> decide) (decode92 _ _ H92.board) (retireSrl _ _ H92.agree H92.board _ _ _) rfl
    5 (sum m a >>> (3 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s92 4) 5 (s92.reg 5 >>> (3 : Nat)) = _
      rw [time])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 5 (sum m a >>> (3 : Nat))
  obtain ⟨u96,step96,H100⟩ := setReg H96 (by decide) (by decide) (mulReg 5 7 mulhuOp)
    (by cases a.preset <;> decide) (decode96 _ _ H96.board) (retireMultiply _ _ H96.agree H96.board _ _ _) rfl
    5 (high (sum m a >>> (3 : Nat)) magic) (by decide) (by
      change cpuPut (cpuAdvance s96 4) 5 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s96.reg 5) (s96.reg 7) .High) = _
      rw [mulhu_product]
      simp (config := {decide := true}) only [s96,putSelf,putOther,digit];rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 5 (high (sum m a >>> (3 : Nat)) magic)
  obtain ⟨u100,step100,H104⟩ := setReg H100 (by decide) (by decide) (shift 5 5 4 .SRLI)
    (by cases a.preset <;> decide) (decode100 _ _ H100.board) (retireSrl _ _ H100.agree H100.board _ _ _) rfl
    5 (pick m a) (by decide) (by
      change cpuPut (cpuAdvance s100 4) 5 (s100.reg 5 >>> (4 : Nat)) = _
      simp (config := {decide := true}) only [s100,putSelf,putOther];rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 5 (pick m a)
  have hptr : s104.reg 13 = addr a.out := by
    simp (config := {decide := true}) only [s104,s100,s96,putSelf,putOther]
    exact ptr
  have last := commit ha he H104 mem ok hptr (by simp (config := {decide := true}) only [s104,putSelf])
  exact step92.pre (step96.pre (step100.pre (last)))

private theorem divide72 {s72 : CPU} (ha : admitted e m a) (he : Entry m a)
    (H72 : Ready e a.preset 72 u s72) (mem : s72.mem = m) (ok : safe m a)
    (ptr : s72.reg 13 = addr a.out) (time : s72.reg 5 = sum m a) (digit : s72.reg 7 = 0x20c49ba000) :
    Runs e m a u s72 (quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: quiet e 88 :: quiet e 92 :: quiet e 96 :: quiet e 100 :: tailLog e a) := by
  obtain ⟨u72,step72,H76⟩ := setReg H72 (by decide) (by decide) (addi 7 7 1507)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    7 (0x20c49ba5e3) (by decide) (by
      change cpuPut (cpuAdvance s72 4) 7 (s72.reg 7 + (1507#12).signExtend 64) = _
      rw [digit];rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (0x20c49ba5e3)
  obtain ⟨u76,step76,H80⟩ := setReg H76 (by decide) (by decide) (shift 7 7 12 .SLLI)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board) (retireSll _ _ H76.agree H76.board _ _ _) rfl
    7 (0x20c49ba5e3000) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 7 (s76.reg 7 <<< (12 : Nat)) = _
      simp (config := {decide := true}) only [s76,putSelf];rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 7 (0x20c49ba5e3000)
  obtain ⟨u80,step80,H84⟩ := setReg H80 (by decide) (by decide) (addi 7 7 1343)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    7 (0x20c49ba5e353f) (by decide) (by
      change cpuPut (cpuAdvance s80 4) 7 (s80.reg 7 + (1343#12).signExtend 64) = _
      simp (config := {decide := true}) only [s80,putSelf];rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 7 (0x20c49ba5e353f)
  obtain ⟨u84,step84,H88⟩ := setReg H84 (by decide) (by decide) (shift 7 7 12 .SLLI)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) (retireSll _ _ H84.agree H84.board _ _ _) rfl
    7 (0x20c49ba5e353f000) (by decide) (by
      change cpuPut (cpuAdvance s84 4) 7 (s84.reg 7 <<< (12 : Nat)) = _
      simp (config := {decide := true}) only [s84,putSelf];rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 7 (0x20c49ba5e353f000)
  obtain ⟨u88,step88,H92⟩ := setReg H88 (by decide) (by decide) (addi 7 7 1999)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    7 (magic) (by decide) (by
      change cpuPut (cpuAdvance s88 4) 7 (s88.reg 7 + (1999#12).signExtend 64) = _
      simp (config := {decide := true}) only [s88,putSelf];rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 7 (magic)
  have hptr : s92.reg 13 = addr a.out := by
    simp (config := {decide := true}) only [s92,s88,s84,s80,s76,putSelf,putOther]
    exact ptr
  have htime : s92.reg 5 = sum m a := by
    simp (config := {decide := true}) only [s92,s88,s84,s80,s76,putSelf,putOther]
    exact time
  have last := divide92 ha he H92 mem ok hptr htime (by simp (config := {decide := true}) only [s92,putSelf])
  exact step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (last)))))

private theorem divide {s48 : CPU} (ha : admitted e m a) (he : Entry m a)
    (H48 : Ready e a.preset 48 u s48) (mem : s48.mem = m) (ok : safe m a)
    (ptr : s48.reg 13 = addr a.out) (time : s48.reg 5 = sum m a) :
    Runs e m a u s48 (divideLog e a) := by
  obtain ⟨u48,step48,H52⟩ := setReg H48 (by decide) (by decide) (addi 7 0 2)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    7 (0x2) (by decide) (by
      change cpuPut (cpuAdvance s48 4) 7 (s48.reg 0 + (2#12).signExtend 64) = _
      rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 7 (0x2)
  obtain ⟨u52,step52,H56⟩ := setReg H52 (by decide) (by decide) (shift 7 7 12 .SLLI)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireSll _ _ H52.agree H52.board _ _ _) rfl
    7 (0x2000) (by decide) (by
      change cpuPut (cpuAdvance s52 4) 7 (s52.reg 7 <<< (12 : Nat)) = _
      simp (config := {decide := true}) only [s52,putSelf];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 7 (0x2000)
  obtain ⟨u56,step56,H60⟩ := setReg H56 (by decide) (by decide) (addi 7 7 197)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    7 (0x20c5) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 7 (s56.reg 7 + (197#12).signExtend 64) = _
      simp (config := {decide := true}) only [s56,putSelf];rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (0x20c5)
  obtain ⟨u60,step60,H64⟩ := setReg H60 (by decide) (by decide) (shift 7 7 12 .SLLI)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board) (retireSll _ _ H60.agree H60.board _ _ _) rfl
    7 (0x20c5000) (by decide) (by
      change cpuPut (cpuAdvance s60 4) 7 (s60.reg 7 <<< (12 : Nat)) = _
      simp (config := {decide := true}) only [s60,putSelf];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 7 (0x20c5000)
  obtain ⟨u64,step64,H68⟩ := setReg H64 (by decide) (by decide) (addi 7 7 2490)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    7 (0x20c49ba) (by decide) (by
      change cpuPut (cpuAdvance s64 4) 7 (s64.reg 7 + (2490#12).signExtend 64) = _
      simp (config := {decide := true}) only [s64,putSelf];rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 7 (0x20c49ba)
  obtain ⟨u68,step68,H72⟩ := setReg H68 (by decide) (by decide) (shift 7 7 12 .SLLI)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireSll _ _ H68.agree H68.board _ _ _) rfl
    7 (0x20c49ba000) (by decide) (by
      change cpuPut (cpuAdvance s68 4) 7 (s68.reg 7 <<< (12 : Nat)) = _
      simp (config := {decide := true}) only [s68,putSelf];rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 7 (0x20c49ba000)
  have hptr : s72.reg 13 = addr a.out := by
    simp (config := {decide := true}) only [s72,s68,s64,s60,s56,s52,putSelf,putOther]
    exact ptr
  have htime : s72.reg 5 = sum m a := by
    simp (config := {decide := true}) only [s72,s68,s64,s60,s56,s52,putSelf,putOther]
    exact time
  have last := divide72 ha he H72 mem ok hptr htime (by simp (config := {decide := true}) only [s72,putSelf])
  exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (last))))))

private theorem choose (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 44 u s) (mem : s.mem = m) (ptr : s.reg 13 = addr a.out)
    (time : s.reg 5 = sum m a) (err : s.reg 28 = flag m a) (status : s.reg 10 = 4) :
    Runs e m a u s (quiet e 44 :: (if safe m a then divideLog e a else [quiet e 110])) := by
  have cond : s.reg 28 = 0#64 ↔ safe m a := by rw [err];exact flag_ok m a
  have cpu : cpuStep s (br 28 0 66 .BNE) =
      {s with pc := pcAt e (if safe m a then 48 else 110)} := by
    have fall : (cpuAdvance s 4).pc = pcAt e 48 := advanceAt (s := s) (i := 44) h.pc 4
    have jump : s.pc + (66#13).signExtend 64 = pcAt e 110 := by
      rw [h.pc,pcAt,pcAt,BitVec.add_assoc];rfl
    change (if decide (s.reg 28 ≠ 0#64) then
      {s with pc := s.pc + (66#13).signExtend 64} else cpuAdvance s 4) = _
    rw [jump]
    by_cases ok : safe m a <;> simp only [decide_eq_true_eq,ne_eq,cond,ok,not_true_eq_false,
      not_false_eq_true,ite_true,ite_false]
    exact congrArg (fun p => {s with pc := p}) fall
  obtain ⟨v,first,B⟩ := branch h (by decide) (by decide) _ (by cases a.preset <;> decide) (decode44 _ _ h.board)
    (retireBne _ _ h.agree h.board _ _ _ (by decide) (h.even (by decide) (by decide))) rfl _ cpu rfl
  apply first.pre
  by_cases ok : safe m a
  · simp only [ok,ite_true] at B ⊢
    exact divide (s48 := {s with pc := pcAt e 48}) ha he B mem ok ptr time
  · simp only [ok,ite_false] at B ⊢
    apply close ha B _ (by decide) (by decide) (by decide) (by cases a.preset <;> decide) (decode110 _ _ B.board)
    change Post m a (s.reg 10).toNat s.mem
    rw [mem,status]
    exact rollback (Nat.le_of_not_lt ok)

private theorem checkSum {s28 : CPU} (ha : admitted e m a) (he : Entry m a)
    (H28 : Ready e a.preset 28 u s28) (mem : s28.mem = m) (ptr : s28.reg 13 = addr a.out)
    (lo : s28.reg 5 = low m a) (hi : s28.reg 28 = upper m a)
    (g : s28.reg 7 = addr (u64At m a.genesis)) :
    Runs e m a u s28 (quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 ::
      (if safe m a then divideLog e a else [quiet e 110])) := by
  obtain ⟨u28,step28,H32⟩ := setReg H28 (by decide) (by decide) (alu 5 5 7 .ADD)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireAdd _ _ H28.agree H28.board _ _ _) rfl
    5 (sum m a) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 5 (s28.reg 5 + s28.reg 7) = _
      rw [lo,g];rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (sum m a)
  obtain ⟨u32,step32,H36⟩ := setReg H32 (by decide) (by decide) (alu 7 5 7 .SLTU)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireSLTU _ _ H32.agree H32.board _ _ _) rfl
    7 (carry m a) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 7 (if (s32.reg 5).toNat < (s32.reg 7).toNat then 1 else 0) = _
      simp (config := {decide := true}) only [s32,putSelf,putOther,g,Lantern.Reference.NodeEth1Period.word,carry])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 7 (carry m a)
  obtain ⟨u36,step36,H40⟩ := setReg H36 (by decide) (by decide) (alu 28 28 7 .OR)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireOr _ _ H36.agree H36.board _ _ _) rfl
    28 (flag m a) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 28 (s36.reg 28 ||| s36.reg 7) = _
      simp (config := {decide := true}) only [s36,s32,putSelf,putOther,hi,flag])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 28 (flag m a)
  obtain ⟨u40,step40,H44⟩ := setReg H40 (by decide) (by decide) (addi 10 0 4)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    10 (4) (by decide) (by
      change cpuPut (cpuAdvance s40 4) 10 (s40.reg 0 + (4#12).signExtend 64) = _
      rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 10 (4)
  have last := choose ha he H44 mem (by
    simp (config := {decide := true}) only [s44,s40,s36,s32,putSelf,putOther]
    exact ptr) (by simp (config := {decide := true}) only [s44,s40,s36,s32,putSelf,putOther]) (by simp (config := {decide := true}) only [s44,s40,putSelf,putOther]) (by simp (config := {decide := true}) only [s44,putSelf,putOther])
  exact step28.pre (step32.pre (step36.pre (step40.pre (last))))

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
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  obtain ⟨u0,step0,B⟩ := read ha H (by decide) (by decide) 10 a.slot 8
    (h.argRegs 0 (by simp [argsList])) (funext h.memory) he.slotFits he.slotAligned ha.2.2.1
    (fun _ hx => Or.inl hx) 5 0 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H.board)
  let b := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.slot+0)))
  obtain ⟨u4,step4,C⟩ := read ha B (by decide) (by decide) 11 a.duration 8
    ((B.unchanged 11 (by decide)).trans (h.argRegs 1 (by simp [argsList]))) (funext h.memory) he.durationFits he.durationAligned ha.2.2.2.1
    (fun _ hx => Or.inr (Or.inl hx)) 6 0 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ B.board)
  let c := cpuPut (cpuAdvance b 4) 6 (addr (u64At m (a.duration+0)))
  obtain ⟨u8,step8,D⟩ := read ha C (by decide) (by decide) 12 a.genesis 8
    ((C.unchanged 12 (by decide)).trans (h.argRegs 2 (by simp [argsList]))) (funext h.memory) he.genesisFits he.genesisAligned ha.2.2.2.2.1
    (fun _ hx => Or.inr (Or.inr hx)) 7 0 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode8 _ _ C.board)
  let d := cpuPut (cpuAdvance c 4) 7 (addr (u64At m (a.genesis+0)))

  have slot : d.reg 5 = addr (u64At m a.slot) := by
    simp (config := {decide := true}) only [d,c,b,putSelf,putOther,Nat.add_zero]
  have sh : (BitVec.ofNat 6 (amount a.preset)).toNat = amount a.preset := by cases a.preset <;> decide
  obtain ⟨u12,step12,F⟩ := setReg D (by decide) (by decide) (shift 5 5 (BitVec.ofNat 6 (amount a.preset)) .SRLI)
    (by cases a.preset <;> decide) (decode12 _ _ D.board) (retireSrl _ _ D.agree D.board _ _ _) rfl
    5 (shifted m a) (by decide) (by
      change cpuPut (cpuAdvance d 4) 5 (d.reg 5 >>> (BitVec.ofNat 6 (amount a.preset)).toNat) = _
      rw [slot,sh];rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨D.pc,D.sp,rfl,rfl⟩)
  let f := cpuPut (cpuAdvance d 4) 5 (shifted m a)

  obtain ⟨u16,step16,H20⟩ := setReg F (by decide) (by decide) (shift 5 5 (BitVec.ofNat 6 (amount a.preset)) .SLLI)
    (by cases a.preset <;> decide) (decode16 _ _ F.board) (retireSll _ _ F.agree F.board _ _ _) rfl
    5 (aligned m a) (by decide) (by
      change cpuPut (cpuAdvance f 4) 5 (f.reg 5 <<< (BitVec.ofNat 6 (amount a.preset)).toNat) = _
      rw [sh]
      simp (config := {decide := true}) only [f,putSelf,aligned];rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨F.pc,F.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance f 4) 5 (aligned m a)
  obtain ⟨u20,step20,H24⟩ := setReg H20 (by decide) (by decide) (mulReg 28 6 mulhuOp)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireMultiply _ _ H20.agree H20.board _ _ _) rfl
    28 (upper m a) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s20.reg 5) (s20.reg 6) .High) = _
      rw [mulhu_product]
      simp (config := {decide := true}) only [s20,f,d,c,putSelf,Nat.add_zero,putOther]; rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 28 (upper m a)
  obtain ⟨u24,step24,H28⟩ := setReg H24 (by decide) (by decide) (mulReg 5 6 mulOp)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireMultiply _ _ H24.agree H24.board _ _ _) rfl
    5 (low m a) (by decide) (by
      change cpuPut (cpuAdvance s24 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s24.reg 5) (s24.reg 6) .Low) = _
      rw [mul_product]
      simp (config := {decide := true}) only [s24,s20,f,d,c,putSelf,Nat.add_zero,putOther]; rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 5 (low m a)
  have ptr : s28.reg 13 = addr a.out := by
    simp (config := {decide := true}) only [s28,s24,s20,f,d,c,b,putOther]
    exact h.argRegs 3 (by simp [argsList])
  have last := checkSum ha he H28 (funext h.memory) ptr
    (by simp (config := {decide := true}) only [s28,putSelf])
    (by simp (config := {decide := true}) only [s28,s24,putSelf,putOther])
    (by simp (config := {decide := true}) only [s28,s24,s20,f,d,putSelf,putOther,Nat.add_zero])
  obtain ⟨out,walk,ret,sys,ok⟩ :=
    step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (last)))))))
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeEth1Period
