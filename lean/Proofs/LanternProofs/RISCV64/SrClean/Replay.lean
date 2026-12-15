import LanternProofs.RISCV64.SrClean.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.SrClean

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SrClean
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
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
private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬contract.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    have hw := hs.window.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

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
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56 ∨ off = 64 ∨ off = 72 ∨ off = 80 ∨ off = 88 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 13 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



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

private theorem Ready.unchanged (h : Ready e k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 28) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 76) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 13 → r ≠ 28 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 13 ∨ dst = 28)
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
    (even : k%2 = 0) (lim : k+4 ≤ 76)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16)
    (small : rd = 5)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by subst rd;decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 76)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed e.canRead e.base post := by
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


private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+2 ≤ 76) (room : k+4 ≤ 76 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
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

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish (ha : admitted e m a) (h : Ready e 72 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 72,quiet e 74] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 72 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode72 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 74 v b := by
    refine ⟨advanceAt (s := s) (i := 72) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y)
  have frag : Fragment e u s v b (quiet e 72) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode74 _ bd))

def clearLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 52,quiet e 72,quiet e 74]
  | j,n+1 => quiet e 52 :: writeLog e 56 (atWord a j) :: quiet e 60 :: quiet e 64 :: quiet e 68 ::
      clearLog e a (j+1) n

def levels (e : Env) (a : Args) (n : Nat) : List Event :=
  quiet e 12 ::
    (if n < 2 then quiet e 40 :: writeLog e 44 a.count :: writeLog e 48 a.old ::
       clearLog e a 0 (bitmapWords a.leaves)
     else quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: quiet e 36 ::
       levels e a ((n+1)/2))
termination_by n
decreasing_by omega

def footprint (e : Env) (a : Args) :=
  readLog e 0 a.capacity :: quiet e 4 :: quiet e 8 :: levels e a a.leaves


private theorem clear (ha : admitted e m a) (he : Entry m a) (n j : Nat)
    (total : j+n = bitmapWords a.leaves) (h : Ready e 52 u s)
    (len : s.reg 6 = addr n) (ptr : s.reg 13 = addr (atWord a j)) (done : Cleared m a j s.mem) :
    Runs e m a u s (clearLog e a j n) := by
  induction n generalizing j s u with
  | _ =>
    have bound := wordBound he
    have jump : s.pc + (20#13).signExtend 64 = pcAt e 72 := by
      rw [h.pc,pcAt,pcAt,BitVec.add_assoc];rfl
    rw [clearLog]
    first
    | (have eq : cpuStep s (br 6 0 20 .BEQ) = {s with pc := pcAt e 72} := by
         change (if decide (s.reg 6 = s.reg 0) then
           {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
         rw [len,jump];rfl
       obtain ⟨v,first,B⟩ := branch h (by decide) (by decide) _ (by decide) (decode52 _ h.board)
         (retireBeq _ _ h.agree h.board _ _ _ (by decide) (h.even (by decide) (by decide))) rfl 72 eq rfl
       rw [Nat.add_zero] at total
       rw [total] at done
       exact first.pre (finish ha B ⟨done.done he,done.frame⟩))
    | (rename_i n ih
       have ne : s.reg 6 ≠ s.reg 0 := by
         rw [len]
         intro h
         have eq := congrArg BitVec.toNat h
         rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
         change n+1 = 0 at eq
         omega
       have eq : cpuStep s (br 6 0 20 .BEQ) = {s with pc := pcAt e 56} := by
         change (if decide (s.reg 6 = s.reg 0) then
           {s with pc := s.pc + (20#13).signExtend 64} else cpuAdvance s 4) = _
         simp only [decide_eq_true_eq,ne,ite_false]
         exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := 52) h.pc 4)
       obtain ⟨v,first,B⟩ := branch h (by decide) (by decide) _ (by decide) (decode52 _ h.board)
         (retireBeq _ _ h.agree h.board _ _ _ (by decide) (h.even (by decide) (by decide))) rfl 56 eq rfl
       have lt : j < bitmapWords a.leaves := by omega
       have win : RAMWindow (addr (atWord a j)) 8 := by
         unfold atWord
         rw [show addr (a.dirty+j*8) = addr a.dirty + addr (j*8) from BitVec.ofNat_add ..]
         exact ha.2.2.2.2.2.offset (by unfold extent;omega : j*8+8 ≤ extent a)
       obtain ⟨u56,step56,C,w⟩ := write ha B (by decide) (by decide) 0 13 0 (atWord a j) 0
         ((BitVec.add_zero _).trans ptr) rfl (fitsWord he lt) (by have := he.dirtyAlign;unfold atWord;omega)
         win (by decide) (allowWord lt) (by decide) (decode56 _ B.board)
       let c := {cpuAdvance {s with pc := pcAt e 56} 4 with mem := store64Mem s.mem (addr (atWord a j)) 0}
       obtain ⟨u60,step60,D⟩ := setReg C (by decide) (by decide) (addi 13 13 8)
         (by decide) (decode60 _ C.board) (retireAddi _ _ C.agree C.board _ _ _) rfl
         13 (addr (atWord a (j+1))) (by decide) (by change cpuPut (cpuAdvance c 4) 13 (c.reg 13 + addr 8) = _;rw [show c.reg 13 = _ from ptr,← BitVec.ofNat_add,atNext];rfl)
         (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨C.pc,C.sp,rfl,rfl⟩)
       let d := cpuPut (cpuAdvance c 4) 13 (addr (atWord a (j+1)))
       have size : d.reg 6 = addr (n+1) := (putOther c 4 13 6 (addr (atWord a (j+1))) (by decide)).trans len
       obtain ⟨u64,step64,F⟩ := setReg D (by decide) (by decide) (addi 6 6 (-1))
         (by decide) (decode64 _ D.board) (retireAddi _ _ D.agree D.board _ _ _) rfl
         6 (addr n) (by decide) (by change cpuPut (cpuAdvance d 4) 6 (d.reg 6 + (-1#64)) = _;rw [size,show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add ..,BitVec.add_assoc];exact congrArg (cpuPut (cpuAdvance d 4) 6) (BitVec.add_zero _))
         (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨D.pc,D.sp,rfl,rfl⟩)
       let f := cpuPut (cpuAdvance d 4) 6 (addr n)
       have go : cpuStep f (br 0 0 (-16) .BEQ) = {f with pc := pcAt e 52} := by
         have pc : f.pc = pcAt e 68 := F.pc
         simp only [cpuStep,lantern_store_size.cpuStep,br,decide_true,ite_true,pc,pcAt]
         rw [BitVec.add_assoc];rfl
       obtain ⟨u68,step68,Z⟩ := branch F (by decide) (by decide) _ (by decide) (decode68 _ F.board)
         (retireBeq _ _ F.agree F.board _ _ _ (by decide) (F.even (by decide) (by decide))) rfl 52 go rfl
       have rest := ih (j+1) (by omega) Z (putSelf d 4 6 _ (by decide))
         ((putOther d 4 6 13 (addr n) (by decide)).trans (putSelf c 4 13 _ (by decide))) (done.next he lt w)
       exact first.pre (step56.pre (step60.pre (step64.pre (step68.pre rest)))))


private theorem reset (ha : admitted e m a) (he : Entry m a) (h : Ready e 40 u s)
    (mem : s.mem = m) (ptr : s.reg 13 = addr a.dirty) (sum : s.reg 6 + s.reg 5 = addr (bitmapWords a.leaves)) :
    Runs e m a u s (quiet e 40 :: writeLog e 44 a.count :: writeLog e 48 a.old ::
      clearLog e a 0 (bitmapWords a.leaves)) := by
  obtain ⟨u40,step40,B⟩ := setReg h (by decide) (by decide) (alu 6 6 5 .ADD)
    (by decide) (decode40 _ h.board) (retireAdd _ _ h.agree h.board _ _ _) rfl
    6 (addr (bitmapWords a.leaves)) (by decide) (by change cpuPut (cpuAdvance s 4) 6 (s.reg 6 + s.reg 5) = _;rw [sum])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let b := cpuPut (cpuAdvance s 4) 6 (addr (bitmapWords a.leaves))

  have p : s.reg 11 = addr a.count := (h.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  have q : s.reg 12 = addr a.old := (h.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  have count : b.reg 11 = addr a.count := by simp (config := {decide := true}) only [b,putOther,p]
  have old : b.reg 12 = addr a.old := by simp (config := {decide := true}) only [b,putOther,q]
  obtain ⟨u44,step44,C,w⟩ := write ha B (by decide) (by decide) 0 11 0 a.count 0
    ((BitVec.add_zero _).trans count) rfl he.countFit he.countAlign ha.2.2.2.1
    (by decide) (fun _ hx => Or.inl hx) (by decide) (decode44 _ B.board)
  obtain ⟨u48,step48,D,v⟩ := write ha C (by decide) (by decide) 0 12 0 a.old 0
    ((BitVec.add_zero _).trans old) rfl he.oldFit he.oldAlign ha.2.2.2.2.1
    (by decide) (fun _ hx => Or.inr (Or.inl hx)) (by decide) (decode48 _ C.board)
  have len : b.reg 6 = addr (bitmapWords a.leaves) := putSelf s 4 6 _ (by decide)
  have loc : b.reg 13 = addr (atWord a 0) := by simp (config := {decide := true}) only [b,putOther,atWord,Nat.zero_mul,Nat.add_zero,ptr]
  have w' : Write m a.count 0 (store64Mem s.mem (addr a.count) (addr 0)) := by rw [← mem];exact w
  have rest := clear ha he (bitmapWords a.leaves) 0 (Nat.zero_add _) D len loc (start he w' v)
  exact step40.pre (step44.pre (step48.pre rest))

private theorem visit (ha : admitted e m a) (he : Entry m a) (n acc : Nat) (le : n ≤ a.leaves)
    (total : acc + bitmapWords n = bitmapWords a.leaves)
    (h : Ready e 12 u s) (mem : s.mem = m)
    (ptr : s.reg 13 = addr a.dirty) (two : s.reg 7 = addr 2)
    (cur : s.reg 5 = addr n) (sum : s.reg 6 = addr acc) :
    Runs e m a u s (levels e a n) := by
  induction n using Nat.strongRecOn generalizing acc u s with
  | ind n ih =>
  have bound := leafBound he
  have landing : s.pc + (28#13).signExtend 64 = pcAt e 40 := by
    rw [h.pc,pcAt,pcAt,BitVec.add_assoc];rfl
  have even : Sail.BitVec.access (s.pc + (28#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have hb := h.code.aligned
    rw [landing,pcAt,pcNat h.code (by decide)]
    omega
  have cpu : cpuStep s (br 5 7 28 .BLTU) =
      {s with pc := pcAt e (if n < 2 then 40 else 16)} := by
    have fall : (cpuAdvance s 4).pc = pcAt e 16 := advanceAt (s := s) (i := 12) h.pc 4
    have x : (s.reg 5).toNat = n := by rw [cur,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have y : (s.reg 7).toNat = 2 := by rw [two];rfl
    change (if decide ((s.reg 5).toNat < (s.reg 7).toNat) then
      {s with pc := s.pc + (28#13).signExtend 64} else cpuAdvance s 4) = _
    rw [x,y,landing]
    simp only [decide_eq_true_eq]
    split <;> first | rfl | exact congrArg (fun p => {s with pc := p}) fall
  obtain ⟨u12,step12,B⟩ := branch h (by decide) (by decide) _ (by decide) (decode12 _ h.board)
    (retireBltu _ _ h.agree h.board _ _ _ even) rfl _ cpu rfl
  rw [levels]
  by_cases small : n < 2
  · rw [ite_eq_left small] at step12 B ⊢
    rw [lastLevel n small] at total
    have final : s.reg 6 + s.reg 5 = addr (bitmapWords a.leaves) := by rw [sum,cur,← BitVec.ofNat_add,total]
    exact step12.pre (reset ha he B mem ptr final)
  rw [ite_eq_right small] at step12 B ⊢
  let b := {s with pc := pcAt e 16}
  obtain ⟨u16,step16,C⟩ := setReg B (by decide) (by decide) (addi 28 5 63)
    (by decide) (decode16 _ B.board) (retireAddi _ _ B.agree B.board _ _ _) rfl
    28 (addr (n+63)) (by decide) (by change cpuPut (cpuAdvance b 4) 28 (b.reg 5 + addr 63) = _;rw [show b.reg 5 = _ from cur,← BitVec.ofNat_add])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance b 4) 28 (addr (n+63))
  obtain ⟨u20,step20,D⟩ := setReg C (by decide) (by decide) (shift 28 28 6 .SRLI)
    (by decide) (decode20 _ C.board) (retireSrl _ _ C.agree C.board _ _ _) rfl
    28 (addr ((n+63)/64)) (by decide) (by change cpuPut (cpuAdvance c 4) 28 (c.reg 28 >>> 6) = _;rw [show c.reg 28 = addr (n+63) from putSelf b 4 28 _ (by decide),shr _ _ (by omega)])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨C.pc,C.sp,rfl,rfl⟩)
  let d := cpuPut (cpuAdvance c 4) 28 (addr ((n+63)/64))

  have prev : d.reg 6 = addr acc := by simp (config := {decide := true}) only [d,c,putOther];exact sum
  have term : d.reg 28 = addr ((n+63)/64) := putSelf c 4 28 _ (by decide)
  obtain ⟨u24,step24,F⟩ := setReg D (by decide) (by decide) (alu 6 6 28 .ADD)
    (by decide) (decode24 _ D.board) (retireAdd _ _ D.agree D.board _ _ _) rfl
    6 (addr (acc+(n+63)/64)) (by decide) (by change cpuPut (cpuAdvance d 4) 6 (d.reg 6 + d.reg 28) = _;rw [prev,term,← BitVec.ofNat_add])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨D.pc,D.sp,rfl,rfl⟩)
  let f := cpuPut (cpuAdvance d 4) 6 (addr (acc+(n+63)/64))

  have size : f.reg 5 = addr n := by simp (config := {decide := true}) only [f,d,c,putOther];exact cur
  obtain ⟨u28,step28,G⟩ := setReg F (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode28 _ F.board) (retireAddi _ _ F.agree F.board _ _ _) rfl
    5 (addr (n+1)) (by decide) (by change cpuPut (cpuAdvance f 4) 5 (f.reg 5 + addr 1) = _;rw [size,← BitVec.ofNat_add])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨F.pc,F.sp,rfl,rfl⟩)
  let g := cpuPut (cpuAdvance f 4) 5 (addr (n+1))
  obtain ⟨u32,step32,K⟩ := setReg G (by decide) (by decide) (shift 5 5 1 .SRLI)
    (by decide) (decode32 _ G.board) (retireSrl _ _ G.agree G.board _ _ _) rfl
    5 (addr ((n+1)/2)) (by decide) (by change cpuPut (cpuAdvance g 4) 5 (g.reg 5 >>> 1) = _;rw [show g.reg 5 = addr (n+1) from putSelf f 4 5 _ (by decide),shr _ _ (by omega)])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨G.pc,G.sp,rfl,rfl⟩)
  let k := cpuPut (cpuAdvance g 4) 5 (addr ((n+1)/2))
  have go : cpuStep k (br 0 0 (-24) .BEQ) = {k with pc := pcAt e 12} := by
    have pc : k.pc = pcAt e 36 := K.pc
    simp only [cpuStep,lantern_store_size.cpuStep,br,decide_true,ite_true,pc,pcAt]
    rw [BitVec.add_assoc];rfl
  obtain ⟨u36,step36,Z⟩ := branch K (by decide) (by decide) _ (by decide) (decode36 _ K.board)
    (retireBeq _ _ K.agree K.board _ _ _ (by decide) (K.even (by decide) (by decide))) rfl 12 go rfl

  rw [moreLevels n (by omega)] at total
  have loc : k.reg 13 = addr a.dirty := by simp (config := {decide := true}) only [k,g,f,d,c,putOther];exact ptr
  have constant : k.reg 7 = addr 2 := by simp (config := {decide := true}) only [k,g,f,d,c,putOther];exact two
  have now : k.reg 6 = addr (acc+(n+63)/64) := by simp (config := {decide := true}) only [k,g,f,putOther,putSelf]
  have rest := ih ((n+1)/2) (by omega) (acc+(n+63)/64) (by omega) (by omega) Z mem loc constant
    (putSelf g 4 5 _ (by decide)) now
  exact step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre rest))))))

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
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  obtain ⟨u0,step0,B⟩ := read ha H (by decide) (by decide) 10 a.capacity 8
    (h.argRegs 0 (by simp [argsList])) (funext h.memory) he.capFit he.capAlign ha.2.2.1
    (fun _ hx => hx) 5 0 (by decide) (by decide) rfl (by decide) (decode0 _ H.board)
  let b := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.capacity+0)))
  obtain ⟨u4,step4,C⟩ := setReg B (by decide) (by decide) (addi 6 0 0)
    (by decide) (decode4 _ B.board) (retireAddi _ _ B.agree B.board _ _ _) rfl
    6 (addr 0) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance b 4) 6 (addr 0)
  obtain ⟨u8,step8,D⟩ := setReg C (by decide) (by decide) (addi 7 0 2)
    (by decide) (decode8 _ C.board) (retireAddi _ _ C.agree C.board _ _ _) rfl
    7 (addr 2) (by decide) rfl
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨C.pc,C.sp,rfl,rfl⟩)
  let d := cpuPut (cpuAdvance c 4) 7 (addr 2)

  have ptr : d.reg 13 = addr a.dirty := by
    simp (config := {decide := true}) only [d,c,b,putOther]
    exact h.argRegs 3 (by simp [argsList])
  have len : d.reg 5 = addr a.leaves := by
    simp (config := {decide := true}) only [d,c,b,putOther,putSelf,Nat.add_zero,he.capEq]
  have sum : d.reg 6 = addr 0 := by simp (config := {decide := true}) only [d,c,putOther,putSelf]
  have rest := visit ha he a.leaves 0 (by omega) (Nat.zero_add _) D (funext h.memory) ptr
    (putSelf c 4 7 _ (by decide)) len sum
  obtain ⟨f,walk,ret,sys,post⟩ := step0.pre (step4.pre (step8.pre rest))
  exact ⟨⟨f,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.SrClean
