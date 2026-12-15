import LanternProofs.RISCV64.NextForkEpoch.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NextForkEpoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NextForkEpoch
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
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


private structure Ready (e : Env) (p : Fork) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 13 → r ≠ 17 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Fork}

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 104) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 13 → r ≠ 17 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst = 13 ∨ dst = 17 ∨ dst = 30 ∨ dst = 31)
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

private theorem read (ha : admitted e m a) (h : Ready e a.fork k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 104)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd = 13 ∨ rd = 17 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half a.fork k) = false) (dec : Dec32 a.fork u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.fork (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.fork k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 104)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.fork k) = false) (dec : Dec32 a.fork u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.fork (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed a.fork e.canRead e.base post := by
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 104) (room : k+4 ≤ 104 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 210000
private theorem finish (ha : admitted e m a) (h : Ready e p 100 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 100,quiet e 102] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 100 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode100 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 102 v b := by
    refine ⟨advanceAt (s := s) (i := 100) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 100) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode102 _ _ bd))



def finishLog (e : Env) (a : Args) := [writeLog e 96 a.out,quiet e 100,quiet e 102]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.fork 96 u s) (mem : s.mem = m) (val : s.reg 13 = addr (ref m a)) :
    Runs e m a u s (finishLog e a) := by
  have ptr : s.reg 12 = addr a.out :=
    (h.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList,ComputeForkVersion.argsList]))
  obtain ⟨v,step96,B,w⟩ := write ha h (by decide) (by decide) 13 12 0 a.out (ref m a)
    ((BitVec.add_zero _).trans ptr) val he.outFits he.outAligned
    ha.2.2.2.2 (refBound ..) (fun _ hx => hx) (by cases a.fork <;> decide) (decode96 _ _ h.board)
  have transport {p n f} (w : Write s.mem p n f) : Write m p n f := mem ▸ w
  exact step96.pre (finish ha B (post (transport w)))

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl


def walkLogEnd (e : Env) (a : Args) := quiet e 72 :: finishLog e a

def walkLogBody (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (floor d b : Nat) (tail : List Event) :=
  readLog e 40 (a.config+d) :: quiet e 44 :: (if value m a d < floor then tail else quiet e 48 :: (if epoch m a < value m a d then
    quiet e 52 :: (if value m a d < b then quiet e 56 :: tail else tail) else tail))

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor : Nat)
    (tail : List Event) : Nat → Nat → Nat → List Event
  | _, 0, _ => quiet e 36 :: tail
  | d, n+1, b => quiet e 36 :: walkLogBody e m a floor d b (quiet e 60 :: quiet e 64 :: quiet e 68 ::
      walkLog e m a floor tail (d+16) n
      (improve (epoch m a) floor (value m a d) b))

def walkLogResume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  quiet e 72 :: (if a.fork.number = 0 then finishLog e a else quiet e 76 :: quiet e 80 :: quiet e 84 ::
      quiet e 88 :: quiet e 92 :: walkLog e m a 0 (walkLogEnd e a) 16 a.fork.number b)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.epoch) :: quiet e 4 :: quiet e 8 ::
      readLog e 12 (a.config+96) :: readLog e 16 (a.config+400) :: quiet e 20 ::
      quiet e 24 :: (if u64At m (a.config+400) ≤ limit a.fork then [] else [quiet e 28]) ++
    quiet e 32 :: walkLog e m a (fulu m a)
    (walkLogResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor second : Nat)
    (tail : List Event) (d n b : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.fork 36 u s → s.mem = m →
    s.reg 10 = addr (epoch m a) → s.reg 13 = addr b → s.reg 14 = addr second → s.reg 15 = addr floor →
    s.reg 16 = addr n → s.reg 17 = addr (a.config+d) →
    Runs e m a u s (walkLog e m a floor tail d n b)

private theorem advance (floor second d n b : Nat) (tail : List Event)
    (next : Chain e m a floor second tail (d+16) n b)
    {s60 : CPU} (H60 : Ready e a.fork 60 u s60) (mem : s60.mem = m)
    (ep : s60.reg 10 = addr (epoch m a)) (best : s60.reg 13 = addr b)
    (mode : s60.reg 14 = addr second) (low : s60.reg 15 = addr floor)
    (left : s60.reg 16 = addr (n+1)) (ptr : s60.reg 17 = addr (a.config+d)) :
    Runs e m a u s60 (quiet e 60 :: quiet e 64 :: quiet e 68 ::
      walkLog e m a floor tail (d+16) n b) := by
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (addi 17 17 16)
    (by cases a.fork <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    17 (addr (a.config+(d+16))) (by decide) (by
      change cpuPut _ 17 (s60.reg 17 + 16#64) = _
      rw [ptr,show addr (a.config+d) + 16#64 = addr (a.config+d+16) from (BitVec.ofNat_add ..).symm,
        Nat.add_assoc])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 17 (addr (a.config+(d+16)))
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (addi 16 16 4095)
    (by cases a.fork <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    16 (addr n) (by decide) (by
      change cpuPut _ 16 (s64.reg 16 + (-1#64)) = _
      have x : s64.reg 16 = addr (n+1) := (putOther _ _ _ _ _ (by decide)).trans left
      rw [x,show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..,BitVec.add_assoc,
        show 1#64 + -1#64 = 0#64 from rfl,BitVec.add_zero])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 16 (addr n)
  have flag68 : s68.reg 0 = s68.reg 0 ↔ True := by
    simp
  have taken68 : s68.pc + (8160#13).signExtend 64 = pcAt e 36 := by
    rw [H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 0 0 8160 .BEQ) = {s68 with pc := pcAt e (if True then 36 else 72)} := by
    change (if decide (s68.reg 0 = s68.reg 0) then {s68 with pc := s68.pc + (8160#13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,flag68,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 0 0 8160 .BEQ) (by cases a.fork <;> decide) (decode68 _ _ H68.board)
    (retireBeq _ s68 H68.agree H68.board 0 0 8160 (by decide) (H68.even (by decide) (by decide))) rfl
    _ cpu68 rfl
  generalize pcAt e (if True then 36 else 72) = pc68 at step68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e a.fork (if True then 36 else 72) u68 s72 at H72
  rw [ite_true] at H72
  have rest := next H72 mem
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, best] <;> rfl)
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, low] <;> rfl)
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, ptr] <;> rfl)
  exact step60.pre (step64.pre (step68.pre (rest)))

private theorem inspect (ha : admitted e m a) (he : Entry m a) (floor second d n b : Nat) (tail : List Event)
    (fit : d+16*(n+1) ≤ 1928) (al : d%8 = 0) (fl : floor < 2^64) (bound : b < 2^64)
    (next : Chain e m a floor second tail (d+16) n (improve (epoch m a) floor (value m a d) b))
    {s40 : CPU} (H40 : Ready e a.fork 40 u s40) (mem : s40.mem = m)
    (ep : s40.reg 10 = addr (epoch m a)) (best : s40.reg 13 = addr b)
    (mode : s40.reg 14 = addr second) (low : s40.reg 15 = addr floor)
    (left : s40.reg 16 = addr (n+1)) (ptr : s40.reg 17 = addr (a.config+d)) :
    Runs e m a u s40 (walkLogBody e m a floor d b (quiet e 60 :: quiet e 64 :: quiet e 68 ::
      walkLog e m a floor tail (d+16) n (improve (epoch m a) floor (value m a d) b))) := by
  have fnat : (addr floor).toNat = floor := Nat.mod_eq_of_lt fl
  have bn : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  have vn : (addr (value m a d)).toNat = value m a d := NodeWindow.word ..
  have en : (addr (epoch m a)).toNat = epoch m a := NodeWindow.word ..
  unfold walkLogBody
  unfold improve at next ⊢
  obtain ⟨u40,step40,H44⟩ := read (s := s40) ha H40 (by decide) (by decide)
    17 a.config 1928 d mem he.configFit
    (by have := he.configAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    5 (by omega) 0 (by
      rw [ptr];exact BitVec.add_zero _)
    (by decide) (by cases a.fork <;> decide) (decode40 _ _ H40.board)
  let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (u64At m (a.config+d)))
  have v : s44.reg 5 = addr (value m a d) := putSelf _ _ _ _ (by decide)
  have f : s44.reg 15 = addr floor := by simp (config := {decide := true}) only [s44, putSelf, putOther, regPC, low]
  have flag44 : (s44.reg 5).toNat < (s44.reg 15).toNat ↔ value m a d < floor := by
    rw [v,f,vn,fnat]
  have taken44 : s44.pc + (16#13).signExtend 64 = pcAt e 60 := by
    rw [H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 5 15 16 .BLTU) = {s44 with pc := pcAt e (if value m a d < floor then 60 else 48)} := by
    change (if decide ((s44.reg 5).toNat < (s44.reg 15).toNat) then {s44 with pc := s44.pc + (16#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by decide) (br 5 15 16 .BLTU) (by cases a.fork <;> decide) (decode44 _ _ H44.board)
    (retireBltu _ s44 H44.agree H44.board 5 15 16 (by
      apply access0_of_mod2
      change (s44.pc + (16#13).signExtend 64).toNat % 2 = 0
      rw [taken44,pcAt,pcNat H44.code (by decide)]
      have := H44.code.aligned
      omega)) rfl
    _ cpu44 rfl
  generalize pcAt e (if value m a d < floor then 60 else 48) = pc44 at step44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e a.fork (if value m a d < floor then 60 else 48) u44 s48 at H48
  by_cases c44 : value m a d < floor
  case pos =>
    rw [ite_eq_left c44] at H48
    simp only [ite_eq_left c44] at next ⊢
    have rest := advance floor second d n _ tail next H48 mem
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, ep] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, best] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, mode] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, low] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, ptr] <;> rfl)
    exact step40.pre (step44.pre (rest))

  rw [ite_eq_right c44] at H48
  simp only [ite_eq_right c44] at next ⊢
  have ep48 : s48.reg 10 = addr (epoch m a) := by simp (config := {decide := true}) only [s48, s44, putSelf, putOther, regPC, ep]
  have flag48 : (s48.reg 5).toNat ≤ (s48.reg 10).toNat ↔ ¬ epoch m a < value m a d := by
    rw [ep48,en,show s48.reg 5 = addr (value m a d) from v,vn,Nat.not_lt]
  have taken48 : s48.pc + (12#13).signExtend 64 = pcAt e 60 := by
    rw [H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 10 5 12 .BGEU) = {s48 with pc := pcAt e (if ¬ epoch m a < value m a d then 60 else 52)} := by
    change (if decide ((s48.reg 5).toNat ≤ (s48.reg 10).toNat) then {s48 with pc := s48.pc + (12#13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,flag48,taken48]
    split
    · rfl
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u48,step48,H52⟩ := branch (s := s48) H48 (by decide) (by decide) (br 10 5 12 .BGEU) (by cases a.fork <;> decide) (decode48 _ _ H48.board)
    (retireBgeu _ s48 H48.agree H48.board 10 5 12 (by decide) (H48.even (by decide) (by decide))) rfl
    _ cpu48 rfl
  generalize pcAt e (if ¬ epoch m a < value m a d then 60 else 52) = pc48 at step48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e a.fork (if ¬ epoch m a < value m a d then 60 else 52) u48 s52 at H52
  by_cases c48 : epoch m a < value m a d
  case neg =>
    rw [ite_eq_left c48] at H52
    simp only [ite_eq_right c48] at next ⊢
    have rest := advance floor second d n _ tail next H52 mem
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, ep] <;> rfl)
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, best] <;> rfl)
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, mode] <;> rfl)
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, low] <;> rfl)
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, ptr] <;> rfl)
    exact step40.pre (step44.pre (step48.pre (rest)))

  rw [ite_eq_right (fun h => h c48)] at H52
  simp only [ite_eq_left c48] at next ⊢
  have best52 : s52.reg 13 = addr b := by simp (config := {decide := true}) only [s52, s48, s44, putSelf, putOther, regPC, best]
  have flag52 : (s52.reg 13).toNat ≤ (s52.reg 5).toNat ↔ ¬ value m a d < b := by
    rw [best52,bn,show s52.reg 5 = addr (value m a d) from v,vn,Nat.not_lt]
  have taken52 : s52.pc + (8#13).signExtend 64 = pcAt e 60 := by
    rw [H52.pc,pcAt,BitVec.add_assoc];rfl
  have cpu52 : cpuStep s52 (br 5 13 8 .BGEU) = {s52 with pc := pcAt e (if ¬ value m a d < b then 60 else 56)} := by
    change (if decide ((s52.reg 13).toNat ≤ (s52.reg 5).toNat) then {s52 with pc := s52.pc + (8#13).signExtend 64} else cpuAdvance s52 4) = _
    simp only [decide_eq_true_eq,flag52,taken52]
    split
    · rfl
    · exact congrArg (fun p => {s52 with pc := p}) (advanceAt (s := s52) H52.pc 4)
  obtain ⟨u52,step52,H56⟩ := branch (s := s52) H52 (by decide) (by decide) (br 5 13 8 .BGEU) (by cases a.fork <;> decide) (decode52 _ _ H52.board)
    (retireBgeu _ s52 H52.agree H52.board 5 13 8 (by decide) (H52.even (by decide) (by decide))) rfl
    _ cpu52 rfl
  generalize pcAt e (if ¬ value m a d < b then 60 else 56) = pc52 at step52 H56
  let s56 := {s52 with pc := pc52}
  change Ready e a.fork (if ¬ value m a d < b then 60 else 56) u52 s56 at H56
  by_cases smaller : value m a d < b
  case neg =>
    rw [ite_eq_left smaller] at H56
    simp only [ite_eq_right smaller,Nat.min_eq_left (Nat.le_of_not_gt smaller)] at next ⊢
    have rest := advance floor second d n _ tail next H56 mem
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, ep] <;> rfl)
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, best] <;> rfl)
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, mode] <;> rfl)
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, low] <;> rfl)
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s56, s52, s48, s44, putSelf, putOther, regPC, ptr] <;> rfl)
    exact step40.pre (step44.pre (step48.pre (step52.pre (rest))))

  rw [ite_eq_right (fun h => h smaller)] at H56
  simp only [ite_eq_left smaller,Nat.min_eq_right (Nat.le_of_lt smaller)] at next ⊢
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 13 5 0)
    (by cases a.fork <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    13 (addr (value m a d)) (by decide) (by
      change cpuPut _ 13 (s56.reg 5 + 0#64) = _
      rw [BitVec.add_zero,show s56.reg 5 = addr (value m a d) from v])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 13 (addr (value m a d))
  have rest := advance floor second d n _ tail next H60 mem
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, best] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, low] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, putSelf, putOther, regPC, ptr] <;> rfl)
  exact step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (rest)))))


private def Exit (e : Env) (m : Lantern.Reference.Memory) (a : Args) (second : Nat) (tail : List Event) (b : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.fork 72 u s → s.mem = m → s.reg 10 = addr (epoch m a) → s.reg 13 = addr b → s.reg 14 = addr second →
    Runs e m a u s tail

private theorem loop (ha : admitted e m a) (he : Entry m a) (floor second d n b : Nat) (tail : List Event)
    (fit : d+16*n ≤ 1928) (al : d%8 = 0) (fl : floor < 2^64) (bound : b < 2^64)
    (done : Exit e m a second tail (scan m a floor d n b)) : Chain e m a floor second tail d n b := by
  induction n generalizing d b with
  | zero =>
    intro u s36 H36 mem ep best mode low left ptr
    rw [walkLog]
    have flag36 : s36.reg 16 = s36.reg 0 ↔ True := by
      rw [left,show s36.reg 0 = 0 from rfl];decide
    have taken36 : s36.pc + (36#13).signExtend 64 = pcAt e 72 := by
      rw [H36.pc,pcAt,BitVec.add_assoc];rfl
    have cpu36 : cpuStep s36 (br 16 0 36 .BEQ) = {s36 with pc := pcAt e (if True then 72 else 40)} := by
      change (if decide (s36.reg 16 = s36.reg 0) then {s36 with pc := s36.pc + (36#13).signExtend 64} else cpuAdvance s36 4) = _
      simp only [decide_eq_true_eq,flag36,taken36]
      split
      · rfl
      · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
    obtain ⟨u36,step36,H40⟩ := branch (s := s36) H36 (by decide) (by decide) (br 16 0 36 .BEQ) (by cases a.fork <;> decide) (decode36 _ _ H36.board)
      (retireBeq _ s36 H36.agree H36.board 16 0 36 (by decide) (H36.even (by decide) (by decide))) rfl
      _ cpu36 rfl
    generalize pcAt e (if True then 72 else 40) = pc36 at step36 H40
    let s40 := {s36 with pc := pc36}
    change Ready e a.fork (if True then 72 else 40) u36 s40 at H40
    rw [ite_true] at H40
    exact step36.pre (done H40 mem ep best mode)
  | succ n ih =>
    intro u s36 H36 mem ep best mode low left ptr
    have small : n+1 < 2^64 := by omega
    rw [walkLog]
    rw [scan] at done
    have rest : Chain e m a floor second tail (d+16) n (improve (epoch m a) floor (value m a d) b) := ih (d+16) _ (by omega) (by omega) (improveBound bound ..) done
    have flag36 : s36.reg 16 = s36.reg 0 ↔ False := by
      rw [left,show s36.reg 0 = 0 from rfl,← BitVec.toNat_inj,
        show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt small]
      change (n+1=0) ↔ False
      simp
    have taken36 : s36.pc + (36#13).signExtend 64 = pcAt e 72 := by
      rw [H36.pc,pcAt,BitVec.add_assoc];rfl
    have cpu36 : cpuStep s36 (br 16 0 36 .BEQ) = {s36 with pc := pcAt e (if False then 72 else 40)} := by
      change (if decide (s36.reg 16 = s36.reg 0) then {s36 with pc := s36.pc + (36#13).signExtend 64} else cpuAdvance s36 4) = _
      simp only [decide_eq_true_eq,flag36,taken36]
      split
      · rfl
      · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
    obtain ⟨u36,step36,H40⟩ := branch (s := s36) H36 (by decide) (by decide) (br 16 0 36 .BEQ) (by cases a.fork <;> decide) (decode36 _ _ H36.board)
      (retireBeq _ s36 H36.agree H36.board 16 0 36 (by decide) (H36.even (by decide) (by decide))) rfl
      _ cpu36 rfl
    generalize pcAt e (if False then 72 else 40) = pc36 at step36 H40
    let s40 := {s36 with pc := pc36}
    change Ready e a.fork (if False then 72 else 40) u36 s40 at H40
    rw [ite_false] at H40
    exact step36.pre (inspect ha he floor second d n b tail fit al fl bound rest
      H40 mem ep best mode low left ptr)

private theorem last (ha : admitted e m a) (he : Entry m a) : Exit e m a 0 (walkLogEnd e a) (ref m a) := by
  intro u s72 H72 mem _ best mode
  have flag72 : s72.reg 14 = s72.reg 0 ↔ True := by
    rw [mode,show s72.reg 0 = 0 from rfl];decide
  have taken72 : s72.pc + (24#13).signExtend 64 = pcAt e 96 := by
    rw [H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu72 : cpuStep s72 (br 14 0 24 .BEQ) = {s72 with pc := pcAt e (if True then 96 else 76)} := by
    change (if decide (s72.reg 14 = s72.reg 0) then {s72 with pc := s72.pc + (24#13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,flag72,taken72]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u72,step72,H76⟩ := branch (s := s72) H72 (by decide) (by decide) (br 14 0 24 .BEQ) (by cases a.fork <;> decide) (decode72 _ _ H72.board)
    (retireBeq _ s72 H72.agree H72.board 14 0 24 (by decide) (H72.even (by decide) (by decide))) rfl
    _ cpu72 rfl
  generalize pcAt e (if True then 96 else 76) = pc72 at step72 H76
  let s76 := {s72 with pc := pc72}
  change Ready e a.fork (if True then 96 else 76) u72 s76 at H76
  rw [ite_true] at H76
  exact step72.pre (commit ha he H76 mem best)

private theorem resume (ha : admitted e m a) (he : Entry m a) (b : Nat) (bound : b < 2^64)
    (correct : scan m a 0 16 a.fork.number b = ref m a) :
    Exit e m a a.fork.number (walkLogResume e m a b) b := by
  intro u s72 H72 mem ep best mode
  have boundFork := forkBound a.fork
  have fnat : (addr a.fork.number).toNat = a.fork.number := Nat.mod_eq_of_lt (by omega)
  unfold walkLogResume
  have flag72 : s72.reg 14 = s72.reg 0 ↔ a.fork.number = 0 := by
    rw [mode,show s72.reg 0 = 0 from rfl,← BitVec.toNat_inj,fnat];rfl
  have taken72 : s72.pc + (24#13).signExtend 64 = pcAt e 96 := by
    rw [H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu72 : cpuStep s72 (br 14 0 24 .BEQ) = {s72 with pc := pcAt e (if a.fork.number = 0 then 96 else 76)} := by
    change (if decide (s72.reg 14 = s72.reg 0) then {s72 with pc := s72.pc + (24#13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,flag72,taken72]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u72,step72,H76⟩ := branch (s := s72) H72 (by decide) (by decide) (br 14 0 24 .BEQ) (by cases a.fork <;> decide) (decode72 _ _ H72.board)
    (retireBeq _ s72 H72.agree H72.board 14 0 24 (by decide) (H72.even (by decide) (by decide))) rfl
    _ cpu72 rfl
  generalize pcAt e (if a.fork.number = 0 then 96 else 76) = pc72 at step72 H76
  let s76 := {s72 with pc := pc72}
  change Ready e a.fork (if a.fork.number = 0 then 96 else 76) u72 s76 at H76
  by_cases z : a.fork.number = 0
  case pos =>
    rw [z,scan] at correct
    simp only [ite_eq_left z]
    rw [ite_eq_left z] at H76
    rw [correct] at best
    exact step72.pre (commit ha he H76 mem best)
  simp only [ite_eq_right z]
  have next : Chain e m a 0 0 (walkLogEnd e a) 16 a.fork.number b :=
    loop ha he 0 0 16 _ b (walkLogEnd e a) (by omega) (by decide) (by decide) bound
      (by rw [correct]; exact last ha he)
  rw [ite_eq_right z] at H76
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (addi 16 14 0)
    (by cases a.fork <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    16 (addr a.fork.number) (by decide) (by
      change cpuPut _ 16 (s76.reg 14 + 0#64) = _
      rw [BitVec.add_zero,show s76.reg 14 = addr a.fork.number from mode])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 16 (addr a.fork.number)
  obtain ⟨u80,step80,H84⟩ := setReg (s := s80) H80 (by decide) (by decide) (addi 14 0 0)
    (by cases a.fork <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    14 (0) (by decide) rfl
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 14 (0)
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (addi 15 0 0)
    (by cases a.fork <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    15 (0) (by decide) rfl
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 15 (0)
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (addi 17 11 16)
    (by cases a.fork <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    17 (addr (a.config+16)) (by decide) (by
      change cpuPut _ 17 (s88.reg 11 + 16#64) = _
      have cfg : s88.reg 11 = addr a.config :=
        (H88.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList,ComputeForkVersion.argsList]))
      rw [cfg,show addr a.config + 16#64 = addr (a.config+16) from (BitVec.ofNat_add ..).symm])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 17 (addr (a.config+16))
  have flag92 : s92.reg 0 = s92.reg 0 ↔ True := by
    simp
  have taken92 : s92.pc + (8136#13).signExtend 64 = pcAt e 36 := by
    rw [H92.pc,pcAt,BitVec.add_assoc];rfl
  have cpu92 : cpuStep s92 (br 0 0 8136 .BEQ) = {s92 with pc := pcAt e (if True then 36 else 96)} := by
    change (if decide (s92.reg 0 = s92.reg 0) then {s92 with pc := s92.pc + (8136#13).signExtend 64} else cpuAdvance s92 4) = _
    simp only [decide_eq_true_eq,flag92,taken92]
    split
    · rfl
    · exact congrArg (fun p => {s92 with pc := p}) (advanceAt (s := s92) H92.pc 4)
  obtain ⟨u92,step92,H96⟩ := branch (s := s92) H92 (by decide) (by decide) (br 0 0 8136 .BEQ) (by cases a.fork <;> decide) (decode92 _ _ H92.board)
    (retireBeq _ s92 H92.agree H92.board 0 0 8136 (by decide) (H92.even (by decide) (by decide))) rfl
    _ cpu92 rfl
  generalize pcAt e (if True then 36 else 96) = pc92 at step92 H96
  let s96 := {s92 with pc := pc92}
  change Ready e a.fork (if True then 36 else 96) u92 s96 at H96
  rw [ite_true] at H96
  have rest := next H96 mem
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC, best] <;> rfl)
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC] <;> rfl)
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC] <;> rfl)
      (by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, s76, putSelf, putOther, regPC] <;> rfl)
  exact step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (rest))))))

private theorem initScan (ha : admitted e m a) (he : Entry m a) {s32 : CPU} (H32 : Ready e a.fork 32 u s32) (mem : s32.mem = m)
    (ep : s32.reg 10 = addr (epoch m a)) (best : s32.reg 13 = addr future)
    (mode : s32.reg 14 = addr a.fork.number) (low : s32.reg 15 = addr (fulu m a))
    (left : s32.reg 16 = addr (count m a)) :
    Runs e m a u s32 (quiet e 32 :: walkLog e m a (fulu m a) (walkLogResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future) := by
  let v := scan m a (fulu m a) 408 (count m a) future
  have cv : scan m a 0 16 a.fork.number v = ref m a := (ref_eq m a).symm
  have vb : v < 2^64 := scanBound _ _ _ _ _ _ (by decide)
  have fit := countBound m a
  have start : Chain e m a (fulu m a) a.fork.number (walkLogResume e m a v) 408 (count m a) future :=
    loop ha he _ _ _ _ _ (walkLogResume e m a v) (by omega) (by decide)
      (SeenSize.u64At_lt ..) (by decide) (resume ha he v vb cv)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 17 11 408)
    (by cases a.fork <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    17 (addr (a.config+408)) (by decide) (by
      change cpuPut _ 17 (s32.reg 11 + 408#64) = _
      have cfg : s32.reg 11 = addr a.config :=
        (H32.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList,ComputeForkVersion.argsList]))
      rw [cfg,show addr a.config + 408#64 = addr (a.config+408) from (BitVec.ofNat_add ..).symm])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 17 (addr (a.config+408))
  exact step32.pre (start H36 mem
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, ep] <;> rfl)
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, best] <;> rfl)
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, mode] <;> rfl)
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, low] <;> rfl)
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC] <;> rfl))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

private theorem capCount (ha : admitted e m a) (he : Entry m a) {s24 : CPU} (H24 : Ready e a.fork 24 u s24) (mem : s24.mem = m)
    (ep : s24.reg 10 = addr (epoch m a)) (best : s24.reg 13 = addr future)
    (mode : s24.reg 14 = addr a.fork.number) (low : s24.reg 15 = addr (fulu m a))
    (num : s24.reg 16 = addr (u64At m (a.config+400))) (cap : s24.reg 5 = addr (limit a.fork)) :
    Runs e m a u s24 (quiet e 24 :: (if u64At m (a.config+400) ≤ limit a.fork then [] else [quiet e 28]) ++ quiet e 32 :: walkLog e m a (fulu m a) (walkLogResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future) := by
  have lnat : (addr (limit a.fork)).toNat = limit a.fork := by cases a.fork <;> decide
  have flag24 : (s24.reg 16).toNat ≤ (s24.reg 5).toNat ↔ u64At m (a.config+400) ≤ limit a.fork := by
    rw [cap,num,NodeWindow.word,lnat]
  have taken24 : s24.pc + (8#13).signExtend 64 = pcAt e 32 := by
    rw [H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu24 : cpuStep s24 (br 5 16 8 .BGEU) = {s24 with pc := pcAt e (if u64At m (a.config+400) ≤ limit a.fork then 32 else 28)} := by
    change (if decide ((s24.reg 16).toNat ≤ (s24.reg 5).toNat) then {s24 with pc := s24.pc + (8#13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,flag24,taken24]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u24,step24,H28⟩ := branch (s := s24) H24 (by decide) (by decide) (br 5 16 8 .BGEU) (by cases a.fork <;> decide) (decode24 _ _ H24.board)
    (retireBgeu _ s24 H24.agree H24.board 5 16 8 (by decide) (H24.even (by decide) (by decide))) rfl
    _ cpu24 rfl
  generalize pcAt e (if u64At m (a.config+400) ≤ limit a.fork then 32 else 28) = pc24 at step24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e a.fork (if u64At m (a.config+400) ≤ limit a.fork then 32 else 28) u24 s28 at H28
  by_cases ok : u64At m (a.config+400) ≤ limit a.fork
  case pos =>
    rw [ite_eq_left ok] at H28
    simp only [ite_eq_left ok,List.nil_append]
    have rest := initScan ha he H28 mem
        (by simp (config := {decide := true}) only [s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_left ok] <;> rfl)
        (by simp (config := {decide := true}) only [s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_left ok] <;> rfl)
        (by simp (config := {decide := true}) only [s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_left ok] <;> rfl)
        (by simp (config := {decide := true}) only [s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_left ok] <;> rfl)
        (by simp (config := {decide := true}) only [s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_left ok] <;> rfl)
    exact step24.pre (rest)

  rw [ite_eq_right ok] at H28
  simp only [ite_eq_right ok,List.cons_append,List.nil_append]
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 16 5 0)
    (by cases a.fork <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    16 (addr (limit a.fork)) (by decide) (by
      change cpuPut _ 16 (s28.reg 5 + 0#64) = _
      rw [BitVec.add_zero,show s28.reg 5 = addr (limit a.fork) from cap])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 16 (addr (limit a.fork))
  have rest := initScan ha he H32 mem
      (by simp (config := {decide := true}) only [s32, s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_right (Nat.le_of_not_ge ok)] <;> rfl)
      (by simp (config := {decide := true}) only [s32, s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_right (Nat.le_of_not_ge ok)] <;> rfl)
      (by simp (config := {decide := true}) only [s32, s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_right (Nat.le_of_not_ge ok)] <;> rfl)
      (by simp (config := {decide := true}) only [s32, s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_right (Nat.le_of_not_ge ok)] <;> rfl)
      (by simp (config := {decide := true}) only [s32, s28, ep, best, mode, low, num, cap, putSelf, putOther, regPC, fulu, epoch, count, Nat.min_eq_right (Nat.le_of_not_ge ok)] <;> rfl)
  exact step24.pre (step28.pre (rest))

private theorem setup (ha : admitted e m a) (he : Entry m a) {s12 : CPU} (H12 : Ready e a.fork 12 u s12) (mem : s12.mem = m)
    (ep : s12.reg 10 = addr (epoch m a)) (best : s12.reg 13 = addr future)
    (mode : s12.reg 14 = addr a.fork.number) :
    Runs e m a u s12 (readLog e 12 (a.config+96) :: readLog e 16 (a.config+400) :: quiet e 20 ::
      quiet e 24 :: (if u64At m (a.config+400) ≤ limit a.fork then [] else [quiet e 28]) ++ quiet e 32 :: walkLog e m a (fulu m a) (walkLogResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future) := by
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by decide)
    11 a.config 1928 96 mem he.configFit
    (by have := he.configAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    15 (by omega) 96 (by
      have cfg : s12.reg 11 = addr a.config :=
        (H12.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList,ComputeForkVersion.argsList]))
      rw [cfg,show addr (a.config+96) = addr a.config + addr 96 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.fork <;> decide) (decode12 _ _ H12.board)
  let s16 := cpuPut (cpuAdvance s12 4) 15 (addr (u64At m (a.config+96)))
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    11 a.config 1928 400 mem he.configFit
    (by have := he.configAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    16 (by omega) 400 (by
      have cfg : s16.reg 11 = addr a.config :=
        (H16.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList,ComputeForkVersion.argsList]))
      rw [cfg,show addr (a.config+400) = addr a.config + addr 400 from BitVec.ofNat_add ..] <;> rfl)
    (by decide) (by cases a.fork <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 16 (addr (u64At m (a.config+400)))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (addi 5 0 (BitVec.ofNat 12 (limit a.fork)))
    (by cases a.fork <;> decide) (decode20 _ _ H20.board) (retireAddi _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (limit a.fork)) (by decide) (by
      change cpuPut _ 5 (s20.reg 0 + _) = _
      rw [show s20.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.fork <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (limit a.fork))
  have rest := capCount ha he H24 mem
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s20, s16, ep, best, mode, putSelf, putOther, regPC, fulu, epoch] <;> rfl)
  exact step12.pre (step16.pre (step20.pre (rest)))

private theorem boot (ha : admitted e m a) (he : Entry m a) {s0 : CPU} (H0 : Ready e a.fork 0 u s0) (mem : s0.mem = m)
    (arg : s0.reg 10 = addr a.epoch) :
    Runs e m a u s0 (footprint e m a) := by
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    10 a.epoch 8 0 mem he.epochFit
    (by have := he.epochAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    10 (by omega) 0 (by
      rw [show s0.reg 10 = addr a.epoch from arg];exact BitVec.add_zero _)
    (by decide) (by cases a.fork <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 10 (addr (u64At m a.epoch))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 13 0 4095)
    (by cases a.fork <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    13 (addr future) (by decide) (by
      change cpuPut _ 13 (s4.reg 0 + _) = _
      rw [show s4.reg 0 = 0#64 from rfl,BitVec.zero_add]
      rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 13 (addr future)
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.fork.number))
    (by cases a.fork <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    14 (addr a.fork.number) (by decide) (by
      change cpuPut _ 14 (s8.reg 0 + _) = _
      rw [show s8.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.fork <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 14 (addr a.fork.number)
  have rest := setup ha he H12 mem
      (by simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC, epoch] <;> rfl)
      (by simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC, epoch] <;> rfl)
  exact step0.pre (step4.pre (step8.pre (rest)))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed a.fork e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.fork 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have whole := boot ha he H0 mem (h.argRegs 0 (by simp [argsList,ComputeForkVersion.argsList]))
  obtain ⟨out,walk,ret,sys,ok⟩ := whole
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NextForkEpoch
