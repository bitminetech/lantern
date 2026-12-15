import LanternProofs.RISCV64.NodeWindow.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeWindow

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeWindow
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

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 48) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 48)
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

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 48)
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
    (even : k%2 = 0) (lim : k+4 ≤ 48)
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
    (even : k%2 = 0) (lim : k+4 ≤ 48)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 48) (room : k+4 ≤ 48 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 48)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish (ha : admitted e m a) (h : Ready e p 44 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 44,quiet e 46] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 44 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode44 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 46 v b := by
    refine ⟨advanceAt (s := s) (i := 44) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y)
  have frag : Fragment e u s v b (quiet e 44) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode46 _ _ bd))


def tailLog (e : Env) (a : Args) := [writeLog e 40 a.out,quiet e 44,quiet e 46]

def takeFork (m : Lantern.Reference.Memory) (a : Args) :=
  earliest m a < u64At m a.activation

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (takeFork m a) :=
  inferInstanceAs (Decidable (earliest m a < u64At m a.activation))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: readLog e 4 a.epochs :: readLog e 8 a.activation ::
  quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 ::
  (if takeFork m a then quiet e 36 :: tailLog e a else tailLog e a)

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 40 u s) (mem : s.mem = m)
    (ptr : s.reg 13 = addr a.out) (val : s.reg 5 = pick m a) :
    Runs e m a u s (tailLog e a) := by
  obtain ⟨v,step40,B,w⟩ := write ha h (by decide) (by decide) 5 13 0 a.out (pick m a).toNat
    ((BitVec.add_zero _).trans ptr) (by rw [val];simp [addr]) he.outFits he.outAligned
    ha.2.2.2.2.2 (pick m a).isLt (fun _ hx => hx) (by cases a.preset <;> decide) (decode40 _ _ h.board)
  have transport {p n f} (w : Write s.mem p n f) : Write m p n f := mem ▸ w
  exact step40.pre (finish ha B (post (transport w)))

private theorem choose (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 32 u s) (mem : s.mem = m) (ptr : s.reg 13 = addr a.out)
    (cut : s.reg 5 = sat (shifted m a) (addr (u64At m a.epochs)))
    (fork : s.reg 7 = addr (u64At m a.activation)) :
    Runs e m a u s (quiet e 32 :: (if takeFork m a then quiet e 36 :: tailLog e a else tailLog e a)) := by
  have cond : (s.reg 7).toNat ≤ (s.reg 5).toNat ↔ ¬takeFork m a := by
    rw [fork,cut,sat_word,shifted,BitVec.toNat_ushiftRight]
    simp only [Lantern.Reference.NodeWindow.word,takeFork,earliest,epoch,Nat.not_lt]
  have cpu : cpuStep s (br 5 7 8 .BGEU) =
      {s with pc := pcAt e (if takeFork m a then 36 else 40)} := by
    have fall : (cpuAdvance s 4).pc = pcAt e 36 := advanceAt (s := s) (i := 32) h.pc 4
    have jump : s.pc + (8#13).signExtend 64 = pcAt e 40 := by
      rw [h.pc,pcAt,pcAt,BitVec.add_assoc];rfl
    change (if decide ((s.reg 7).toNat ≤ (s.reg 5).toNat) then
      {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    rw [jump]
    by_cases ok : takeFork m a <;> simp only [decide_eq_true_eq,cond,ok,not_true_eq_false,
      not_false_eq_true,ite_true,ite_false]
    exact congrArg (fun p => {s with pc := p}) fall
  obtain ⟨v,first,B⟩ := branch h (by decide) (by decide) _ (by cases a.preset <;> decide) (decode32 _ _ h.board)
    (retireBgeu _ _ h.agree h.board _ _ _ (by decide) (h.even (by decide) (by decide))) rfl _ cpu rfl
  have eq : pick m a = if takeFork m a then s.reg 7 else s.reg 5 := by
    rw [pick,larger,← cut,← fork]
    have test : (s.reg 5).toNat < (s.reg 7).toNat ↔ takeFork m a := by rw [← Nat.not_le,cond];simp
    simp only [test]
  by_cases ok : takeFork m a
  · rw [ite_eq_left ok] at first B eq ⊢
    let b := {s with pc := pcAt e 36}
    obtain ⟨u36,step36,C⟩ := setReg B (by decide) (by decide) (addi 5 7 0)
      (by cases a.preset <;> decide) (decode36 _ _ B.board) (retireAddi _ _ B.agree B.board _ _ _) rfl
      5 (s.reg 7) (by decide) (by change cpuPut (cpuAdvance b 4) 5 (s.reg 7 + 0#64) = _;rw [BitVec.add_zero])
      (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
    let c := cpuPut (cpuAdvance b 4) 5 (s.reg 7)

    have out : c.reg 13 = addr a.out := (putOther b 4 5 13 (s.reg 7) (by decide)).trans ptr
    have got : c.reg 5 = pick m a := (putSelf b 4 5 _ (by decide)).trans eq.symm
    exact first.pre (step36.pre (commit ha he C mem out got))
  · rw [ite_eq_right ok] at first B eq ⊢
    exact first.pre (commit ha he B mem ptr eq.symm)

private theorem mask (x y : Addr) :
    (x - y) &&& ((if x.toNat < y.toNat then (1 : Addr) else 0) + (-1#64)) = sat x y := by
  unfold sat
  split
  · change (x-y) &&& 0#64 = 0
    simp
  · change (x-y) &&& (~~~(0#64)) = x-y
    exact BitVec.and_allOnes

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
  obtain ⟨u4,step4,C⟩ := read ha B (by decide) (by decide) 11 a.epochs 8
    ((B.unchanged 11 (by decide)).trans (h.argRegs 1 (by simp [argsList]))) (funext h.memory) he.epochsFits he.epochsAligned ha.2.2.2.1
    (fun _ hx => Or.inr (Or.inl hx)) 6 0 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ B.board)
  let c := cpuPut (cpuAdvance b 4) 6 (addr (u64At m (a.epochs+0)))
  obtain ⟨u8,step8,D⟩ := read ha C (by decide) (by decide) 12 a.activation 8
    ((C.unchanged 12 (by decide)).trans (h.argRegs 2 (by simp [argsList]))) (funext h.memory) he.activationFits he.activationAligned ha.2.2.2.2.1
    (fun _ hx => Or.inr (Or.inr hx)) 7 0 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode8 _ _ C.board)
  let d := cpuPut (cpuAdvance c 4) 7 (addr (u64At m (a.activation+0)))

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

  let x := shifted m a
  let y := addr (u64At m a.epochs)
  let flag : Addr := if x.toNat < y.toNat then 1 else 0
  have epochVal : f.reg 5 = x := putSelf d 4 5 _ (by decide)
  have len : f.reg 6 = y := by simp (config := {decide := true}) only [f,d,c,y,putOther,putSelf,Nat.add_zero]
  obtain ⟨u16,step16,G⟩ := setReg F (by decide) (by decide) (alu 28 5 6 .SLTU)
    (by cases a.preset <;> decide) (decode16 _ _ F.board) (retireSLTU _ _ F.agree F.board _ _ _) rfl
    28 (flag) (by decide) (by
      change cpuPut (cpuAdvance f 4) 28 (if (f.reg 5).toNat < (f.reg 6).toNat then 1 else 0) = _
      rw [epochVal,len])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨F.pc,F.sp,rfl,rfl⟩)
  let g := cpuPut (cpuAdvance f 4) 28 (flag)
  obtain ⟨u20,step20,J⟩ := setReg G (by decide) (by decide) (alu 5 5 6 .SUB)
    (by cases a.preset <;> decide) (decode20 _ _ G.board) (retireSUB _ _ G.agree G.board _ _ _) rfl
    5 (x-y) (by decide) (by
      change cpuPut (cpuAdvance g 4) 5 (g.reg 5 - g.reg 6) = _
      simp (config := {decide := true}) only [g,putOther,epochVal,len];rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨G.pc,G.sp,rfl,rfl⟩)
  let j := cpuPut (cpuAdvance g 4) 5 (x-y)
  obtain ⟨u24,step24,K⟩ := setReg J (by decide) (by decide) (addi 28 28 (-1))
    (by cases a.preset <;> decide) (decode24 _ _ J.board) (retireAddi _ _ J.agree J.board _ _ _) rfl
    28 (flag+(-1#64)) (by decide) (by
      change cpuPut (cpuAdvance j 4) 28 (j.reg 28 + (-1#64)) = _
      simp (config := {decide := true}) only [j,g,putSelf,putOther];rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨J.pc,J.sp,rfl,rfl⟩)
  let k := cpuPut (cpuAdvance j 4) 28 (flag+(-1#64))
  obtain ⟨u28,step28,Z⟩ := setReg K (by decide) (by decide) (alu 5 5 28 .AND)
    (by cases a.preset <;> decide) (decode28 _ _ K.board) (retireAND _ _ K.agree K.board _ _ _) rfl
    5 (sat x y) (by decide) (by
      change cpuPut (cpuAdvance k 4) 5 (k.reg 5 &&& k.reg 28) = _
      rw [← mask x y]
      simp (config := {decide := true}) only [k,j,putSelf,putOther,flag];rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨K.pc,K.sp,rfl,rfl⟩)
  let z := cpuPut (cpuAdvance k 4) 5 (sat x y)

  have ptr : z.reg 13 = addr a.out := by
    simp (config := {decide := true}) only [z,k,j,g,f,d,c,b,putOther]
    exact h.argRegs 3 (by simp [argsList])
  have fork : z.reg 7 = addr (u64At m a.activation) := by
    simp (config := {decide := true}) only [z,k,j,g,f,d,putOther,putSelf,Nat.add_zero]
  have last := choose ha he Z (funext h.memory) ptr (putSelf k 4 5 _ (by decide)) fork
  obtain ⟨out,walk,ret,sys,ok⟩ :=
    step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre last)))))))
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeWindow
