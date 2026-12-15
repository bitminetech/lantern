import LanternProofs.RISCV64.NodeRewardEntry.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeRewardEntry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeRewardEntry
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
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post m a n (f.cpu.reg 10).toNat f.cpu.mem

def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩

def finishLog (e : Env) (a : Args) :=
  [writeLog e 90 a.out,writeLog e 94 (a.out+8),quiet e 98,quiet e 102]

def missLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 12 a.query :: readLog e 16 (a.query+8) :: quiet e 20 ::
  (if valid m a then quiet e 54 :: quiet e 58 :: readLog e 62 (balanceAt m a) ::
    writeLog e 66 (slot a) :: writeLog e 70 (slot a+8) :: writeLog e 74 (slot a+16) ::
    quiet e 78 :: quiet e 82 :: finishLog e a
   else [quiet e 24,quiet e 28])

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 4 (a.query+16) :: quiet e 8 :: missLog e m a
  | i, n+1 =>
    readLog e 4 (a.query+16) :: quiet e 8 ::
    readLog e 30 (atIndex a i) :: readLog e 34 a.query :: quiet e 38 ::
      (if hit m a i then readLog e 86 (a.query+16) :: finishLog e a else
        quiet e 42 :: quiet e 46 :: quiet e 50 :: scan e m a (i+1) n)

private def Fragment (e : Env) (u : SailMachine) (s : CPU)
    (v : SailMachine) (t : CPU) (ev : Event) :=
  (∀ mf sf es, SailWalk e.canRead v t mf sf es → SailWalk e.canRead u s mf sf (ev :: es)) ∧
    SystemRegistersAgree u v

variable {e : Env} {u v : SailMachine} {s t : CPU} {k : Nat} {ev : Event}
  {m : Lantern.Reference.Memory} {a : Args}

private theorem Fragment.pre (frag : Fragment e u s v t ev) {n : Nat} {log : List Event}
    (run : Runs e m a v t n log) : Runs e m a u s n (ev :: log) := by
  obtain ⟨f,walk,returned,sys,post⟩ := run
  exact ⟨f,frag.1 _ _ _ walk,returned,frag.2.trans sys,post⟩

private theorem Ready.unchanged (h : Ready e k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 104) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 28)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h28
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h28)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 104)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16)
    (small : rd = 6 ∨ rd = 7 ∨ rd = 28)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 104)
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
    (i : Nat) (ok : Post m a i (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+2 ≤ 104) (room : k+4 ≤ 104 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
    Runs e m a u s i [quiet e k] := by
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

private theorem finish (ha : admitted e m a) (he : Entry m a) (h : Ready e 90 u s)
    (i n : Nat) (hi : i < 2^64) (hn : n < 2^64)
    (ix : s.reg 5 = addr i) (count : s.reg 6 = addr n)
    (done : ∀ f g, Write s.mem a.out i f → Write f (a.out+8) n g → Post m a i Status.OK g) :
    Runs e m a u s i (finishLog e a) := by
  have out := (h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  change s.reg 13 = addr a.out at out
  have hf := he.outFits
  unfold Fits at hf
  have ram := ha.2.2.2.2.2
  have align := he.outAligned
  obtain ⟨v,first,B,w⟩ := write ha h (by decide) (by decide) 5 13 0 a.out i
    ((BitVec.add_zero _).trans out) ix (by unfold Fits;omega) align
    (by simpa using ram.offset (by decide : 0+8 ≤ 16)) hi
    (fun q hq => Or.inr (by unfold Within at *;omega)) (by decide) (decode90 _ h.board)
  obtain ⟨v',second,C,x⟩ := write ha B (by decide) (by decide) 6 13 8 (a.out+8) n
    (by change s.reg 13 + addr 8 = _;rw [out,← BitVec.ofNat_add]) count (by unfold Fits;omega) (by omega)
    (by rw [show addr (a.out+8) = addr a.out + addr 8 from BitVec.ofNat_add ..];exact ram.offset (by decide : 8+8 ≤ 16)) hn
    (fun q hq => Or.inr (by unfold Within at *;omega)) (by decide) (decode94 _ B.board)
  obtain ⟨v'',third,D⟩ := setReg C (by decide) (by decide) (addi 10 0 0)
    (by decide) (decode98 _ C.board) (retireAddi _ _ C.agree C.board _ _ _) rfl
    10 0 (by decide) rfl (ev := quiet e 98)
    (Event.mk.injEq .. |>.mpr ⟨C.pc,C.sp,rfl,rfl⟩)
  have last := close ha D i (by rw [putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0)];exact done _ _ w x)
    (by decide) (by decide) (by decide) (by decide) (decode102 _ D.board)
  exact first.pre (second.pre (third.pre last))

private theorem reject (ha : admitted e m a) (h : Ready e 24 u s) (mem : s.mem = m)
    (bad : ¬valid m a) : Runs e m a u s a.count [quiet e 24,quiet e 28] := by
  obtain ⟨v,first,B⟩ := setReg h (by decide) (by decide) (addi 10 0 56)
    (by decide) (decode24 _ h.board) (retireAddi _ _ h.agree h.board _ _ _) rfl
    10 56 (by decide) rfl (ev := quiet e 24)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have last := close ha B a.count (by
    rw [putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0)]
    change Post m a a.count invalid s.mem
    rw [mem];exact postMiss m a bad)
    (by decide) (by decide) (by decide) (by decide) (decode28 _ B.board)
  exact first.pre last

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 104)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved

private theorem publishRow (ha : admitted e m a) (he : Entry m a) (h : Ready e 78 u s)
    (i : s.reg 5 = addr a.count)
    (done : ∀ f g, Write s.mem a.out a.count f → Write f (a.out+8) (a.count+1) g →
      Post m a a.count Status.OK g) :
    Runs e m a u s a.count (quiet e 78 :: quiet e 82 :: finishLog e a) := by
  obtain ⟨v,first,B⟩ := setReg h (by decide) (by decide) (addi 6 5 1)
    (by decide) (decode78 _ h.board) (retireAddi _ _ h.agree h.board _ _ _) rfl
    6 (addr (a.count+1)) (by decide)
    (by change cpuPut _ 6 (s.reg 5 + addr 1) = _;rw [i,← BitVec.ofNat_add])
    (ev := quiet e 78) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let b := cpuPut (cpuAdvance s 4) 6 (addr (a.count+1))
  have eq : cpuStep b (br 0 0 8 .BEQ) = {b with pc := pcAt e 90} := by
    have pc : b.pc = pcAt e 82 := B.pc
    simp only [cpuStep,lantern_store_size.cpuStep,br,decide_true,ite_true,pc,pcAt]
    rw [BitVec.add_assoc];rfl
  obtain ⟨v',second,C⟩ := branch B (by decide) (by decide) _ (by decide) (decode82 _ B.board)
    (retireBeq _ _ B.agree B.board _ _ _ (by decide) (B.even (by decide) (by decide))) rfl 90 eq rfl
  have bound := countBound he
  have last := finish ha he C a.count (a.count+1) (by omega) bound
    ((putOther s 4 6 5 (addr (a.count+1)) (by decide)).trans i) (putSelf s 4 6 (addr (a.count+1)) (by decide)) done
  exact first.pre (second.pre last)


private theorem insert (ha : admitted e m a) (he : Entry m a) (h : Ready e 66 u s)
    (ok : valid m a) (mem : s.mem = m) (ix : s.reg 5 = addr a.count)
    (row : s.reg 10 = addr (slot a)) (key : s.reg 7 = addr (wanted m a))
    (amount : s.reg 28 = addr (balance m a).toNat) :
    Runs e m a u s a.count (writeLog e 66 (slot a) :: writeLog e 70 (slot a+8) ::
      writeLog e 74 (slot a+16) :: quiet e 78 :: quiet e 82 :: finishLog e a) := by
  have hf := he.tableFit
  unfold Fits at hf
  have lo : a.table ≤ slot a := Nat.le_add_right _ _
  have hi := fitAt he (Nat.le_refl _)
  have upper : slot a + 24 ≤ a.table + extent a := by unfold slot atIndex;omega
  have aligned : slot a % 8 = 0 := alignedAt he _
  have ram (d : Nat) (lim : d+8 ≤ 24) : RAMWindow (addr (slot a+d)) 8 := by
    unfold slot atIndex
    rw [Nat.add_assoc,show addr (a.table+(a.count*24+d)) = addr a.table + addr (a.count*24+d) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by omega)
  obtain ⟨v,first,B,w⟩ := write ha h (by decide) (by decide) 7 10 0 (slot a) (wanted m a)
    ((BitVec.add_zero _).trans row) key (by unfold Fits;omega) aligned (ram 0 (by decide))
    (by rw [wantedEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega)) (by decide) (decode66 _ h.board)
  obtain ⟨v',second,C,x⟩ := write ha B (by decide) (by decide) 28 10 8 (slot a+8) (balance m a).toNat
    (by change s.reg 10 + addr 8 = _;rw [row,← BitVec.ofNat_add]) amount
    (by unfold Fits;omega) (by omega) (ram 8 (by decide))
    (by rw [balanceEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega)) (by decide) (decode70 _ B.board)
  obtain ⟨v'',third,D,y⟩ := write ha C (by decide) (by decide) 0 10 16 (slot a+16) 0
    (by change s.reg 10 + addr 16 = _;rw [row,← BitVec.ofNat_add]) rfl
    (by unfold Fits;omega) (by omega) (ram 16 (by decide)) (by decide)
    (fun q hq => Or.inl (by unfold Within at *;omega)) (by decide) (decode74 _ C.board)
  have w' : Write m (slot a) (wanted m a) (store64Mem s.mem (addr (slot a)) (addr (wanted m a))) :=
    Eq.mp (congrArg (fun mm => Write mm (slot a) (wanted m a)
      (store64Mem s.mem (addr (slot a)) (addr (wanted m a)))) mem) w
  have last := publishRow ha he D ix (fun _ _ => postAppend he ok w' x y)
  exact first.pre (second.pre (third.pre last))

private theorem readAmount (ha : admitted e m a) (he : Entry m a) (h : Ready e 62 u s)
    (ok : valid m a) (mem : s.mem = m) (ix : s.reg 5 = addr a.count)
    (row : s.reg 10 = addr (slot a)) (key : s.reg 7 = addr (wanted m a))
    (p : Nat) (ptr : s.reg 28 = addr p)
    (hp : p = balanceAt m a)
    (value : u64At m (p+0) = (balance m a).toNat) :
    Runs e m a u s a.count (readLog e 62 p ::
      writeLog e 66 (slot a) :: writeLog e 70 (slot a+8) ::
      writeLog e 74 (slot a+16) :: quiet e 78 :: quiet e 82 :: finishLog e a) := by
  have lim : wanted m a*8+8 ≤ a.length*8 := by unfold valid at ok;omega
  have fit : Fits p 8 := by
    rw [hp]
    have := he.balancesFit;unfold Fits at this ⊢;unfold balanceAt;omega
  have ram : RAMWindow (addr p) 8 := by
    rw [hp]
    unfold balanceAt
    rw [show addr (a.balances+wanted m a*8) = addr a.balances + addr (wanted m a*8) from BitVec.ofNat_add ..];exact ha.2.2.2.2.1.offset lim
  have al : p % 8 = 0 := by rw [hp]; unfold balanceAt;have := he.balancesAligned;omega
  obtain ⟨v'',third,D⟩ := read ha h (by decide) (by decide) 28 p 8
    ptr mem fit al ram
    (fun x hx => Or.inr (Or.inr (by rw [hp] at hx;unfold Within at *;unfold balanceAt at hx;omega))) 28 0
    (by decide) (by decide) (by decide) (by decide) (decode62 _ h.board)
  let d := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (p+0)))
  have amount : d.reg 28 = addr (balance m a).toNat := by
    exact (putSelf s 4 28 (addr (u64At m (p+0))) (by decide)).trans (congrArg addr value)
  have last := insert ha he D ok mem
    (by simp (config := {decide := true}) only [putOther,ix])
    (by simp (config := {decide := true}) only [putOther,row])
    (by simp (config := {decide := true}) only [putOther,key])
    amount
  exact third.pre last

private theorem loadBalance (ha : admitted e m a) (he : Entry m a) (h : Ready e 54 u s)
    (ok : valid m a) (mem : s.mem = m) (ix : s.reg 5 = addr a.count)
    (row : s.reg 10 = addr (slot a)) (key : s.reg 7 = addr (wanted m a)) :
    Runs e m a u s a.count (quiet e 54 :: quiet e 58 :: readLog e 62 (balanceAt m a) ::
      writeLog e 66 (slot a) :: writeLog e 70 (slot a+8) ::
      writeLog e 74 (slot a+16) :: quiet e 78 :: quiet e 82 :: finishLog e a) := by
  have sh : addr (wanted m a) <<< (3 : Nat) = addr (wanted m a * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,wantedEq,Lantern.Reference.NodeRewardEntry.word]
    rfl
  obtain ⟨v,first,B⟩ := setReg h (by decide) (by decide) (shift 28 7 3 .SLLI)
    (by decide) (decode54 _ h.board) (lantern_store_size.retireSll _ _ h.agree h.board _ _ _) rfl
    28 (addr (wanted m a*8)) (by decide)
    (by change cpuPut (cpuAdvance s 4) 28 (s.reg 7 <<< (3 : Nat)) = _;rw [key,sh])
    (ev := quiet e 54) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let b := cpuPut (cpuAdvance s 4) 28 (addr (wanted m a*8))
  have base : b.reg 12 = addr a.balances :=
    (B.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  have off : b.reg 28 = addr (wanted m a*8) := putSelf _ _ _ _ (by decide)
  obtain ⟨v',second,C⟩ := setReg B (by decide) (by decide) (alu 28 12 28 .ADD)
    (by decide) (decode58 _ B.board) (retireAdd _ _ B.agree B.board _ _ _) rfl
    28 (addr (balanceAt m a)) (by decide)
    (by change cpuPut (cpuAdvance b 4) 28 (b.reg 12 + b.reg 28) = _
        rw [base,off,← BitVec.ofNat_add];rfl)
    (ev := quiet e 58) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  have last := readAmount ha he C ok mem
    (by simp (config := {decide := true}) only [putOther,ix])
    (by simp (config := {decide := true}) only [putOther,row])
    (by simp (config := {decide := true}) only [putOther,key])
    (balanceAt m a) (putSelf b 4 28 (addr (balanceAt m a)) (by decide)) rfl (by rw [Nat.add_zero,balanceEq])
  exact first.pre (second.pre last)


private theorem miss (ha : admitted e m a) (he : Entry m a) (h : Ready e 12 u s)
    (mem : s.mem = m) (ix : s.reg 5 = addr a.count) (row : s.reg 10 = addr (slot a)) :
    Runs e m a u s a.count (missLog e m a) := by
  obtain ⟨ub,step12,B⟩ := read ha h (by decide) (by decide) 11 a.query 24
    ((h.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hp => Or.inr (Or.inl hp))
    7 0 (by decide) (by decide) (by decide) (by decide) (decode12 _ h.board)
  let b := cpuPut (cpuAdvance s 4) 7 (addr (u64At m (a.query+0)))
  obtain ⟨uc,step16,C⟩ := read ha B (by decide) (by decide) 11 a.query 24
    ((B.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hp => Or.inr (Or.inl hp))
    28 8 (by decide) (by decide) (by decide) (by decide) (decode16 _ B.board)
  let c := cpuPut (cpuAdvance b 4) 28 (addr (u64At m (a.query+8)))
  have key : c.reg 7 = addr (wanted m a) := by
    rw [wantedEq]
    exact (putOther b 4 28 7 (addr (u64At m (a.query+8))) (by decide)).trans (putSelf s 4 7 (addr (u64At m (a.query+0))) (by decide))
  have index : c.reg 5 = addr a.count := by simp (config := {decide := true}) only [c,b,putOther,ix]
  have entry : c.reg 10 = addr (slot a) := by simp (config := {decide := true}) only [c,b,putOther,row]
  have landing : c.pc + (34#13).signExtend 64 = pcAt e 54 := by
    have pc : c.pc = pcAt e 20 := C.pc
    rw [pc,pcAt,pcAt,BitVec.add_assoc];rfl
  have even : Sail.BitVec.access (c.pc + (34#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have hb := C.code.aligned
    rw [landing,pcAt,pcNat C.code (by decide)]
    omega
  have cpu : cpuStep c (br 7 28 34 .BLTU) =
      {c with pc := pcAt e (if valid m a then 54 else 24)} := by
    have pc : c.pc = pcAt e 20 := C.pc
    have fall : (cpuAdvance c 4).pc = pcAt e 24 := advanceAt (s := c) (i := 20) pc 4
    have x : (c.reg 7).toNat = wanted m a := by rw [key,wantedEq,Lantern.Reference.NodeRewardEntry.word]
    have y : (c.reg 28).toNat = a.length := by rw [show c.reg 28 = _ from putSelf b 4 28 (addr (u64At m (a.query+8))) (by decide),Lantern.Reference.NodeRewardEntry.word,he.lengthEq]
    change (if decide ((c.reg 7).toNat < (c.reg 28).toNat) then
      {c with pc := c.pc + (34#13).signExtend 64} else cpuAdvance c 4) = _
    rw [x,y,landing]
    simp only [decide_eq_true_eq,valid]
    split <;> first | rfl | exact congrArg (fun p => {c with pc := p}) fall
  obtain ⟨ut,step20,T⟩ := branch C (by decide) (by decide) _ (by decide) (decode20 _ C.board)
    (retireBltu _ _ C.agree C.board _ _ _ even) rfl _ cpu rfl
  unfold missLog
  by_cases ok : valid m a
  · rw [ite_eq_left ok] at T step20 ⊢
    exact step12.pre (step16.pre (step20.pre (loadBalance ha he T ok mem index entry key)))
  · rw [ite_eq_right ok] at T step20 ⊢
    exact step12.pre (step16.pre (step20.pre (reject ha T mem ok)))

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ u s, Ready e 4 u s → s.mem = m → s.reg 5 = addr i → s.reg 10 = addr (atIndex a i) →
    Runs e m a u s (search m a i n) (scan e m a i n)

private theorem advance (i n : Nat) (next : Chain e m a (i+1) n)
    (h : Ready e 42 u s) (mem : s.mem = m) (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) :
    Runs e m a u s (search m a (i+1) n)
      (quiet e 42 :: quiet e 46 :: quiet e 50 :: scan e m a (i+1) n) := by
  obtain ⟨v,first,B⟩ := setReg h (by decide) (by decide) (addi 10 10 24)
    (by decide) (decode42 _ h.board) (retireAddi _ _ h.agree h.board _ _ _) rfl
    10 (addr (atIndex a (i+1))) (by decide)
    (by change cpuPut (cpuAdvance s 4) 10 (s.reg 10 + addr 24) = _
        rw [row,← BitVec.ofNat_add,nextIndex])
    (ev := quiet e 42) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let b := cpuPut (cpuAdvance s 4) 10 (addr (atIndex a (i+1)))
  have k : b.reg 5 = addr i := (putOther s 4 10 5 (addr (atIndex a (i+1))) (by decide)).trans ix
  obtain ⟨v',second,C⟩ := setReg B (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode46 _ B.board) (retireAddi _ _ B.agree B.board _ _ _) rfl
    5 (addr (i+1)) (by decide)
    (by change cpuPut (cpuAdvance b 4) 5 (b.reg 5 + addr 1) = _;rw [k,← BitVec.ofNat_add])
    (ev := quiet e 46) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance b 4) 5 (addr (i+1))
  have eq : cpuStep c (br 0 0 (-46) .BEQ) = {c with pc := pcAt e 4} := by
    have pc : c.pc = pcAt e 50 := C.pc
    simp only [cpuStep,lantern_store_size.cpuStep,br,decide_true,ite_true,pc,pcAt]
    rw [BitVec.add_assoc];rfl
  obtain ⟨v'',third,D⟩ := branch C (by decide) (by decide) _ (by decide) (decode50 _ C.board)
    (retireBeq _ _ C.agree C.board _ _ _ (by decide) (C.even (by decide) (by decide))) rfl 4 eq rfl
  have rest := next _ _ D mem (putSelf b 4 5 _ (by decide))
    ((putOther b 4 5 10 (addr (i+1)) (by decide)).trans (putSelf s 4 10 _ (by decide)))
  exact first.pre (second.pre (third.pre rest))

private theorem found (ha : admitted e m a) (he : Entry m a) (i : Nat) (lt : i < a.count)
    (h : Ready e 86 u s) (mem : s.mem = m) (ix : s.reg 5 = addr i) :
    Runs e m a u s i (readLog e 86 (a.query+16) :: finishLog e a) := by
  obtain ⟨ub,step86,B⟩ := read ha h (by decide) (by decide) 11 a.query 24
    ((h.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hp => Or.inr (Or.inl hp))
    6 16 (by decide) (by decide) (by decide) (by decide) (decode86 _ h.board)
  let b := cpuPut (cpuAdvance s 4) 6 (addr (u64At m (a.query+16)))
  have index : b.reg 5 = addr i := (putOther s 4 6 5 (addr (u64At m (a.query+16))) (by decide)).trans ix
  have len : b.reg 6 = addr a.count := (putSelf s 4 6 (addr (u64At m (a.query+16))) (by decide)).trans (congrArg addr he.countEq)
  have bound := countBound he
  have endOK := finish ha he B i a.count (by omega) (by omega) index len (by
    intro f g w v
    have mem' : b.mem = m := mem
    change Write b.mem _ _ _ at w
    rw [mem'] at w
    exact postHit he lt w v)
  exact step86.pre endOK


private theorem compare (ha : admitted e m a) (he : Entry m a) (i n : Nat) (lt : i < a.count)
    (next : Chain e m a (i+1) n) (h : Ready e 30 u s) (mem : s.mem = m)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) :
    Runs e m a u s (search m a i (n+1))
      (readLog e 30 (atIndex a i) :: readLog e 34 a.query :: quiet e 38 ::
        (if hit m a i then readLog e 86 (a.query+16) :: finishLog e a else
          quiet e 42 :: quiet e 46 :: quiet e 50 :: scan e m a (i+1) n)) := by
  have bound := fitAt he (Nat.le_of_lt lt)
  have ram : RAMWindow (addr (atIndex a i)) 8 := by
    rw [show addr (atIndex a i) = addr a.table + addr (i*24) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by omega)
  have fit : Fits (atIndex a i) 8 := by
    have := he.tableFit;unfold Fits at this ⊢;unfold atIndex;omega
  obtain ⟨ub,step30,B⟩ := read ha h (by decide) (by decide) 10 (atIndex a i) 8 row
    mem fit (alignedAt he i) ram (fun _ hp => Or.inl (by unfold Within at *;unfold atIndex at hp;omega))
    6 0 (by decide) (by decide) (by decide) (by decide) (decode30 _ h.board)
  let b := cpuPut (cpuAdvance s 4) 6 (addr (u64At m (atIndex a i+0)))
  obtain ⟨uc,step34,C⟩ := read ha B (by decide) (by decide) 11 a.query 24
    ((B.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hp => Or.inr (Or.inl hp))
    7 0 (by decide) (by decide) (by decide) (by decide) (decode34 _ B.board)
  let c := cpuPut (cpuAdvance b 4) 7 (addr (u64At m (a.query+0)))
  have index : c.reg 5 = addr i := by simp (config := {decide := true}) only [c,b,putOther,ix]
  have entry : c.reg 10 = addr (atIndex a i) := by simp (config := {decide := true}) only [c,b,putOther,row]
  have cpu : cpuStep c (br 6 7 48 .BEQ) = {c with pc := pcAt e (if hit m a i then 86 else 42)} := by
    have pc : c.pc = pcAt e 38 := C.pc
    have fall : (cpuAdvance c 4).pc = pcAt e 42 := advanceAt (s := c) (i := 38) pc 4
    have jump : c.pc + (48#13).signExtend 64 = pcAt e 86 := by
      rw [pc,pcAt,pcAt,BitVec.add_assoc];rfl
    have eq : c.reg 6 = c.reg 7 ↔ hit m a i := by
      simp (config := {decide := true}) only [c,b,putOther,putSelf,← BitVec.toNat_inj,
        Lantern.Reference.NodeRewardEntry.word,hit,Nat.add_zero]
    change (if decide (c.reg 6 = c.reg 7) then
      {c with pc := c.pc + (48#13).signExtend 64} else cpuAdvance c 4) = _
    rw [jump]
    simp only [decide_eq_true_eq,eq]
    split <;> first | rfl | exact congrArg (fun p => {c with pc := p}) fall
  obtain ⟨ut,step38,T⟩ := branch C (by decide) (by decide) _ (by decide) (decode38 _ C.board)
    (retireBeq _ _ C.agree C.board _ _ _ (by decide) (C.even (by decide) (by decide))) rfl _ cpu rfl
  rw [more]
  by_cases ok : hit m a i
  · rw [ite_eq_left ok] at T step38
    rw [ite_eq_left ok,ite_eq_left ok]
    exact step30.pre (step34.pre (step38.pre (found ha he i lt T mem index)))
  · rw [ite_eq_right ok] at T step38
    rw [ite_eq_right ok,ite_eq_right ok]
    exact step30.pre (step34.pre (step38.pre (advance i n next T mem index entry)))

private theorem check (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (total : i+n = a.count) (next : ∀ k, n = k+1 → Chain e m a (i+1) k)
    (h : Ready e 4 u s) (mem : s.mem = m)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) :
    Runs e m a u s (search m a i n) (scan e m a i n) := by
  obtain ⟨ub,step4,B⟩ := read ha h (by decide) (by decide) 11 a.query 24
    ((h.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hp => Or.inr (Or.inl hp))
    6 16 (by decide) (by decide) (by decide) (by decide) (decode4 _ h.board)
  let b := cpuPut (cpuAdvance s 4) 6 (addr (u64At m (a.query+16)))
  have index : b.reg 5 = addr i := (putOther s 4 6 5 (addr (u64At m (a.query+16))) (by decide)).trans ix
  have entry : b.reg 10 = addr (atIndex a i) := (putOther s 4 6 10 (addr (u64At m (a.query+16))) (by decide)).trans row
  have bound := countBound he
  have landing : b.pc + (22#13).signExtend 64 = pcAt e 30 := by
    have pc : b.pc = pcAt e 8 := B.pc
    rw [pc,pcAt,pcAt,BitVec.add_assoc];rfl
  have even : Sail.BitVec.access (b.pc + (22#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have hb := B.code.aligned
    rw [landing,pcAt,pcNat B.code (by decide)]
    omega
  have cpu : cpuStep b (br 5 6 22 .BLTU) =
      {b with pc := pcAt e (if i < a.count then 30 else 12)} := by
    have pc : b.pc = pcAt e 8 := B.pc
    have fall : (cpuAdvance b 4).pc = pcAt e 12 := advanceAt (s := b) (i := 8) pc 4
    have x : (b.reg 5).toNat = i := by rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have y : (b.reg 6).toNat = a.count := by rw [show b.reg 6 = _ from putSelf s 4 6 (addr (u64At m (a.query+16))) (by decide),Lantern.Reference.NodeRewardEntry.word,he.countEq]
    change (if decide ((b.reg 5).toNat < (b.reg 6).toNat) then
      {b with pc := b.pc + (22#13).signExtend 64} else cpuAdvance b 4) = _
    rw [x,y,landing]
    simp only [decide_eq_true_eq,valid]
    split <;> first | rfl | exact congrArg (fun p => {b with pc := p}) fall
  obtain ⟨ut,step8,T⟩ := branch B (by decide) (by decide) _ (by decide) (decode8 _ B.board)
    (retireBltu _ _ B.agree B.board _ _ _ even) rfl _ cpu rfl
  cases n with
  | zero =>
    rw [ite_eq_right (by omega : ¬i < a.count)] at T step8
    rw [scan,empty]
    have eq : i = a.count := by omega
    rw [eq] at index entry
    exact step4.pre (step8.pre (miss ha he T mem index entry))
  | succ n =>
    have lt : i < a.count := by omega
    rw [ite_eq_left lt] at T step8
    rw [scan]
    exact step4.pre (step8.pre (compare ha he i n lt (next n rfl) T mem index entry))

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (total : i+n = a.count) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro u s h mem ix row
    exact check ha he i 0 total (by intro k hk;omega) h mem ix row
  | succ n ih =>
    intro u s h mem ix row
    exact check ha he i (n+1) total (by
      intro k hk
      have : n = k := by omega
      subst k
      exact ih _ (by omega)) h mem ix row

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: scan e m a 0 a.count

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
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  let s := cpuPut (cpuAdvance s0 4) 5 0
  obtain ⟨u,rt,bd,ag,sys⟩ := retireAddi m0 s0 ag0 bd0 5 0 0
  have cpu : cpuStep s0 (addi 5 0 0) = s := rfl
  change StateAgrees e.canRead _ (cpuStep s0 (addi 5 0 0)) at ag
  rw [cpu] at ag
  have st := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (addi 5 0 0)
    (by decide) (decode0 m0 bd0) rt
  have obs : (⟨s0.pc,s0.reg 2,accesses s0 (addi 5 0 0),none⟩ : Event) = quiet e 0 := by
    rw [pc0]; rfl
  have ready : Ready e 4 u s := ⟨advanceAt (s := s0) (i := 0) pc0 4,code,
    fun r h5 _ _ _ _ => putOther s0 4 5 r 0 h5,ag,bd⟩
  have ptr : s.reg 10 = addr (atIndex a 0) := by
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact (putOther s0 4 5 10 0 (by decide)).trans (h.argRegs 0 (by simp [argsList]))
  obtain ⟨f,hw,ret,sys',post⟩ := loop ha he a.count 0 (Nat.zero_add _) u s ready (funext h.memory)
    (putSelf s0 4 5 0 (by decide)) ptr
  exact ⟨⟨f,toNext (e := e) st ag cpu rfl obs hw,⟨ret,sys.trans sys'⟩,post,post.frame he⟩⟩

end Lantern.Proofs.RISCV64.NodeRewardEntry
