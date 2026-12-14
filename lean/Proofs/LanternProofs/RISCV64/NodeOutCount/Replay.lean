import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.NodeOutCount.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeOutCount

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeOutCount
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (cpuStep SailWalk accesses retireBne retireBltu retireAdd alu)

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
theorem retireWrite (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (hal : (s.reg 12).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 12 + (0#12).signExtend 64 = s.reg 12 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 5 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 32) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl <;> rfl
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
  mem : s.mem = e.cpu.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def finishLog (e : Env) (a : Args) (i : Nat) :=
  [⟨pcAt e i,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+4),quiet e (i+6)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = Status.OK ∧
    HoldsU64 f.cpu.mem a.out n ∧ (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)


private theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 36 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 36) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 36 (by decide) (by decide) pcL
    publish (by decide) (decode36 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 40 := advanceAt (s := sL) (i := 36) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 40 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode40 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 42 := advanceAt (s := s1) (i := 40) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 42 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode42 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 36,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 40 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 42 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 42] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  refine ⟨final,tail,⟨?_,?_⟩,sys0.trans (sys1.trans sys2),?_,?_,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 8 a.query :: quiet e 12 :: finishLog e a 36
  | i, n+1 => readLog e 8 a.query :: quiet e 12 :: readLog e 16 (atIndex m a i) ::
    quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: scan e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: scan e m a 0 (ref m a)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w)

private theorem extend {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s t : CPU} {u u' : SailMachine} {i : instruction} {n : Nat} {events : List Event} {ev : Event}
    (step : stepScalar.run u = .ok (some i) u') (ag : StateAgrees e.canRead u' t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false)
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    (sys : SystemRegistersAgree u u') (tail : Runs e m a u' t n events) :
    Runs e m a u s n (ev :: events) := by
  obtain ⟨f,walk,abi,system,post⟩ := tail
  exact ⟨f,toNext (e := e) step ag ht nr obs walk,abi,sys.trans system,post⟩

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e 8 u s → s.reg 5 = addr i → s.reg 10 = addr (atIndex m a i) →
    s.reg 6 = addr (position m a i) → Runs e m a u s (ref m a) (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (lt : i < ref m a)
    (nextRun : Chain e m a (i+1) n) (m4 : SailMachine) (s4 : CPU) (h4 : Ready e 16 m4 s4)
    (ix : s4.reg 5 = addr i) (ptr : s4.reg 10 = addr (atIndex m a i))
    (pos : s4.reg 6 = addr (position m a i)) :
    Runs e m a m4 s4 (ref m a)
      (readLog e 16 (atIndex m a i) :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 ::
        scan e m a (i+1) n) := by
  have fit := he.prefix.fit lt
  have align : atIndex m a i % 8 = 0 := by
    simp [atIndex,Nat.add_mod,he.tableAligned,(he.prefix.valid i lt).1]
  have ram : RAMWindow (addr (atIndex m a i)) 8 := by
    unfold atIndex addr;rw [BitVec.ofNat_add]
    exact ha.2.2.1.offset fit
  have read (q : Addr) (hq : Within (atIndex m a i) 8 q) : contract.readable m a q := by
    left
    unfold Within at *
    unfold atIndex at hq
    omega
  let s5 := cpuPut (cpuAdvance s4 4) 7 (addr (u64At m (atIndex m a i)))
  obtain ⟨m5,rt4,bd5,ag5,sys4,cpu4,acc4⟩ :=
    loadField ha h4.agree h4.board 10 (atIndex m a i) 8 ptr (h4.mem.trans (funext ha.2.1.memory))
      (by have hf := he.tableFit; unfold Fits at hf ⊢; unfold atIndex; omega)
      align ram read 7 0 (by decide) (by decide)
  change StateAgrees e.canRead m5 s5 at ag5
  change cpuStep s4 (readAt 7 10 0) = s5 at cpu4
  change accesses s4 (readAt 7 10 0) = _ at acc4
  have h5 : Ready e 20 m5 s5 := h4.update 7 _ (by decide) ag5 bd5
  have st4 := step32 h4.agree h4.board (h4.code ha) 16 (by decide) (by decide) h4.pc
    (readAt 7 10 0) (by decide) (decode16 m4 h4.board) rt4
  have obs4 : (⟨s4.pc,s4.reg 2,accesses s4 (readAt 7 10 0),none⟩ : Event) =
      readLog e 16 (atIndex m a i) := by
    rw [h4.pc,h4.sp,acc4] <;> rfl
  have len : s5.reg 7 = addr (u64At m (atIndex m a i)) := putSelf s4 4 7 _ (by decide)
  have p5 : s5.reg 10 = addr (atIndex m a i) := (putOther s4 4 7 10 _ (by decide)).trans ptr
  obtain ⟨m6,rt5,bd6,ag6,sys5⟩ :=
    retireAdd m5 s5 h5.agree h5.board 10 10 7
  have st5 := step32 h5.agree h5.board (h5.code ha) 20 (by decide) (by decide) h5.pc
    (alu 10 10 7 .ADD) (by decide) (decode20 m5 h5.board) rt5
  have obs5 : (⟨s5.pc,s5.reg 2,accesses s5 (alu 10 10 7 .ADD),none⟩ : Event) =
      quiet e 20 := by
    rw [h5.pc,h5.sp] <;> rfl
  let s6 := cpuPut (cpuAdvance s5 4) 10 (addr (atIndex m a (i+1)))
  have cpu5 : cpuStep s5 (alu 10 10 7 .ADD) = s6 := by
    change cpuPut (cpuAdvance s5 4) 10 (s5.reg 10 + s5.reg 7) = _
    rw [p5,len,← BitVec.ofNat_add,nextIndex]

  change StateAgrees e.canRead m6 (cpuStep s5 (alu 10 10 7 .ADD)) at ag6
  rw [cpu5] at ag6
  have h6 : Ready e 24 m6 s6 := h5.update 10 _ (by decide) ag6 bd6
  have l6 : s6.reg 7 = addr (u64At m (atIndex m a i)) := (putOther s5 4 10 7 _ (by decide)).trans len
  have p6 : s6.reg 6 = addr (position m a i) := (putOther s5 4 10 6 _ (by decide)).trans
    ((putOther s4 4 7 6 _ (by decide)).trans pos)
  obtain ⟨m7,rt6,bd7,ag7,sys6⟩ :=
    retireAdd m6 s6 h6.agree h6.board 6 6 7
  have st6 := step32 h6.agree h6.board (h6.code ha) 24 (by decide) (by decide) h6.pc
    (alu 6 6 7 .ADD) (by decide) (decode24 m6 h6.board) rt6
  have obs6 : (⟨s6.pc,s6.reg 2,accesses s6 (alu 6 6 7 .ADD),none⟩ : Event) =
      quiet e 24 := by
    rw [h6.pc,h6.sp] <;> rfl
  let s7 := cpuPut (cpuAdvance s6 4) 6 (addr (position m a (i+1)))
  have cpu6 : cpuStep s6 (alu 6 6 7 .ADD) = s7 := by
    change cpuPut (cpuAdvance s6 4) 6 (s6.reg 6 + s6.reg 7) = _
    rw [p6,l6,← BitVec.ofNat_add,← Lantern.Reference.NodeOutCount.next]

  change StateAgrees e.canRead m7 (cpuStep s6 (alu 6 6 7 .ADD)) at ag7
  rw [cpu6] at ag7
  have h7 : Ready e 28 m7 s7 := h6.update 6 _ (by decide) ag7 bd7
  have ix7 : s7.reg 5 = addr i := (putOther s6 4 6 5 _ (by decide)).trans
    ((putOther s5 4 10 5 _ (by decide)).trans ((putOther s4 4 7 5 _ (by decide)).trans ix))
  obtain ⟨m8,rt7,bd8,ag8,sys7⟩ :=
    retireAddi m7 s7 h7.agree h7.board 5 5 1
  have st7 := step32 h7.agree h7.board (h7.code ha) 28 (by decide) (by decide) h7.pc
    (addi 5 5 1) (by decide) (decode28 m7 h7.board) rt7
  have obs7 : (⟨s7.pc,s7.reg 2,accesses s7 (addi 5 5 1),none⟩ : Event) =
      quiet e 28 := by
    rw [h7.pc,h7.sp] <;> rfl
  let s8 := cpuPut (cpuAdvance s7 4) 5 (addr (i+1))
  have cpu7 : cpuStep s7 (addi 5 5 1) = s8 := by
    change cpuPut (cpuAdvance s7 4) 5 (s7.reg 5 + 1) = _
    rw [ix7,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]

  change StateAgrees e.canRead m8 (cpuStep s7 (addi 5 5 1)) at ag8
  rw [cpu7] at ag8
  have h8 : Ready e 32 m8 s8 := h7.update 5 _ (by decide) ag8 bd8
  have even8 : s8.pc.toNat % 2 = 0 := by
    rw [h8.pc,pcAt,pcNat (h8.code ha) (by decide)]
    have := (h8.code ha).aligned
    omega
  obtain ⟨m9,rt8,bd9,ag9,sys8⟩ :=
    NodeStreamList.retireBeq m8 s8 h8.agree h8.board 0 0 (-24) (by decide) even8
  have st8 := step32 h8.agree h8.board (h8.code ha) 32 (by decide) (by decide) h8.pc
    (br 0 0 (-24) .BEQ) (by decide) (decode32 m8 h8.board) rt8
  have obs8 : (⟨s8.pc,s8.reg 2,accesses s8 (br 0 0 (-24) .BEQ),none⟩ : Event) =
      quiet e 32 := by
    rw [h8.pc,h8.sp] <;> rfl
  let s9 := {s8 with pc := pcAt e (if True then 8 else 36)}
  have cpu8 : cpuStep s8 (br 0 0 (-24) .BEQ) = s9 := by
    have target : s8.pc + (-24#13).signExtend 64 = pcAt e 8 := by
      rw [h8.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s8.reg 0 = s8.reg 0) then
        {s8 with pc := s8.pc + (-24#13).signExtend 64} else cpuAdvance s8 4) = _
    unfold s9
    simp only [decide_eq_true_eq,ite_true,target]
  change StateAgrees e.canRead m9 (cpuStep s8 (br 0 0 (-24) .BEQ)) at ag9
  rw [cpu8] at ag9
  have h9 : Ready e (if True then 8 else 36) m9 s9 :=
    ⟨rfl,h8.mem,h8.saved,ag9,bd9⟩
  have tail := nextRun m9 s9 h9 (putSelf s7 4 5 _ (by decide))
    ((putOther s7 4 5 10 (addr (i+1)) (by decide)).trans
      ((putOther s6 4 6 10 (addr (position m a (i+1))) (by decide)).trans (putSelf s5 4 10 _ (by decide))))
    ((putOther s7 4 5 6 (addr (i+1)) (by decide)).trans (putSelf s6 4 6 _ (by decide)))
  exact extend (e := e) st4 ag5 cpu4 rfl obs4 sys4
    (extend (e := e) st5 ag6 cpu5 rfl obs5 sys5
    (extend (e := e) st6 ag7 cpu6 rfl obs6 sys6
    (extend (e := e) st7 ag8 cpu7 rfl obs7 sys7
    (extend (e := e) st8 ag9 cpu8 rfl obs8 sys8
    (tail)))))

private theorem check {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n = ref m a)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro m2 s2 h2 ix ptr pos
  have q : s2.reg 11 = addr a.query :=
    (h2.saved 11 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr (u64At m a.query))
  obtain ⟨m3,rt2,bd3,ag3,sys2,cpu2,acc2⟩ :=
    loadField ha h2.agree h2.board 11 a.query 8 q (h2.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hq => Or.inr hq) 7 0 (by decide) (by decide)
  change StateAgrees e.canRead m3 s3 at ag3
  change cpuStep s2 (readAt 7 11 0) = s3 at cpu2
  change accesses s2 (readAt 7 11 0) = _ at acc2
  have h3 : Ready e 12 m3 s3 := h2.update 7 _ (by decide) ag3 bd3
  have st2 := step32 h2.agree h2.board (h2.code ha) 8 (by decide) (by decide) h2.pc
    (readAt 7 11 0) (by decide) (decode8 m2 h2.board) rt2
  have obs2 : (⟨s2.pc,s2.reg 2,accesses s2 (readAt 7 11 0),none⟩ : Event) =
      readLog e 8 a.query := by
    rw [h2.pc,h2.sp,acc2] <;> rfl
  have size : s3.reg 7 = addr a.bytes := by rw [← he.bytesEq];exact putSelf s2 4 7 _ (by decide)
  have p3 : s3.reg 6 = addr (position m a i) := (putOther s2 4 7 6 _ (by decide)).trans pos
  have ix3 : s3.reg 5 = addr i := (putOther s2 4 7 5 _ (by decide)).trans ix
  have row : s3.reg 10 = addr (atIndex m a i) := (putOther s2 4 7 10 _ (by decide)).trans ptr
  have bound := bytesBound he
  have flag3 : s3.reg 6 = s3.reg 7 ↔ position m a i = a.bytes := by
    have := he.prefix.bound (by omega : i ≤ ref m a)
    rw [p3,size,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : position m a i < 2^64),Nat.mod_eq_of_lt bound]
  have even3 : s3.pc.toNat % 2 = 0 := by
    rw [h3.pc,pcAt,pcNat (h3.code ha) (by decide)]
    have := (h3.code ha).aligned
    omega
  obtain ⟨m4,rt3,bd4,ag4,sys3⟩ :=
    NodeStreamList.retireBeq m3 s3 h3.agree h3.board 6 7 (24) (by decide) even3
  have st3 := step32 h3.agree h3.board (h3.code ha) 12 (by decide) (by decide) h3.pc
    (br 6 7 24 .BEQ) (by decide) (decode12 m3 h3.board) rt3
  have obs3 : (⟨s3.pc,s3.reg 2,accesses s3 (br 6 7 24 .BEQ),none⟩ : Event) =
      quiet e 12 := by
    rw [h3.pc,h3.sp] <;> rfl
  let s4 := {s3 with pc := pcAt e (if position m a i = a.bytes then 36 else 16)}
  have cpu3 : cpuStep s3 (br 6 7 24 .BEQ) = s4 := by
    have target : s3.pc + (24#13).signExtend 64 = pcAt e 36 := by
      rw [h3.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s3.reg 6 = s3.reg 7) then
        {s3 with pc := s3.pc + (24#13).signExtend 64} else cpuAdvance s3 4) = _
    unfold s4
    simp only [decide_eq_true_eq,flag3,target]
    split
    · rfl
    · have eq : (cpuAdvance s3 4).pc = pcAt e 16 := advanceAt (s := s3) h3.pc 4
      rw [← eq]; rfl
  change StateAgrees e.canRead m4 (cpuStep s3 (br 6 7 24 .BEQ)) at ag4
  rw [cpu3] at ag4
  have h4 : Ready e (if position m a i = a.bytes then 36 else 16) m4 s4 :=
    ⟨rfl,h3.mem,h3.saved,ag4,bd4⟩
  cases n with
  | zero =>
    have last : i = ref m a := by omega
    rw [ite_eq_left (show position m a i = a.bytes by rw [last,he.prefix.last])] at h4
    have tail := found ha he m4 s4 h4 (ref m a) (Nat.lt_of_le_of_lt he.prefix.le bound)
      (ix3.trans (congrArg addr last))
    rw [scan]
    exact extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail))
  | succ k =>
    have lt : i < ref m a := by omega
    rw [ite_eq_right (show position m a i ≠ a.bytes by have := he.prefix.fit lt;omega)] at h4
    have tail := advance ha he i k lt (nextRun k rfl) m4 s4 h4 ix3 row p3
    rw [scan]
    exact extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail))

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i : Nat) (total : i+n = ref m a) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check ha he i 0 total (by intro k hk;omega)
  | succ k ih =>
    apply check ha he i (k+1) total
    intro j eq
    have : j = k := by omega
    subst j
    exact ih (i+1) (by omega)

private theorem start {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.sail e.cpu (ref m a) (footprint e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have h0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ => rfl,ag0,bd0⟩
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ :=
    retireAddi m0 s0 h0.agree h0.board 5 0 0
  have st0 := step32 h0.agree h0.board (h0.code ha) 0 (by decide) (by decide) h0.pc
    (addi 5 0 0) (by decide) (decode0 m0 h0.board) rt0
  have obs0 : (⟨s0.pc,s0.reg 2,accesses s0 (addi 5 0 0),none⟩ : Event) =
      quiet e 0 := by
    rw [h0.pc,h0.sp] <;> rfl
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr 0)
  have cpu0 : cpuStep s0 (addi 5 0 0) = s1 := rfl
  change StateAgrees e.canRead m1 (cpuStep s0 (addi 5 0 0)) at ag1
  rw [cpu0] at ag1
  have h1 : Ready e 4 m1 s1 := h0.update 5 _ (by decide) ag1 bd1
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ :=
    retireAddi m1 s1 h1.agree h1.board 6 0 0
  have st1 := step32 h1.agree h1.board (h1.code ha) 4 (by decide) (by decide) h1.pc
    (addi 6 0 0) (by decide) (decode4 m1 h1.board) rt1
  have obs1 : (⟨s1.pc,s1.reg 2,accesses s1 (addi 6 0 0),none⟩ : Event) =
      quiet e 4 := by
    rw [h1.pc,h1.sp] <;> rfl
  let s2 := cpuPut (cpuAdvance s1 4) 6 (addr 0)
  have cpu1 : cpuStep s1 (addi 6 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 6 0 0)) at ag2
  rw [cpu1] at ag2
  have h2 : Ready e 8 m2 s2 := h1.update 6 _ (by decide) ag2 bd2
  have tail := loop ha he (ref m a) 0 (Nat.zero_add _) m2 s2 h2
    ((putOther s1 4 6 5 (addr 0) (by decide)).trans (putSelf s0 4 5 _ (by decide)))
    ((putOther s1 4 6 10 (addr 0) (by decide)).trans
      ((putOther s0 4 5 10 (addr 0) (by decide)).trans (h.argRegs 0 (by simp [argsList]))))
    (putSelf s1 4 6 _ (by decide))
  exact extend (e := e) st0 ag1 cpu0 rfl obs0 sys0
    (extend (e := e) st1 ag2 cpu1 rfl obs1 sys1
    (tail))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨f,walk,abi,sys,status,out,frame⟩ := start ha he
  exact ⟨f,walk,⟨abi,sys⟩,⟨status,out⟩,frame⟩

end Lantern.Proofs.RISCV64.NodeOutCount
