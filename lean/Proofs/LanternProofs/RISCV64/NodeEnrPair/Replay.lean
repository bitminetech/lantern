import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.NodeEnrPair.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeEnrPair

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEnrPair
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open ProduceInSlashing (lwu jump retireBeq retireJump)
open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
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
theorem retireWrite (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 13) 8) (hal : (s.reg 13).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 13 + (0#12).signExtend 64 = s.reg 13 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 7 13 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 := by decide
private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 128) :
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
  code : Placed e.canRead e.base s.mem
  saved : ∀ r, r ≠ 10 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 12 → r ≠ 28 → r ≠ 29 → r ≠ 30 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def finishLog (e : Env) (a : Args) (i : Nat) :=
  [⟨pcAt e i,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+4),quiet e (i+8)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = Status.OK ∧
    HoldsU64 f.cpu.mem a.out n ∧ (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)


private theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 108 mL sL)
    (memLast : sL.mem = e.cpu.mem) (n : Nat) (bound : n < 2^64) (len : sL.reg 7 = addr n) :
    Runs e m a mL sL n (finishLog e a 108) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 12 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30) : sL.reg r = e.cpu.reg r :=
    by obtain ⟨a,b,c,d,f,g,h,i⟩ := hr;exact init.saved r a b c d f g h i
  have outL := (keep 13 (by decide)).trans output
  have spL := keep 2 (by decide)

  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 13).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 108 (by decide) (by decide) pcL
    publish (by decide) (decode108 mL bdL) rt0
  have ptr : sL.reg 13 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 13 + (0#12).signExtend 64) (sL.reg 7) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 112 := advanceAt (s := sL) (i := 108) pcL 4

  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 112 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode112 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 116 := advanceAt (s := s1) (i := 112) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 12 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := NodeEth1BlockDrop.retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 116 (by decide) (by decide) pc2
    NodeEth1BlockDrop.wideRet (by decide) (decode116 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 NodeEth1BlockDrop.wideRet⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 108,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 112 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 NodeEth1BlockDrop.wideRet, none⟩ : Event) = quiet e 116 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 116] := by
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
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 4 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩

private def Fragment (e : Env) (u : SailMachine) (s : CPU)
    (v : SailMachine) (t : CPU) (ev : Event) :=
  (∀ mf sf es, SailWalk e.canRead v t mf sf es → SailWalk e.canRead u s mf sf (ev :: es)) ∧
    SystemRegistersAgree u v

variable {e : Env} {u v : SailMachine} {s t : CPU} {k : Nat} {ev : Event}
  {m : Lantern.Reference.Memory} {a : Args}

private theorem Fragment.pre (frag : Fragment e u s v t ev) {log : List Event} {n : Nat}
    (run : Runs e m a v t n log) : Runs e m a u s n (ev :: log) := by
  obtain ⟨f,walk,returned,sys,post⟩ := run
  exact ⟨f,frag.1 _ _ _ walk,returned,frag.2.trans sys,post⟩

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 120) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 10 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 12 → r ≠ 28 → r ≠ 29 → r ≠ 30 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 10 ∨ dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 12 ∨ dst = 28 ∨ dst = 29 ∨ dst = 30)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h10 h5 h6 h7 h12 h28 h29 h30
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h10 h5 h6 h7 h12 h28 h29 h30)

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 120)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 128)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 10)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩
private theorem loadShort (ha : admitted e m a) (he : Entry m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 120) (mem : s.mem = m)
    (rd rs : Reg) (imm : BitVec 12) (p : Nat) (ptr : s.reg rs + imm.signExtend 64 = addr p)
    (fit : a.enr ≤ p ∧ p+4 ≤ a.enr + 3208) (al : p % 4 = 0)
    (small : rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (lwu rd rs imm)) :
    let t := cpuPut (cpuAdvance s 4) rd (addr (u32At m p))
    ∃ v, Fragment e u s v t (shortLog e k p) ∧ Ready e (k+4) v t := by
  have hf := he.enrFit
  unfold Fits at hf
  have win : RAMWindow (s.reg rs + imm.signExtend 64) 4 := by
    rw [ptr,show addr p = addr a.enr + addr (p-a.enr) by rw [← BitVec.ofNat_add];congr 1;omega]
    exact ha.2.2.1.offset (by omega)
  have aligned : (s.reg rs + imm.signExtend 64).toNat % 4 = 0 := by
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  have perm : canReadSpan e.canRead (s.reg rs + imm.signExtend 64) 4 = true := by
    rw [ptr]
    apply bytePermissions
    intro j hj
    apply ha.2.1.readPerm
    apply Or.inl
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

private theorem loadByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a)
    (hm : s.mem = m) (rd base : Reg) (p : Nat) (ptr : s.reg base = addr p) (read : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) rd ((m (addr p)).zeroExtend 64)
    ∃ v, (retireScalar 4 (octet rd base)).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧ cpuStep s (octet rd base) = t ∧
      accesses s (octet rd base) = [⟨false,addr p,1⟩] := by
  intro t
  have loc : s.reg base + (0#12).signExtend 64 = addr p := (BitVec.add_zero _).trans ptr
  have perm := ha.2.1.readPerm _ read
  have win : RAMWindow (s.reg base + (0#12).signExtend 64) 1 := loc.symm ▸ ha.1.readableRAM _ perm
  have allowed : canReadSpan e.canRead (s.reg base + (0#12).signExtend 64) 1 = true := by
    rw [loc];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s base rd 0 true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win allowed
  obtain ⟨v,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 (octet rd base) rd _ run
  have val : s.mem (s.reg base + (0#12).signExtend 64) = m (addr p) := by
    rw [loc,hm]
  refine ⟨v,rt,bd,?_,sys,?_,congrArg (fun q => [DataAccess.mk false q 1]) loc⟩
  · unfold t;rw [← val];exact ag
  · unfold t;rw [← val];rfl


private theorem eqAddr (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem predAddr (n : Nat) : addr (n+1) + (-1#12).signExtend 64 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

def failLog (e : Env) (a : Args) := quiet e 104 :: finishLog e a 108

def selected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  shortLog e 72 (row a i+16) :: quiet e 76 :: quiet e 80 ::
    (if kind m a i = 1 then readLog e 84 (row a i+8) :: quiet e 88 :: finishLog e a 108
     else failLog e a)

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (next : List Event) :
    Nat → List Event
  | 0 => quiet e 40 :: selected e m a i
  | j+1 => quiet e 40 :: quiet e 44 :: quiet e 48 :: byteLog e 52 (keyPtr m a i+j) ::
    quiet e 56 :: byteLog e 60 (a.query+8+j) :: quiet e 64 ::
    (if hit m a i j then quiet e 68 :: checkLog e m a i next j else next)

def advance (e : Env) (l : List Event) := quiet e 92 :: quiet e 96 :: quiet e 100 :: l

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 16 :: failLog e a
  | n+1 => quiet e 16 :: shortLog e 20 (row a i+4) :: quiet e 24 ::
    (if keyLen m a i = a.len then shortLog e 28 (row a i) :: quiet e 32 :: quiet e 36 ::
      checkLog e m a i (advance e (scan e m a (i+1) n)) a.len
     else advance e (scan e m a (i+1) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.enr+128) :: quiet e 4 :: readLog e 8 a.query :: quiet e 12 ::
  scan e m a 0 a.count

private structure Row (e : Env) (a : Args) (i n : Nat) (u : SailMachine) (s : CPU) (k : Nat) : Prop where
  atPC : Ready e k u s
  mem : s.mem = e.cpu.mem
  ptr : s.reg 10 = addr (row a i)
  data : s.reg 11 = addr a.bytes
  query : s.reg 12 = addr (a.query+8)
  left : s.reg 5 = addr n
  len : s.reg 6 = addr a.len


private theorem absent (he : Entry m a) (ha : admitted e m a)
    (u26 : SailMachine) (s26 : CPU) (h26 : Ready e 104 u26 s26) (hm : s26.mem = e.cpu.mem) :
    Runs e m a u26 s26 0 (failLog e a) := by
  let s27 := cpuPut (cpuAdvance s26 4) 7 (0)
  have cpu26 : cpuStep s26 (addi 7 0 0) = s27 := by
    rfl
  obtain ⟨u27,w26,h27⟩ := setReg h26 (by decide) (by decide) _ (by decide) (decode104 _ h26.board)
    (retireAddi _ _ h26.agree h26.board 7 0 0) rfl 7 _ (by decide) cpu26
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩)
  change Ready e 108 u27 s27 at h27
  have rest := found ha he u27 s27 h27 hm 0 (by decide) (by simp (config := {decide := true}) only [s27,regPC,putOther,putSelf,BitVec.add_zero])
  exact w26.pre (rest)


private theorem readResult (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (u21 : SailMachine) (s21 : CPU) (h21 : Ready e 84 u21 s21) (hm : s21.mem = e.cpu.mem)
    (hp : s21.reg 10 = addr (row a i)) :
    Runs e m a u21 s21 (descriptor m a i) (readLog e 84 (row a i+8) :: quiet e 88 :: finishLog e a 108) := by
  have bound := he.pairBound
  have fit : Fits (row a i) 24 := by
    have := he.enrFit
    unfold Fits at *
    unfold row
    omega
  have win : RAMWindow (addr (row a i)) 24 := by
    rw [row,Nat.add_assoc,addr,BitVec.ofNat_add]
    exact ha.2.2.1.offset (by omega)
  let s22 := cpuPut (cpuAdvance s21 4) 7 (addr (descriptor m a i))
  obtain ⟨u22,w21,h22⟩ := read ha h21 (by decide) (by decide) 10 (row a i) 24 hp
    (hm.trans (funext ha.2.1.memory)) fit (by have := he.enrAligned;unfold row;omega) win
    (fun _ h => Or.inl (by unfold Within row at *;omega)) 7 8 (by decide) (by decide)
    (by decide) (by decide) (decode84 _ h21.board)
  change Ready e 88 u22 s22 at h22
  let s23 := {s22 with pc := pcAt e 108}
  have cpu22 : cpuStep s22 (jump (20)) = s23 := by
    have j : s22.pc + ((20) : BitVec 21).signExtend 64 = pcAt e 108 := by
      rw [h22.pc,pcAt,BitVec.add_assoc];rfl
    exact congrArg (fun p => {s22 with pc := p}) j
  obtain ⟨u23,w22,h23⟩ := branch h22 (by decide) (by decide) _ (by decide) (decode88 _ h22.board)
    (retireJump _ _ h22.agree h22.board (20) (by decide) (h22.even (by decide) (by decide)))
    rfl 108 cpu22 rfl
  change Ready e 108 u23 s23 at h23
  have rest := found ha he u23 s23 h23 hm (descriptor m a i) (U256Lo.u64At_lt _ _) (by simp (config := {decide := true}) only [s23,s22,regPC,putOther,putSelf,BitVec.add_zero])
  exact w21.pre (w22.pre (rest))


private theorem selectRow (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (u18 : SailMachine) (s18 : CPU) (h18 : Ready e 72 u18 s18) (hm : s18.mem = e.cpu.mem)
    (hp : s18.reg 10 = addr (row a i)) :
    Runs e m a u18 s18 (if kind m a i = 1 then descriptor m a i else 0) (selected e m a i) := by
  have loc : s18.reg 10 + (16#12).signExtend 64 = addr (row a i+16) := by
    rw [hp]
    exact (BitVec.ofNat_add (n := 64) (row a i) 16).symm
  let s19 := cpuPut (cpuAdvance s18 4) 7 (addr (kind m a i))
  obtain ⟨u19,w18,h19⟩ := loadShort ha he h18 (by decide) (by decide)
    (hm.trans (funext ha.2.1.memory)) 7 10 16 (row a i+16) loc
    (by have := he.pairBound;unfold row;omega) (by have := he.enrAligned;unfold row;omega)
    (by decide) (by decide) (decode72 _ h18.board)
  change Ready e 76 u19 s19 at h19
  let s20 := cpuPut (cpuAdvance s19 4) 28 (1)
  have cpu19 : cpuStep s19 (addi 28 0 1) = s20 := by
    rfl
  obtain ⟨u20,w19,h20⟩ := setReg h19 (by decide) (by decide) _ (by decide) (decode76 _ h19.board)
    (retireAddi _ _ h19.agree h19.board 28 0 1) rfl 28 _ (by decide) cpu19
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  change Ready e 80 u20 s20 at h20
  have flag : s20.reg 7 ≠ s20.reg 28 ↔ ¬kind m a i = 1 := by
    simp (config := {decide := true}) only [s20,s19,hp,regPC,putOther,putSelf,BitVec.add_zero]
    exact not_congr (eqAddr _ 1 (u32Bound _ _) (by decide))
  let dest := if ¬kind m a i = 1 then 104 else 84
  let s21 := {s20 with pc := pcAt e dest}
  have cpu20 : cpuStep s20 (br 7 28 24 .BNE) = s21 := by
    have target : s20.pc + (24#13).signExtend 64 = pcAt e 104 := by
      rw [h20.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s20.reg 7 ≠ s20.reg 28) then
        {s20 with pc := s20.pc + (24#13).signExtend 64} else cpuAdvance s20 4) = _
    unfold s21 dest
    simp only [decide_eq_true_eq,flag,target]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) h20.pc 4)
  obtain ⟨u21,w20,ht⟩ := branch h20 (by decide) (by decide) _ (by decide) (decode80 _ h20.board)
    (retireBne _ _ h20.agree h20.board 7 28 24 (by decide) (h20.even (by decide) (by decide)))
    rfl dest cpu20 rfl
  change Ready e dest u21 s21 at ht

  unfold selected
  by_cases ok : kind m a i = 1
  · have z : dest = 84 := ite_eq_right (fun no => no ok)
    rw [z] at ht
    rw [ite_eq_left ok,ite_eq_left ok]
    have rest := readResult he ha hi u21 s21 ht hm (by simp (config := {decide := true}) only [s21,s20,s19,hp,regPC,putOther,putSelf,BitVec.add_zero])
    exact w18.pre (w19.pre (w20.pre (rest)))

  · have z : dest = 104 := ite_eq_left ok
    rw [z] at ht
    rw [ite_eq_right ok,ite_eq_right ok]
    have rest := absent he ha u21 s21 ht hm
    exact w18.pre (w19.pre (w20.pre (rest)))


private def NextRow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u t, Row e a i (n+1) u t 92 → Runs e m a u t (search m a (i+1) n)
    (advance e (scan e m a (i+1) n))

private theorem advanceRow {i n : Nat}
    (next : ∀ u t, Row e a (i+1) n u t 16 → Runs e m a u t (search m a (i+1) n)
      (scan e m a (i+1) n)) : NextRow e m a i n := by
  intro u23 s23 h
  have h23 := h.atPC
  let s24 := cpuPut (cpuAdvance s23 4) 10 (addr (row a i+24))
  have cpu23 : cpuStep s23 (addi 10 10 24) = s24 := by
    change cpuPut (cpuAdvance s23 4) 10 (s23.reg 10 + ((24) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    unfold s24 addr
    rw [show ((24) : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨u24,w23,h24⟩ := setReg h23 (by decide) (by decide) _ (by decide) (decode92 _ h23.board)
    (retireAddi _ _ h23.agree h23.board 10 10 24) rfl 10 _ (by decide) cpu23
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  change Ready e 96 u24 s24 at h24
  let s25 := cpuPut (cpuAdvance s24 4) 5 (addr (n))
  have cpu24 : cpuStep s24 (addi 5 5 (-1)) = s25 := by
    change cpuPut (cpuAdvance s24 4) 5 (s24.reg 5 + ((-1) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [s24,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    rw [show ((-1) : BitVec 12) = -1#12 from rfl,predAddr] <;> rfl
  obtain ⟨u25,w24,h25⟩ := setReg h24 (by decide) (by decide) _ (by decide) (decode96 _ h24.board)
    (retireAddi _ _ h24.agree h24.board 5 5 (-1)) rfl 5 _ (by decide) cpu24
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  change Ready e 100 u25 s25 at h25
  let s26 := {s25 with pc := pcAt e 16}
  have cpu25 : cpuStep s25 (jump (-84)) = s26 := by
    have j : s25.pc + ((-84) : BitVec 21).signExtend 64 = pcAt e 16 := by
      rw [h25.pc,pcAt,BitVec.add_assoc];rfl
    exact congrArg (fun p => {s25 with pc := p}) j
  obtain ⟨u26,w25,h26⟩ := branch h25 (by decide) (by decide) _ (by decide) (decode100 _ h25.board)
    (retireJump _ _ h25.agree h25.board (-84) (by decide) (h25.even (by decide) (by decide)))
    rfl 16 cpu25 rfl
  change Ready e 16 u26 s26 at h26
  have row' : Row e a (i+1) n u26 s26 16 := by
    refine ⟨h26,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s26,s25,s24,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    rfl
  have rest := next u26 s26 row'
  exact w23.pre (w24.pre (w25.pre (rest)))


private def choice (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat) :=
  if matchesAt m a i j then (if kind m a i = 1 then descriptor m a i else 0)
  else search m a (i+1) n

private def Bytes (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat) :=
  ∀ u t, Row e a i (n+1) u t 40 → t.reg 7 = addr (keyPtr m a i) → t.reg 28 = addr j →
    Runs e m a u t (choice m a i n j)
      (checkLog e m a i (advance e (scan e m a (i+1) n)) j)

private theorem repeatStep {i n j : Nat}
    (again : Bytes e m a i n j) (u17 : SailMachine) (s17 : CPU)
    (h : Row e a i (n+1) u17 s17 68)
    (ptr : s17.reg 7 = addr (keyPtr m a i)) (rem : s17.reg 28 = addr j) :
    Runs e m a u17 s17 (choice m a i n j)
      (quiet e 68 :: checkLog e m a i (advance e (scan e m a (i+1) n)) j) := by
  have h17 := h.atPC
  let s18 := {s17 with pc := pcAt e 40}
  have cpu17 : cpuStep s17 (jump (-28)) = s18 := by
    have j : s17.pc + ((-28) : BitVec 21).signExtend 64 = pcAt e 40 := by
      rw [h17.pc,pcAt,BitVec.add_assoc];rfl
    exact congrArg (fun p => {s17 with pc := p}) j
  obtain ⟨u18,w17,h18⟩ := branch h17 (by decide) (by decide) _ (by decide) (decode68 _ h17.board)
    (retireJump _ _ h17.agree h17.board (-28) (by decide) (h17.even (by decide) (by decide)))
    rfl 40 cpu17 rfl
  change Ready e 40 u18 s18 at h18
  have row' : Row e a i (n+1) u18 s18 40 := by
    refine ⟨h18,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s18,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
  have rest := again u18 s18 row' (by simp (config := {decide := true}) only [s18,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]) (by simp (config := {decide := true}) only [s18,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero])
  exact w17.pre (rest)


private theorem compareStep (he : Entry m a) (ha : admitted e m a) {i n j : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (hj : j < a.len)
    (next : NextRow e m a i n) (again : Bytes e m a i n j)
    (u11 : SailMachine) (s11 : CPU) (h : Row e a i (n+1) u11 s11 44)
    (ptr : s11.reg 7 = addr (keyPtr m a i)) (rem : s11.reg 28 = addr (j+1)) :
    Runs e m a u11 s11 (choice m a i n (j+1))
      (quiet e 44 :: quiet e 48 :: byteLog e 52 (keyPtr m a i+j) ::
        quiet e 56 :: byteLog e 60 (a.query+8+j) :: quiet e 64 ::
        (if hit m a i j then quiet e 68 :: checkLog e m a i (advance e (scan e m a (i+1) n)) j
         else advance e (scan e m a (i+1) n))) := by
  have h11 := h.atPC
  let s12 := cpuPut (cpuAdvance s11 4) 28 (addr (j))
  have cpu11 : cpuStep s11 (addi 28 28 (-1)) = s12 := by
    change cpuPut (cpuAdvance s11 4) 28 (s11.reg 28 + ((-1) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
    rw [show ((-1) : BitVec 12) = -1#12 from rfl,predAddr] <;> rfl
  obtain ⟨u12,w11,h12⟩ := setReg h11 (by decide) (by decide) _ (by decide) (decode44 _ h11.board)
    (retireAddi _ _ h11.agree h11.board 28 28 (-1)) rfl 28 _ (by decide) cpu11
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  change Ready e 48 u12 s12 at h12
  let s13 := cpuPut (cpuAdvance s12 4) 29 (addr (keyPtr m a i+j))
  have cpu12 : cpuStep s12 (alu 29 7 28 .ADD) = s13 := by
    change cpuPut (cpuAdvance s12 4) 29 (s12.reg 7 + s12.reg 28) = _
    simp (config := {decide := true}) only [s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
    rw [← BitVec.ofNat_add] <;> rfl
  obtain ⟨u13,w12,h13⟩ := setReg h12 (by decide) (by decide) _ (by decide) (decode48 _ h12.board)
    (retireAdd _ _ h12.agree h12.board 29 7 28) rfl 29 _ (by decide) cpu12
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  change Ready e 52 u13 s13 at h13
  let s14 := cpuPut (cpuAdvance s13 4) 29 ((m (addr (keyPtr m a i+j))).zeroExtend 64)
  obtain ⟨v13,rt13,bd13,ag13,sys13,cpu13,acc13⟩ := loadByte h13 ha
    (h.mem.trans (funext ha.2.1.memory)) 29 29 (keyPtr m a i+j) (by simp (config := {decide := true}) only [s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]) (keyRead he hi (by omega : j < keyLen m a i)).one
  have retired13 : Retired e.canRead u13 s13 4 (octet 29 29) :=
    ⟨v13,rt13,bd13,cpu13.symm ▸ ag13,sys13⟩
  obtain ⟨u14,w13,h14⟩ := setReg h13 (by decide) (by decide) _ (by decide) (decode52 _ h13.board)
    retired13 rfl 29 _ (by decide) cpu13 (ev := byteLog e 52 (keyPtr m a i+j))
    (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,acc13,rfl⟩)
  change Ready e 56 u14 s14 at h14
  let s15 := cpuPut (cpuAdvance s14 4) 30 (addr (a.query+8+j))
  have cpu14 : cpuStep s14 (alu 30 12 28 .ADD) = s15 := by
    change cpuPut (cpuAdvance s14 4) 30 (s14.reg 12 + s14.reg 28) = _
    simp (config := {decide := true}) only [s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
    rw [← BitVec.ofNat_add] <;> rfl
  obtain ⟨u15,w14,h15⟩ := setReg h14 (by decide) (by decide) _ (by decide) (decode56 _ h14.board)
    (retireAdd _ _ h14.agree h14.board 30 12 28) rfl 30 _ (by decide) cpu14
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  change Ready e 60 u15 s15 at h15
  let s16 := cpuPut (cpuAdvance s15 4) 30 ((m (addr (a.query+8+j))).zeroExtend 64)
  obtain ⟨v15,rt15,bd15,ag15,sys15,cpu15,acc15⟩ := loadByte h15 ha
    (h.mem.trans (funext ha.2.1.memory)) 30 30 (a.query+8+j) (by simp (config := {decide := true}) only [s15,s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]) (queryRead he hj).one
  have retired15 : Retired e.canRead u15 s15 4 (octet 30 30) :=
    ⟨v15,rt15,bd15,cpu15.symm ▸ ag15,sys15⟩
  obtain ⟨u16,w15,h16⟩ := setReg h15 (by decide) (by decide) _ (by decide) (decode60 _ h15.board)
    retired15 rfl 30 _ (by decide) cpu15 (ev := byteLog e 60 (a.query+8+j))
    (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,acc15,rfl⟩)
  change Ready e 64 u16 s16 at h16
  have flag : s16.reg 29 ≠ s16.reg 30 ↔ ¬hit m a i j := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
    unfold hit;bv_omega
  let dest := if ¬hit m a i j then 92 else 68
  let s17 := {s16 with pc := pcAt e dest}
  have cpu16 : cpuStep s16 (br 29 30 28 .BNE) = s17 := by
    have target : s16.pc + (28#13).signExtend 64 = pcAt e 92 := by
      rw [h16.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s16.reg 29 ≠ s16.reg 30) then
        {s16 with pc := s16.pc + (28#13).signExtend 64} else cpuAdvance s16 4) = _
    unfold s17 dest
    simp only [decide_eq_true_eq,flag,target]
    split
    · rfl
    · exact congrArg (fun p => {s16 with pc := p}) (advanceAt (s := s16) h16.pc 4)
  obtain ⟨u17,w16,ht⟩ := branch h16 (by decide) (by decide) _ (by decide) (decode64 _ h16.board)
    (retireBne _ _ h16.agree h16.board 29 30 28 (by decide) (h16.even (by decide) (by decide)))
    rfl dest cpu16 rfl
  change Ready e dest u17 s17 at ht
  have row' : Row e a i (n+1) u17 s17 dest := by
    refine ⟨ht,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]

  by_cases ok : hit m a i j
  · have z : dest = 68 := ite_eq_right (fun no => no ok)
    rw [z] at row'
    have rest := repeatStep again u17 s17 row' (by simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]) (by simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero])
    simp only [choice,matchesAt,ok,ite_true] at rest ⊢
    exact w11.pre (w12.pre (w13.pre (w14.pre (w15.pre (w16.pre (rest))))))

  · have z : dest = 92 := ite_eq_left ok
    rw [z] at row'
    have rest := next u17 s17 row'
    simp only [choice,matchesAt,ok,ite_false,Bool.false_eq_true]
    exact w11.pre (w12.pre (w13.pre (w14.pre (w15.pre (w16.pre (rest))))))


private theorem compareKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (next : NextRow e m a i n)
    (j : Nat) (hj : j ≤ a.len) : Bytes e m a i n j := by
  have lt : j < 2^64 := by have := he.shortKey;omega
  induction j <;> intro u10 s10 h ptr rem <;> have h10 := h.atPC
  · have flag : s10.reg 28 = s10.reg 0 ↔ 0 = 0 := by
      rw [rem]
      exact eqAddr _ 0 lt (by decide)
    let dest := if 0 = 0 then 72 else 44
    let s11 := {s10 with pc := pcAt e dest}
    have cpu10 : cpuStep s10 (br 28 0 32 .BEQ) = s11 := by
      have target : s10.pc + (32#13).signExtend 64 = pcAt e 72 := by
        rw [h10.pc,pcAt,BitVec.add_assoc];rfl
      change (if decide (s10.reg 28 = s10.reg 0) then
          {s10 with pc := s10.pc + (32#13).signExtend 64} else cpuAdvance s10 4) = _
      unfold s11 dest
      simp only [decide_eq_true_eq,flag,target]
      split
      · rfl
      · exact congrArg (fun p => {s10 with pc := p}) (advanceAt (s := s10) h10.pc 4)
    obtain ⟨u11,w10,ht⟩ := branch h10 (by decide) (by decide) _ (by decide) (decode40 _ h10.board)
      (retireBeq _ _ h10.agree h10.board 28 0 32 (by decide) (h10.even (by decide) (by decide)))
      rfl dest cpu10 rfl
    change Ready e dest u11 s11 at ht
    have z : dest = 72 := by simp [dest]
    rw [z] at ht
    have rest := selectRow he ha hi u11 s11 ht h.mem (by simp (config := {decide := true}) only [s11,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero])
    exact w10.pre (rest)

  · rename_i j ih
    have flag : s10.reg 28 = s10.reg 0 ↔ j+1 = 0 := by
      rw [rem]
      exact eqAddr _ 0 lt (by decide)
    let dest := if j+1 = 0 then 72 else 44
    let s11 := {s10 with pc := pcAt e dest}
    have cpu10 : cpuStep s10 (br 28 0 32 .BEQ) = s11 := by
      have target : s10.pc + (32#13).signExtend 64 = pcAt e 72 := by
        rw [h10.pc,pcAt,BitVec.add_assoc];rfl
      change (if decide (s10.reg 28 = s10.reg 0) then
          {s10 with pc := s10.pc + (32#13).signExtend 64} else cpuAdvance s10 4) = _
      unfold s11 dest
      simp only [decide_eq_true_eq,flag,target]
      split
      · rfl
      · exact congrArg (fun p => {s10 with pc := p}) (advanceAt (s := s10) h10.pc 4)
    obtain ⟨u11,w10,ht⟩ := branch h10 (by decide) (by decide) _ (by decide) (decode40 _ h10.board)
      (retireBeq _ _ h10.agree h10.board 28 0 32 (by decide) (h10.even (by decide) (by decide)))
      rfl dest cpu10 rfl
    change Ready e dest u11 s11 at ht
    have z : dest = 44 := by simp [dest]
    rw [z] at ht
    have row' : Row e a i (n+1) u11 s11 44 := by
      refine ⟨ht,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s11,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]
    have rest := compareStep he ha hi len hj next (ih (by omega) (by omega)) u11 s11 row' (by simp (config := {decide := true}) only [s11,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero]) (by simp (config := {decide := true}) only [s11,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,regPC,putOther,putSelf,BitVec.add_zero])
    exact w10.pre (rest)


private theorem beginKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (next : NextRow e m a i n)
    (u7 : SailMachine) (s7 : CPU) (h : Row e a i (n+1) u7 s7 28) :
    Runs e m a u7 s7 (choice m a i n a.len)
      (shortLog e 28 (row a i) :: quiet e 32 :: quiet e 36 ::
        checkLog e m a i (advance e (scan e m a (i+1) n)) a.len) := by
  have h7 := h.atPC
  have loc : s7.reg 10 + (0#12).signExtend 64 = addr (row a i) := by
    rw [h.ptr]
    exact (BitVec.ofNat_add (n := 64) (row a i) 0).symm
  let s8 := cpuPut (cpuAdvance s7 4) 7 (addr (keyOff m a i))
  obtain ⟨u8,w7,h8⟩ := loadShort ha he h7 (by decide) (by decide)
    (h.mem.trans (funext ha.2.1.memory)) 7 10 0 (row a i) loc
    (by have := he.pairBound;unfold row;omega) (by have := he.enrAligned;unfold row;omega)
    (by decide) (by decide) (decode28 _ h7.board)
  change Ready e 32 u8 s8 at h8
  let s9 := cpuPut (cpuAdvance s8 4) 7 (addr (keyPtr m a i))
  have cpu8 : cpuStep s8 (alu 7 11 7 .ADD) = s9 := by
    change cpuPut (cpuAdvance s8 4) 7 (s8.reg 11 + s8.reg 7) = _
    simp (config := {decide := true}) only [s8,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    rw [← BitVec.ofNat_add] <;> rfl
  obtain ⟨u9,w8,h9⟩ := setReg h8 (by decide) (by decide) _ (by decide) (decode32 _ h8.board)
    (retireAdd _ _ h8.agree h8.board 7 11 7) rfl 7 _ (by decide) cpu8
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  change Ready e 36 u9 s9 at h9
  let s10 := cpuPut (cpuAdvance s9 4) 28 (addr (a.len))
  have cpu9 : cpuStep s9 (addi 28 6 0) = s10 := by
    change cpuPut (cpuAdvance s9 4) 28 (s9.reg 6 + ((0) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [s9,s8,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero] <;> rfl
  obtain ⟨u10,w9,h10⟩ := setReg h9 (by decide) (by decide) _ (by decide) (decode36 _ h9.board)
    (retireAddi _ _ h9.agree h9.board 28 6 0) rfl 28 _ (by decide) cpu9
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  change Ready e 40 u10 s10 at h10
  have row' : Row e a i (n+1) u10 s10 40 := by
    refine ⟨h10,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s10,s9,s8,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
  have rest := compareKey he ha hi len next a.len (by omega) u10 s10 row' (by simp (config := {decide := true}) only [s10,s9,s8,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]) (by simp (config := {decide := true}) only [s10,s9,s8,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero])
  exact w7.pre (w8.pre (w9.pre (rest)))


private theorem tryRow (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (next : NextRow e m a i n)
    (u5 : SailMachine) (s5 : CPU) (h : Row e a i (n+1) u5 s5 20) :
    Runs e m a u5 s5 (search m a i (n+1))
      (shortLog e 20 (row a i+4) :: quiet e 24 ::
        (if keyLen m a i = a.len then shortLog e 28 (row a i) :: quiet e 32 :: quiet e 36 ::
          checkLog e m a i (advance e (scan e m a (i+1) n)) a.len
         else advance e (scan e m a (i+1) n))) := by
  have h5 := h.atPC
  have loc : s5.reg 10 + (4#12).signExtend 64 = addr (row a i+4) := by
    rw [h.ptr]
    exact (BitVec.ofNat_add (n := 64) (row a i) 4).symm
  let s6 := cpuPut (cpuAdvance s5 4) 7 (addr (keyLen m a i))
  obtain ⟨u6,w5,h6⟩ := loadShort ha he h5 (by decide) (by decide)
    (h.mem.trans (funext ha.2.1.memory)) 7 10 4 (row a i+4) loc
    (by have := he.pairBound;unfold row;omega) (by have := he.enrAligned;unfold row;omega)
    (by decide) (by decide) (decode20 _ h5.board)
  change Ready e 24 u6 s6 at h6
  have flag : s6.reg 7 ≠ s6.reg 6 ↔ ¬keyLen m a i = a.len := by
    simp (config := {decide := true}) only [s6,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    exact not_congr (eqAddr _ _ (u32Bound _ _) (keyFits he i).2.2.2.1)
  let dest := if ¬keyLen m a i = a.len then 92 else 28
  let s7 := {s6 with pc := pcAt e dest}
  have cpu6 : cpuStep s6 (br 7 6 68 .BNE) = s7 := by
    have target : s6.pc + (68#13).signExtend 64 = pcAt e 92 := by
      rw [h6.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s6.reg 7 ≠ s6.reg 6) then
        {s6 with pc := s6.pc + (68#13).signExtend 64} else cpuAdvance s6 4) = _
    unfold s7 dest
    simp only [decide_eq_true_eq,flag,target]
    split
    · rfl
    · exact congrArg (fun p => {s6 with pc := p}) (advanceAt (s := s6) h6.pc 4)
  obtain ⟨u7,w6,ht⟩ := branch h6 (by decide) (by decide) _ (by decide) (decode24 _ h6.board)
    (retireBne _ _ h6.agree h6.board 7 6 68 (by decide) (h6.even (by decide) (by decide)))
    rfl dest cpu6 rfl
  change Ready e dest u7 s7 at ht
  have row' : Row e a i (n+1) u7 s7 dest := by
    refine ⟨ht,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s7,s6,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
  by_cases ok : keyLen m a i = a.len
  · have z : dest = 28 := ite_eq_right (fun no => no ok)
    rw [z] at row'
    have rest := beginKey he ha hi ok next u7 s7 row'
    simp only [search,ok,true_and,ite_true]
    exact w5.pre (w6.pre (rest))

  · have z : dest = 92 := ite_eq_left ok
    rw [z] at row'
    have rest := next u7 s7 row'
    simp only [search,ok,false_and,ite_false]
    exact w5.pre (w6.pre (rest))


private theorem loop (he : Entry m a) (ha : admitted e m a) (i n : Nat) (fit : i+n = a.count)
    (u4 : SailMachine) (s4 : CPU) (h : Row e a i n u4 s4 16) :
    Runs e m a u4 s4 (search m a i n) (scan e m a i n) := by
  have lt : n < 2^64 := by have := he.pairBound;omega
  have h4 := h.atPC
  induction n generalizing i u4 s4 with
  | zero =>
    have flag : s4.reg 5 = s4.reg 0 ↔ 0 = 0 := by
      rw [h.left]
      exact eqAddr _ 0 lt (by decide)
    let dest := if 0 = 0 then 104 else 20
    let s5 := {s4 with pc := pcAt e dest}
    have cpu4 : cpuStep s4 (br 5 0 88 .BEQ) = s5 := by
      have target : s4.pc + (88#13).signExtend 64 = pcAt e 104 := by
        rw [h4.pc,pcAt,BitVec.add_assoc];rfl
      change (if decide (s4.reg 5 = s4.reg 0) then
          {s4 with pc := s4.pc + (88#13).signExtend 64} else cpuAdvance s4 4) = _
      unfold s5 dest
      simp only [decide_eq_true_eq,flag,target]
      split
      · rfl
      · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) h4.pc 4)
    obtain ⟨u5,w4,ht⟩ := branch h4 (by decide) (by decide) _ (by decide) (decode16 _ h4.board)
      (retireBeq _ _ h4.agree h4.board 5 0 88 (by decide) (h4.even (by decide) (by decide)))
      rfl dest cpu4 rfl
    change Ready e dest u5 s5 at ht
    have z : dest = 104 := by simp [dest]
    rw [z] at ht
    have rest := absent he ha u5 s5 ht h.mem
    exact w4.pre (rest)

  | succ n ih =>
    have flag : s4.reg 5 = s4.reg 0 ↔ n+1 = 0 := by
      rw [h.left]
      exact eqAddr _ 0 lt (by decide)
    let dest := if n+1 = 0 then 104 else 20
    let s5 := {s4 with pc := pcAt e dest}
    have cpu4 : cpuStep s4 (br 5 0 88 .BEQ) = s5 := by
      have target : s4.pc + (88#13).signExtend 64 = pcAt e 104 := by
        rw [h4.pc,pcAt,BitVec.add_assoc];rfl
      change (if decide (s4.reg 5 = s4.reg 0) then
          {s4 with pc := s4.pc + (88#13).signExtend 64} else cpuAdvance s4 4) = _
      unfold s5 dest
      simp only [decide_eq_true_eq,flag,target]
      split
      · rfl
      · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) h4.pc 4)
    obtain ⟨u5,w4,ht⟩ := branch h4 (by decide) (by decide) _ (by decide) (decode16 _ h4.board)
      (retireBeq _ _ h4.agree h4.board 5 0 88 (by decide) (h4.even (by decide) (by decide)))
      rfl dest cpu4 rfl
    change Ready e dest u5 s5 at ht
    have z : dest = 20 := by simp [dest]
    rw [z] at ht
    have row' : Row e a i (n+1) u5 s5 20 := by
      refine ⟨ht,h.mem,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s5,h.ptr,h.data,h.query,h.left,h.len,regPC,putOther,putSelf,BitVec.add_zero]
    have next : NextRow e m a i n :=
      advanceRow (fun v t hv => ih (i+1) (by omega) v t hv (by omega) hv.atPC)
    have rest := tryRow he ha (by omega) next u5 s5 row'
    exact w4.pre (rest)

private theorem start {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.sail e.cpu (ref m a) (footprint e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let u0 := e.sail
  have ag0 : StateAgrees e.canRead u0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard u0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have h0 : Ready e 0 u0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩

  have a0 : s0.reg 10 = addr a.enr := h.argRegs 0 (by simp [argsList])
  have a1 : s0.reg 11 = addr a.bytes := h.argRegs 1 (by simp [argsList])
  have a2 : s0.reg 12 = addr a.query := h.argRegs 2 (by simp [argsList])
  have mem : s0.mem = m := funext h.memory
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.enr+128)))
  obtain ⟨u1,w0,h1⟩ := read ha h0 (by decide) (by decide) 10 a.enr 3208 a0 mem he.enrFit
    he.enrAligned ha.2.2.1 (fun _ h => Or.inl h) 5 128 (by decide) (by decide)
    (by decide) (by decide) (decode0 _ h0.board)
  change Ready e 4 u1 s1 at h1
  let s2 := cpuPut (cpuAdvance s1 4) 10 (addr (a.enr+136))
  have cpu1 : cpuStep s1 (addi 10 10 136) = s2 := by
    change cpuPut (cpuAdvance s1 4) 10 (s1.reg 10 + ((136) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [s1,a0,a1,a2,regPC,putOther,putSelf,BitVec.add_zero]
    unfold s2 addr
    rw [show ((136) : BitVec 12).signExtend 64 = BitVec.ofNat 64 136 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨u2,w1,h2⟩ := setReg h1 (by decide) (by decide) _ (by decide) (decode4 _ h1.board)
    (retireAddi _ _ h1.agree h1.board 10 10 136) rfl 10 _ (by decide) cpu1
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  change Ready e 8 u2 s2 at h2
  let s3 := cpuPut (cpuAdvance s2 4) 6 (addr (u64At m a.query))
  obtain ⟨u3,w2,h3⟩ := read ha h2 (by decide) (by decide) 12 a.query 16 a2 mem he.queryFit
    he.queryAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h)) 6 0 (by decide) (by decide)
    (by decide) (by decide) (decode8 _ h2.board)
  change Ready e 12 u3 s3 at h3
  let s4 := cpuPut (cpuAdvance s3 4) 12 (addr (a.query+8))
  have cpu3 : cpuStep s3 (addi 12 12 8) = s4 := by
    change cpuPut (cpuAdvance s3 4) 12 (s3.reg 12 + ((8) : BitVec 12).signExtend 64) = _
    simp (config := {decide := true}) only [s3,s2,s1,a0,a1,a2,regPC,putOther,putSelf,BitVec.add_zero]
    unfold s4 addr
    rw [show ((8) : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨u4,w3,h4⟩ := setReg h3 (by decide) (by decide) _ (by decide) (decode12 _ h3.board)
    (retireAddi _ _ h3.agree h3.board 12 12 8) rfl 12 _ (by decide) cpu3
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  change Ready e 16 u4 s4 at h4
  have row' : Row e a 0 a.count u4 s4 16 := by
    refine ⟨h4,rfl,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s4,s3,s2,s1,a0,a1,a2,he.countEq,he.lenEq,Nat.add_zero,row,Nat.mul_zero,regPC,putOther,putSelf,BitVec.add_zero]
  have rest := loop he ha 0 a.count (by omega) u4 s4 row'
  rw [ref_eq he]
  exact w0.pre (w1.pre (w2.pre (w3.pre (rest))))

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

end Lantern.Proofs.RISCV64.NodeEnrPair
