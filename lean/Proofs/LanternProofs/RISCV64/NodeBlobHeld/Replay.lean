import LanternProofs.RISCV64.NodeBlobHeld.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeBlobHeld

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBlobHeld
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open RootLookup (cpuStep SailWalk)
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
theorem retireWrite (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (hal : (s.reg 12).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 12 + (0#12).signExtend 64 = s.reg 12 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 29 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 29 → r ≠ 10 → r ≠ 7 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (mL : SailMachine) (sL : CPU) (init : Ready e 16 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 29 = addr n) :
    Runs e m a mL sL n (finishLog e a 16) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 29 ∧ r ≠ 7 ∧ r ≠ 28) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 16 (by decide) (by decide) pcL
    publish (by decide) (decode16 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : lantern_store_size.cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 29) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 20 := advanceAt (s := sL) (i := 16) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 20 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode20 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 22 := advanceAt (s := s1) (i := 20) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 29 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 22 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode22 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 16,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 20 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 22 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 22] := by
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


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 8 (a.query+32) :: quiet e 12 :: finishLog e a 16
  | i, n+1 =>
    readLog e 8 (a.query+32) :: quiet e 12 :: readLog e 24 (atIndex a i) ::
    readLog e 28 a.query :: quiet e 32 :: readLog e 36 (atIndex a i+8) :: readLog e 40 (a.query+8) ::
      quiet e 44 :: quiet e 48 :: readLog e 52 (atIndex a i+16) :: readLog e 56 (a.query+16) ::
      quiet e 60 :: quiet e 64 :: readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
    ((if hit m a i then [quiet e 120] else []) ++
      readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ selected, selected ≤ i → ∀ u s, Ready e 8 u s → s.reg 5 = addr i → s.reg 10 = addr (atIndex a i) →
    s.reg 29 = addr selected → Runs e m a u s (search m a i n selected) (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i+1) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u : SailMachine) (s : CPU) (h : Ready e 124 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 29 = addr selected) :
    Runs e m a u s (search m a (i+1) n selected)
      (readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (a.query+40)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 a.query 56 query mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 40 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 11 40) = s1 at cpu1
  change accesses s0 (readAt 6 11 40) = _ at access1
  have step1 := step32 ag0 bd0 code 124 (by decide) (by decide) pc0 (readAt 6 11 40)
    (by decide) (decode124 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 11 40),none⟩ : Event) =
      readLog e 124 (a.query+40) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 128 := advanceAt (s := s0) (i := 124) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
  have row1 : s1.reg 10 = addr (atIndex a i) := (putOther s0 4 6 10 _ (by decide)).trans row
  have stride : s1.reg 6 = addr a.stride := by
    rw [← he.strideEq]
    exact putSelf s0 4 6 _ (by decide)
  let s2 := cpuPut (cpuAdvance s1 4) 10 (addr (atIndex a (i+1)))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireAdd m1 s1 ag1 bd1 10 10 6
  have cpu2 : lantern_store_size.cpuStep s1 (alu 10 10 6 .ADD) = s2 := by
    change cpuPut (cpuAdvance s1 4) 10 (s1.reg 10 + s1.reg 6) = _
    rw [row1,stride,← BitVec.ofNat_add,nextIndex]
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code 128 (by decide) (by decide) pc1 (alu 10 10 6 .ADD)
    (by decide) (decode128 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (alu 10 10 6 .ADD),none⟩ : Event) =
      quiet e 128 := by
    rw [pc1,sp1] <;> rfl
  have pc2 : s2.pc = pcAt e 132 := advanceAt (s := s1) (i := 128) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 10 2 _ (by decide)).trans sp1
  have index : s2.reg 5 = addr i := by
    simp (config := {decide := true}) only [s2,s1,s0,putOther,ix]
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr (i+1))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAddi m2 s2 ag2 bd2 5 5 1
  have cpu3 : lantern_store_size.cpuStep s2 (addi 5 5 1) = s3 := by
    change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 + (1#12).signExtend 64) = _
    rw [index,show (1#12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 132 (by decide) (by decide) pc2 (addi 5 5 1)
    (by decide) (decode132 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (addi 5 5 1),none⟩ : Event) =
      quiet e 132 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 136 := advanceAt (s := s2) (i := 132) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 5 2 _ (by decide)).trans sp2

  have even : s3.pc.toNat % 2 = 0 := by
    rw [pc3,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireBne m3 s3 ag3 bd3 5 0 (-128) (by decide) even
  let s4 := cpuStep s3 (br 5 0 (-128) .BNE)
  have step4 := step32 ag3 bd3 code 136 (by decide) (by decide) pc3 (br 5 0 (-128) .BNE)
    (by decide) (decode136 m3 bd3) rt4
  have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (br 5 0 (-128) .BNE),none⟩ : Event) =
      quiet e 136 := by
    rw [pc3,sp3] <;> rfl

  have index' : s3.reg 5 = addr (i+1) := putSelf s2 4 5 _ (by decide)
  have nonzero : s3.reg 5 ≠ s3.reg 0 := by
    rw [index']
    intro eq
    have e0 := congrArg BitVec.toNat eq
    change (addr (i+1)).toNat = 0 at e0
    have := countBound he
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)] at e0
    omega
  have target : s3.pc + (-128#13).signExtend 64 = pcAt e 8 := by
    rw [pc3,pcAt,BitVec.add_assoc]; rfl
  have branch : s4 = {s3 with pc := pcAt e 8} := by
    change (if decide (s3.reg 5 ≠ s3.reg 0) then {s3 with pc := s3.pc + (-128#13).signExtend 64}
      else cpuAdvance s3 4) = _
    rw [ite_eq_left (decide_eq_true nonzero),target]
  have ready : Ready e 8 m4 s4 := by
    refine ⟨by rw [branch],by rw [branch]; exact h.mem,?_,ag4,bd4⟩
    intro r r5 r6 r7 r10 rtmp r28
    rw [branch]
    change s3.reg r = _
    simp only [s3,s2,s1,s0,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r10,putOther _ _ _ _ _ r6,
      h.saved r r5 r6 r7 r10 rtmp r28]
  have out : s4.reg 10 = addr (atIndex a (i+1)) := by
    rw [branch]
    exact (putOther s2 4 5 10 (addr (i+1)) (by decide)).trans (putSelf s1 4 10 _ (by decide))
  have keep : s4.reg 29 = addr selected := by
    rw [branch]
    change s3.reg 29 = _
    simp (config := {decide := true}) only [s3,s2,s1,s0,putOther,acc]
  have tail := next selected le m4 s4 ready (by rw [branch];exact index') out keep
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 rfl rfl obs4 walk)))),abi,
    sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys)))),post⟩

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (ins : instruction) (room : i+4 ≤ 140) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (result : Nat) (log : List Event)
    (next : ∀ w t, Ready e (i+4) w t → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t result log) :
    Runs e m a u s result (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e (i+4) w t := by
    refine ⟨?_,?_,?_,ag,bd⟩
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact advanceAt (s:=s) (i:=i) h.pc 4
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact h.mem
    intro r h5 h6 h29 h10 h7 h28
    apply Eq.trans _ (h.saved r h5 h6 h29 h10 h7 h28)
    apply putOther
    rcases dst with rfl|rfl|rfl|rfl <;> assumption
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


private theorem finishRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (m1 : SailMachine) (s1 : CPU) (h : Ready e 116 m1 s1)
    (index : s1.reg 5 = addr i) (ptr : s1.reg 10 = addr (atIndex a i)) (keep : s1.reg 29 = addr selected)
    (x : s1.reg 6 = mismatch m a i) :
    Runs e m a m1 s1 (search m a i (n+1) selected)
      (quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have code : Placed e.canRead e.base s1.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have pc1 := h.pc
  have sp1 := h.sp
  have bd1 := h.board
  have ag1 := h.agree
  have even : s1.pc.toNat % 2 = 0 := by
    rw [pc1,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireBne m1 s1 ag1 bd1 6 0 8 (by decide) even
  let s2 := cpuStep s1 (br 6 0 8 .BNE)
  have step2 := step32 ag1 bd1 code 116 (by decide) (by decide) pc1 (br 6 0 8 .BNE)
    (by decide) (decode116 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (br 6 0 8 .BNE),none⟩ : Event) =
      quiet e 116 := by
    rw [pc1,sp1] <;> rfl
  have branch : s2 = if hit m a i then cpuAdvance s1 4 else cpuAdvance s1 8 := by
    change (if decide (s1.reg 6 ≠ 0#64) then cpuAdvance s1 8 else cpuAdvance s1 4) = _
    simp only [x,decide_eq_true_eq,ne_eq,hit_iff,ite_not]
  have move (r : Reg) (j : Nat) : (cpuAdvance s1 j).reg r = s1.reg r :=
    (show ∀ (c : CPU), (cpuAdvance c j).reg r = c.reg r from fun _ => rfl) s1
  have saved (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 29) (r10 : r ≠ 10) (rtmp : r ≠ 7) (r28 : r ≠ 28) :
      (cpuAdvance s1 j).reg r = e.cpu.reg r := by
    rw [move]
    exact h.saved r r5 r6 r7 r10 rtmp r28
  have tail : Runs e m a m2 s2 (search m a i (n+1) selected)
      ((if hit m a i then [quiet e 120] else []) ++
        readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n) := by
    change StateAgrees e.canRead m2 s2 at ag2
    rw [branch] at ag2 ⊢
    rw [more]
    by_cases same : hit m a i
    · simp only [ite_eq_left same,List.cons_append,List.nil_append] at ag2 ⊢
      let c := cpuAdvance s1 4
      have pc2 : c.pc = pcAt e 120 := advanceAt (i := 116) pc1 4
      let s3 := cpuPut (cpuAdvance c 4) 29 (addr (i+1))
      obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAddi m2 c ag2 bd2 29 5 1
      have cpu3 : lantern_store_size.cpuStep c (addi 29 5 1) = s3 := by
        change cpuPut (cpuAdvance c 4) 29 (c.reg 5 + (1#12).signExtend 64) = _
        rw [show c.reg 5 = addr i from index,show (1#12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
      rw [cpu3] at ag3
      have step3 := step32 ag2 bd2 code 120 (by decide) (by decide) pc2 (addi 29 5 1)
        (by decide) (decode120 m2 bd2) rt3
      have obs3 : (⟨c.pc,c.reg 2,accesses c (addi 29 5 1),none⟩ : Event) =
          quiet e 120 := by rw [pc2,show c.reg 2 = e.cpu.reg 2 from sp1];rfl
      have ready : Ready e 124 m3 s3 :=
        ⟨advanceAt (i := 120) pc2 4,h.mem,fun r r5 r6 r7 r10 rtmp r28 =>
          (putOther c 4 29 r _ r7).trans (saved 4 r r5 r6 r7 r10 rtmp r28),ag3,bd3⟩
      obtain ⟨f,walk,abi,sys,post⟩ := advance ha he i n (i+1) (by omega) lt next m3 s3 ready
        ((putOther c 4 29 5 _ (by decide)).trans index)
        ((putOther c 4 29 10 _ (by decide)).trans ptr) (putSelf c 4 29 _ (by decide))
      exact ⟨f,toNext (e := e) step3 ag3 cpu3 rfl obs3 walk,abi,sys3.trans sys,post⟩
    · simp only [ite_eq_right same,List.nil_append] at ag2 ⊢
      exact advance ha he i n selected (by omega) lt next m2 _
        ⟨advanceAt (i := 116) pc1 8,h.mem,saved 8,ag2,bd2⟩ index ptr keep
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,toNext (e := e) step2 ag2 rfl rfl obs2 walk,abi,sys2.trans sys,post⟩

private theorem compare56 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u100 : SailMachine) (s100 : CPU) (H100 : Ready e 100 u100 s100)
    (ix : s100.reg 5 = addr i) (row : s100.reg 10 = addr (atIndex a i)) (acc : s100.reg 29 = addr selected)
    (tag : s100.reg 6 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
      (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+48)))) :
    Runs e m a u100 s100 (search m a i (n+1) selected)
      (readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H100 (readAt 7 10 56) (by decide) (by decide) (by decide)
    (decode100 _ H100.board) rfl 7 (by decide) (addr (u64At m ((atIndex a i)+56)))
    [⟨false,addr ((atIndex a i)+56),8⟩] ?_ _ _ ?_
  · exact loadField ha H100.agree H100.board 10 (atIndex a i) 64 row
      (H100.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 7 56 (by decide) (by decide)
  intro u104 s104 H104 v104 keep104
  refine putStep ha H104 (addi 28 0 2) (by decide) (by decide) (by decide)
    (decode104 _ H104.board) rfl 28 (by decide) 2 [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi _ _ H104.agree H104.board 28 0 2
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u108 s108 H108 v108 keep108
  refine putStep ha H108 (alu 7 7 28 .XOR) (by decide) (by decide) (by decide)
    (decode108 _ H108.board) rfl 7 (by decide) (s108.reg 7 ^^^ s108.reg 28) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H108.agree H108.board 7 7 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u112 s112 H112 v112 keep112
  refine putStep ha H112 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
    (decode112 _ H112.board) rfl 6 (by decide) (s112.reg 6 ||| s112.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireOR _ _ H112.agree H112.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u116 s116 H116 v116 keep116
  apply finishRow ha he i n selected le lt next _ _ H116
  · rw [keep116 5 (by decide),keep112 5 (by decide),keep108 5 (by decide),keep104 5 (by decide),ix]
  · rw [keep116 10 (by decide),keep112 10 (by decide),keep108 10 (by decide),keep104 10 (by decide),row]
  · rw [keep116 29 (by decide),keep112 29 (by decide),keep108 29 (by decide),keep104 29 (by decide),acc]
  · rw [v116,keep112 6 (by decide),keep108 6 (by decide),keep104 6 (by decide),tag,v112,keep108 7 (by decide),v104,v108]
    <;> rfl

private theorem compare32 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u84 : SailMachine) (s84 : CPU) (H84 : Ready e 84 u84 s84)
    (ix : s84.reg 5 = addr i) (row : s84.reg 10 = addr (atIndex a i)) (acc : s84.reg 29 = addr selected)
    (tag : s84.reg 6 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16))) |||
      (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24)))) :
    Runs e m a u84 s84 (search m a i (n+1) selected)
      (readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) ::
      quiet e 92 :: quiet e 96 :: readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H84 (readAt 7 10 32) (by decide) (by decide) (by decide)
    (decode84 _ H84.board) rfl 7 (by decide) (addr (u64At m ((atIndex a i)+32)))
    [⟨false,addr ((atIndex a i)+32),8⟩] ?_ _ _ ?_
  · exact loadField ha H84.agree H84.board 10 (atIndex a i) 64 row
      (H84.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 7 32 (by decide) (by decide)
  intro u88 s88 H88 v88 keep88
  have query : s88.reg 11 = addr a.query :=
    (H88.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha H88 (readAt 28 11 48) (by decide) (by decide) (by decide)
    (decode88 _ H88.board) rfl 28 (by decide) (addr (u64At m (a.query+48)))
    [⟨false,addr (a.query+48),8⟩] ?_ _ _ ?_
  · exact loadField ha H88.agree H88.board 11 a.query 56 query
      (H88.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 28 48 (by decide) (by decide)
  intro u92 s92 H92 v92 keep92
  refine putStep ha H92 (alu 7 7 28 .XOR) (by decide) (by decide) (by decide)
    (decode92 _ H92.board) rfl 7 (by decide) (s92.reg 7 ^^^ s92.reg 28) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H92.agree H92.board 7 7 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u96 s96 H96 v96 keep96
  refine putStep ha H96 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
    (decode96 _ H96.board) rfl 6 (by decide) (s96.reg 6 ||| s96.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireOR _ _ H96.agree H96.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u100 s100 H100 v100 keep100
  apply compare56 ha he i n selected le lt next _ _ H100
  · rw [keep100 5 (by decide),keep96 5 (by decide),keep92 5 (by decide),keep88 5 (by decide),ix]
  · rw [keep100 10 (by decide),keep96 10 (by decide),keep92 10 (by decide),keep88 10 (by decide),row]
  · rw [keep100 29 (by decide),keep96 29 (by decide),keep92 29 (by decide),keep88 29 (by decide),acc]
  · rw [v100,keep96 6 (by decide),keep92 6 (by decide),keep88 6 (by decide),tag,v96,keep92 7 (by decide),v88,v92]
    <;> rfl

private theorem compare24 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u68 : SailMachine) (s68 : CPU) (H68 : Ready e 68 u68 s68)
    (ix : s68.reg 5 = addr i) (row : s68.reg 10 = addr (atIndex a i)) (acc : s68.reg 29 = addr selected)
    (tag : s68.reg 6 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16)))) :
    Runs e m a u68 s68 (search m a i (n+1) selected)
      (readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H68 (readAt 7 10 24) (by decide) (by decide) (by decide)
    (decode68 _ H68.board) rfl 7 (by decide) (addr (u64At m ((atIndex a i)+24)))
    [⟨false,addr ((atIndex a i)+24),8⟩] ?_ _ _ ?_
  · exact loadField ha H68.agree H68.board 10 (atIndex a i) 64 row
      (H68.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 7 24 (by decide) (by decide)
  intro u72 s72 H72 v72 keep72
  have query : s72.reg 11 = addr a.query :=
    (H72.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha H72 (readAt 28 11 24) (by decide) (by decide) (by decide)
    (decode72 _ H72.board) rfl 28 (by decide) (addr (u64At m (a.query+24)))
    [⟨false,addr (a.query+24),8⟩] ?_ _ _ ?_
  · exact loadField ha H72.agree H72.board 11 a.query 56 query
      (H72.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 28 24 (by decide) (by decide)
  intro u76 s76 H76 v76 keep76
  refine putStep ha H76 (alu 7 7 28 .XOR) (by decide) (by decide) (by decide)
    (decode76 _ H76.board) rfl 7 (by decide) (s76.reg 7 ^^^ s76.reg 28) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H76.agree H76.board 7 7 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u80 s80 H80 v80 keep80
  refine putStep ha H80 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
    (decode80 _ H80.board) rfl 6 (by decide) (s80.reg 6 ||| s80.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireOR _ _ H80.agree H80.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u100 s100 H100 v100 keep100
  apply compare32 ha he i n selected le lt next _ _ H100
  · rw [keep100 5 (by decide),keep80 5 (by decide),keep76 5 (by decide),keep72 5 (by decide),ix]
  · rw [keep100 10 (by decide),keep80 10 (by decide),keep76 10 (by decide),keep72 10 (by decide),row]
  · rw [keep100 29 (by decide),keep80 29 (by decide),keep76 29 (by decide),keep72 29 (by decide),acc]
  · rw [v100,keep80 6 (by decide),keep76 6 (by decide),keep72 6 (by decide),tag,v80,keep76 7 (by decide),v72,v76]
    <;> rfl

private theorem compare16 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u52 : SailMachine) (s52 : CPU) (H52 : Ready e 52 u52 s52)
    (ix : s52.reg 5 = addr i) (row : s52.reg 10 = addr (atIndex a i)) (acc : s52.reg 29 = addr selected)
    (tag : s52.reg 6 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8)))) :
    Runs e m a u52 s52 (search m a i (n+1) selected)
      (readLog e 52 (atIndex a i+16) :: readLog e 56 (a.query+16) ::
      quiet e 60 :: quiet e 64 :: readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H52 (readAt 7 10 16) (by decide) (by decide) (by decide)
    (decode52 _ H52.board) rfl 7 (by decide) (addr (u64At m ((atIndex a i)+16)))
    [⟨false,addr ((atIndex a i)+16),8⟩] ?_ _ _ ?_
  · exact loadField ha H52.agree H52.board 10 (atIndex a i) 64 row
      (H52.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 7 16 (by decide) (by decide)
  intro u56 s56 H56 v56 keep56
  have query : s56.reg 11 = addr a.query :=
    (H56.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha H56 (readAt 28 11 16) (by decide) (by decide) (by decide)
    (decode56 _ H56.board) rfl 28 (by decide) (addr (u64At m (a.query+16)))
    [⟨false,addr (a.query+16),8⟩] ?_ _ _ ?_
  · exact loadField ha H56.agree H56.board 11 a.query 56 query
      (H56.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 28 16 (by decide) (by decide)
  intro u60 s60 H60 v60 keep60
  refine putStep ha H60 (alu 7 7 28 .XOR) (by decide) (by decide) (by decide)
    (decode60 _ H60.board) rfl 7 (by decide) (s60.reg 7 ^^^ s60.reg 28) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H60.agree H60.board 7 7 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u64 s64 H64 v64 keep64
  refine putStep ha H64 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
    (decode64 _ H64.board) rfl 6 (by decide) (s64.reg 6 ||| s64.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireOR _ _ H64.agree H64.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u68 s68 H68 v68 keep68
  apply compare24 ha he i n selected le lt next _ _ H68
  · rw [keep68 5 (by decide),keep64 5 (by decide),keep60 5 (by decide),keep56 5 (by decide),ix]
  · rw [keep68 10 (by decide),keep64 10 (by decide),keep60 10 (by decide),keep56 10 (by decide),row]
  · rw [keep68 29 (by decide),keep64 29 (by decide),keep60 29 (by decide),keep56 29 (by decide),acc]
  · rw [v68,keep64 6 (by decide),keep60 6 (by decide),keep56 6 (by decide),tag,v64,keep60 7 (by decide),v56,v60]
    <;> rfl

private theorem compare8 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u36 : SailMachine) (s36 : CPU) (H36 : Ready e 36 u36 s36)
    (ix : s36.reg 5 = addr i) (row : s36.reg 10 = addr (atIndex a i)) (acc : s36.reg 29 = addr selected)
    (tag : s36.reg 6 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0)))) :
    Runs e m a u36 s36 (search m a i (n+1) selected)
      (readLog e 36 (atIndex a i+8) :: readLog e 40 (a.query+8) ::
      quiet e 44 :: quiet e 48 :: readLog e 52 (atIndex a i+16) :: readLog e 56 (a.query+16) ::
      quiet e 60 :: quiet e 64 :: readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H36 (readAt 7 10 8) (by decide) (by decide) (by decide)
    (decode36 _ H36.board) rfl 7 (by decide) (addr (u64At m ((atIndex a i)+8)))
    [⟨false,addr ((atIndex a i)+8),8⟩] ?_ _ _ ?_
  · exact loadField ha H36.agree H36.board 10 (atIndex a i) 64 row
      (H36.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 7 8 (by decide) (by decide)
  intro u40 s40 H40 v40 keep40
  have query : s40.reg 11 = addr a.query :=
    (H40.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha H40 (readAt 28 11 8) (by decide) (by decide) (by decide)
    (decode40 _ H40.board) rfl 28 (by decide) (addr (u64At m (a.query+8)))
    [⟨false,addr (a.query+8),8⟩] ?_ _ _ ?_
  · exact loadField ha H40.agree H40.board 11 a.query 56 query
      (H40.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 28 8 (by decide) (by decide)
  intro u44 s44 H44 v44 keep44
  refine putStep ha H44 (alu 7 7 28 .XOR) (by decide) (by decide) (by decide)
    (decode44 _ H44.board) rfl 7 (by decide) (s44.reg 7 ^^^ s44.reg 28) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H44.agree H44.board 7 7 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u48 s48 H48 v48 keep48
  refine putStep ha H48 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
    (decode48 _ H48.board) rfl 6 (by decide) (s48.reg 6 ||| s48.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireOR _ _ H48.agree H48.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u52 s52 H52 v52 keep52
  apply compare16 ha he i n selected le lt next _ _ H52
  · rw [keep52 5 (by decide),keep48 5 (by decide),keep44 5 (by decide),keep40 5 (by decide),ix]
  · rw [keep52 10 (by decide),keep48 10 (by decide),keep44 10 (by decide),keep40 10 (by decide),row]
  · rw [keep52 29 (by decide),keep48 29 (by decide),keep44 29 (by decide),keep40 29 (by decide),acc]
  · rw [v52,keep48 6 (by decide),keep44 6 (by decide),keep40 6 (by decide),tag,v48,keep44 7 (by decide),v40,v44]
    <;> rfl

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n selected : Nat) (le : selected ≤ i) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u24 : SailMachine) (s24 : CPU) (H24 : Ready e 24 u24 s24)
    (ix : s24.reg 5 = addr i) (row : s24.reg 10 = addr (atIndex a i)) (acc : s24.reg 29 = addr selected) :
    Runs e m a u24 s24 (search m a i (n+1) selected)
      (readLog e 24 (atIndex a i) ::
    readLog e 28 a.query :: quiet e 32 :: readLog e 36 (atIndex a i+8) :: readLog e 40 (a.query+8) ::
      quiet e 44 :: quiet e 48 :: readLog e 52 (atIndex a i+16) :: readLog e 56 (a.query+16) ::
      quiet e 60 :: quiet e 64 :: readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
        ((if hit m a i then [quiet e 120] else []) ++
          readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) n)) := by
  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 64 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 64 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset ok
  have allow (q) (hq : Within (atIndex a i) 64 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  refine putStep ha H24 (readAt 6 10 0) (by decide) (by decide) (by decide)
    (decode24 _ H24.board) rfl 6 (by decide) (addr (u64At m ((atIndex a i)+0)))
    [⟨false,addr ((atIndex a i)+0),8⟩] ?_ _ _ ?_
  · exact loadField ha H24.agree H24.board 10 (atIndex a i) 64 row
      (H24.mem.trans (funext ha.2.1.memory))
      fits (alignedAt he i) win allow 6 0 (by decide) (by decide)
  intro u28 s28 H28 v28 keep28
  have query : s28.reg 11 = addr a.query :=
    (H28.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha H28 (readAt 7 11 0) (by decide) (by decide) (by decide)
    (decode28 _ H28.board) rfl 7 (by decide) (addr (u64At m (a.query+0)))
    [⟨false,addr (a.query+0),8⟩] ?_ _ _ ?_
  · exact loadField ha H28.agree H28.board 11 a.query 56 query
      (H28.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 7 0 (by decide) (by decide)
  intro u32 s32 H32 v32 keep32
  refine putStep ha H32 (alu 6 6 7 .XOR) (by decide) (by decide) (by decide)
    (decode32 _ H32.board) rfl 6 (by decide) (s32.reg 6 ^^^ s32.reg 7) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := RootLookup.retireXOR _ _ H32.agree H32.board 6 6 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u36 s36 H36 v36 keep36
  apply compare8 ha he i n selected le lt next _ _ H36
  · rw [keep36 5 (by decide),keep32 5 (by decide),keep28 5 (by decide),ix]
  · rw [keep36 10 (by decide),keep32 10 (by decide),keep28 10 (by decide),row]
  · rw [keep36 29 (by decide),keep32 29 (by decide),keep28 29 (by decide),acc]
  · rw [v36,keep32 6 (by decide),v28,v32]
    <;> rfl

private theorem checkCount {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n = a.count)
    (next : ∀ k, n = k+1 → Chain e m a (i+1) k)
    (selected : Nat) (le : selected ≤ i) (u : SailMachine) (s : CPU) (h : Ready e 8 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 29 = addr selected) :
    Runs e m a u s (search m a i n selected) (scan e m a i n) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (a.query+32)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 a.query 56 query mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 32 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 11 32) = s1 at cpu1
  change accesses s0 (readAt 6 11 32) = _ at access1
  have step1 := step32 ag0 bd0 code 8 (by decide) (by decide) pc0 (readAt 6 11 32)
    (by decide) (decode8 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 11 32),none⟩ : Event) =
      readLog e 8 (a.query+32) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 12 := advanceAt (s := s0) (i := 8) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0

  have limit : s1.reg 6 = addr a.count := by rw [← he.countEq]; exact putSelf s0 4 6 _ (by decide)
  have count : s1.reg 5 = addr i := (putOther s0 4 6 5 _ (by decide)).trans ix
  have ptr : s1.reg 10 = addr (atIndex a i) := (putOther s0 4 6 10 _ (by decide)).trans row
  have target : s1.pc + (12#13).signExtend 64 = pcAt e 24 := by
    rw [pc1,pcAt,BitVec.add_assoc]; rfl
  have low : Sail.BitVec.access (s1.pc + (12#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireBltu m1 s1 ag1 bd1 5 6 12 low
  let s2 := cpuStep s1 (br 5 6 12 .BLTU)
  have step2 := step32 ag1 bd1 code 12 (by decide) (by decide) pc1 (br 5 6 12 .BLTU)
    (by decide) (decode12 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (br 5 6 12 .BLTU),none⟩ : Event) =
      quiet e 12 := by
    rw [pc1,sp1] <;> rfl

  have branch : s2 = if i < a.count then cpuAdvance s1 12 else cpuAdvance s1 4 := by
    have bound := countBound he
    change (if decide ((s1.reg 5).toNat < (s1.reg 6).toNat) then cpuAdvance s1 12 else cpuAdvance s1 4) = _
    simp only [count,limit,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have move (r : Reg) (j : Nat) : (cpuAdvance s1 j).reg r = s1.reg r :=
    (show ∀ (c : CPU), (cpuAdvance c j).reg r = c.reg r from fun _ => rfl) s1
  have saved (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 29) (r10 : r ≠ 10) (rtmp : r ≠ 7) (r28 : r ≠ 28) :
      (cpuAdvance s1 j).reg r = e.cpu.reg r := by
    rw [move]
    exact (putOther s0 4 6 r _ r6).trans (h.saved r r5 r6 r7 r10 rtmp r28)
  have keep : s1.reg 29 = addr selected := (putOther s0 4 6 29 _ (by decide)).trans acc
  have tail : Runs e m a m2 s2 (search m a i n selected)
      (match n with
       | 0 => finishLog e a 16
       | k+1 => readLog e 24 (atIndex a i) ::
    readLog e 28 a.query :: quiet e 32 :: readLog e 36 (atIndex a i+8) :: readLog e 40 (a.query+8) ::
      quiet e 44 :: quiet e 48 :: readLog e 52 (atIndex a i+16) :: readLog e 56 (a.query+16) ::
      quiet e 60 :: quiet e 64 :: readLog e 68 (atIndex a i+24) :: readLog e 72 (a.query+24) ::
      quiet e 76 :: quiet e 80 :: readLog e 84 (atIndex a i+32) :: readLog e 88 (a.query+48) :: quiet e 92 :: quiet e 96 ::
      readLog e 100 (atIndex a i+56) :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 ::
          ((if hit m a i then [quiet e 120] else []) ++
            readLog e 124 (a.query+40) :: quiet e 128 :: quiet e 132 :: quiet e 136 :: scan e m a (i+1) k)) := by
    change StateAgrees e.canRead m2 s2 at ag2
    rw [branch] at ag2 ⊢
    cases n with
    | zero =>
      simp only [ite_eq_right (by omega : ¬i < a.count),empty] at ag2 ⊢
      exact found ha he m2 _ ⟨advanceAt (i := 12) pc1 4,h.mem,saved 4,ag2,bd2⟩ selected
        (by have := countBound he;omega) keep
    | succ k =>
      have lt : i < a.count := by omega
      simp only [ite_eq_left lt] at ag2 ⊢
      exact inspectRow ha he i k selected le lt (next k rfl) m2 _
        ⟨advanceAt (i := 12) pc1 12,h.mem,saved 12,ag2,bd2⟩ count ptr keep
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  have run := (toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 rfl rfl obs2 walk))
  refine ⟨f,?_,abi,sys1.trans (sys2.trans sys),post⟩
  cases n <;> exact run


private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact checkCount ha he i 0 total (by intro k bad; omega)
  | succ n ih =>
    apply checkCount ha he i (n+1) total
    intro k eq
    have : n = k := by omega
    subst k
    exact ih (i+1) (by omega)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: scan e m a 0 a.count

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
  have cpu : lantern_store_size.cpuStep s0 (addi 5 0 0) = s := rfl
  rw [cpu] at ag
  have st := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (addi 5 0 0)
    (by decide) (decode0 m0 bd0) rt
  have obs : (⟨s0.pc,s0.reg 2,accesses s0 (addi 5 0 0),none⟩ : Event) = quiet e 0 := by
    rw [pc0]; rfl
  have ready : Ready e 4 u s := ⟨advanceAt (s := s0) (i := 0) pc0 4,rfl,
    fun r h5 _ _ _ _ _ => putOther s0 4 5 r 0 h5,ag,bd⟩
  have ptr : s.reg 10 = addr (atIndex a 0) := by
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact (putOther s0 4 5 10 0 (by decide)).trans (h.argRegs 0 (by simp [argsList]))
  let b := cpuPut (cpuAdvance s 4) 29 0
  obtain ⟨u1,rt1,bd1,ag1,sys1⟩ := retireAddi u s ag bd 29 0 0
  have cpu1 : lantern_store_size.cpuStep s (addi 29 0 0) = b := rfl
  rw [cpu1] at ag1
  have st1 := step32 ag bd code 4 (by decide) (by decide) ready.pc (addi 29 0 0)
    (by decide) (decode4 u bd) rt1
  have obs1 : (⟨s.pc,s.reg 2,accesses s (addi 29 0 0),none⟩ : Event) = quiet e 4 := by
    rw [ready.pc,ready.sp];rfl
  have B : Ready e 8 u1 b := ⟨advanceAt (s := s) (i := 4) ready.pc 4,rfl,
    fun r h5 h6 h7 h10 htmp h28 => (putOther s 4 29 r 0 h7).trans (ready.saved r h5 h6 h7 h10 htmp h28),ag1,bd1⟩
  obtain ⟨f,hw,ret,sys',status,val,frame⟩ := loop ha he a.count 0 (Nat.zero_add _) 0 (by decide) u1 b B
    ((putOther s 4 29 5 _ (by decide)).trans (putSelf s0 4 5 0 (by decide)))
    ((putOther s 4 29 10 _ (by decide)).trans ptr) (putSelf s 4 29 0 (by decide))
  refine ⟨⟨f,toNext (e := e) st ag cpu rfl obs (toNext (e := e) st1 ag1 cpu1 rfl obs1 hw),
    ⟨ret,sys.trans (sys1.trans sys')⟩,⟨status,?_⟩,frame⟩⟩
  rw [ref_eq]
  exact val

end Lantern.Proofs.RISCV64.NodeBlobHeld
