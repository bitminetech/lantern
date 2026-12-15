import LanternProofs.RISCV64.ProduceAttBits.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceAttBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceAttBits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
open lantern_store_size (cpuStep accesses SailWalk retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 136) :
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


private structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  mem : s.mem = e.cpu.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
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
    (n : Nat) (bound : n < 2^64) (len : sL.reg 7 = addr n) :
    Runs e m a mL sL n (finishLog e a 16) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17 ∧ r ≠ 28 ∧ r ≠ 29) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2
  have outL := (keep 13 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 13).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 16 (by decide) (by decide) pcL
    publish (by decide) (decode16 mL bdL) rt0
  have ptr : sL.reg 13 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 13 + (0#12).signExtend 64) (sL.reg 7) } = _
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
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17 ∧ r ≠ 28 ∧ r ≠ 29) : s2.reg r = e.cpu.reg r :=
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

def innerLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat)
    (tail : List Event) : Nat → Nat → List Event
  | _, 0 => readLog e 60 (atIndex a i+136) :: quiet e 64 :: tail
  | d, k+1 =>
    quiet e 28 :: readLog e 32 (atIndex a i+d) :: quiet e 36 :: readLog e 40 (a.query+d) ::
    quiet e 44 :: (if u64At m (atIndex a i+d) = u64At m (a.query+d) then
      quiet e 48 :: quiet e 52 :: quiet e 56 :: innerLog e m a i tail (d+8) k else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 8 a.size :: quiet e 12 :: finishLog e a 16
  | i, n+1 => readLog e 8 a.size :: quiet e 12 :: quiet e 24 ::
      innerLog e m a i (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) 0 16

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ counted, counted ≤ i*2048 → ∀ u s, Ready e 8 u s → s.reg 5 = addr i → s.reg 10 = addr (atIndex a i) →
    s.reg 7 = addr counted → Runs e m a u s (counted + search m a i n) (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n counted : Nat) (le : counted ≤ (i+1)*2048) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u : SailMachine) (s : CPU) (h : Ready e 68 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 7 = addr counted) :
    Runs e m a u s (counted + search m a (i+1) n)
      (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  let s1 := s
  let m1 := u
  have ag1 := h.agree
  have bd1 := h.board
  have pc1 := h.pc
  have sp1 := h.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 (addr (atIndex a (i+1)))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireAddi m1 s1 ag1 bd1 10 10 504
  have cpu2 : cpuStep s1 (addi 10 10 504) = s2 := by
    change cpuPut (cpuAdvance s1 4) 10 (s.reg 10 + addr a.stride) = _
    rw [row,← BitVec.ofNat_add,nextIndex]
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code 68 (by decide) (by decide) pc1 (addi 10 10 504)
    (by decide) (decode68 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (addi 10 10 504),none⟩ : Event) =
      quiet e 68 := by
    rw [pc1,sp1] <;> rfl
  have pc2 : s2.pc = pcAt e 72 := advanceAt (s := s1) (i := 68) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 10 2 _ (by decide)).trans sp1
  have index : s2.reg 5 = addr i := by
    simp (config := {decide := true}) only [s2,s1,putOther,ix]
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr (i+1))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAddi m2 s2 ag2 bd2 5 5 1
  have cpu3 : cpuStep s2 (addi 5 5 1) = s3 := by
    change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 + (1#12).signExtend 64) = _
    rw [index,show (1#12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 72 (by decide) (by decide) pc2 (addi 5 5 1)
    (by decide) (decode72 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (addi 5 5 1),none⟩ : Event) =
      quiet e 72 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 76 := advanceAt (s := s2) (i := 72) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 5 2 _ (by decide)).trans sp2

  have even : s3.pc.toNat % 2 = 0 := by
    rw [pc3,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireBne m3 s3 ag3 bd3 5 0 (-68) (by decide) even
  let s4 := cpuStep s3 (br 5 0 (-68) .BNE)
  have step4 := step32 ag3 bd3 code 76 (by decide) (by decide) pc3 (br 5 0 (-68) .BNE)
    (by decide) (decode76 m3 bd3) rt4
  have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (br 5 0 (-68) .BNE),none⟩ : Event) =
      quiet e 76 := by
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
  have target : s3.pc + (-68#13).signExtend 64 = pcAt e 8 := by
    rw [pc3,pcAt,BitVec.add_assoc]; rfl
  have branch : s4 = {s3 with pc := pcAt e 8} := by
    change (if decide (s3.reg 5 ≠ s3.reg 0) then {s3 with pc := s3.pc + (-68#13).signExtend 64}
      else cpuAdvance s3 4) = _
    rw [ite_eq_left (decide_eq_true nonzero),target]
  have ready : Ready e 8 m4 s4 := by
    refine ⟨by rw [branch],by rw [branch]; exact h.mem,?_,ag4,bd4⟩
    intro r r5 r6 r7 r10 r28 r29
    rw [branch]
    change s3.reg r = _
    simp only [s3,s2,s1,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r10,putOther _ _ _ _ _ r6,
      h.saved r r5 r6 r7 r10 r28 r29]
  have out : s4.reg 10 = addr (atIndex a (i+1)) := by
    rw [branch]
    exact (putOther s2 4 5 10 (addr (i+1)) (by decide)).trans (putSelf s1 4 10 _ (by decide))
  have keep : s4.reg 7 = addr counted := by
    rw [branch]
    change s3.reg 7 = _
    simp (config := {decide := true}) only [s3,s2,s1,putOther,acc]
  have tail := next counted le m4 s4 ready (by rw [branch];exact index') out keep
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨f,(toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 rfl rfl obs4 walk))),abi,
    sys2.trans (sys3.trans (sys4.trans sys)),post⟩

private theorem addLength {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u : SailMachine) (s : CPU) (h : Ready e 60 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 7 = addr counted) :
    Runs e m a u s ((counted+lengthAt m a i)+search m a (i+1) n)
      (readLog e 60 (atIndex a i+136) :: quiet e 64 :: (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n)) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u

  have ok := fitAt he lt
  have fits : Fits (atIndex a i) 144 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 144 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by omega)
  have allow (q) (hq : Within (atIndex a i) 144 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  have aligned : atIndex a i % 8 = 0 := by
    simp [atIndex,Nat.add_mod,Nat.mul_mod,he.tableAligned,Args.stride]
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (atIndex a i+136)))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 10 (atIndex a i) 144 row mem fits aligned win allow 6 136 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 10 136) = s1 at cpu1
  change accesses s0 (readAt 6 10 136) = _ at access1
  have step1 := step32 ag0 bd0 code 60 (by decide) (by decide) pc0 (readAt 6 10 136)
    (by decide) (decode60 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 10 136),none⟩ : Event) =
      readLog e 60 (atIndex a i+136) := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 64 := advanceAt (s := s0) (i := 60) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
  let s2 := cpuPut (cpuAdvance s1 4) 7 (addr (counted+lengthAt m a i))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireAdd m1 s1 ag1 bd1 7 7 6
  have cpu2 : cpuStep s1 (alu 7 7 6 .ADD) = s2 := by
    have x : s1.reg 7 = addr counted := (putOther s0 4 6 7 _ (by decide)).trans acc
    have y : s1.reg 6 = addr (lengthAt m a i) := putSelf s0 4 6 _ (by decide)
    change cpuPut (cpuAdvance s1 4) 7 (s1.reg 7 + s1.reg 6) = _
    rw [x,y,← BitVec.ofNat_add]
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code 64 (by decide) (by decide) pc1 (alu 7 7 6 .ADD)
    (by decide) (decode64 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (alu 7 7 6 .ADD),none⟩ : Event) = quiet e 64 := by
    rw [pc1,sp1]; rfl
  have ready : Ready e 68 m2 s2 := by
    refine ⟨advanceAt (s := s1) (i := 64) pc1 4,h.mem,?_,ag2,bd2⟩
    intro r r5 r6 r7 r10 r28 r29
    exact (putOther s1 4 7 r _ r7).trans ((putOther s0 4 6 r _ r6).trans (h.saved r r5 r6 r7 r10 r28 r29))
  obtain ⟨f,walk,abi,sys,post⟩ := advance ha he i n (counted+lengthAt m a i)
    (by have := lengthBound he lt;omega) lt next m2 s2 ready
    (by simp (config := {decide := true}) only [s2,s1,s0,putOther,ix])
    (by simp (config := {decide := true}) only [s2,s1,s0,putOther,row])
    (putSelf s1 4 7 _ (by decide))
  exact ⟨f,toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2 walk),abi,sys1.trans (sys2.trans sys),post⟩

private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (d : Nat) (fit : d+8 ≤ 128)
    (u : SailMachine) (s : CPU) (h : Ready e 48 u s) (ix : s.reg 29 = addr d)
    (q : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if d+8 < 128 then 28 else 60) v t → t.reg 29 = addr (d+8) →
      (∀ r, r ≠ 6 → r ≠ 29 → t.reg r = s.reg r) →
      Runs e m a v t q log) :
    Runs e m a u s q (quiet e 48 :: quiet e 52 :: quiet e 56 :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  let b := cpuPut (cpuAdvance s 4) 29 (addr (d+8))
  obtain ⟨v,rtB,bdB,agB,sysB⟩ := retireAddi u s h.agree h.board 29 29 8
  have cpuB : cpuStep s (addi 29 29 8) = b := by
    change cpuPut (cpuAdvance s 4) 29 (s.reg 29 + (8#12).signExtend 64) = _
    rw [ix,show (8#12).signExtend 64 = addr 8 from rfl,← BitVec.ofNat_add]
  rw [cpuB] at agB
  have stepB := step32 h.agree h.board code 48 (by decide) (by decide) h.pc (addi 29 29 8)
    (by decide) (decode48 u h.board) rtB
  have obsB : (⟨s.pc,s.reg 2,accesses s (addi 29 29 8),none⟩ : Event) = quiet e 48 := by
    rw [h.pc,h.sp]; rfl
  have pcB : b.pc = pcAt e 52 := advanceAt (s := s) (i := 48) h.pc 4
  have spB : b.reg 2 = e.cpu.reg 2 := (putOther s 4 29 2 _ (by decide)).trans h.sp
  let c := cpuPut (cpuAdvance b 4) 6 128
  obtain ⟨w,rtC,bdC,agC,sysC⟩ := retireAddi v b agB bdB 6 0 128
  have cpuC : cpuStep b (addi 6 0 128) = c := rfl
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 52 (by decide) (by decide) pcB (addi 6 0 128)
    (by decide) (decode52 v bdB) rtC
  have obsC : (⟨b.pc,b.reg 2,accesses b (addi 6 0 128),none⟩ : Event) = quiet e 52 := by
    rw [pcB,spB]; rfl
  have pcC : c.pc = pcAt e 56 := advanceAt (s := b) (i := 52) pcB 4
  have spC : c.reg 2 = e.cpu.reg 2 := (putOther b 4 6 2 _ (by decide)).trans spB
  have count : c.reg 29 = addr (d+8) :=
    (putOther b 4 6 29 _ (by decide)).trans (putSelf s 4 29 _ (by decide))
  have limit : c.reg 6 = 128 := putSelf b 4 6 _ (by decide)
  have target : c.pc + (-28#13).signExtend 64 = pcAt e 28 := by
    rw [pcC,pcAt,BitVec.add_assoc]; rfl
  have low : Sail.BitVec.access (c.pc + (-28#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨z,rtZ,bdZ,agZ,sysZ⟩ := retireBltu w c agC bdC 29 6 (-28) low
  have stepZ := step32 agC bdC code 56 (by decide) (by decide) pcC (br 29 6 (-28) .BLTU)
    (by decide) (decode56 w bdC) rtZ
  have obsZ : (⟨c.pc,c.reg 2,accesses c (br 29 6 (-28) .BLTU),none⟩ : Event) = quiet e 56 := by
    rw [pcC,spC]; rfl
  let t := cpuStep c (br 29 6 (-28) .BLTU)
  have cpuZ : t = if d+8 < 128 then { c with pc := pcAt e 28 } else cpuAdvance c 4 := by
    simp only [t,cpuStep,br,limit,count,target,decide_eq_true_eq,
      show (addr (d+8)).toNat = d+8 from Nat.mod_eq_of_lt (by omega),
      show (128#64).toNat = 128 from rfl]
    change (if d+8 < 128 then { c with pc := c.pc + (-28#13).signExtend 64 } else cpuAdvance c 4) = _
    rw [target]
  have kept (r : Reg) : t.reg r = c.reg r := by rw [cpuZ]; split <;> rfl
  have ready : Ready e (if d+8 < 128 then 28 else 60) z t := by
    refine ⟨?_,?_,?_,agZ,bdZ⟩
    · rw [cpuZ]
      split
      · rfl
      · exact advanceAt (i := 56) pcC 4
    · rw [cpuZ]; split <;> exact h.mem
    · intro r a5 x a7 a10 y z'
      rw [kept,show c.reg r = b.reg r from putOther b 4 6 r _ x,
        show b.reg r = s.reg r from putOther s 4 29 r _ z']
      exact h.saved r a5 x a7 a10 y z'
  have stable (r : Reg) (x : r ≠ 6) (y : r ≠ 29) : t.reg r = s.reg r :=
    (kept r).trans ((putOther b 4 6 r _ x).trans (putOther s 4 29 r _ y))
  obtain ⟨f,walk,abi,sys,post⟩ := next z t ready ((kept 29).trans count) stable
  exact ⟨f,toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC
    (toNext (e := e) stepZ agZ rfl rfl obsZ walk)),abi,sysB.trans (sysC.trans (sysZ.trans sys)),post⟩


private theorem compareRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (k d : Nat) (fit : d+8*k = 128) (al : d%8 = 0)
    (u : SailMachine) (s : CPU) (h : Ready e (if d < 128 then 28 else 60) u s)
    (j : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 7 = addr counted)
    (ix : s.reg 29 = addr d) :
    Runs e m a u s ((if same m a i d k then counted+lengthAt m a i else counted) + search m a (i+1) n)
      (innerLog e m a i (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) d k) := by
  induction k generalizing u s d with
  | zero =>
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact addLength ha he i n counted le lt next u s h j row acc
  | succ k ih =>
    rw [ite_eq_left (by omega : d < 128)] at h
    have ok : d+8 ≤ 128 := by omega
    have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
    have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
    have ag0 := h.agree
    have bd0 := h.board
    have pc0 := h.pc
    have sp0 := h.sp
    let s0 := s
    let m0 := u
    have arg1 : s0.reg 10 = addr (atIndex a i) := row
    have bound := fitAt he lt
    have aligned : atIndex a i % 8 = 0 := by
      simp [atIndex,Nat.add_mod,Nat.mul_mod,he.tableAligned,Args.stride]
    have idx1 : s0.reg 29 = addr d := by
      exact ix
    let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (atIndex a i+d))
    obtain ⟨m1,rt1,bd1,ag1,sys1⟩ := retireAdd m0 s0 ag0 bd0 6 10 29
    have cpu1 : cpuStep s0 (alu 6 10 29 .ADD) = s1 := by
      change cpuPut (cpuAdvance s0 4) 6 (s0.reg 10 + s0.reg 29) = _
      rw [arg1,idx1,← BitVec.ofNat_add]
    rw [cpu1] at ag1
    have step1 := step32 ag0 bd0 code 28 (by decide) (by decide) pc0 (alu 6 10 29 .ADD)
      (by decide) (decode28 m0 bd0) rt1
    have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (alu 6 10 29 .ADD),none⟩ : Event) =
        quiet e 28 := by
      rw [pc0,sp0]; rfl
    have pc1 : s1.pc = pcAt e 32 := advanceAt (s := s0) (i := 28) pc0 4
    have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
    have fits1 : Fits (atIndex a i+d) 8 := by
      have := he.tableFit
      unfold atIndex
      unfold Fits at this ⊢
      omega
    have win1 : RAMWindow (addr (atIndex a i+d)) 8 := by
      rw [atIndex,Nat.add_assoc,show addr (a.table+(i*a.stride+d)) = addr a.table + addr (i*a.stride+d) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega)
    have allow1 (q) (hq : Within (atIndex a i+d) 8 q) : spec.readable m a q := by
      apply Or.inl
      unfold Within at hq ⊢
      unfold atIndex at hq
      omega
    let s2 := cpuPut (cpuAdvance s1 4) 6 (addr (u64At m (atIndex a i+d)))
    obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
      loadField ha (s := s1) ag1 bd1 6 (atIndex a i+d) 8
        (putSelf s0 4 6 _ (by decide)) mem fits1 (by have := aligned; omega)
        win1 allow1 6 0 (by decide) (by decide)
    change StateAgrees e.canRead m2 s2 at ag2
    change cpuStep s1 (readAt 6 6 0) = s2 at cpu2
    change accesses s1 (readAt 6 6 0) = _ at access2
    have step2 := step32 ag1 bd1 code 32 (by decide) (by decide) pc1 (readAt 6 6 0)
      (by decide) (decode32 m1 bd1) rt2
    have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 6 6 0),none⟩ : Event) =
        ⟨pcAt e 32,e.cpu.reg 2,[⟨false,addr (atIndex a i+d),8⟩],none⟩ := by
      rw [pc1,sp1,access2,Nat.add_zero]
    have pc2 : s2.pc = pcAt e 36 := advanceAt (s := s1) (i := 32) pc1 4
    have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 6 2 _ (by decide)).trans sp1
    have arg3 : s2.reg 11 = addr a.query := by
      simp (config := {decide := true}) only [s2,s1,putOther]
      exact (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList]))
    have idx3 : s2.reg 29 = addr d := by
      simp (config := {decide := true}) only [s2,s1,putOther,ix,s0]
    let s3 := cpuPut (cpuAdvance s2 4) 28 (addr (a.query+d))
    obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAdd m2 s2 ag2 bd2 28 11 29
    have cpu3 : cpuStep s2 (alu 28 11 29 .ADD) = s3 := by
      change cpuPut (cpuAdvance s2 4) 28 (s2.reg 11 + s2.reg 29) = _
      rw [arg3,idx3,← BitVec.ofNat_add]
    rw [cpu3] at ag3
    have step3 := step32 ag2 bd2 code 36 (by decide) (by decide) pc2 (alu 28 11 29 .ADD)
      (by decide) (decode36 m2 bd2) rt3
    have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (alu 28 11 29 .ADD),none⟩ : Event) =
        quiet e 36 := by
      rw [pc2,sp2]; rfl
    have pc3 : s3.pc = pcAt e 40 := advanceAt (s := s2) (i := 36) pc2 4
    have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 28 2 _ (by decide)).trans sp2
    have fits3 : Fits (a.query+d) 8 := by
      have := he.queryFit
      unfold Fits at this ⊢
      omega
    have win3 : RAMWindow (addr (a.query+d)) 8 := by
      rw [show addr (a.query+d) = addr a.query+addr d from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset ok
    have allow3 (q) (hq : Within (a.query+d) 8 q) : spec.readable m a q := by
      apply Or.inr
      apply Or.inl
      unfold Within at hq ⊢
      omega
    let s4 := cpuPut (cpuAdvance s3 4) 28 (addr (u64At m (a.query+d)))
    obtain ⟨m4,rt4,bd4,ag4,sys4,cpu4,access4⟩ :=
      loadField ha (s := s3) ag3 bd3 28 (a.query+d) 8
        (putSelf s2 4 28 _ (by decide)) mem fits3 (by have := he.queryAligned; omega)
        win3 allow3 28 0 (by decide) (by decide)
    change StateAgrees e.canRead m4 s4 at ag4
    change cpuStep s3 (readAt 28 28 0) = s4 at cpu4
    change accesses s3 (readAt 28 28 0) = _ at access4
    have step4 := step32 ag3 bd3 code 40 (by decide) (by decide) pc3 (readAt 28 28 0)
      (by decide) (decode40 m3 bd3) rt4
    have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (readAt 28 28 0),none⟩ : Event) =
        ⟨pcAt e 40,e.cpu.reg 2,[⟨false,addr (a.query+d),8⟩],none⟩ := by
      rw [pc3,sp3,access4,Nat.add_zero]
    have pc4 : s4.pc = pcAt e 44 := advanceAt (s := s3) (i := 40) pc3 4
    have sp4 : s4.reg 2 = e.cpu.reg 2 := (putOther s3 4 28 2 _ (by decide)).trans sp3

    have even : s4.pc.toNat % 2 = 0 := by
      rw [pc4,pcAt,pcNat code (by decide)]
      have := code.aligned
      omega
    obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retireBne m4 s4 ag4 bd4 6 28 24 (by decide) even
    have step5 := step32 ag4 bd4 code 44 (by decide) (by decide) pc4 (br 6 28 24 .BNE)
      (by decide) (decode44 m4 bd4) rt5
    have obs5 : (⟨s4.pc,s4.reg 2,accesses s4 (br 6 28 24 .BNE),none⟩ : Event) = quiet e 44 := by
      rw [pc4,sp4]; rfl
    have x : s4.reg 6 = addr (u64At m (atIndex a i+d)) := by
      simp (config := {decide := true}) only [s4,s3,s2,putOther,putSelf]
    have y : s4.reg 28 = addr (u64At m (a.query+d)) := putSelf s3 4 28 _ (by decide)
    have kept (r : Reg) (r5 : r ≠ 6) (r6 : r ≠ 28) : s4.reg r = s.reg r := by
      simp only [s4,s3,s2,s1,s0,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r6]
    let t := cpuStep s4 (br 6 28 24 .BNE)
    have cpu5 : t = if u64At m (atIndex a i+d) = u64At m (a.query+d) then
        cpuAdvance s4 4 else cpuAdvance s4 24 := by
      change (if decide (s4.reg 6 ≠ s4.reg 28) then cpuAdvance s4 24 else cpuAdvance s4 4) = _
      have inj (l r : Nat) (hl : l < 2^64) (hr : r < 2^64) : addr l = addr r ↔ l = r := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr]
      simp only [x,y,decide_eq_true_eq,ne_eq,inj _ _ (SeenSize.u64At_lt _ _) (SeenSize.u64At_lt _ _),ite_not]
    have move (r : Reg) (j : Nat) : (cpuAdvance s4 j).reg r = s4.reg r := by
      exact (show ∀ (x : CPU), (cpuAdvance x j).reg r = x.reg r from fun x => rfl) s4
    have savedAt (v : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) (r10 : r ≠ 10)
        (r28 : r ≠ 28) (r29 : r ≠ 29) :
        (cpuAdvance s4 v).reg r = e.cpu.reg r :=
      (move r v).trans ((kept r r6 r28).trans (h.saved r r5 r6 r7 r10 r28 r29))
    have jt := (kept 5 (by decide) (by decide)).trans j
    have rt := (kept 10 (by decide) (by decide)).trans row
    have ct := (kept 7 (by decide) (by decide)).trans acc
    have tail : Runs e m a m5 t
        ((if same m a i d (k+1) then counted+lengthAt m a i else counted) + search m a (i+1) n)
        (if u64At m (atIndex a i+d) = u64At m (a.query+d) then
          quiet e 48 :: quiet e 52 :: quiet e 56 :: innerLog e m a i (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) (d+8) k
         else (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n)) := by
      change StateAgrees e.canRead m5 t at ag5
      rw [cpu5] at ag5 ⊢
      rw [sameStep]
      by_cases same : u64At m (atIndex a i+d) = u64At m (a.query+d)
      · rw [ite_eq_left same] at ag5
        rw [ite_eq_left same,ite_eq_left same,decide_eq_true same,Bool.true_and]
        have ready : Ready e 48 m5 (cpuAdvance s4 4) :=
          ⟨advanceAt (i := 44) pc4 4,h.mem,savedAt 4,ag5,bd5⟩
        exact increment ha d ok m5 _ ready ((move 29 4).trans ((kept 29 (by decide) (by decide)).trans ix))
          _ _ (fun v r ready off stable => ih (d+8) (by omega) (by omega) v r ready
            ((stable 5 (by decide) (by decide)).trans jt) ((stable 10 (by decide) (by decide)).trans rt)
            ((stable 7 (by decide) (by decide)).trans ct) off)
      · rw [ite_eq_right same] at ag5
        rw [ite_eq_right same,ite_eq_right same,decide_eq_false same,Bool.false_and]
        exact advance ha he i n counted (by omega) lt next m5 (cpuAdvance s4 24)
          ⟨advanceAt (i := 44) pc4 24,h.mem,savedAt 24,ag5,bd5⟩ jt rt ct
    obtain ⟨f,walk,abi,sys,post⟩ := tail
    rw [innerLog]
    exact ⟨f,toNext (e := e) step1 ag1 cpu1 rfl obs1
      (toNext (e := e) step2 ag2 cpu2 rfl obs2
      (toNext (e := e) step3 ag3 cpu3 rfl obs3
      (toNext (e := e) step4 ag4 cpu4 rfl obs4
      (toNext (e := e) step5 ag5 rfl rfl obs5 walk)))),abi,
      sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans sys)))),post⟩

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n counted : Nat) (le : counted ≤ i*2048) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (u : SailMachine) (s : CPU) (h : Ready e 24 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 7 = addr counted) :
    Runs e m a u s (counted+search m a i (n+1))
      (quiet e 24 :: innerLog e m a i (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) 0 16) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  let b := cpuPut (cpuAdvance s 4) 29 0
  obtain ⟨v,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 29 0 0
  have cpu : cpuStep s (addi 29 0 0) = b := rfl
  rw [cpu] at ag
  have st := step32 h.agree h.board code 24 (by decide) (by decide) h.pc (addi 29 0 0)
    (by decide) (decode24 u h.board) rt
  have obs : (⟨s.pc,s.reg 2,accesses s (addi 29 0 0),none⟩ : Event) = quiet e 24 := by
    rw [h.pc,h.sp]; rfl
  have ready : Ready e 28 v b := ⟨advanceAt (s := s) (i := 24) h.pc 4,h.mem,
    fun r h5 h6 h7 h10 h28 h29 => (putOther s 4 29 r _ h29).trans (h.saved r h5 h6 h7 h10 h28 h29),ag,bd⟩
  obtain ⟨f,walk,abi,sys',post⟩ := compareRow ha he i n counted le lt next 16 0 rfl rfl v b
    (by rw [ite_eq_left (by decide : 0 < 128)]; exact ready)
    ((putOther s 4 29 5 _ (by decide)).trans ix)
    ((putOther s 4 29 10 _ (by decide)).trans row)
    ((putOther s 4 29 7 _ (by decide)).trans acc)
    (putSelf s 4 29 _ (by decide))
  rw [more]
  exact ⟨f,toNext (e := e) st ag cpu rfl obs walk,abi,sys.trans sys',post⟩

private theorem checkCount {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n = a.count)
    (next : ∀ k, n = k+1 → Chain e m a (i+1) k)
    (counted : Nat) (le : counted ≤ i*2048) (u : SailMachine) (s : CPU) (h : Ready e 8 u s)
    (ix : s.reg 5 = addr i) (row : s.reg 10 = addr (atIndex a i)) (acc : s.reg 7 = addr counted) :
    Runs e m a u s (counted + search m a i n) (scan e m a i n) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s.reg 12 = addr a.size :=
    (h.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 2 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s0 := s
  let m0 := u
  let s1 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m a.size))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 12 a.size 8 query mem he.sizeFit he.sizeAligned
      ha.2.2.2.2.1 (fun _ hq => Or.inr (Or.inr hq)) 6 0 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 6 12 0) = s1 at cpu1
  change accesses s0 (readAt 6 12 0) = _ at access1
  have step1 := step32 ag0 bd0 code 8 (by decide) (by decide) pc0 (readAt 6 12 0)
    (by decide) (decode8 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 6 12 0),none⟩ : Event) =
      readLog e 8 a.size := by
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
  have saved (j : Nat) (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) (r7 : r ≠ 7) (r10 : r ≠ 10) (r28 : r ≠ 28) (r29 : r ≠ 29) :
      (cpuAdvance s1 j).reg r = e.cpu.reg r := by
    rw [move]
    exact (putOther s0 4 6 r _ r6).trans (h.saved r r5 r6 r7 r10 r28 r29)
  have keep : s1.reg 7 = addr counted := (putOther s0 4 6 7 _ (by decide)).trans acc
  have tail : Runs e m a m2 s2 (counted + search m a i n)
      (match n with
       | 0 => finishLog e a 16
       | k+1 => quiet e 24 :: innerLog e m a i (quiet e 68 :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) k) 0 16) := by
    change StateAgrees e.canRead m2 s2 at ag2
    rw [branch] at ag2 ⊢
    cases n with
    | zero =>
      simp only [ite_eq_right (by omega : ¬i < a.count),empty,Nat.add_zero] at ag2 ⊢
      exact found ha he m2 _ ⟨advanceAt (i := 12) pc1 4,h.mem,saved 4,ag2,bd2⟩ counted
        (by have := countLimit he;omega) keep
    | succ k =>
      have lt : i < a.count := by omega
      simp only [ite_eq_left lt] at ag2 ⊢
      exact inspectRow ha he i k counted le lt (next k rfl) m2 _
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
  have cpu : cpuStep s0 (addi 5 0 0) = s := rfl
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
  let b := cpuPut (cpuAdvance s 4) 7 0
  obtain ⟨u1,rt1,bd1,ag1,sys1⟩ := retireAddi u s ag bd 7 0 0
  have cpu1 : cpuStep s (addi 7 0 0) = b := rfl
  rw [cpu1] at ag1
  have st1 := step32 ag bd code 4 (by decide) (by decide) ready.pc (addi 7 0 0)
    (by decide) (decode4 u bd) rt1
  have obs1 : (⟨s.pc,s.reg 2,accesses s (addi 7 0 0),none⟩ : Event) = quiet e 4 := by
    rw [ready.pc,ready.sp];rfl
  have B : Ready e 8 u1 b := ⟨advanceAt (s := s) (i := 4) ready.pc 4,rfl,
    fun r h5 h6 h7 h10 h28 h29 => (putOther s 4 7 r 0 h7).trans (ready.saved r h5 h6 h7 h10 h28 h29),ag1,bd1⟩
  obtain ⟨f,hw,ret,sys',status,val,frame⟩ := loop ha he a.count 0 (Nat.zero_add _) 0 (by decide) u1 b B
    ((putOther s 4 7 5 _ (by decide)).trans (putSelf s0 4 5 0 (by decide)))
    ((putOther s 4 7 10 _ (by decide)).trans ptr) (putSelf s 4 7 0 (by decide))
  refine ⟨⟨f,toNext (e := e) st ag cpu rfl obs (toNext (e := e) st1 ag1 cpu1 rfl obs1 hw),
    ⟨ret,sys.trans (sys1.trans sys')⟩,⟨status,?_⟩,frame⟩⟩
  rw [ref_eq]
  rw [Nat.zero_add] at val
  exact val

end Lantern.Proofs.RISCV64.ProduceAttBits
