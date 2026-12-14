import LanternProofs.RISCV64.NodeColumnCount.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeColumnCount

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeColumnCount
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_app_hex_digit (cpuStep SailWalk retireAND)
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
    (win : RAMWindow (s.reg 11) 8) (hal : (s.reg 11).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 7 11 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl <;> rfl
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
    (mL : SailMachine) (sL : CPU) (init : Ready e 20 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 7 = addr n) :
    Runs e m a mL sL n (finishLog e a 20) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1
  have outL := (keep 11 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 11).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 20 (by decide) (by decide) pcL
    publish (by decide) (decode20 mL bdL) rt0
  have ptr : sL.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 11 + (0#12).signExtend 64) (sL.reg 7) } = _
    rw [ptr, len, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 24 := advanceAt (s := sL) (i := 20) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 24 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode24 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 26 := advanceAt (s := s1) (i := 24) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 26 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode26 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 20,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 24 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 26 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 26] := by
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


private theorem branch {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 60) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r 0 delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r = 0 then i+4 else j) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := retireBne u s h.agree h.board r 0 delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r 0 delta .BNE) wide decode rt
  let t := cpuStep s (br r 0 delta .BNE)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r 0 delta .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r = 0 then i+4 else j)} := by
    change (if decide (s.reg r ≠ s.reg 0) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [show s.reg 0 = 0 from rfl,decide_eq_true_eq,ite_not]
    by_cases z : s.reg r = 0
    · rw [ite_eq_left z,ite_eq_left z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
    · rw [ite_eq_right z,ite_eq_right z,dest]
  have ready : Ready e (if s.reg r = 0 then i+4 else j) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem clear {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i j : Nat} {delta : BitVec 13}
    (whereAt : (i = 8 ∧ j = 28 ∧ delta = -32) ∨ (i = 16 ∧ j = 44 ∧ delta = -40))
    (v : Addr) (acc : Nat) (room : acc < 128)
    (m0 : SailMachine) (s0 : CPU) (h : Ready e j m0 s0)
    (ptr : s0.reg 10 = addr a.columns) (val : s0.reg 5 = v) (cnt : s0.reg 7 = addr acc)
    (result : Nat) (log : List Event)
    (next : ∀ u s, Ready e i u s → s.reg 10 = addr a.columns →
      s.reg 5 = v &&& (v-1) → s.reg 7 = addr (acc+1) → Runs e m a u s result log) :
    Runs e m a m0 s0 result (quiet e j :: quiet e (j+4) :: quiet e (j+8) :: quiet e (j+12) :: log) := by
  have code : Placed e.canRead e.base s0.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s1 := cpuPut (cpuAdvance s0 4) 6 (v-1)
  obtain ⟨m1,rt1,bd1,ag1,sys1⟩ := retireAddi m0 s0 ag0 bd0 6 5 (-1)
  have cpu1 : cpuStep s0 (addi 6 5 (-1)) = s1 := by
    change cpuPut (cpuAdvance s0 4) 6 (s0.reg 5 + (-1#12).signExtend 64) = _
    rw [val,show (-1#12).signExtend 64 = -(1 : Addr) from rfl, ← BitVec.sub_eq_add_neg]
  change StateAgrees e.canRead m1 (cpuStep s0 (addi 6 5 (-1))) at ag1
  rw [cpu1] at ag1
  have step1 := step32 ag0 bd0 code j (by omega) (by omega) pc0 (addi 6 5 (-1))
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        · exact decode28 m0 bd0
        · exact decode44 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (addi 6 5 (-1)),none⟩ : Event) = quiet e j := by
    rw [pc0,sp0];rfl
  have pc1 : s1.pc = pcAt e (j+4) := advanceAt (s := s0) (i := j) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 6 2 _ (by decide)).trans sp0
  let s2 := cpuPut (cpuAdvance s1 4) 5 (v &&& (v-1))
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retireAND m1 s1 ag1 bd1 5 5 6
  have cpu2 : cpuStep s1 (alu 5 5 6 .AND) = s2 := by
    change cpuPut (cpuAdvance s1 4) 5 (s1.reg 5 &&& s1.reg 6) = _
    rw [show s1.reg 5 = v from (putOther s0 4 6 5 _ (by decide)).trans val,
      show s1.reg 6 = v-1 from putSelf s0 4 6 _ (by decide)]
  change StateAgrees e.canRead m2 (cpuStep s1 (alu 5 5 6 .AND)) at ag2
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code (j+4) (by omega) (by omega) pc1 (alu 5 5 6 .AND)
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        · exact decode32 m1 bd1
        · exact decode48 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (alu 5 5 6 .AND),none⟩ : Event) = quiet e (j+4) := by
    rw [pc1,sp1];rfl
  have pc2 : s2.pc = pcAt e (j+8) := advanceAt (s := s1) (i := (j+4)) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 5 2 _ (by decide)).trans sp1
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr (acc+1))
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireAddi m2 s2 ag2 bd2 7 7 1
  have cpu3 : cpuStep s2 (addi 7 7 1) = s3 := by
    have x : s2.reg 7 = addr acc := by
      simp (config := {decide := true}) only [s2,s1,putOther,cnt]
    change cpuPut (cpuAdvance s2 4) 7 (s2.reg 7 + (1#12).signExtend 64) = _
    rw [x,show (1#12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  change StateAgrees e.canRead m3 (cpuStep s2 (addi 7 7 1)) at ag3
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code (j+8) (by omega) (by omega) pc2 (addi 7 7 1)
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
    (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
        · exact decode36 m2 bd2
        · exact decode52 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (addi 7 7 1),none⟩ : Event) = quiet e (j+8) := by
    rw [pc2,sp2];rfl
  have pc3 : s3.pc = pcAt e (j+12) := advanceAt (s := s2) (i := (j+8)) pc2 4
  have ready : Ready e (j+12) m3 s3 := by
    refine ⟨pc3,h.mem,?_,ag3,bd3⟩
    intro r r5 r6 r7 r10
    simp only [s3,s2,s1,putOther _ _ _ _ _ r5,putOther _ _ _ _ _ r6,putOther _ _ _ _ _ r7,
      h.saved r r5 r6 r7 r10]
  have inc : s3.reg 7 = addr (acc+1) := putSelf s2 4 7 _ (by decide)
  have nonzero : s3.reg 7 ≠ 0 := by
    rw [inc]
    intro eq
    have hx := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc+1 < 2^64)] at hx
    change acc+1 = 0 at hx
    omega
  have tail : Runs e m a m3 s3 result (quiet e (j+12)::log) := by
    refine branch ha ready 7 delta i (by omega) (by omega)
      (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide) (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
      (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
          · exact decode40 m3 bd3
          · exact decode56 m3 bd3)
      (by rcases whereAt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide) result log ?_
    intro u s H regs
    rw [ite_eq_right nonzero] at H
    refine next u s H ?_ ?_ ((regs 7).trans inc)
    · simp (config := {decide := true}) only [regs,s3,s2,s1,putOther,ptr]
    · simp (config := {decide := true}) only [regs,s3,s2,putOther,putSelf]
  obtain ⟨f,w,abi,sys,post⟩ := tail
  exact ⟨f,toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2 (toNext (e := e) step3 ag3 cpu3 rfl obs3 w)),
    abi,sys1.trans (sys2.trans (sys3.trans sys)),post⟩


def scan (e : Env) (i j : Nat) : Nat → List Event → List Event
  | 0, tail => quiet e i :: tail
  | n+1, tail => quiet e i :: quiet e j :: quiet e (j+4) :: quiet e (j+8) ::
      quiet e (j+12) :: scan e i j n tail

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i j : Nat) (hi : (i = 8 ∧ j = 28) ∨ (i = 16 ∧ j = 44))
    (result : Nat) (tail : List Event) (n : Nat) (v : Addr) (hv : count v = n)
    (acc : Nat) (limit : acc+n ≤ 128)
    (next : ∀ u t, Ready e (i+4) u t → t.reg 10 = addr a.columns →
      t.reg 7 = addr (acc+n) → Runs e m a u t result tail)
    (u : SailMachine) (s : CPU) (h : Ready e i u s) (ptr : s.reg 10 = addr a.columns)
    (val : s.reg 5 = v) (cnt : s.reg 7 = addr acc) :
    Runs e m a u s result (scan e i j n tail) := by
  induction n generalizing u s v acc with
  | _ =>
    rw [scan]
    refine branch ha h 5 (if i = 8 then 20 else 28) j (by omega) (by omega)
      (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
      (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact decode8 u h.board
          · exact decode16 u h.board)
      (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) result _ ?_
    intro u' t H regs
    rw [val] at H
    first
    | have zero : v = 0 := EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mp hv
      rw [ite_eq_left zero] at H
      exact next u' t H ((regs 10).trans ptr) ((regs 7).trans cnt)
    | rename_i n ih
      have nz : v ≠ 0 := fun z => Nat.succ_ne_zero n
        (hv.symm.trans (EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mpr z))
      rw [ite_eq_right nz] at H
      have dec : count (v &&& (v-1)) = n := Nat.succ.inj ((clearOne v nz).trans hv)
      refine clear ha (i := i) (delta := if i = 8 then -32 else -40)
        (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) v acc (by omega) u' t H ((regs 10).trans ptr)
        ((regs 5).trans val) ((regs 7).trans cnt) result _ ?_
      exact ih _ dec (acc+1) (by omega) (by rw [show acc+1+n = acc+(n+1) by omega];exact next)

abbrev dataWord := Lantern.Reference.NodeColumnCount.word

private theorem readMask {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {i : Nat} (off : Nat)
    (hi : (i = 4 ∧ off = 0) ∨ (i = 12 ∧ off = 8)) {u : SailMachine} {s : CPU}
    (h : Ready e i u s) (ptr : s.reg 10 = addr a.columns) (n : Nat) (cnt : s.reg 7 = addr n)
    (result : Nat) (tail : List Event)
    (next : ∀ v t, Ready e (i+4) v t → t.reg 10 = addr a.columns →
      t.reg 5 = dataWord m (a.columns+off) → t.reg 7 = addr n → Runs e m a v t result tail) :
    Runs e m a u s result (readLog e i (a.columns+off)::tail) := by
  have code : Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  let dst := addr (u64At m (a.columns+off))
  let t := cpuPut (cpuAdvance s 4) 5 dst
  let ins := readAt 5 10 (BitVec.ofNat 12 off)
  obtain ⟨v,rt,bd,ag,sys,cpu,access⟩ := loadField ha h.agree h.board 10 a.columns 16 ptr
    (h.mem.trans (funext ha.2.1.memory)) he.columnsFit he.columnsAligned ha.2.2.1 (fun _ h => h)
    5 off (by omega) (by omega)
  change StateAgrees e.canRead v t at ag
  change cpuStep s ins = t at cpu
  change accesses s ins = _ at access
  have step := step32 h.agree h.board code i (by omega) (by omega) h.pc ins
    (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (by rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact decode4 u h.board
        · exact decode12 u h.board) rt
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = readLog e i (a.columns+off) := by
    rw [h.pc,h.sp,access];rfl
  have ready : Ready e (i+4) v t :=
    ⟨advanceAt (s := s) (i := i) h.pc 4,h.mem,
      fun r r5 r6 r7 r10 => (putOther s 4 5 r dst r5).trans (h.saved r r5 r6 r7 r10),ag,bd⟩
  obtain ⟨f,w,abi,sys',post⟩ := next v t ready
    ((putOther s 4 5 10 dst (by decide)).trans ptr)
    ((putSelf s 4 5 dst (by decide)).trans (word_eq _ _).symm)
    ((putOther s 4 5 7 dst (by decide)).trans cnt)
  exact ⟨f,toNext (e := e) step ag cpu rfl obs w,abi,sys.trans sys',post⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 4 a.columns ::
    scan e 8 28 (count (dataWord m a.columns)) (readLog e 12 (a.columns+8) ::
      scan e 16 44 (count (dataWord m (a.columns+8))) (finishLog e a 20))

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
  let s := cpuPut (cpuAdvance s0 4) 7 0
  obtain ⟨u,rt,bd,ag,sys⟩ := retireAddi m0 s0 ag0 bd0 7 0 0
  have cpu : cpuStep s0 (addi 7 0 0) = s := rfl
  change StateAgrees e.canRead u (cpuStep s0 (addi 7 0 0)) at ag
  rw [cpu] at ag
  have st := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (addi 7 0 0)
    (by decide) (decode0 m0 bd0) rt
  have obs : (⟨s0.pc,s0.reg 2,accesses s0 (addi 7 0 0),none⟩ : Event) = quiet e 0 := by
    rw [pc0]; rfl
  have ready : Ready e 4 u s := ⟨advanceAt (s := s0) (i := 0) pc0 4,rfl,
    fun r _ _ h7 _ => putOther s0 4 7 r 0 h7,ag,bd⟩

  have ptr : s.reg 10 = addr a.columns :=
    (putOther s0 4 7 10 0 (by decide)).trans (h.argRegs 0 (by simp [argsList]))
  have tail : Runs e m a u s (ref m a) (readLog e 4 a.columns ::
      scan e 8 28 (count (dataWord m a.columns)) (readLog e 12 (a.columns+8) ::
        scan e 16 44 (count (dataWord m (a.columns+8))) (finishLog e a 20))) := by
    have hb := bound m a
    rw [ref_eq] at hb
    refine readMask ha he 0 (by decide) ready ptr 0 (putSelf s0 4 7 0 (by decide)) _ _ ?_
    intro v t T col lo zero
    refine loop ha 8 28 (by decide) _ _ _ _ rfl 0 ?_ ?_ v t T col lo zero
    · unfold dataWord;omega
    intro v' t' H col' cnt
    rw [Nat.zero_add] at cnt
    refine readMask ha he 8 (by decide) H col' _ cnt _ _ ?_
    intro v₁ t₁ H₁ col₁ high keep
    refine loop ha 16 44 (by decide) _ _ _ _ rfl _ hb ?_ v₁ t₁ H₁ col₁ high keep
    intro v₂ t₂ H₂ _ total
    change t₂.reg 7 = addr (count (Lantern.Reference.NodeColumnCount.word m a.columns) +
      count (Lantern.Reference.NodeColumnCount.word m (a.columns+8))) at total
    rw [← ref_eq] at total
    exact found ha he v₂ t₂ H₂ _ (by have := bound m a;omega) total
  obtain ⟨f,w,ret,sys',status,val,frame⟩ := tail
  exact ⟨⟨f,toNext (e := e) st ag cpu rfl obs w,⟨ret,sys.trans sys'⟩,⟨status,val⟩,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeColumnCount
