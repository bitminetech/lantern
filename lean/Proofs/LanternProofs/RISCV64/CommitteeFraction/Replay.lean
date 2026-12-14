import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.CommitteeFraction.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.CommitteeFraction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeFraction
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions loadRoom br addi retireLoad retireAddi retireSrl)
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
  exact NodeForkLimit.retire_store_8 m s h b 4 13 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed a.preset e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬contract.writable m a p → mem p = e.cpu.mem p) : Placed a.preset e.canRead e.base mem := by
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 16 ∨ off = 104 ∨ off = 112) :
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
  saved : ∀ r, r ≠ 13 → r ≠ 14 → r ≠ 11 → r ≠ 10 → r ≠ 15 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


private def Post (a : Args) (n : Option Nat) (status : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  match n with
  | none => status = Status.INVALID_OVERFLOW
  | some v => status = Status.OK ∧ HoldsU64 mem a.out v

open lantern_store_size (multiply mulhuOp mulOp retireMultiply)

def finishLog (e : Env) (a : Args) (i : Nat) :=
  [⟨pcAt e i,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩,
    quiet e (i+4),quiet e (i+8)]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (n : Option Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post a n (f.cpu.reg 10).toNat f.cpu.mem ∧ (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)


private theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e 32 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 13 = addr n) :
    Runs e m a mL sL (some n) (finishLog e a 32) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega

  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 11 ∧ r ≠ 15 ∧ r ≠ 28) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := init.mem
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed a.preset e.canRead e.base sL.mem by rw [memLast]; exact code) 32 (by decide) (by decide) pcL
    publish (by cases a.preset <;> decide) (decode32 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 13) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 36 := advanceAt (s := sL) (i := 32) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 36 (by decide) (by decide) pc1
    (addi 10 0 0) (by cases a.preset <;> decide) (decode36 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 40 := advanceAt (s := s1) (i := 36) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 11 ∧ r ≠ 15 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 40 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode40 a.preset m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 32,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 36 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 40 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 40] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  refine ⟨final,tail,⟨?_,?_⟩,sys0.trans (sys1.trans sys2),⟨?_,?_⟩,?_⟩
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

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 13 ∨ r = 14 ∨ r = 10 ∨ r = 11 ∨ r = 15 ∨ r = 28)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w t b
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t b)

def failLog (e : Env) := [quiet e 42,quiet e 46]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {u : SailMachine} {s : CPU} (h : Ready e 42 u s) :
    Runs e m a u s none (failLog e) := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 10 0 4
  have st := step32 h.agree h.board (h.code ha) 42 (by decide) (by decide) h.pc
    (addi 10 0 4) (by cases a.preset <;> decide) (decode42 a.preset u h.board) rt
  let t := cpuPut (cpuAdvance s 4) 10 4
  have cpu : cpuStep s (addi 10 0 4) = t := rfl
  change StateAgrees e.canRead v (cpuStep s (addi 10 0 4)) at ag
  rw [cpu] at ag
  have ht : Ready e 46 v t := h.update 10 _ (by decide) ag bd
  have even : (t.reg 1).toNat % 2 = 0 := by
    rw [ht.saved 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ha.2.1.raEven
  obtain ⟨mf,rt2,_,ag2,sys2⟩ := retireReturn v t ag bd even
  have step2 := step16 ag bd (ht.code ha) 46 (by decide) (by decide) ht.pc (by decide)
    returnInst (by cases a.preset <;> decide) (decode46 a.preset v bd) rt2
  let final : Final := ⟨mf, cpuStep t returnInst⟩
  have obs : (⟨s.pc, s.reg 2, accesses s (addi 10 0 4), none⟩ : Event) = quiet e 42 := by
    rw [h.pc,h.sp]; rfl
  have obs2 : (⟨t.pc, t.reg 2, accesses t returnInst, none⟩ : Event) = quiet e 46 := by
    rw [ht.pc,ht.sp]; rfl
  have last : SailWalk e.canRead v t mf final.cpu [quiet e 46] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag2
  refine ⟨final,toNext (e := e) st ag cpu rfl obs last,⟨?_,?_⟩,sys.trans sys2,?_,?_⟩
  · change t.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even]
    exact ht.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨o,a1,b,c,d,f⟩ := avoid ⟨i,hi⟩
    exact ht.saved _ a1 b c o d f
  · change (t.reg 10).toNat = Status.INVALID_OVERFLOW
    rw [show t.reg 10 = 4 from putSelf s 4 10 _ (by decide)]
    rfl
  · intro q _
    change t.mem q = _
    rw [ht.mem,ha.2.1.memory]

private theorem branchNe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 48) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Option Nat) (log : List Event)
    (next : ∀ v t, Ready e (if s.reg r ≠ s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := retireBne u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BNE) wide decode rt
  let t := cpuStep s (br r y delta .BNE)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r ≠ s.reg y then j else i+4)} := by
    change (if decide (s.reg r ≠ s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r ≠ s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e (if s.reg r ≠ s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (ins : instruction) (room : i+4 ≤ 48) (align : i%2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 13 ∨ rd = 14 ∨ rd = 15 ∨ rd = 11)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (result : Option Nat) (log : List Event)
    (next : ∀ w t, Ready e (i+4) w t → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t result log) :
    Runs e m a u s result (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e (i+4) w t := by
    refine ⟨?_,?_,?_,ag,bd⟩
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact advanceAt (s:=s) (i:=i) h.pc 4
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact h.mem
    intro r h5 h6 h11 h10 h7 h28
    apply Eq.trans _ (h.saved r h5 h6 h11 h10 h7 h28)
    apply putOther
    rcases dst with rfl|rfl|rfl|rfl <;> assumption
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


private theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hp : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · intro h
    have h0 : (x * y) / 2 ^ 64 = 0 := by
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using congrArg BitVec.toNat h
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp h0
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]


def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 a.total :: quiet e 4 :: readLog e 8 a.percent :: quiet e 12 :: quiet e 16 ::
    if product m a < 2^64 then
      quiet e 20 :: quiet e 24 :: quiet e 28 :: finishLog e a 32
    else failLog e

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
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have H0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  suffices Runs e m a m0 s0 (ref m a) (footprint e m a) by

    obtain ⟨f,w,ret,sys,post,frame⟩ := this
    exact ⟨⟨f,w,⟨ret,sys⟩,post,frame⟩⟩
  have hw := weight_lt m a
  have hb := SeenSize.u64At_lt m a.percent
  rw [ref_eq,footprint]
  refine putStep ha H0 (readAt 13 10 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode0 a.preset _ H0.board) rfl 13 (by decide) (addr (u64At m a.total)) [⟨false,addr a.total,8⟩] ?_ _ _ ?_
  · exact loadField ha H0.agree H0.board 10 a.total 8 (h.argRegs 0 (by simp [argsList]))
      (funext h.memory) he.totalFit he.totalAligned ha.2.2.1 (fun _ h => Or.inl h) 13 0 (by decide) (by decide)
  intro u4 s4 H4 val4 keep4
  refine putStep ha H4 (shift a.preset) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode4 a.preset _ H4.board) rfl 13 (by decide) (addr (weight m a)) [] ?_ _ _ ?_
  · let imm := BitVec.ofNat 6 (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset)
    obtain ⟨w,rt,bd,ag,sys⟩ := retireSrl u4 s4 H4.agree H4.board 13 13 imm
    have eq : cpuStep s4 (shift a.preset) = cpuPut (cpuAdvance s4 4) 13 (addr (weight m a)) := by
      change cpuPut (cpuAdvance s4 4) 13 (s4.reg 13 >>> imm.toNat) = _
      have n : imm.toNat = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by
        unfold imm
        cases a.preset <;> rfl
      rw [n,val4]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
      rfl
    refine ⟨w,rt,bd,?_,sys,eq,rfl⟩
    rw [← eq];exact ag
  intro u8 s8 H8 val8 keep8
  have a8 : s8.reg 11 = addr a.percent := by
    rw [keep8 _ (by decide),keep4 _ (by decide)]
    exact h.argRegs 1 (by simp [argsList])
  refine putStep ha H8 (readAt 14 11 0) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode8 a.preset _ H8.board) rfl 14 (by decide) (addr (u64At m a.percent)) [⟨false,addr a.percent,8⟩] ?_ _ _ ?_
  · exact loadField ha H8.agree H8.board 11 a.percent 8 a8 (H8.mem.trans (funext h.memory))
      he.percentFit he.percentAligned ha.2.2.2.1 (fun _ h => Or.inr h) 14 0 (by decide) (by decide)
  intro u12 s12 H12 val12 keep12
  have t12 : s12.reg 13 = addr (weight m a) := (keep12 _ (by decide)).trans val8
  refine putStep ha H12 (times 15 mulhuOp) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode12 a.preset _ H12.board) rfl 15 (by decide) (addr (product m a / 2^64)) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr H12.agree H12.board 4 (times 15 mulhuOp) 15 _
      (exec_MUL_run _ s12 (H12.agree.regs.next _) 14 13 15 mulhuOp)
    have eq : cpuStep s12 (times 15 mulhuOp) = cpuPut (cpuAdvance s12 4) 15 (addr (product m a / 2^64)) := by
      change cpuPut _ 15 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s12.reg 13) (s12.reg 14) .High) = _
      rw [mult_unsigned_high,t12,val12,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hb]
      rfl
    refine ⟨w,rt,bd,?_,sys,eq,rfl⟩
    rw [← eq];exact ag
  intro u16 s16 H16 val16 keep16
  refine branchNe ha H16 15 0 26 42 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode16 a.preset _ H16.board) rfl _ _ ?_
  intro u20 s20 H20 keep20
  have high : s16.reg 15 = s16.reg 0 ↔ product m a < 2^64 := by
    rw [val16,show s16.reg 0 = 0 from rfl]
    exact high_zero_iff _ _ hw hb
  by_cases fits : product m a < 2^64
  case neg =>
    rw [ite_eq_right fits,ite_eq_right fits]
    rw [ite_eq_left (mt high.mp fits)] at H20
    exact fail ha H20
  rw [ite_eq_left fits,ite_eq_left fits]
  rw [ite_eq_right (not_not_intro (high.mpr fits))] at H20
  have t20 : s20.reg 13 = addr (weight m a) := by rw [keep20,keep16 _ (by decide),t12]
  have b20 : s20.reg 14 = addr (u64At m a.percent) := by rw [keep20,keep16 _ (by decide),val12]
  refine putStep ha H20 (times 13 mulOp) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode20 a.preset _ H20.board) rfl 13 (by decide) (addr (product m a)) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr H20.agree H20.board 4 (times 13 mulOp) 13 _
      (exec_MUL_run _ s20 (H20.agree.regs.next _) 14 13 13 mulOp)
    have eq : cpuStep s20 (times 13 mulOp) = cpuPut (cpuAdvance s20 4) 13 (addr (product m a)) := by
      change cpuPut _ 13 (mult_to_bits_half (l := 64) .Signed .Signed (s20.reg 13) (s20.reg 14) .Low) = _
      rw [mult_signed_low,t20,b20,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hb]
      change cpuPut _ 13 (addr (product m a % 2^64)) = _
      rw [Nat.mod_eq_of_lt fits]
    refine ⟨w,rt,bd,?_,sys,eq,rfl⟩
    rw [← eq];exact ag
  intro u24 s24 H24 val24 keep24
  refine putStep ha H24 (addi 14 0 100) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode24 a.preset _ H24.board) rfl 14 (by decide) (100) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u24 s24 H24.agree H24.board 14 0 100
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u28 s28 H28 val28 keep28
  have t28 : s28.reg 13 = addr (product m a) := (keep28 _ (by decide)).trans val24
  refine putStep ha H28 (quotient) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode28 a.preset _ H28.board) rfl 13 (by decide) (addr (product m a / 100)) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr H28.agree H28.board 4 quotient 13 _
      (exec_DIVU _ s28 (H28.agree.regs.next _) 14 13 13 (by rw [val28];decide))
    have eq : cpuStep s28 quotient = cpuPut (cpuAdvance s28 4) 13 (addr (product m a / 100)) := by
      change cpuPut _ 13 (addr ((s28.reg 13).toNat / (s28.reg 14).toNat)) = _
      rw [t28,val28,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
      rfl
    refine ⟨w,rt,bd,?_,sys,eq,rfl⟩
    rw [← eq];exact ag
  intro u32 s32 H32 val32 _
  exact found ha he u32 s32 H32 _ (by omega : product m a / 100 < 2^64) val32

end Lantern.Proofs.RISCV64.CommitteeFraction
