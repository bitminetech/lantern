import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeStreamList.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeStreamList

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeStreamList
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll multiply mulOp retireMultiply)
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
    (win : RAMWindow (s.reg 12) 8) (hal : (s.reg 12).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 12 + (0#12).signExtend 64 = s.reg 12 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 6 12 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
    (mL : SailMachine) (sL : CPU) (init : Ready e 32 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 6 = addr n) :
    Runs e m a mL sL n (finishLog e a 32) := by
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 32 (by decide) (by decide) pcL
    publish (by decide) (decode32 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 6) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 36 := advanceAt (s := sL) (i := 32) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 36 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode36 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 38 := advanceAt (s := s1) (i := 36) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 38 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode38 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 32,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 36 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 38 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 38] := by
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


abbrev Agrees := StateAgrees

variable {canRead : Addr → Nat → Bool}

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    lantern_store_size.Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : lantern_store_size.Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, cpuAdvance, cond, hc]

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

def responseLog (e : Env) (a : Args) : List Event :=
  quiet e 12 :: readLog e 16 (a.query+16) :: quiet e 20 :: readLog e 24 (a.query+8) :: quiet e 28 :: finishLog e a 32

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.response :: readLog e 4 a.query :: quiet e 8 ::
    (if u64At m a.response = 0 then finishLog e a 32 else responseLog e a)

private theorem responsePath {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (m0 : SailMachine) (s0 : CPU) (h : Ready e 12 m0 s0)
    (id : s0.reg 5 = addr (u64At m a.response)) (pos : u64At m a.response ≠ 0) :
    Runs e m a m0 s0 (externalList m a) (responseLog e a) := by
  have code : Placed e.canRead e.base s0.mem := by rw [h.mem,← ha.1.placed]; exact ha.2.1.placed
  have mem : s0.mem = m := h.mem.trans (funext ha.2.1.memory)
  have query : s0.reg 11 = addr a.query :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  have ag0 := h.agree
  have bd0 := h.board
  have pc0 := h.pc
  have sp0 := h.sp
  let s1 := cpuPut (cpuAdvance s0 4) 5 (s0.reg 5 + (-1#64))
  obtain ⟨m1,rt1,bd1,ag1,sys1⟩ := retireAddi m0 s0 ag0 bd0 5 5 (-1)
  have cpu1 : cpuStep s0 (addi 5 5 (-1)) = s1 := by rfl
  rw [cpu1] at ag1
  have step1 := step32 ag0 bd0 code 12 (by decide) (by decide) pc0 (addi 5 5 (-1))
    (by decide) (decode12 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (addi 5 5 (-1)),none⟩ : Event) =
      quiet e 12 := by
    rw [pc0,sp0] <;> rfl
  have pc1 : s1.pc = pcAt e 16 := advanceAt (s := s0) (i := 12) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans sp0
  have q1 : s1.reg 11 = addr a.query := by
    simp (config := {decide := true}) only [s1,putOther,query]
  let s2 := cpuPut (cpuAdvance s1 4) 6 (addr (u64At m (a.query+16)))
  obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
    loadField ha (s := s1) ag1 bd1 11 a.query 24 q1 mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 16 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 6 11 16) = s2 at cpu2
  change accesses s1 (readAt 6 11 16) = _ at access2
  have step2 := step32 ag1 bd1 code 16 (by decide) (by decide) pc1 (readAt 6 11 16)
    (by decide) (decode16 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 6 11 16),none⟩ : Event) =
      readLog e 16 (a.query+16) := by
    rw [pc1,sp1,access2] <;> rfl
  have pc2 : s2.pc = pcAt e 20 := advanceAt (s := s1) (i := 16) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 6 2 _ (by decide)).trans sp1
  let s3 := cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 * s2.reg 6)
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireMultiply m2 s2 ag2 bd2 5 mulOp
  have cpu3 : cpuStep s2 (multiply 5 mulOp) = s3 := by
    change cpuPut (cpuAdvance s2 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s2.reg 5) (s2.reg 6) .Low) = _
    rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code 20 (by decide) (by decide) pc2 (multiply 5 mulOp)
    (by decide) (decode20 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (multiply 5 mulOp),none⟩ : Event) =
      quiet e 20 := by
    rw [pc2,sp2] <;> rfl
  have pc3 : s3.pc = pcAt e 24 := advanceAt (s := s2) (i := 20) pc2 4
  have sp3 : s3.reg 2 = e.cpu.reg 2 := (putOther s2 4 5 2 _ (by decide)).trans sp2
  have q3 : s3.reg 11 = addr a.query := by
    simp (config := {decide := true}) only [s3,s2,s1,putOther,query]
  let s4 := cpuPut (cpuAdvance s3 4) 6 (addr (u64At m (a.query+8)))
  obtain ⟨m4,rt4,bd4,ag4,sys4,cpu4,access4⟩ :=
    loadField ha (s := s3) ag3 bd3 11 a.query 24 q3 mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 8 (by decide) (by decide)
  change StateAgrees e.canRead m4 s4 at ag4
  change cpuStep s3 (readAt 6 11 8) = s4 at cpu4
  change accesses s3 (readAt 6 11 8) = _ at access4
  have step4 := step32 ag3 bd3 code 24 (by decide) (by decide) pc3 (readAt 6 11 8)
    (by decide) (decode24 m3 bd3) rt4
  have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (readAt 6 11 8),none⟩ : Event) =
      readLog e 24 (a.query+8) := by
    rw [pc3,sp3,access4] <;> rfl
  have pc4 : s4.pc = pcAt e 28 := advanceAt (s := s3) (i := 24) pc3 4
  have sp4 : s4.reg 2 = e.cpu.reg 2 := (putOther s3 4 6 2 _ (by decide)).trans sp3
  let s5 := cpuPut (cpuAdvance s4 4) 6 (s4.reg 6 + s4.reg 5)
  obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retireAdd m4 s4 ag4 bd4 6 6 5
  have cpu5 : cpuStep s4 (alu 6 6 5 .ADD) = s5 := by rfl
  rw [cpu5] at ag5
  have step5 := step32 ag4 bd4 code 28 (by decide) (by decide) pc4 (alu 6 6 5 .ADD)
    (by decide) (decode28 m4 bd4) rt5
  have obs5 : (⟨s4.pc,s4.reg 2,accesses s4 (alu 6 6 5 .ADD),none⟩ : Event) =
      quiet e 28 := by
    rw [pc4,sp4] <;> rfl
  have pc5 : s5.pc = pcAt e 32 := advanceAt (s := s4) (i := 28) pc4 4
  have sp5 : s5.reg 2 = e.cpu.reg 2 := (putOther s4 4 6 2 _ (by decide)).trans sp4
  have H : Ready e 32 m5 s5 := by
    refine ⟨pc5,h.mem,?_,ag5,bd5⟩
    intro r h5 h6 h7 h10
    simp only [s5,s4,s3,s2,s1,putOther _ _ _ _ _ h5,putOther _ _ _ _ _ h6,h.saved r h5 h6 h7 h10]
  have val : s5.reg 6 = addr (externalList m a) := by
    simp (config := {decide := true}) only [s5,s4,s3,s2,s1,putSelf,putOther,id,offsetEq m a pos]
  obtain ⟨f,walk,abi,sys,post⟩ := found ha he m5 s5 H (externalList m a) (he.offsetFit (Nat.pos_of_ne_zero pos)) val
  exact ⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 cpu4 rfl obs4
    (toNext (e := e) step5 ag5 cpu5 rfl obs5 walk))))),abi,
    sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans sys)))),post⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact ha.2.1.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ ha.2.1.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from ha.2.1.pc, ha.1.entryOffset]; rfl
  have sp0 : s0.reg 2 = e.cpu.reg 2 := rfl
  have mem : s0.mem = m := funext ha.2.1.memory
  have query : s0.reg 11 = addr a.query := ha.2.1.argRegs 1 (by simp [argsList])
  have response : s0.reg 10 = addr a.response := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m a.response))
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 10 a.response 8 response mem he.responseFit he.responseAligned ha.2.2.1 (fun _ hq => Or.inl hq) 5 0 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 5 10 0) = s1 at cpu1
  change accesses s0 (readAt 5 10 0) = _ at access1
  have step1 := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (readAt 5 10 0)
    (by decide) (decode0 m0 bd0) rt1
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 5 10 0),none⟩ : Event) =
      readLog e 0 a.response := by
    rw [pc0,sp0,access1] <;> rfl
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have sp1 : s1.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans sp0
  have q1 : s1.reg 11 = addr a.query := by
    simp (config := {decide := true}) only [s1,putOther,query]
  let s2 := cpuPut (cpuAdvance s1 4) 6 (addr (u64At m (a.query+0)))
  obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
    loadField ha (s := s1) ag1 bd1 11 a.query 24 q1 mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 0 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 6 11 0) = s2 at cpu2
  change accesses s1 (readAt 6 11 0) = _ at access2
  have step2 := step32 ag1 bd1 code 4 (by decide) (by decide) pc1 (readAt 6 11 0)
    (by decide) (decode4 m1 bd1) rt2
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 6 11 0),none⟩ : Event) =
      readLog e 4 (a.query+0) := by
    rw [pc1,sp1,access2] <;> rfl
  have pc2 : s2.pc = pcAt e 8 := advanceAt (s := s1) (i := 4) pc1 4
  have sp2 : s2.reg 2 = e.cpu.reg 2 := (putOther s1 4 6 2 _ (by decide)).trans sp1
  have even : s2.pc.toNat % 2 = 0 := by
    rw [pc2,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireBeq m2 s2 ag2 bd2 5 0 24 (by decide) even
  let s3 := cpuStep s2 (br 5 0 24 .BEQ)
  have step3 := step32 ag2 bd2 code 8 (by decide) (by decide) pc2 (br 5 0 24 .BEQ)
    (by decide) (decode8 m2 bd2) rt3
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (br 5 0 24 .BEQ),none⟩ : Event) = quiet e 8 := by
    rw [pc2,sp2] <;> rfl
  have id : s2.reg 5 = addr (u64At m a.response) := by
    simp (config := {decide := true}) only [s2,s1,putOther,putSelf]
  have branch : s3 = if u64At m a.response = 0 then cpuAdvance s2 24 else cpuAdvance s2 4 := by
    change (if decide (s2.reg 5 = s2.reg 0) then cpuAdvance s2 24 else cpuAdvance s2 4) = _
    rw [id,show s2.reg 0 = (0 : Addr) from rfl]
    simp only [decide_eq_true_eq,zeroResponse]
  have saved (j : Nat) (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) (_ : r ≠ 7) (_ : r ≠ 10) :
      (cpuAdvance s2 j).reg r = e.cpu.reg r := by
    change s2.reg r = _
    simp only [s2,s1,s0,putOther _ _ _ _ _ h5,putOther _ _ _ _ _ h6]
  have tail : Runs e m a m3 s3 (ref m a)
      (if u64At m a.response = 0 then finishLog e a 32 else responseLog e a) := by
    change StateAgrees e.canRead m3 s3 at ag3
    rw [branch] at ag3 ⊢
    rw [ref_eq]
    by_cases empty : u64At m a.response = 0
    · simp only [ite_eq_left empty] at ag3 ⊢
      exact found ha he m3 _ ⟨advanceAt (i := 8) pc2 24,rfl,saved 24,ag3,bd3⟩ _ (SeenSize.u64At_lt m a.query)
        (putSelf s1 4 6 _ (by decide))
    · simp only [ite_eq_right empty] at ag3 ⊢
      exact responsePath ha he m3 _ ⟨advanceAt (i := 8) pc2 4,rfl,saved 4,ag3,bd3⟩ id empty
  obtain ⟨f,walk,abi,sys,post⟩ := tail
  exact ⟨⟨f,(toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 rfl rfl obs3 walk))),⟨abi,
    sys1.trans (sys2.trans (sys3.trans sys))⟩,⟨post.1,post.2.1⟩,post.2.2⟩⟩

end Lantern.Proofs.RISCV64.NodeStreamList
