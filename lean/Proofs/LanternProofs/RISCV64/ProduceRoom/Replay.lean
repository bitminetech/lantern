import LanternProofs.RISCV64.ProduceRoom.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses alu retireAdd retireBltu)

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
def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩
def rd (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

def suffix (e : Env) (route : Path) : List Event :=
  quiet e 20 ::
  match route with
  | .wrap => [quiet e 30]
  | .short => [quiet e 24,quiet e 30]
  | .fits => [quiet e 24,quiet e 28,quiet e 30]

def events (e : Env) (a : Args) (route : Path) : List Event :=
  rd e 0 a.span :: rd e 4 (a.span+8) :: rd e 8 a.cap :: quiet e 12 :: quiet e 16 :: suffix e route

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (rs rd : Reg) (p extent off : Nat) (aligned : p % 8 = 0) (hf : Fits p extent)
    (window : RAMWindow (addr p) extent) (region : ∀ q, Within p extent q → spec.readable m a q)
    (input : s.reg rs = addr p) (mem : s.mem = m) (ok : off + 8 ≤ extent)
    (choices : off = 0 ∨ off = 8) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd rs imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have align : off % 8 = 0 := by omega
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases choices with rfl|rfl <;> rfl
  have ptr : s.reg rs + imm.signExtend 64 = addr (p + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg rs + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact window.offset ok
  have hal : (s.reg rs + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg rs + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (region _ (addr_within_sub hf ok hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 rs rd imm win hal hr
  have val : read64Mem s.mem (s.reg rs + imm.signExtend 64) = addr (u64At m (p + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr


private def Preserved (r : Reg) := r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 30 ∧ r ≠ 31

private def Runs (e : Env) (v : SailMachine) (s : CPU) (n : Nat) (es : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead v s f.sail f.cpu es ∧ Returned e f ∧
    SystemRegistersAgree v f.sail ∧ (f.cpu.reg 10).toNat = n ∧ f.cpu.mem = e.cpu.mem

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {u : SailMachine} {s : CPU} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (pc : s.pc = pcAt e 30) (mem : s.mem = e.cpu.mem)
    (saved : ∀ r, Preserved r → s.reg r = e.cpu.reg r) {n : Nat} (val : (s.reg 10).toNat = n) :
    Runs e u s n [quiet e 30] := by
  have code : Placed e.canRead e.base s.mem := by rw [mem,← ha.1.placed]; exact ha.2.1.placed
  have even : (s.reg 1).toNat % 2 = 0 := by rw [saved 1 (by unfold Preserved;decide)];exact ha.2.1.raEven
  obtain ⟨mf,rt,_,af,sys⟩ := retireReturn u s ag bd even
  have step := step16 ag bd code 30 (by decide) (by decide) pc (by decide)
    returnInst (by decide) (decodeRet u bd) rt
  let f : Final := ⟨mf,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e 30 := by
    rw [pc,saved 2 (by unfold Preserved;decide)];rfl
  refine ⟨f,?_,⟨?_,?_⟩,sys,val,mem⟩
  · rw [← obs];exact .last rfl step rfl af
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,saved 1 (by unfold Preserved;decide)]
  · intro r hr
    apply saved
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

private theorem branchResult (s : CPU) (a b : Reg) (imm : BitVec 13) (x y dest : Addr)
    (va : s.reg a = x) (vb : s.reg b = y) (ht : s.pc + imm.signExtend 64 = dest) :
    cpuStep s (br a b imm .BLTU) =
      if x < y then {s with pc := dest} else cpuAdvance s 4 := by
  simp only [cpuStep,lantern_store_size.cpuStep,br,va,vb,ht,decide_eq_true_eq,BitVec.lt_def]

private theorem advanceReg (s : CPU) (r : Reg) : (cpuAdvance s 4).reg r = s.reg r := rfl

private theorem checkEnd {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m5 : SailMachine} {s5 : CPU}
    (ag5 : StateAgrees e.canRead m5 s5) (bd5 : ScalarBoard m5)
    (pc5 : s5.pc = pcAt e 20) (mem5 : s5.mem = e.cpu.mem)
    (saved : ∀ r, Preserved r → s5.reg r = e.cpu.reg r) (fail : (s5.reg 10).toNat = 1)
    (total : s5.reg 30 = pos m a + len m a) (length : s5.reg 11 = len m a)
    (capacity : s5.reg 31 = bound m a) :
    Runs e m5 s5 (ref m a) (suffix e (path m a)) := by
  let x := pos m a
  let y := len m a
  let z := bound m a
  have code : Placed e.canRead e.base s5.mem := by rw [mem5,← ha.1.placed]; exact ha.2.1.placed
  have target6 : s5.pc + (10#13).signExtend 64 = pcAt e 30 := by
    rw [pc5,pcAt,BitVec.add_assoc];rfl
  have low6 : Sail.BitVec.access (s5.pc + (10#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target6,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m6,rt6,bd6,ag6,sys6⟩ := retireBltu m5 s5 ag5 bd5 30 11 10 low6
  have step6 := step32 ag5 bd5 code 20 (by decide) (by decide) pc5 (br 30 11 10 .BLTU)
    (by decide) (decode20 m5 bd5) rt6
  have obs6 : (⟨s5.pc,s5.reg 2,accesses s5 (br 30 11 10 .BLTU),none⟩ : Event) = quiet e 20 := by
    rw [pc5,show s5.reg 2 = e.cpu.reg 2 from saved 2 (by unfold Preserved;decide)];rfl
  let s6 := cpuAdvance s5 4
  have pc6 : s6.pc = pcAt e 24 := advanceAt (s := s5) (i := 20) pc5 4
  have cpu6 : cpuStep s5 (br 30 11 10 .BLTU) =
      if x+y < y then {s5 with pc := pcAt e 30} else s6 := by
    exact branchResult s5 30 11 10 _ _ _ total length target6
  change StateAgrees e.canRead m6 (cpuStep s5 (br 30 11 10 .BLTU)) at ag6
  rw [cpu6] at ag6
  have route := status_eq m a
  unfold path at route
  by_cases wrap : x+y < y
  · rw [ite_eq_left wrap] at cpu6 ag6 route
    obtain ⟨f,hw,abi,sys,n,mem⟩ := finish ha ag6 bd6 rfl mem5 saved fail
    have walk := (toNext (e := e) step6 ag6 cpu6 rfl obs6
      hw)
    refine ⟨f,?_,abi,(sys6.trans sys),?_,mem⟩
    · unfold path
      rw [ite_eq_left wrap]
      exact walk
    · rw [route];exact n
  rw [ite_eq_right wrap] at cpu6 ag6 route
  have target7 : s6.pc + (6#13).signExtend 64 = pcAt e 30 := by
    rw [pc6,pcAt,BitVec.add_assoc];rfl
  have low7 : Sail.BitVec.access (s6.pc + (6#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target7,pcAt,pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨m7,rt7,bd7,ag7,sys7⟩ := retireBltu m6 s6 ag6 bd6 31 30 6 low7
  have step7 := step32 ag6 bd6 code 24 (by decide) (by decide) pc6 (br 31 30 6 .BLTU)
    (by decide) (decode24 m6 bd6) rt7
  have obs7 : (⟨s6.pc,s6.reg 2,accesses s6 (br 31 30 6 .BLTU),none⟩ : Event) = quiet e 24 := by
    rw [pc6,show s6.reg 2 = e.cpu.reg 2 from (advanceReg s5 2).trans (saved 2 (by unfold Preserved;decide))];rfl
  let s7 := cpuAdvance s6 4
  have pc7 : s7.pc = pcAt e 28 := advanceAt (s := s6) (i := 24) pc6 4
  have cpu7 : cpuStep s6 (br 31 30 6 .BLTU) =
      if z < x+y then {s6 with pc := pcAt e 30} else s7 := by
    exact branchResult s6 31 30 6 _ _ _ capacity total target7
  change StateAgrees e.canRead m7 (cpuStep s6 (br 31 30 6 .BLTU)) at ag7
  rw [cpu7] at ag7
  by_cases short : z < x+y
  · rw [ite_eq_left short] at cpu7 ag7 route
    obtain ⟨f,hw,abi,sys,n,mem⟩ := finish ha ag7 bd7 rfl mem5 saved fail
    have walk := (toNext (e := e) step6 ag6 cpu6 rfl obs6
      (toNext (e := e) step7 ag7 cpu7 rfl obs7
      hw))
    refine ⟨f,?_,abi,(sys6.trans (sys7.trans sys)),?_,mem⟩
    · unfold path
      rw [ite_eq_right wrap,ite_eq_left short]
      exact walk
    · rw [route];exact n
  rw [ite_eq_right short] at cpu7 ag7 route
  let s8 := cpuPut (cpuAdvance s7 2) 10 0
  obtain ⟨m8,rt8,bd8,ag8,sys8⟩ := retireStatus m7 s7 ag7 bd7 0 (by decide)
  have step8 := step16 ag7 bd7 code 28 (by decide) (by decide) pc7 (by decide)
    (cStatus 0) (by decide) (decodeStatus m7 bd7) rt8
  have cpu8 : cpuStep s7 (cStatus 0) = s8 := rfl
  change StateAgrees e.canRead m8 (cpuStep s7 (cStatus 0)) at ag8
  rw [cpu8] at ag8
  have obs8 : (⟨s7.pc,s7.reg 2,accesses s7 (cStatus 0),none⟩ : Event) = quiet e 28 := by
    rw [pc7,show s7.reg 2 = e.cpu.reg 2 from (advanceReg s6 2).trans ((advanceReg s5 2).trans (saved 2 (by unfold Preserved;decide)))];rfl
  have pc8 : s8.pc = pcAt e 30 := advanceAt (s := s7) (i := 28) pc7 2
  have success : (s8.reg 10).toNat = 0 := by rw [show s8.reg 10 = 0 from putSelf s7 2 10 0 (by decide)];rfl
  have saved8 (r : Reg) (hr : Preserved r) : s8.reg r = e.cpu.reg r :=
    (putOther s7 2 10 r 0 hr.1).trans (saved r hr)
  obtain ⟨f,hw,abi,sys,n,mem⟩ := finish ha ag8 bd8 pc8 mem5 saved8 success
  have walk := (toNext (e := e) step6 ag6 cpu6 rfl obs6
    (toNext (e := e) step7 ag7 cpu7 rfl obs7
    (toNext (e := e) step8 ag8 cpu8 rfl obs8
    hw)))
  refine ⟨f,?_,abi,(sys6.trans (sys7.trans (sys8.trans sys))),?_,mem⟩
  · unfold path
    rw [ite_eq_right wrap,ite_eq_right short]
    exact walk
  · rw [route];exact n

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.cap := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.span := h.argRegs 1 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  let x := pos m a
  let y := len m a
  let z := bound m a
  let s1 := cpuPut (cpuAdvance s0 4) 30 x
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,access1⟩ :=
    loadField ha (s := s0) ag0 bd0 11 30 a.span 16 0
      he.spanAligned he.spanFits ha.2.2.2 (fun _ h => Or.inr h)
      output mem0 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 30 11 0) = s1 at cpu1
  change accesses s0 (readAt 30 11 0) = _ at access1
  have step1 := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (readAt 30 11 0)
    (by decide) (decode0 m0 bd0) rt1
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have obs1 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 30 11 0),none⟩ : Event) =
      rd e 0 (a.span+0) := by rw [pc0,access1];rfl
  let s2 := cpuPut (cpuAdvance s1 4) 11 y
  obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,access2⟩ :=
    loadField ha (s := s1) ag1 bd1 11 11 a.span 16 8
      he.spanAligned he.spanFits ha.2.2.2 (fun _ h => Or.inr h)
      (show s1.reg 11 = addr a.span by simp (config := {decide := true}) only [s1,putOther,output]) mem0 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 11 11 8) = s2 at cpu2
  change accesses s1 (readAt 11 11 8) = _ at access2
  have step2 := step32 ag1 bd1 code 4 (by decide) (by decide) pc1 (readAt 11 11 8)
    (by decide) (decode4 m1 bd1) rt2
  have pc2 : s2.pc = pcAt e 8 := advanceAt (s := s1) (i := 4) pc1 4
  have obs2 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 11 11 8),none⟩ : Event) =
      rd e 4 (a.span+8) := by rw [pc1,access2];rfl
  let s3 := cpuPut (cpuAdvance s2 4) 31 z
  obtain ⟨m3,rt3,bd3,ag3,sys3,cpu3,access3⟩ :=
    loadField ha (s := s2) ag2 bd2 10 31 a.cap 8 0
      he.capAligned he.capFit ha.2.2.1 (fun _ h => Or.inl h)
      (show s2.reg 10 = addr a.cap by simp (config := {decide := true}) only [s2,s1,putOther,input]) mem0 (by decide) (by decide)
  change StateAgrees e.canRead m3 s3 at ag3
  change cpuStep s2 (readAt 31 10 0) = s3 at cpu3
  change accesses s2 (readAt 31 10 0) = _ at access3
  have step3 := step32 ag2 bd2 code 8 (by decide) (by decide) pc2 (readAt 31 10 0)
    (by decide) (decode8 m2 bd2) rt3
  have pc3 : s3.pc = pcAt e 12 := advanceAt (s := s2) (i := 8) pc2 4
  have obs3 : (⟨s2.pc,s2.reg 2,accesses s2 (readAt 31 10 0),none⟩ : Event) =
      rd e 8 (a.cap+0) := by rw [pc2,access3];rfl
  let s4 := cpuPut (cpuAdvance s3 4) 30 (x+y)
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireAdd m3 s3 ag3 bd3 30 30 11
  have cpu4 : cpuStep s3 (alu 30 30 11 .ADD) = s4 := by
    change cpuPut (cpuAdvance s3 4) 30 (s3.reg 30 + s3.reg 11) = _
    simp (config := {decide := true}) only [s4,s3,s2,s1,putOther,putSelf]
  change StateAgrees e.canRead m4 (cpuStep s3 (alu 30 30 11 .ADD)) at ag4
  rw [cpu4] at ag4
  have step4 := step32 ag3 bd3 code 12 (by decide) (by decide) pc3 (alu 30 30 11 .ADD)
    (by decide) (decode12 m3 bd3) rt4
  have pc4 : s4.pc = pcAt e 16 := advanceAt (s := s3) (i := 12) pc3 4
  have obs4 : (⟨s3.pc,s3.reg 2,accesses s3 (alu 30 30 11 .ADD),none⟩ : Event) = quiet e 12 := by
    rw [pc3]; rfl
  let s5 := cpuPut (cpuAdvance s4 4) 10 1
  obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retireAddi m4 s4 ag4 bd4 10 0 1
  have cpu5 : cpuStep s4 (addi 10 0 1) = s5 := rfl
  change StateAgrees e.canRead m5 (cpuStep s4 (addi 10 0 1)) at ag5
  rw [cpu5] at ag5
  have step5 := step32 ag4 bd4 code 16 (by decide) (by decide) pc4 (addi 10 0 1)
    (by decide) (decode16 m4 bd4) rt5
  have pc5 : s5.pc = pcAt e 20 := advanceAt (s := s4) (i := 16) pc4 4
  have obs5 : (⟨s4.pc,s4.reg 2,accesses s4 (addi 10 0 1),none⟩ : Event) = quiet e 16 := by
    rw [pc4];rfl
  have saved (r : Reg) (hr : Preserved r) : s5.reg r = e.cpu.reg r := by
    simp only [s5,s4,s3,s2,s1,s0,putOther _ _ _ _ _ hr.1,putOther _ _ _ _ _ hr.2.1,
      putOther _ _ _ _ _ hr.2.2.1,putOther _ _ _ _ _ hr.2.2.2]
  have fail : (s5.reg 10).toNat = 1 := by rw [show s5.reg 10 = 1 from putSelf s4 4 10 1 (by decide)];rfl
  have total : s5.reg 30 = x+y := by
    simp (config := {decide := true}) only [s5,s4,putOther,putSelf]
  have length : s5.reg 11 = y := by
    simp (config := {decide := true}) only [s5,s4,s3,s2,putOther,putSelf]
  have capacity : s5.reg 31 = z := by
    simp (config := {decide := true}) only [s5,s4,s3,putOther,putSelf]
  obtain ⟨f,hw,abi,sys,n,mem⟩ := checkEnd ha ag5 bd5 pc5 rfl saved fail total length capacity
  have state : f.cpu.mem = m := mem.trans mem0
  refine ⟨⟨f,?_,⟨abi,(sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans sys)))))⟩,
    ⟨n,state⟩,fun q _ => congrFun state q⟩⟩
  exact toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 cpu4 rfl obs4
    (toNext (e := e) step5 ag5 cpu5 rfl obs5 hw))))

end Lantern.Proofs.RISCV64.ProduceRoom
