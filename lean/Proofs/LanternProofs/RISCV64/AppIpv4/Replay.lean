import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.AppIpv4.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppIpv4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppIpv4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 7 → r ≠ 28 → r ≠ 29 → r ≠ 30 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


private def Post (a : Args) (n : Option Nat) (status : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  match n with
  | none => status = invalid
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
    (mL : SailMachine) (sL : CPU) (init : Ready e 148 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL (some n) (finishLog e a 148) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 148 (by decide) (by decide) pcL
    publish (by decide) (decode148 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 152 := advanceAt (s := sL) (i := 148) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 152 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode152 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 156 := advanceAt (s := s1) (i := 152) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 156 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode156 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 148,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 152 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 156 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 156] := by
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

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 10 ∨ r = 11 ∨ r = 7 ∨ r = 28 ∨ r = 29 ∨ r = 30)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w t b c d
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t b c d)

private theorem extend {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s t : CPU} {u u' : SailMachine} {i : instruction} {n : Option Nat} {events : List Event} {ev : Event}
    (step : stepScalar.run u = .ok (some i) u') (ag : StateAgrees e.canRead u' t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false)
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    (sys : SystemRegistersAgree u u') (tail : Runs e m a u' t n events) :
    Runs e m a u s n (ev :: events) := by
  obtain ⟨f,walk,abi,system,post⟩ := tail
  exact ⟨f,toNext (e := e) step ag ht nr obs walk,abi,sys.trans system,post⟩

private theorem loadByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a)
    (rd base : Reg) (p : Nat) (ptr : s.reg base = addr p) (read : Readable a (addr p)) :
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
    rw [loc,h.mem,ha.2.1.memory]
  refine ⟨v,rt,bd,?_,sys,?_,congrArg (fun q => [DataAccess.mk false q 1]) loc⟩
  · unfold t;rw [← val];exact ag
  · unfold t;rw [← val];rfl

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p + i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def failLog (e : Env) := [quiet e 158,quiet e 162]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {u : SailMachine} {s : CPU} (h : Ready e 158 u s) :
    Runs e m a u s none (failLog e) := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 10 0 61
  have st := step32 h.agree h.board (h.code ha) 158 (by decide) (by decide) h.pc
    (addi 10 0 61) (by decide) (decode158 u h.board) rt
  let t := cpuPut (cpuAdvance s 4) 10 61
  have cpu : cpuStep s (addi 10 0 61) = t := rfl
  change StateAgrees e.canRead v (cpuStep s (addi 10 0 61)) at ag
  rw [cpu] at ag
  have ht : Ready e 162 v t := h.update 10 _ (by decide) ag bd
  have even : (t.reg 1).toNat % 2 = 0 := by
    rw [ht.saved 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ha.2.1.raEven
  obtain ⟨mf,rt2,_,ag2,sys2⟩ := retireReturn v t ag bd even
  have step2 := step16 ag bd (ht.code ha) 162 (by decide) (by decide) ht.pc (by decide)
    returnInst (by decide) (decode162 v bd) rt2
  let final : Final := ⟨mf, cpuStep t returnInst⟩
  have obs : (⟨s.pc, s.reg 2, accesses s (addi 10 0 61), none⟩ : Event) = quiet e 158 := by
    rw [h.pc,h.sp]; rfl
  have obs2 : (⟨t.pc, t.reg 2, accesses t returnInst, none⟩ : Event) = quiet e 162 := by
    rw [ht.pc,ht.sp]; rfl
  have last : SailWalk e.canRead v t mf final.cpu [quiet e 162] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag2
  refine ⟨final,toNext (e := e) st ag cpu rfl obs last,⟨?_,?_⟩,sys.trans sys2,?_,?_⟩
  · change t.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even]
    exact ht.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨o,a1,b,c,d,f,g,j⟩ := avoid ⟨i,hi⟩
    exact ht.saved _ a1 b c o d f g j
  · change (t.reg 10).toNat = invalid
    rw [show t.reg 10 = 61 from putSelf s 4 10 _ (by decide)]
    rfl
  · intro q _
    change t.mem q = _
    rw [ht.mem,ha.2.1.memory]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private def Transfer (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (x : Event) :=
  ∀ {n es}, Runs e m a v t n es → Runs e m a u s n (x :: es)

private theorem writeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s)
    (room : j+4 ≤ 164) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
    (dec : Dec32 u j i) (nr : isRetIns i = false)
    (rd : Reg) (allow : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30)
    (val : Addr) (data : List DataAccess)
    (effect : ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v (cpuPut (cpuAdvance s 4) rd val) ∧ SystemRegistersAgree u v ∧
      cpuStep s i = cpuPut (cpuAdvance s 4) rd val ∧ accesses s i = data) :
    ∃ v t, Ready e (j+4) v t ∧ t.reg rd = val ∧ (∀ r, r ≠ rd → t.reg r = s.reg r) ∧
      Transfer e m a u s v t ⟨pcAt e j,e.cpu.reg 2,data,none⟩ := by
  obtain ⟨v,rt,bd,ag,sys,step,log⟩ := effect
  have st := step32 h.agree h.board (h.code ha) j even room h.pc i wide dec rt
  refine ⟨v,_,h.update rd val allow ag bd,putSelf s 4 _ _ ?_,fun r hr => putOther s 4 _ _ _ hr,?_⟩
  · rcases allow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro n es tail
    exact extend (e := e) st ag step nr (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,log,rfl⟩) sys tail

private theorem scalarStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s)
    (room : j+4 ≤ 164) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
    (dec : Dec32 u j i) (nr : isRetIns i = false) (noData : accesses s i = [])
    (rd : Reg) (allow : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30)
    (val : Addr) (retired : ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v (cpuStep s i) ∧ SystemRegistersAgree u v)
    (effect : cpuStep s i = cpuPut (cpuAdvance s 4) rd val) :
    ∃ v t, Ready e (j+4) v t ∧ t.reg rd = val ∧ (∀ r, r ≠ rd → t.reg r = s.reg r) ∧
      Transfer e m a u s v t (quiet e j) := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retired
  change StateAgrees e.canRead v (cpuStep s i) at ag
  rw [effect] at ag
  exact writeStep ha h room even i wide dec nr rd allow val [] ⟨v,rt,bd,ag,sys,effect,noData⟩

private theorem Ready.even {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a)
    (room : j < 164) (even : j%2 = 0) : s.pc.toNat % 2 = 0 := by
  rw [h.pc,pcAt,pcNat (h.code ha) room]
  have := (h.code ha).aligned
  omega

private theorem branchStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s)
    (room : j+4 ≤ 164) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
    (dec : Dec32 u j i) (nr : isRetIns i = false) (noData : accesses s i = [])
    (next : Nat) (retired : ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v (cpuStep s i) ∧ SystemRegistersAgree u v)
    (effect : cpuStep s i = { s with pc := pcAt e next }) :
    ∃ v t, Ready e next v t ∧ (∀ r, t.reg r = s.reg r) ∧
      Transfer e m a u s v t (quiet e j) := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retired
  change StateAgrees e.canRead v (cpuStep s i) at ag
  rw [effect] at ag
  have st := step32 h.agree h.board (h.code ha) j even room h.pc i wide dec rt
  refine ⟨v,{ s with pc := pcAt e next },⟨rfl,h.mem,h.saved,ag,bd⟩,fun _ => rfl,?_⟩
  intro n es tail
  exact extend (e := e) st ag effect nr (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) sys tail

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → Nat → Nat → Nat → List Event
  | _, _, g, v, d, 0 =>
    quiet e 20 :: quiet e 88 :: (if d = 0 then failLog e else
        quiet e 92 :: quiet e 96 :: (if v < 256 then
          quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 ::
        quiet e 140 :: quiet e 144 :: (if g = 3 then finishLog e a 148 else failLog e)
        else failLog e))
  | i, p, g, v, d, n+1 =>
    let b := digit m a i
    quiet e 20 :: byteLog e 24 (a.left + i) :: quiet e 28 :: quiet e 32 ::
        (if b = 46 then
      quiet e 88 :: (if d = 0 then failLog e else
        quiet e 92 :: quiet e 96 :: (if v < 256 then
          quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 ::
        quiet e 116 :: quiet e 120 :: (if g < 3 then
            quiet e 124 :: quiet e 128 :: quiet e 132 :: quiet e 136 ::
        quiet e 12 :: quiet e 16 :: path e m a (i+1) (pack p v) (g+1) 0 0 n
          else failLog e)
        else failLog e))
    else
      quiet e 36 :: quiet e 40 :: quiet e 44 :: (if 48 ≤ b ∧ b ≤ 57 then
        quiet e 48 :: quiet e 52 :: (if d < 3 then
          quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 ::
        quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 ::
        path e m a (i+1) p g (10*v+(b-48)) (d+1) n
        else failLog e)
      else failLog e))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: quiet e 4 :: quiet e 8 :: quiet e 12 ::
        quiet e 16 :: path e m a 0 0 0 0 0 a.count


private theorem natWord (v : Nat) (lt : v < 2^64) : (addr v).toNat = v := Nat.mod_eq_of_lt lt

private theorem subOne (n : Nat) : addr (n+1) + (-1) = addr n := by
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i p g v d n : Nat) : Prop :=
  ∀ (u : SailMachine) (s : CPU), Ready e 20 u s →
    s.reg 10 = addr (a.left + i) → s.reg 11 = addr n →
    s.reg 5 = addr p → s.reg 6 = addr g → s.reg 7 = addr v → s.reg 28 = addr d →
    Runs e m a u s (scan m a i p g v d n) (path e m a i p g v d n)

private theorem reset {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (_he : Entry m a)
    (n i p g : Nat) (next : Chain e m a i p g 0 0 n)
    (u12 : SailMachine) (s12 : CPU) (h12 : Ready e 12 u12 s12)
    (ptr : s12.reg 10 = addr (a.left + i)) (rem : s12.reg 11 = addr n)
    (acc : s12.reg 5 = addr p) (groups : s12.reg 6 = addr g) :
    Runs e m a u12 s12 (scan m a i p g 0 0 n)
      (quiet e 12 :: quiet e 16 :: path e m a i p g 0 0 n) := by
  obtain ⟨u16,s16,h16,val12,old12,w12⟩ := scalarStep ha h12 (by decide) (by decide)
    (addi 7 0 0) (by decide) (decode12 _ h12.board) rfl rfl
    7 (by decide) (addr 0) (retireAddi _ _ h12.agree h12.board _ _ _) rfl
  obtain ⟨u20,s20,h20,val16,old16,w16⟩ := scalarStep ha h16 (by decide) (by decide)
    (addi 28 0 0) (by decide) (decode16 _ h16.board) rfl rfl
    28 (by decide) (addr 0) (retireAddi _ _ h16.agree h16.board _ _ _) rfl
  have tail := next u20 s20 h20
    (by rw [old16 10 (by decide),old12 10 (by decide),ptr])
    (by rw [old16 11 (by decide),old12 11 (by decide),rem])
    (by rw [old16 5 (by decide),old12 5 (by decide),acc])
    (by rw [old16 6 (by decide),old12 6 (by decide),groups])
    (by rw [old16 7 (by decide),val12])
    (by rw [val16])
  exact w12 (w16 (tail))

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (n i p g v d : Nat) (total : i+n = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3) : Chain e m a i p g v d n := by
  induction n generalizing i p g v d with
  | zero =>
    intro u20 s20 h20 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path]
    have flag20 : s20.reg 11 = s20.reg 0 ↔ True := by
      rw [rem]; exact iff_true_intro rfl
    have target20 : s20.pc + (68#13).signExtend 64 = pcAt e 88 := by
      rw [h20.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u24,s24,h24,old20,w20⟩ := branchStep ha h20 (by decide) (by decide)
      (br 11 0 68 .BEQ) (by decide) (decode20 _ h20.board) rfl rfl (if True then 88 else 24)
      (retireBeq _ _ h20.agree h20.board 11 0 68 (by decide) (h20.even ha (by decide) (by decide)))
      (by
        change (if decide (s20.reg 11 = s20.reg 0) then
          {s20 with pc := s20.pc + (68#13).signExtend 64} else cpuAdvance s20 4) = _
        simp only [decide_eq_true_eq, flag20, target20]
        split
        · rfl
        · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) h20.pc 4))
    rw [ite_eq_left trivial] at h24
    have flag88 : s24.reg 28 = s24.reg 0 ↔ d = 0 := by
      rw [old20 28,digits,← BitVec.toNat_inj,natWord d (by omega)];rfl
    have target88 : s24.pc + (70#13).signExtend 64 = pcAt e 158 := by
      rw [h24.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u92,s92,h92,old88,w88⟩ := branchStep ha h24 (by decide) (by decide)
      (br 28 0 70 .BEQ) (by decide) (decode88 _ h24.board) rfl rfl (if d = 0 then 158 else 92)
      (retireBeq _ _ h24.agree h24.board 28 0 70 (by decide) (h24.even ha (by decide) (by decide)))
      (by
        change (if decide (s24.reg 28 = s24.reg 0) then
          {s24 with pc := s24.pc + (70#13).signExtend 64} else cpuAdvance s24 4) = _
        simp only [decide_eq_true_eq, flag88, target88]
        split
        · rfl
        · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) h24.pc 4))
    by_cases empty : d = 0
    case pos =>
      rw [ite_eq_left empty] at h92
      simp only [ite_eq_left empty]
      exact w20 (w88 (fail ha h92))
    rw [ite_eq_right empty] at h92
    simp only [ite_eq_right empty]
    obtain ⟨u96,s96,h96,val92,old92,w92⟩ := scalarStep ha h92 (by decide) (by decide)
      (addi 30 0 256) (by decide) (decode92 _ h92.board) rfl rfl
      30 (by decide) (addr 256) (retireAddi _ _ h92.agree h92.board _ _ _) rfl
    have flag96 : (s96.reg 30).toNat ≤ (s96.reg 7).toNat ↔ ¬ v < 256 := by
      rw [val92,old92 7 (by decide),old88 7,old20 7,num,natWord v (by omega),Nat.not_lt];rfl
    have target96 : s96.pc + (62#13).signExtend 64 = pcAt e 158 := by
      rw [h96.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u100,s100,h100,old96,w96⟩ := branchStep ha h96 (by decide) (by decide)
      (br 7 30 62 .BGEU) (by decide) (decode96 _ h96.board) rfl rfl (if ¬ v < 256 then 158 else 100)
      (retireBgeu _ _ h96.agree h96.board 7 30 62 (by decide) (h96.even ha (by decide) (by decide)))
      (by
        change (if decide ((s96.reg 30).toNat ≤ (s96.reg 7).toNat) then
          {s96 with pc := s96.pc + (62#13).signExtend 64} else cpuAdvance s96 4) = _
        simp only [decide_eq_true_eq, flag96, target96]
        split
        · rfl
        · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) h96.pc 4))
    by_cases ok : v < 256
    case neg =>
      rw [ite_eq_left ok] at h100
      simp only [ite_eq_right ok]
      exact w20 (w88 (w92 (w96 (fail ha h100))))
    rw [ite_eq_right (not_not_intro ok)] at h100
    simp only [ite_eq_left ok]
    obtain ⟨u104,s104,h104,val100,old100,w100⟩ := scalarStep ha h100 (by decide) (by decide)
      (shift 5 5 8 .SRLI) (by decide) (decode100 _ h100.board) rfl rfl
      5 (by decide) (addr p >>> (8 : Nat)) (retireSrl _ _ h100.agree h100.board _ _ _) (by
        change cpuPut (cpuAdvance s100 4) 5 (s100.reg 5 >>> (8 : Nat)) = _
        rw [old96 5,old92 5 (by decide),old88 5,old20 5,acc]
        <;> rfl)
    obtain ⟨u108,s108,h108,val104,old104,w104⟩ := scalarStep ha h104 (by decide) (by decide)
      (shift 7 7 24 .SLLI) (by decide) (decode104 _ h104.board) rfl rfl
      7 (by decide) (addr v <<< (24 : Nat)) (retireSll _ _ h104.agree h104.board _ _ _) (by
        change cpuPut (cpuAdvance s104 4) 7 (s104.reg 7 <<< (24 : Nat)) = _
        rw [old100 7 (by decide),old96 7,old92 7 (by decide),old88 7,old20 7,num]
        <;> rfl)
    obtain ⟨u112,s112,h112,val108,old108,w108⟩ := scalarStep ha h108 (by decide) (by decide)
      (alu 5 5 7 .ADD) (by decide) (decode108 _ h108.board) rfl rfl
      5 (by decide) (addr (pack p v)) (retireAdd _ _ h108.agree h108.board _ _ _) (by
        change cpuPut (cpuAdvance s108 4) 5 (s108.reg 5 + s108.reg 7) = _
        rw [old104 5 (by decide),val100,val104]
        rw [shiftPack bp]
        <;> rfl)
    have flag112 : s112.reg 11 = s112.reg 0 ↔ True := by
      rw [old108 11 (by decide),old104 11 (by decide),old100 11 (by decide),old96 11,old92 11 (by decide),old88 11,old20 11,rem]; exact iff_true_intro rfl
    have target112 : s112.pc + (28#13).signExtend 64 = pcAt e 140 := by
      rw [h112.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u116,s116,h116,old112,w112⟩ := branchStep ha h112 (by decide) (by decide)
      (br 11 0 28 .BEQ) (by decide) (decode112 _ h112.board) rfl rfl (if True then 140 else 116)
      (retireBeq _ _ h112.agree h112.board 11 0 28 (by decide) (h112.even ha (by decide) (by decide)))
      (by
        change (if decide (s112.reg 11 = s112.reg 0) then
          {s112 with pc := s112.pc + (28#13).signExtend 64} else cpuAdvance s112 4) = _
        simp only [decide_eq_true_eq, flag112, target112]
        split
        · rfl
        · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) h112.pc 4))
    rw [ite_eq_left trivial] at h116
    have h140 := h116
    let u140 := u116
    let s140 := s116
    have old140a : ∀ r, s140.reg r = s112.reg r := old112
    obtain ⟨u144,s144,h144,val140,old140,w140⟩ := scalarStep ha h140 (by decide) (by decide)
      (addi 30 0 3) (by decide) (decode140 _ h140.board) rfl rfl
      30 (by decide) (addr 3) (retireAddi _ _ h140.agree h140.board _ _ _) rfl
    have flag144 : s144.reg 6 ≠ s144.reg 30 ↔ ¬ g = 3 := by
      rw [val140,old140 6 (by decide),old140a 6,old108 6 (by decide),old104 6 (by decide),old100 6 (by decide),old96 6,old92 6 (by decide),old88 6,old20 6,groups,ne_eq,← BitVec.toNat_inj,natWord g (by omega)];rfl
    have target144 : s144.pc + (14#13).signExtend 64 = pcAt e 158 := by
      rw [h144.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u148,s148,h148,old144,w144⟩ := branchStep ha h144 (by decide) (by decide)
      (br 6 30 14 .BNE) (by decide) (decode144 _ h144.board) rfl rfl (if ¬ g = 3 then 158 else 148)
      (retireBne _ _ h144.agree h144.board 6 30 14 (by decide) (h144.even ha (by decide) (by decide)))
      (by
        change (if decide (s144.reg 6 ≠ s144.reg 30) then
          {s144 with pc := s144.pc + (14#13).signExtend 64} else cpuAdvance s144 4) = _
        simp only [decide_eq_true_eq, flag144, target144]
        split
        · rfl
        · exact congrArg (fun p => {s144 with pc := p}) (advanceAt (s := s144) h144.pc 4))
    by_cases last : g = 3
    case neg =>
      rw [ite_eq_left last] at h148
      simp only [ite_eq_right last]
      exact w20 (w88 (w92 (w96 (w100 (w104 (w108 (w112 (w140 (w144 (fail ha h148))))))))))
    rw [ite_eq_right (not_not_intro last)] at h148
    simp only [ite_eq_left last]
    have tail := found ha he u148 s148 h148 (pack p v) (by have := packBound bp ok;omega)
      (by rw [old144 5,old140 5 (by decide),old140a 5,val108])
    exact w20 (w88 (w92 (w96 (w100 (w104 (w108 (w112 (w140 (w144 (tail))))))))))

  | succ n ih =>
    intro u20 s20 h20 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path]
    have flag20 : s20.reg 11 = s20.reg 0 ↔ False := by
      rw [rem,← BitVec.toNat_inj,natWord (n+1) (by omega)]
      change (n+1 = 0 ↔ False);simp
    have target20 : s20.pc + (68#13).signExtend 64 = pcAt e 88 := by
      rw [h20.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u24,s24,h24,old20,w20⟩ := branchStep ha h20 (by decide) (by decide)
      (br 11 0 68 .BEQ) (by decide) (decode20 _ h20.board) rfl rfl (if False then 88 else 24)
      (retireBeq _ _ h20.agree h20.board 11 0 68 (by decide) (h20.even ha (by decide) (by decide)))
      (by
        change (if decide (s20.reg 11 = s20.reg 0) then
          {s20 with pc := s20.pc + (68#13).signExtend 64} else cpuAdvance s20 4) = _
        simp only [decide_eq_true_eq, flag20, target20]
        split
        · rfl
        · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) h20.pc 4))
    rw [ite_eq_right (by decide : ¬False)] at h24
    let b := digit m a i
    rw [show digit m a i = b from rfl]
    have hb : b < 256 := byteBound _ _ _
    have digitEq : (m (addr (a.left + i))).zeroExtend 64 = addr b := by
      apply BitVec.eq_of_toNat_eq
      unfold BitVec.zeroExtend
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      rfl
    obtain ⟨u28,s28,h28,val24,old24,w24⟩ := writeStep ha h24 (by decide) (by decide)
      (octet 29 10) (by decide) (decode24 u24 h24.board) rfl 29 (by decide)
      ((m (addr (a.left + i))).zeroExtend 64) [⟨false,addr (a.left + i),1⟩]
      (loadByte h24 ha 29 10 (a.left + i) (by rw [old20 10,ptr]) (Or.inl (byteWithin he.leftFit (by omega : i+1 ≤ a.count))))
    rw [digitEq] at val24
    obtain ⟨u32,s32,h32,val28,old28,w28⟩ := scalarStep ha h28 (by decide) (by decide)
      (addi 30 0 46) (by decide) (decode28 _ h28.board) rfl rfl
      30 (by decide) (addr 46) (retireAddi _ _ h28.agree h28.board _ _ _) rfl
    have flag32 : s32.reg 29 = s32.reg 30 ↔ b = 46 := by
      rw [old28 29 (by decide),val24,val28,← BitVec.toNat_inj,natWord b (by omega)];rfl
    have target32 : s32.pc + (56#13).signExtend 64 = pcAt e 88 := by
      rw [h32.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨u36,s36,h36,old32,w32⟩ := branchStep ha h32 (by decide) (by decide)
      (br 29 30 56 .BEQ) (by decide) (decode32 _ h32.board) rfl rfl (if b = 46 then 88 else 36)
      (retireBeq _ _ h32.agree h32.board 29 30 56 (by decide) (h32.even ha (by decide) (by decide)))
      (by
        change (if decide (s32.reg 29 = s32.reg 30) then
          {s32 with pc := s32.pc + (56#13).signExtend 64} else cpuAdvance s32 4) = _
        simp only [decide_eq_true_eq, flag32, target32]
        split
        · rfl
        · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) h32.pc 4))
    by_cases dot : b = 46
    · rw [ite_eq_left dot] at h36
      simp only [ite_eq_left dot]
      have flag88 : s36.reg 28 = s36.reg 0 ↔ d = 0 := by
        rw [old32 28,old28 28 (by decide),old24 28 (by decide),old20 28,digits,← BitVec.toNat_inj,natWord d (by omega)];rfl
      have target88 : s36.pc + (70#13).signExtend 64 = pcAt e 158 := by
        rw [h36.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u92,s92,h92,old88,w88⟩ := branchStep ha h36 (by decide) (by decide)
        (br 28 0 70 .BEQ) (by decide) (decode88 _ h36.board) rfl rfl (if d = 0 then 158 else 92)
        (retireBeq _ _ h36.agree h36.board 28 0 70 (by decide) (h36.even ha (by decide) (by decide)))
        (by
          change (if decide (s36.reg 28 = s36.reg 0) then
            {s36 with pc := s36.pc + (70#13).signExtend 64} else cpuAdvance s36 4) = _
          simp only [decide_eq_true_eq, flag88, target88]
          split
          · rfl
          · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) h36.pc 4))
      by_cases empty : d = 0
      case pos =>
        rw [ite_eq_left empty] at h92
        simp only [ite_eq_left empty]
        exact w20 (w24 (w28 (w32 (w88 (fail ha h92)))))
      rw [ite_eq_right empty] at h92
      simp only [ite_eq_right empty]
      obtain ⟨u96,s96,h96,val92,old92,w92⟩ := scalarStep ha h92 (by decide) (by decide)
        (addi 30 0 256) (by decide) (decode92 _ h92.board) rfl rfl
        30 (by decide) (addr 256) (retireAddi _ _ h92.agree h92.board _ _ _) rfl
      have flag96 : (s96.reg 30).toNat ≤ (s96.reg 7).toNat ↔ ¬ v < 256 := by
        rw [val92,old92 7 (by decide),old88 7,old32 7,old28 7 (by decide),old24 7 (by decide),old20 7,num,natWord v (by omega),Nat.not_lt];rfl
      have target96 : s96.pc + (62#13).signExtend 64 = pcAt e 158 := by
        rw [h96.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u100,s100,h100,old96,w96⟩ := branchStep ha h96 (by decide) (by decide)
        (br 7 30 62 .BGEU) (by decide) (decode96 _ h96.board) rfl rfl (if ¬ v < 256 then 158 else 100)
        (retireBgeu _ _ h96.agree h96.board 7 30 62 (by decide) (h96.even ha (by decide) (by decide)))
        (by
          change (if decide ((s96.reg 30).toNat ≤ (s96.reg 7).toNat) then
            {s96 with pc := s96.pc + (62#13).signExtend 64} else cpuAdvance s96 4) = _
          simp only [decide_eq_true_eq, flag96, target96]
          split
          · rfl
          · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) h96.pc 4))
      by_cases ok : v < 256
      case neg =>
        rw [ite_eq_left ok] at h100
        simp only [ite_eq_right ok]
        exact w20 (w24 (w28 (w32 (w88 (w92 (w96 (fail ha h100)))))))
      rw [ite_eq_right (not_not_intro ok)] at h100
      simp only [ite_eq_left ok]
      obtain ⟨u104,s104,h104,val100,old100,w100⟩ := scalarStep ha h100 (by decide) (by decide)
        (shift 5 5 8 .SRLI) (by decide) (decode100 _ h100.board) rfl rfl
        5 (by decide) (addr p >>> (8 : Nat)) (retireSrl _ _ h100.agree h100.board _ _ _) (by
          change cpuPut (cpuAdvance s100 4) 5 (s100.reg 5 >>> (8 : Nat)) = _
          rw [old96 5,old92 5 (by decide),old88 5,old32 5,old28 5 (by decide),old24 5 (by decide),old20 5,acc]
          <;> rfl)
      obtain ⟨u108,s108,h108,val104,old104,w104⟩ := scalarStep ha h104 (by decide) (by decide)
        (shift 7 7 24 .SLLI) (by decide) (decode104 _ h104.board) rfl rfl
        7 (by decide) (addr v <<< (24 : Nat)) (retireSll _ _ h104.agree h104.board _ _ _) (by
          change cpuPut (cpuAdvance s104 4) 7 (s104.reg 7 <<< (24 : Nat)) = _
          rw [old100 7 (by decide),old96 7,old92 7 (by decide),old88 7,old32 7,old28 7 (by decide),old24 7 (by decide),old20 7,num]
          <;> rfl)
      obtain ⟨u112,s112,h112,val108,old108,w108⟩ := scalarStep ha h108 (by decide) (by decide)
        (alu 5 5 7 .ADD) (by decide) (decode108 _ h108.board) rfl rfl
        5 (by decide) (addr (pack p v)) (retireAdd _ _ h108.agree h108.board _ _ _) (by
          change cpuPut (cpuAdvance s108 4) 5 (s108.reg 5 + s108.reg 7) = _
          rw [old104 5 (by decide),val100,val104]
          rw [shiftPack bp]
          <;> rfl)
      have flag112 : s112.reg 11 = s112.reg 0 ↔ False := by
        rw [old108 11 (by decide),old104 11 (by decide),old100 11 (by decide),old96 11,old92 11 (by decide),old88 11,old32 11,old28 11 (by decide),old24 11 (by decide),old20 11,rem,← BitVec.toNat_inj,natWord (n+1) (by omega)]
        change (n+1 = 0 ↔ False);simp
      have target112 : s112.pc + (28#13).signExtend 64 = pcAt e 140 := by
        rw [h112.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u116,s116,h116,old112,w112⟩ := branchStep ha h112 (by decide) (by decide)
        (br 11 0 28 .BEQ) (by decide) (decode112 _ h112.board) rfl rfl (if False then 140 else 116)
        (retireBeq _ _ h112.agree h112.board 11 0 28 (by decide) (h112.even ha (by decide) (by decide)))
        (by
          change (if decide (s112.reg 11 = s112.reg 0) then
            {s112 with pc := s112.pc + (28#13).signExtend 64} else cpuAdvance s112 4) = _
          simp only [decide_eq_true_eq, flag112, target112]
          split
          · rfl
          · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) h112.pc 4))
      rw [ite_eq_right (by decide : ¬False)] at h116
      obtain ⟨u120,s120,h120,val116,old116,w116⟩ := scalarStep ha h116 (by decide) (by decide)
        (addi 30 0 3) (by decide) (decode116 _ h116.board) rfl rfl
        30 (by decide) (addr 3) (retireAddi _ _ h116.agree h116.board _ _ _) rfl
      have flag120 : (s120.reg 30).toNat ≤ (s120.reg 6).toNat ↔ ¬ g < 3 := by
        rw [val116,old116 6 (by decide),old112 6,old108 6 (by decide),old104 6 (by decide),old100 6 (by decide),old96 6,old92 6 (by decide),old88 6,old32 6,old28 6 (by decide),old24 6 (by decide),old20 6,groups,natWord g (by omega),Nat.not_lt];rfl
      have target120 : s120.pc + (38#13).signExtend 64 = pcAt e 158 := by
        rw [h120.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u124,s124,h124,old120,w120⟩ := branchStep ha h120 (by decide) (by decide)
        (br 6 30 38 .BGEU) (by decide) (decode120 _ h120.board) rfl rfl (if ¬ g < 3 then 158 else 124)
        (retireBgeu _ _ h120.agree h120.board 6 30 38 (by decide) (h120.even ha (by decide) (by decide)))
        (by
          change (if decide ((s120.reg 30).toNat ≤ (s120.reg 6).toNat) then
            {s120 with pc := s120.pc + (38#13).signExtend 64} else cpuAdvance s120 4) = _
          simp only [decide_eq_true_eq, flag120, target120]
          split
          · rfl
          · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) h120.pc 4))
      by_cases slots : g < 3
      case neg =>
        rw [ite_eq_left slots] at h124
        simp only [ite_eq_right slots]
        exact w20 (w24 (w28 (w32 (w88 (w92 (w96 (w100 (w104 (w108 (w112 (w116 (w120 (fail ha h124)))))))))))))
      rw [ite_eq_right (not_not_intro slots)] at h124
      simp only [ite_eq_left slots]
      obtain ⟨u128,s128,h128,val124,old124,w124⟩ := scalarStep ha h124 (by decide) (by decide)
        (addi 6 6 1) (by decide) (decode124 _ h124.board) rfl rfl
        6 (by decide) (addr (g+1)) (retireAddi _ _ h124.agree h124.board _ _ _) (by
          change cpuPut (cpuAdvance s124 4) 6 (s124.reg 6 + 1) = _
          rw [old120 6,old116 6 (by decide),old112 6,old108 6 (by decide),old104 6 (by decide),old100 6 (by decide),old96 6,old92 6 (by decide),old88 6,old32 6,old28 6 (by decide),old24 6 (by decide),old20 6,groups]
          rw [show (1 : Addr) = addr 1 from rfl,← BitVec.ofNat_add]
          <;> rfl)
      obtain ⟨u132,s132,h132,val128,old128,w128⟩ := scalarStep ha h128 (by decide) (by decide)
        (addi 10 10 1) (by decide) (decode128 _ h128.board) rfl rfl
        10 (by decide) (addr (a.left+(i+1))) (retireAddi _ _ h128.agree h128.board _ _ _) (by
          change cpuPut (cpuAdvance s128 4) 10 (s128.reg 10 + 1) = _
          rw [old124 10 (by decide),old120 10,old116 10 (by decide),old112 10,old108 10 (by decide),old104 10 (by decide),old100 10 (by decide),old96 10,old92 10 (by decide),old88 10,old32 10,old28 10 (by decide),old24 10 (by decide),old20 10,ptr]
          rw [show (1 : Addr) = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
          <;> rfl)
      obtain ⟨u136,s136,h136,val132,old132,w132⟩ := scalarStep ha h132 (by decide) (by decide)
        (addi 11 11 4095) (by decide) (decode132 _ h132.board) rfl rfl
        11 (by decide) (addr n) (retireAddi _ _ h132.agree h132.board _ _ _) (by
          change cpuPut (cpuAdvance s132 4) 11 (s132.reg 11 + (-1)) = _
          rw [old128 11 (by decide),old124 11 (by decide),old120 11,old116 11 (by decide),old112 11,old108 11 (by decide),old104 11 (by decide),old100 11 (by decide),old96 11,old92 11 (by decide),old88 11,old32 11,old28 11 (by decide),old24 11 (by decide),old20 11,rem]
          rw [subOne]
          <;> rfl)
      have flag136 : s136.reg 0 = s136.reg 0 ↔ True := by
        simp
      have target136 : s136.pc + (8068#13).signExtend 64 = pcAt e 12 := by
        rw [h136.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u140,s140,h140,old136,w136⟩ := branchStep ha h136 (by decide) (by decide)
        (br 0 0 8068 .BEQ) (by decide) (decode136 _ h136.board) rfl rfl (if True then 12 else 140)
        (retireBeq _ _ h136.agree h136.board 0 0 8068 (by decide) (h136.even ha (by decide) (by decide)))
        (by
          change (if decide (s136.reg 0 = s136.reg 0) then
            {s136 with pc := s136.pc + (8068#13).signExtend 64} else cpuAdvance s136 4) = _
          simp only [decide_eq_true_eq, flag136, target136]
          split
          · rfl
          · exact congrArg (fun p => {s136 with pc := p}) (advanceAt (s := s136) h136.pc 4))
      rw [ite_eq_left trivial] at h140
      have next := ih (i+1) (pack p v) (g+1) 0 0 (by omega) (packBound bp ok) (by omega) (by decide) (by decide)
      have tail := reset ha he _ _ _ _ next u140 s140 h140
        (by rw [old136 10,old132 10 (by decide),val128])
        (by rw [old136 11,val132])
        (by rw [old136 5,old132 5 (by decide),old128 5 (by decide),old124 5 (by decide),old120 5,old116 5 (by decide),old112 5,val108])
        (by rw [old136 6,old132 6 (by decide),old128 6 (by decide),val124])
      exact w20 (w24 (w28 (w32 (w88 (w92 (w96 (w100 (w104 (w108 (w112 (w116 (w120 (w124 (w128 (w132 (w136 (tail)))))))))))))))))
    · rw [ite_eq_right dot] at h36
      simp only [ite_eq_right dot]
      obtain ⟨u40,s40,h40,val36,old36,w36⟩ := scalarStep ha h36 (by decide) (by decide)
        (addi 29 29 4048) (by decide) (decode36 _ h36.board) rfl rfl
        29 (by decide) (addr b - 48) (retireAddi _ _ h36.agree h36.board _ _ _) (by
          change cpuPut (cpuAdvance s36 4) 29 (s36.reg 29 + (-48)) = _
          rw [old32 29,old28 29 (by decide),val24]
          rw [← BitVec.sub_eq_add_neg]
          <;> rfl)
      obtain ⟨u44,s44,h44,val40,old40,w40⟩ := scalarStep ha h40 (by decide) (by decide)
        (addi 30 0 10) (by decide) (decode40 _ h40.board) rfl rfl
        30 (by decide) (addr 10) (retireAddi _ _ h40.agree h40.board _ _ _) rfl
      have flag44 : (s44.reg 30).toNat ≤ (s44.reg 29).toNat ↔ ¬ (48 ≤ b ∧ b ≤ 57) := by
        rw [val40,old40 29 (by decide),val36,← validDigit m a i,Nat.not_lt];rfl
      have target44 : s44.pc + (114#13).signExtend 64 = pcAt e 158 := by
        rw [h44.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u48,s48,h48,old44,w44⟩ := branchStep ha h44 (by decide) (by decide)
        (br 29 30 114 .BGEU) (by decide) (decode44 _ h44.board) rfl rfl (if ¬ (48 ≤ b ∧ b ≤ 57) then 158 else 48)
        (retireBgeu _ _ h44.agree h44.board 29 30 114 (by decide) (h44.even ha (by decide) (by decide)))
        (by
          change (if decide ((s44.reg 30).toNat ≤ (s44.reg 29).toNat) then
            {s44 with pc := s44.pc + (114#13).signExtend 64} else cpuAdvance s44 4) = _
          simp only [decide_eq_true_eq, flag44, target44]
          split
          · rfl
          · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) h44.pc 4))
      by_cases valid : 48 ≤ b ∧ b ≤ 57
      case neg =>
        rw [ite_eq_left valid] at h48
        simp only [ite_eq_right valid]
        exact w20 (w24 (w28 (w32 (w36 (w40 (w44 (fail ha h48)))))))
      rw [ite_eq_right (not_not_intro valid)] at h48
      simp only [ite_eq_left valid]
      obtain ⟨u52,s52,h52,val48,old48,w48⟩ := scalarStep ha h48 (by decide) (by decide)
        (addi 30 0 3) (by decide) (decode48 _ h48.board) rfl rfl
        30 (by decide) (addr 3) (retireAddi _ _ h48.agree h48.board _ _ _) rfl
      have flag52 : (s52.reg 30).toNat ≤ (s52.reg 28).toNat ↔ ¬ d < 3 := by
        rw [val48,old48 28 (by decide),old44 28,old40 28 (by decide),old36 28 (by decide),old32 28,old28 28 (by decide),old24 28 (by decide),old20 28,digits,natWord d (by omega),Nat.not_lt];rfl
      have target52 : s52.pc + (106#13).signExtend 64 = pcAt e 158 := by
        rw [h52.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u56,s56,h56,old52,w52⟩ := branchStep ha h52 (by decide) (by decide)
        (br 28 30 106 .BGEU) (by decide) (decode52 _ h52.board) rfl rfl (if ¬ d < 3 then 158 else 56)
        (retireBgeu _ _ h52.agree h52.board 28 30 106 (by decide) (h52.even ha (by decide) (by decide)))
        (by
          change (if decide ((s52.reg 30).toNat ≤ (s52.reg 28).toNat) then
            {s52 with pc := s52.pc + (106#13).signExtend 64} else cpuAdvance s52 4) = _
          simp only [decide_eq_true_eq, flag52, target52]
          split
          · rfl
          · exact congrArg (fun p => {s52 with pc := p}) (advanceAt (s := s52) h52.pc 4))
      by_cases width : d < 3
      case neg =>
        rw [ite_eq_left width] at h56
        simp only [ite_eq_right width]
        exact w20 (w24 (w28 (w32 (w36 (w40 (w44 (w48 (w52 (fail ha h56)))))))))
      rw [ite_eq_right (not_not_intro width)] at h56
      simp only [ite_eq_left width]
      obtain ⟨u60,s60,h60,val56,old56,w56⟩ := scalarStep ha h56 (by decide) (by decide)
        (shift 30 7 2 .SLLI) (by decide) (decode56 _ h56.board) rfl rfl
        30 (by decide) (addr v <<< (2 : Nat)) (retireSll _ _ h56.agree h56.board _ _ _) (by
          change cpuPut (cpuAdvance s56 4) 30 (s56.reg 7 <<< (2 : Nat)) = _
          rw [old52 7,old48 7 (by decide),old44 7,old40 7 (by decide),old36 7 (by decide),old32 7,old28 7 (by decide),old24 7 (by decide),old20 7,num]
          <;> rfl)
      obtain ⟨u64,s64,h64,val60,old60,w60⟩ := scalarStep ha h60 (by decide) (by decide)
        (alu 7 7 30 .ADD) (by decide) (decode60 _ h60.board) rfl rfl
        7 (by decide) (addr v + (addr v <<< (2 : Nat))) (retireAdd _ _ h60.agree h60.board _ _ _) (by
          change cpuPut (cpuAdvance s60 4) 7 (s60.reg 7 + s60.reg 30) = _
          rw [old56 7 (by decide),old52 7,old48 7 (by decide),old44 7,old40 7 (by decide),old36 7 (by decide),old32 7,old28 7 (by decide),old24 7 (by decide),old20 7,num,val56]
          <;> rfl)
      obtain ⟨u68,s68,h68,val64,old64,w64⟩ := scalarStep ha h64 (by decide) (by decide)
        (shift 7 7 1 .SLLI) (by decide) (decode64 _ h64.board) rfl rfl
        7 (by decide) ((addr v + (addr v <<< (2 : Nat))) <<< (1 : Nat)) (retireSll _ _ h64.agree h64.board _ _ _) (by
          change cpuPut (cpuAdvance s64 4) 7 (s64.reg 7 <<< (1 : Nat)) = _
          rw [val60]
          <;> rfl)
      obtain ⟨u72,s72,h72,val68,old68,w68⟩ := scalarStep ha h68 (by decide) (by decide)
        (alu 7 7 29 .ADD) (by decide) (decode68 _ h68.board) rfl rfl
        7 (by decide) (addr (10*v+(b-48))) (retireAdd _ _ h68.agree h68.board _ _ _) (by
          change cpuPut (cpuAdvance s68 4) 7 (s68.reg 7 + s68.reg 29) = _
          rw [val64,old64 29 (by decide),old60 29 (by decide),old56 29 (by decide),old52 29,old48 29 (by decide),old44 29,old40 29 (by decide),val36]
          rw [show (48 : Addr) = 48#64 from rfl,digitStep (v := v) valid.1]
          <;> rfl)
      obtain ⟨u76,s76,h76,val72,old72,w72⟩ := scalarStep ha h72 (by decide) (by decide)
        (addi 28 28 1) (by decide) (decode72 _ h72.board) rfl rfl
        28 (by decide) (addr (d+1)) (retireAddi _ _ h72.agree h72.board _ _ _) (by
          change cpuPut (cpuAdvance s72 4) 28 (s72.reg 28 + 1) = _
          rw [old68 28 (by decide),old64 28 (by decide),old60 28 (by decide),old56 28 (by decide),old52 28,old48 28 (by decide),old44 28,old40 28 (by decide),old36 28 (by decide),old32 28,old28 28 (by decide),old24 28 (by decide),old20 28,digits]
          rw [show (1 : Addr) = addr 1 from rfl,← BitVec.ofNat_add]
          <;> rfl)
      obtain ⟨u80,s80,h80,val76,old76,w76⟩ := scalarStep ha h76 (by decide) (by decide)
        (addi 10 10 1) (by decide) (decode76 _ h76.board) rfl rfl
        10 (by decide) (addr (a.left+(i+1))) (retireAddi _ _ h76.agree h76.board _ _ _) (by
          change cpuPut (cpuAdvance s76 4) 10 (s76.reg 10 + 1) = _
          rw [old72 10 (by decide),old68 10 (by decide),old64 10 (by decide),old60 10 (by decide),old56 10 (by decide),old52 10,old48 10 (by decide),old44 10,old40 10 (by decide),old36 10 (by decide),old32 10,old28 10 (by decide),old24 10 (by decide),old20 10,ptr]
          rw [show (1 : Addr) = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
          <;> rfl)
      obtain ⟨u84,s84,h84,val80,old80,w80⟩ := scalarStep ha h80 (by decide) (by decide)
        (addi 11 11 4095) (by decide) (decode80 _ h80.board) rfl rfl
        11 (by decide) (addr n) (retireAddi _ _ h80.agree h80.board _ _ _) (by
          change cpuPut (cpuAdvance s80 4) 11 (s80.reg 11 + (-1)) = _
          rw [old76 11 (by decide),old72 11 (by decide),old68 11 (by decide),old64 11 (by decide),old60 11 (by decide),old56 11 (by decide),old52 11,old48 11 (by decide),old44 11,old40 11 (by decide),old36 11 (by decide),old32 11,old28 11 (by decide),old24 11 (by decide),old20 11,rem]
          rw [subOne]
          <;> rfl)
      have flag84 : s84.reg 0 = s84.reg 0 ↔ True := by
        simp
      have target84 : s84.pc + (8128#13).signExtend 64 = pcAt e 20 := by
        rw [h84.pc,pcAt,BitVec.add_assoc];rfl
      obtain ⟨u88,s88,h88,old84,w84⟩ := branchStep ha h84 (by decide) (by decide)
        (br 0 0 8128 .BEQ) (by decide) (decode84 _ h84.board) rfl rfl (if True then 20 else 88)
        (retireBeq _ _ h84.agree h84.board 0 0 8128 (by decide) (h84.even ha (by decide) (by decide)))
        (by
          change (if decide (s84.reg 0 = s84.reg 0) then
            {s84 with pc := s84.pc + (8128#13).signExtend 64} else cpuAdvance s84 4) = _
          simp only [decide_eq_true_eq, flag84, target84]
          split
          · rfl
          · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) h84.pc 4))
      rw [ite_eq_left trivial] at h88
      have next := ih (i+1) p g (10*v+(b-48)) (d+1) (by omega) bp bg (by rw [Nat.pow_succ];omega) (by omega)
      have tail := next u88 s88 h88
        (by rw [old84 10,old80 10 (by decide),val76])
        (by rw [old84 11,val80])
        (by rw [old84 5,old80 5 (by decide),old76 5 (by decide),old72 5 (by decide),old68 5 (by decide),old64 5 (by decide),old60 5 (by decide),old56 5 (by decide),old52 5,old48 5 (by decide),old44 5,old40 5 (by decide),old36 5 (by decide),old32 5,old28 5 (by decide),old24 5 (by decide),old20 5,acc])
        (by rw [old84 6,old80 6 (by decide),old76 6 (by decide),old72 6 (by decide),old68 6 (by decide),old64 6 (by decide),old60 6 (by decide),old56 6 (by decide),old52 6,old48 6 (by decide),old44 6,old40 6 (by decide),old36 6 (by decide),old32 6,old28 6 (by decide),old24 6 (by decide),old20 6,groups])
        (by rw [old84 7,old80 7 (by decide),old76 7 (by decide),old72 7 (by decide),val68])
        (by rw [old84 28,old80 28 (by decide),old76 28 (by decide),val72])
      exact w20 (w24 (w28 (w32 (w36 (w40 (w44 (w48 (w52 (w56 (w60 (w64 (w68 (w72 (w76 (w80 (w84 (tail)))))))))))))))))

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
  have h0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have q : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have mem : s0.mem = m := funext h.memory

  have ptr : s0.reg 10 = addr a.left := h.argRegs 0 (by simp [argsList])
  obtain ⟨u4,s4,h4,val0,old0,w0⟩ := writeStep ha h0 (by decide) (by decide)
    (readAt 11 11 0) (by decide) (decode0 m0 h0.board) rfl 11 (by decide)
    (addr (u64At m (a.query+0))) [⟨false,addr (a.query+0),8⟩]
    (loadField ha ag0 bd0 11 a.query 8 q mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 11 0 (by decide) (by decide))
  rw [Nat.add_zero,he.countEq] at val0
  obtain ⟨u8,s8,h8,val4,old4,w4⟩ := scalarStep ha h4 (by decide) (by decide)
    (addi 5 0 0) (by decide) (decode4 _ h4.board) rfl rfl
    5 (by decide) (addr 0) (retireAddi _ _ h4.agree h4.board _ _ _) rfl
  obtain ⟨u12,s12,h12,val8,old8,w8⟩ := scalarStep ha h8 (by decide) (by decide)
    (addi 6 0 0) (by decide) (decode8 _ h8.board) rfl rfl
    6 (by decide) (addr 0) (retireAddi _ _ h8.agree h8.board _ _ _) rfl
  rw [ref_eq,footprint]
  have next := loop ha he a.count 0 0 0 0 0 (Nat.zero_add _) (by decide) (by decide) (by decide) (by decide)
  have tail := reset ha he _ _ _ _ next u12 s12 h12
    (by rw [old8 10 (by decide),old4 10 (by decide),old0 10 (by decide),ptr,Nat.add_zero])
    (by rw [old8 11 (by decide),old4 11 (by decide),val0])
    (by rw [old8 5 (by decide),val4]) val8
  exact w0 (w4 (w8 (tail)))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨f,walk,abi,sys,post,frame⟩ := start ha he
  exact ⟨f,walk,⟨abi,sys⟩,post,frame⟩

end Lantern.Proofs.RISCV64.AppIpv4
