import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.AppDecimal.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppDecimal

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDecimal
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 7 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (mL : SailMachine) (sL : CPU) (init : Ready e 68 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL (some n) (finishLog e a 68) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7 ∧ r ≠ 28) : sL.reg r = e.cpu.reg r :=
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 68 (by decide) (by decide) pcL
    publish (by decide) (decode68 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 72 := advanceAt (s := sL) (i := 68) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 72 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode72 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 76 := advanceAt (s := s1) (i := 72) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 76 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode76 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 68,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 72 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 76 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 76] := by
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
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 10 ∨ r = 11 ∨ r = 7 ∨ r = 28)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w t b
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t b)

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

theorem mulhu_ten (x : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x (addr (10)) .High =
      BitVec.ofNat 64 ((x.toNat * (10)) / 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hStride : ((addr (10)) : BitVec 64).toNat = 10 := by decide
  have hprod : x.toNat * (10) < 2 ^ 128 := by omega
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [Sail.BitVec.toNatInt, hStride, to_bits_truncate, Sail.get_slice_int,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hmul_int : Int.ofNat x.toNat * Int.ofNat (10) = Int.ofNat (x.toNat * (10)) := rfl
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1 = 64 := by decide
  rw [hmul_int, hexp129, hexp128, hexp64]
  have hmod129 : Int.ofNat (x.toNat * (10)) % ↑(2 ^ 129 : Nat) = Int.ofNat (x.toNat * (10)) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
  rw [hmod129, show (Int.ofNat (x.toNat * (10))).toNat = x.toNat * (10) from rfl,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hdiv64 : (x.toNat * (10)) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hdiv64, Nat.mod_eq_of_lt hdiv64]

theorem mul_ten (x : BitVec 64) (safe : x.toNat * 10 < 2^64) :
    mult_to_bits_half (l := 64) .Signed .Signed x (addr (10)) .Low =
      BitVec.ofNat 64 ((x.toNat * (10)) % 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hStride : ((addr (10)) : BitVec 64).toInt = (10 : Int) := by decide
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  rw [hStride]
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_setWidth]
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [hexp129, hexp128, hexp64]
  have hxpos : x.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have hm : x.toInt * 10 % ((2^129 : Nat) : Int) = ((x.toNat * 10 : Nat) : Int) := by
    rw [hxpos, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  rw [hm, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega : x.toNat*10 < 2^128)]

def failLog (e : Env) := [quiet e 78,quiet e 82]

private theorem fail {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {u : SailMachine} {s : CPU} (h : Ready e 78 u s) :
    Runs e m a u s none (failLog e) := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 10 0 61
  have st := step32 h.agree h.board (h.code ha) 78 (by decide) (by decide) h.pc
    (addi 10 0 61) (by decide) (decode78 u h.board) rt
  let t := cpuPut (cpuAdvance s 4) 10 61
  have cpu : cpuStep s (addi 10 0 61) = t := rfl
  change StateAgrees e.canRead v (cpuStep s (addi 10 0 61)) at ag
  rw [cpu] at ag
  have ht : Ready e 82 v t := h.update 10 _ (by decide) ag bd
  have even : (t.reg 1).toNat % 2 = 0 := by
    rw [ht.saved 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ha.2.1.raEven
  obtain ⟨mf,rt2,_,ag2,sys2⟩ := retireReturn v t ag bd even
  have step2 := step16 ag bd (ht.code ha) 82 (by decide) (by decide) ht.pc (by decide)
    returnInst (by decide) (decode82 v bd) rt2
  let final : Final := ⟨mf, cpuStep t returnInst⟩
  have obs : (⟨s.pc, s.reg 2, accesses s (addi 10 0 61), none⟩ : Event) = quiet e 78 := by
    rw [h.pc,h.sp]; rfl
  have obs2 : (⟨t.pc, t.reg 2, accesses t returnInst, none⟩ : Event) = quiet e 82 := by
    rw [ht.pc,ht.sp]; rfl
  have last : SailWalk e.canRead v t mf final.cpu [quiet e 82] := by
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
    (room : j+4 ≤ 84) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
    (dec : Dec32 u j i) (nr : isRetIns i = false)
    (rd : Reg) (allow : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 7 ∨ rd = 28)
    (val : Addr) (data : List DataAccess)
    (effect : ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v (cpuPut (cpuAdvance s 4) rd val) ∧ SystemRegistersAgree u v ∧
      cpuStep s i = cpuPut (cpuAdvance s 4) rd val ∧ accesses s i = data) :
    ∃ v t, Ready e (j+4) v t ∧ t.reg rd = val ∧ (∀ r, r ≠ rd → t.reg r = s.reg r) ∧
      Transfer e m a u s v t ⟨pcAt e j,e.cpu.reg 2,data,none⟩ := by
  obtain ⟨v,rt,bd,ag,sys,step,log⟩ := effect
  have st := step32 h.agree h.board (h.code ha) j even room h.pc i wide dec rt
  refine ⟨v,_,h.update rd val allow ag bd,putSelf s 4 _ _ ?_,fun r hr => putOther s 4 _ _ _ hr,?_⟩
  · rcases allow with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro n es tail
    exact extend (e := e) st ag step nr (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,log,rfl⟩) sys tail

private theorem scalarStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s)
    (room : j+4 ≤ 84) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
    (dec : Dec32 u j i) (nr : isRetIns i = false) (noData : accesses s i = [])
    (rd : Reg) (allow : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 7 ∨ rd = 28)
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
    (room : j < 84) (even : j%2 = 0) : s.pc.toNat % 2 = 0 := by
  rw [h.pc,pcAt,pcNat (h.code ha) room]
  have := (h.code ha).aligned
  omega

private theorem branchStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {j : Nat} {u : SailMachine} {s : CPU} (h : Ready e j u s)
    (room : j+4 ≤ 84) (even : j%2 = 0) (i : instruction) (wide : isRVC (half j) = false)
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

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i v : Nat) : Nat → List Event
  | 0 => finishLog e a 68
  | n+1 =>
    let b := digit m a i
    byteLog e 16 (a.left + i) :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
    if 48 ≤ b ∧ b ≤ 57 then
      quiet e 32 :: quiet e 36 ::
      if 10*v < 2^64 then
        let w := 10*v + (b-48)
        quiet e 40 :: quiet e 44 :: quiet e 48 ::
        if w < 2^64 then
          quiet e 52 :: quiet e 56 :: quiet e 60 :: quiet e 64 :: path e m a (i+1) w n
        else failLog e
      else failLog e
    else failLog e

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: quiet e 4 ::
    if a.count = 0 then failLog e
    else quiet e 8 :: quiet e 12 :: path e m a 0 0 a.count



private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i v : Nat)
    (total : i+n = a.count) (bound : v < 2^64)
    (m4 : SailMachine) (s4 : CPU) (h4 : Ready e (if n = 0 then 68 else 16) m4 s4)
    (l : s4.reg 10 = addr (a.left + i)) (c : s4.reg 11 = addr n)
    (val : s4.reg 5 = addr v) (ten : s4.reg 6 = addr 10) :
    Runs e m a m4 s4 (scan m a i v n) (path e m a i v n) := by
  induction n generalizing i v m4 s4 with
  | zero => exact found ha he m4 s4 h4 v bound val
  | succ n ih =>
    change Ready e 16 m4 s4 at h4
    rw [scan,path]
    dsimp only
    let b := digit m a i
    have hb : b < 256 := (m (addr (a.left + i))).isLt
    have digitEq : (m (addr (a.left + i))).zeroExtend 64 = addr b := by
      apply BitVec.eq_of_toNat_eq
      unfold BitVec.zeroExtend
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      rfl
    obtain ⟨m5,s5,h5,new5,old5,w4⟩ := writeStep ha h4 (by decide) (by decide)
      (octet 7 10) (by decide) (decode16 m4 h4.board) rfl 7 (by decide)
      ((m (addr (a.left + i))).zeroExtend 64) [⟨false,addr (a.left + i),1⟩]
      (loadByte h4 ha 7 10 (a.left + i) l (Or.inl (byteWithin he.leftFit (by omega : i+1 ≤ a.count))))
    obtain ⟨m6,s6,h6,new6,old6,w5⟩ :=
      scalarStep ha h5 (by decide) (by decide) (addi 7 7 (-48)) (by decide) (decode20 m5 h5.board) rfl rfl
        7 (by decide) (addr b - 48) (retireAddi m5 s5 h5.agree h5.board 7 7 (-48))
        (by
          change cpuPut (cpuAdvance s5 4) 7 (s5.reg 7 + (-48)) = _
          rw [new5,digitEq,← BitVec.sub_eq_add_neg])
    obtain ⟨m7,s7,h7,new7,old7,w6⟩ :=
      scalarStep ha h6 (by decide) (by decide) (addi 28 0 9) (by decide) (decode24 m6 h6.board) rfl rfl
        28 (by decide) (addr 9) (retireAddi m6 s6 h6.agree h6.board 28 0 9)
        (rfl)
    have flag7 : (s7.reg 28).toNat < (s7.reg 7).toNat ↔ ¬(48 ≤ b ∧ b ≤ 57) := by
      rw [new7,old7 7 (by decide),new6,BitVec.toNat_sub, BitVec.toNat_ofNat,
        show (48 : Addr).toNat = 48 from rfl, BitVec.toNat_ofNat]
      omega
    have goal7 : s7.pc + (50#13).signExtend 64 = pcAt e 78 := by
      rw [h7.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨m8,s8,h8,old8,w7⟩ :=
      branchStep ha h7 (by decide) (by decide) (br 28 7 (50) .BLTU) (by decide)
        (decode28 m7 h7.board) rfl rfl (if ¬(48 ≤ b ∧ b ≤ 57) then 78 else 32)
        (retireBltu m7 s7 h7.agree h7.board 28 7 (50) (by
          apply access0_of_mod2
          change (s7.pc + (50#13).signExtend 64).toNat % 2 = 0
          rw [goal7,pcAt,pcNat (h7.code ha) (by decide)]
          have := (h7.code ha).aligned
          omega))
        (by
          change (if decide ((s7.reg 28).toNat < (s7.reg 7).toNat) then
            {s7 with pc := s7.pc + (50#13).signExtend 64} else cpuAdvance s7 4) = _
          simp only [decide_eq_true_eq, flag7, goal7]
          split
          · rfl
          · exact congrArg (fun p => {s7 with pc := p}) (advanceAt (s := s7) h7.pc 4))
    by_cases valid : 48 ≤ b ∧ b ≤ 57
    case neg =>
      rw [ite_eq_right valid,ite_eq_right valid]
      rw [ite_eq_left valid] at h8
      exact w4 (w5 (w6 (w7 (fail ha h8))))
    rw [ite_eq_left valid,ite_eq_left valid]
    rw [ite_eq_right (not_not_intro valid)] at h8
    have val8 : s8.reg 5 = addr v := by
      rw [old8 5,old7 5 (by decide),old6 5 (by decide),old5 5 (by decide),val]
    have ten8 : s8.reg 6 = addr 10 := by
      rw [old8 6,old7 6 (by decide),old6 6 (by decide),old5 6 (by decide),ten]
    obtain ⟨m9,s9,h9,new9,old9,w8⟩ :=
      scalarStep ha h8 (by decide) (by decide) (multiply 28 mulhuOp) (by decide) (decode32 m8 h8.board) rfl rfl
        28 (by decide) (addr (10*v/2^64)) (retireMultiply m8 s8 h8.agree h8.board 28 mulhuOp)
        (by
          change cpuPut (cpuAdvance s8 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned
            (s8.reg 5) (s8.reg 6) .High) = _
          rw [val8,ten8,mulhu_ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mul_comm])
    have flag9 : s9.reg 28 ≠ s9.reg 0 ↔ ¬(10*v < 2^64) := by
      rw [new9,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (s9.reg 0).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by omega : 10*v/2^64 < 2^64)]
      omega
    have goal9 : s9.pc + (42#13).signExtend 64 = pcAt e 78 := by
      rw [h9.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨m10,s10,h10,old10,w9⟩ :=
      branchStep ha h9 (by decide) (by decide) (br 28 0 (42) .BNE) (by decide)
        (decode36 m9 h9.board) rfl rfl (if ¬(10*v < 2^64) then 78 else 40)
        (retireBne m9 s9 h9.agree h9.board 28 0 (42) (by decide) (h9.even ha (by decide) (by decide)))
        (by
          change (if decide (s9.reg 28 ≠ s9.reg 0) then
            {s9 with pc := s9.pc + (42#13).signExtend 64} else cpuAdvance s9 4) = _
          simp only [decide_eq_true_eq, flag9, goal9]
          split
          · rfl
          · exact congrArg (fun p => {s9 with pc := p}) (advanceAt (s := s9) h9.pc 4))
    by_cases prod : 10*v < 2^64
    case neg =>
      rw [ite_eq_right prod,ite_eq_right prod]
      rw [ite_eq_left prod] at h10
      exact w4 (w5 (w6 (w7 (w8 (w9 (fail ha h10))))))
    rw [ite_eq_left prod,ite_eq_left prod]
    rw [ite_eq_right (not_not_intro prod)] at h10
    have val10 : s10.reg 5 = addr v := by
      rw [old10 5,old9 5 (by decide),val8]
    have ten10 : s10.reg 6 = addr 10 := by
      rw [old10 6,old9 6 (by decide),ten8]
    obtain ⟨m11,s11,h11,new11,old11,w10⟩ :=
      scalarStep ha h10 (by decide) (by decide) (multiply 5 mulOp) (by decide) (decode40 m10 h10.board) rfl rfl
        5 (by decide) (addr (10*v)) (retireMultiply m10 s10 h10.agree h10.board 5 mulOp)
        (by
          change cpuPut (cpuAdvance s10 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed
            (s10.reg 5) (s10.reg 6) .Low) = _
          rw [val10,ten10,mul_ten _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mul_comm];exact prod),BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mul_comm,
            Nat.mod_eq_of_lt prod])
    have digit11 : s11.reg 7 = addr b - 48 := by
      rw [old11 7 (by decide),old10 7,old9 7 (by decide),old8 7,old7 7 (by decide),new6]
    have delta : addr b - 48 = addr (b-48) := by
      rw [← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      have : (48 : Addr).toNat = 48 := rfl
      omega
    obtain ⟨m12,s12,h12,new12,old12,w11⟩ :=
      scalarStep ha h11 (by decide) (by decide) (alu 28 5 7 .ADD) (by decide) (decode44 m11 h11.board) rfl rfl
        28 (by decide) (addr (10*v + (b-48))) (retireAdd m11 s11 h11.agree h11.board 28 5 7)
        (by
          change cpuPut (cpuAdvance s11 4) 28 (s11.reg 5 + s11.reg 7) = _
          rw [new11,digit11,delta,← BitVec.ofNat_add])
    have flag12 : (s12.reg 28).toNat < (s12.reg 5).toNat ↔ ¬(10*v + (b-48) < 2^64) := by
      rw [new12,old12 5 (by decide),new11,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt prod]
      omega
    have goal12 : s12.pc + (30#13).signExtend 64 = pcAt e 78 := by
      rw [h12.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨m13,s13,h13,old13,w12⟩ :=
      branchStep ha h12 (by decide) (by decide) (br 28 5 (30) .BLTU) (by decide)
        (decode48 m12 h12.board) rfl rfl (if ¬(10*v + (b-48) < 2^64) then 78 else 52)
        (retireBltu m12 s12 h12.agree h12.board 28 5 (30) (by
          apply access0_of_mod2
          change (s12.pc + (30#13).signExtend 64).toNat % 2 = 0
          rw [goal12,pcAt,pcNat (h12.code ha) (by decide)]
          have := (h12.code ha).aligned
          omega))
        (by
          change (if decide ((s12.reg 28).toNat < (s12.reg 5).toNat) then
            {s12 with pc := s12.pc + (30#13).signExtend 64} else cpuAdvance s12 4) = _
          simp only [decide_eq_true_eq, flag12, goal12]
          split
          · rfl
          · exact congrArg (fun p => {s12 with pc := p}) (advanceAt (s := s12) h12.pc 4))
    by_cases ok : 10*v + (b-48) < 2^64
    case neg =>
      rw [ite_eq_right ok,ite_eq_right ok]
      rw [ite_eq_left ok] at h13
      exact w4 (w5 (w6 (w7 (w8 (w9 (w10 (w11 (w12 (fail ha h13)))))))))
    rw [ite_eq_left ok,ite_eq_left ok]
    rw [ite_eq_right (not_not_intro ok)] at h13
    obtain ⟨m14,s14,h14,new14,old14,w13⟩ :=
      scalarStep ha h13 (by decide) (by decide) (addi 5 28 0) (by decide) (decode52 m13 h13.board) rfl rfl
        5 (by decide) (addr (10*v + (b-48))) (retireAddi m13 s13 h13.agree h13.board 5 28 0)
        (by
          change cpuPut (cpuAdvance s13 4) 5 (s13.reg 28 + 0#64) = _
          rw [old13,new12,BitVec.add_zero])
    have l14 : s14.reg 10 = addr (a.left + i) := by
      rw [old14 10 (by decide),old13 10,old12 10 (by decide),old11 10 (by decide),old10 10,old9 10 (by decide),old8 10,old7 10 (by decide),old6 10 (by decide),old5 10 (by decide),l]
    obtain ⟨m15,s15,h15,new15,old15,w14⟩ :=
      scalarStep ha h14 (by decide) (by decide) (addi 10 10 1) (by decide) (decode56 m14 h14.board) rfl rfl
        10 (by decide) (addr (a.left + (i+1))) (retireAddi m14 s14 h14.agree h14.board 10 10 1)
        (by
          change cpuPut (cpuAdvance s14 4) 10 (s14.reg 10 + 1) = _
          rw [l14,← Nat.add_assoc]
          unfold addr
          rw [BitVec.ofNat_add (a.left + i) 1]
          rfl)
    have c15 : s15.reg 11 = addr (n+1) := by
      rw [old15 11 (by decide),old14 11 (by decide),old13 11,old12 11 (by decide),old11 11 (by decide),old10 11,old9 11 (by decide),old8 11,old7 11 (by decide),old6 11 (by decide),old5 11 (by decide),c]
    obtain ⟨m16,s16,h16,new16,old16,w15⟩ :=
      scalarStep ha h15 (by decide) (by decide) (addi 11 11 (-1)) (by decide) (decode60 m15 h15.board) rfl rfl
        11 (by decide) (addr n) (retireAddi m15 s15 h15.agree h15.board 11 11 (-1))
        (by
          change cpuPut (cpuAdvance s15 4) 11 (s15.reg 11 + (-1)) = _
          have eq : addr (n+1) + (-1) = addr n := by unfold addr; rw [BitVec.ofNat_add]; bv_omega
          rw [c15,eq])
    have flag16 : s16.reg 11 ≠ s16.reg 0 ↔ n ≠ 0 := by
      rw [new16,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := countBound he;omega : n < 2^64)]
      rfl
    have goal16 : s16.pc + (BitVec.ofInt 13 (-48)).signExtend 64 = pcAt e 16 := by
      rw [h16.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨m17,s17,h17,old17,w16⟩ :=
      branchStep ha h16 (by decide) (by decide) (br 11 0 (-48) .BNE) (by decide)
        (decode64 m16 h16.board) rfl rfl (if n ≠ 0 then 16 else 68)
        (retireBne m16 s16 h16.agree h16.board 11 0 (-48) (by decide) (h16.even ha (by decide) (by decide)))
        (by
          change (if decide (s16.reg 11 ≠ s16.reg 0) then
            {s16 with pc := s16.pc + (BitVec.ofInt 13 (-48)).signExtend 64} else cpuAdvance s16 4) = _
          simp only [decide_eq_true_eq, flag16, goal16]
          split
          · rfl
          · exact congrArg (fun p => {s16 with pc := p}) (advanceAt (s := s16) h16.pc 4))
    have l17 : s17.reg 10 = addr (a.left + (i+1)) := by
      rw [old17 10,old16 10 (by decide),new15]
    have c17 : s17.reg 11 = addr n := by
      rw [old17 11,new16]
    have v17 : s17.reg 5 = addr (10*v + (b-48)) := by
      rw [old17 5,old16 5 (by decide),old15 5 (by decide),new14]
    have ten17 : s17.reg 6 = addr 10 := by
      rw [old17 6,old16 6 (by decide),old15 6 (by decide),old14 6 (by decide),old13 6,old12 6 (by decide),old11 6 (by decide),ten10]
    have pc : (if n ≠ 0 then 16 else 68 : Nat) = (if n = 0 then 68 else 16) := by by_cases hn : n = 0 <;> simp [hn]
    rw [pc] at h17
    have rest := ih (i+1) _ (by omega) ok m17 s17 h17 l17 c17 v17 ten17
    exact w4 (w5 (w6 (w7 (w8 (w9 (w10 (w11 (w12 (w13 (w14 (w15 (w16 (rest)))))))))))))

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
  have h0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have q : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have mem : s0.mem = m := funext h.memory

  have l : s0.reg 10 = addr a.left := h.argRegs 0 (by simp [argsList])
  obtain ⟨m1,s1,h1,new1,old1,w0⟩ := writeStep ha h0 (by decide) (by decide)
    (readAt 11 11 0) (by decide) (decode0 m0 h0.board) rfl 11 (by decide)
    (addr (u64At m (a.query+0))) [⟨false,addr (a.query+0),8⟩]
    (loadField ha ag0 bd0 11 a.query 8 q mem he.queryFit he.queryAligned
      ha.2.2.2.1 (fun _ hq => Or.inr hq) 11 0 (by decide) (by decide))
  rw [Nat.add_zero,he.countEq] at new1
  have flag1 : s1.reg 11 = s1.reg 0 ↔ a.count = 0 := by
    rw [new1,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countBound he)]
    rfl
  have goal1 : s1.pc + (74#13).signExtend 64 = pcAt e 78 := by
    rw [h1.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨m2,s2,h2,old2,w1⟩ :=
    branchStep ha h1 (by decide) (by decide) (br 11 0 (74) .BEQ) (by decide)
      (decode4 m1 h1.board) rfl rfl (if a.count = 0 then 78 else 8)
      (NodeStreamList.retireBeq m1 s1 h1.agree h1.board 11 0 (74) (by decide) (h1.even ha (by decide) (by decide)))
      (by
        change (if decide (s1.reg 11 = s1.reg 0) then
          {s1 with pc := s1.pc + (74#13).signExtend 64} else cpuAdvance s1 4) = _
        simp only [decide_eq_true_eq, flag1, goal1]
        split
        · rfl
        · exact congrArg (fun p => {s1 with pc := p}) (advanceAt (s := s1) h1.pc 4))

  rw [ref_eq,footprint]
  by_cases empty : a.count = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
    rw [ite_eq_left empty] at h2
    exact w0 (w1 (fail ha h2))
  rw [ite_eq_right empty, ite_eq_right empty]
  rw [ite_eq_right empty] at h2
  obtain ⟨m3,s3,h3,new3,old3,w2⟩ :=
    scalarStep ha h2 (by decide) (by decide) (addi 5 0 0) (by decide) (decode8 m2 h2.board) rfl rfl
      5 (by decide) (addr 0) (retireAddi m2 s2 h2.agree h2.board 5 0 0)
      (rfl)
  obtain ⟨m4,s4,h4,new4,old4,w3⟩ :=
    scalarStep ha h3 (by decide) (by decide) (addi 6 0 10) (by decide) (decode12 m3 h3.board) rfl rfl
      6 (by decide) (addr 10) (retireAddi m3 s3 h3.agree h3.board 6 0 10)
      (rfl)
  have l4 : s4.reg 10 = addr a.left := by
    rw [old4 10 (by decide),old3 10 (by decide),old2 10,old1 10 (by decide),l]
  have c4 : s4.reg 11 = addr a.count := by
    rw [old4 11 (by decide),old3 11 (by decide),old2 11,new1]
  have v4 : s4.reg 5 = addr 0 := by
    rw [old4 5 (by decide),new3]

  have init : Ready e (if a.count = 0 then 68 else 16) m4 s4 := by rw [ite_eq_right empty];exact h4
  have run := loop ha he a.count 0 0 (by omega) (by decide) m4 s4 init l4 c4 v4 new4
  exact w0 (w1 (w2 (w3 run)))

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

end Lantern.Proofs.RISCV64.AppDecimal
