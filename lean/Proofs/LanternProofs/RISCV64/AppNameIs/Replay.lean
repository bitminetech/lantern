import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.AppNameIs.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppNameIs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppNameIs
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
    (win : RAMWindow (s.reg 13) 8) (hal : (s.reg 13).toNat % 8 = 0) :
    lantern_store_size.Retired canRead m s 4 publish := by
  have hp : s.reg 13 + (0#12).signExtend 64 = s.reg 13 := BitVec.add_zero _
  exact NodeForkLimit.retire_store_8 m s h b 4 5 13 0 (hp.symm ▸ win) (hp.symm ▸ hal)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 12 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (mL : SailMachine) (sL : CPU) (init : Ready e 56 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 56) := by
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
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 12) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 56 (by decide) (by decide) pcL
    publish (by decide) (decode56 mL bdL) rt0
  have ptr : sL.reg 13 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 13 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len, memLast]
    <;> rfl
  change StateAgrees e.canRead _ (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 60 := advanceAt (s := sL) (i := 56) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 60 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode60 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 62 := advanceAt (s := s1) (i := 60) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 12) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 62 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode62 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = ⟨pcAt e 56,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 60 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 62 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 62] := by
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

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩

def failLog (e : Env) (a : Args) := quiet e 44 :: quiet e 48 :: finishLog e a 56

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 12 :: quiet e 52 :: finishLog e a 56
  | i, n+1 =>
    quiet e 12 :: byteLog e 16 (a.left+ i) :: byteLog e 20 (a.right+ i) :: quiet e 24 ::
      (if hit m a i then quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) n
       else failLog e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+8) :: readLog e 4 a.query :: quiet e 8 ::
    (if a.count = a.other then scan e m a 0 a.count else failLog e a)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 10 ∨ r = 11 ∨ r = 12)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem extend {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s t : CPU} {u u' : SailMachine} {i : instruction} {n : Nat} {events : List Event} {ev : Event}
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

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e 12 u s → s.reg 10 = addr (a.left+ i) → s.reg 12 = addr (a.right+ i) →
    s.reg 11 = addr n → Runs e m a u s (search m a i n) (scan e m a i n)

private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (m11 : SailMachine) (s11 : CPU) (h11 : Ready e 44 m11 s11) :
    Runs e m a m11 s11 0 (failLog e a) := by
  obtain ⟨m12,rt11,bd12,ag12,sys11⟩ :=
    retireAddi m11 s11 h11.agree h11.board 5 0 0
  have st11 := step32 h11.agree h11.board (h11.code ha) 44 (by decide) (by decide) h11.pc
    (addi 5 0 0) (by decide) (decode44 m11 h11.board) rt11
  have obs11 : (⟨s11.pc,s11.reg 2,accesses s11 (addi 5 0 0),none⟩ : Event) =
      quiet e 44 := by
    rw [h11.pc,h11.sp] <;> rfl
  let s12 := cpuPut (cpuAdvance s11 4) 5 (addr 0)
  have cpu11 : cpuStep s11 (addi 5 0 0) = s12 := rfl
  change StateAgrees e.canRead m12 (cpuStep s11 (addi 5 0 0)) at ag12
  rw [cpu11] at ag12
  have h12 : Ready e 48 m12 s12 := h11.update 5 _ (by decide) ag12 bd12
  have even12 : s12.pc.toNat % 2 = 0 := by
    rw [h12.pc,pcAt,pcNat (h12.code ha) (by decide)]
    have := (h12.code ha).aligned
    omega
  obtain ⟨m13,rt12,bd13,ag13,sys12⟩ :=
    NodeStreamList.retireBeq m12 s12 h12.agree h12.board 0 0 (8) (by decide) even12
  have st12 := step32 h12.agree h12.board (h12.code ha) 48 (by decide) (by decide) h12.pc
    (br 0 0 8 .BEQ) (by decide) (decode48 m12 h12.board) rt12
  have obs12 : (⟨s12.pc,s12.reg 2,accesses s12 (br 0 0 8 .BEQ),none⟩ : Event) =
      quiet e 48 := by
    rw [h12.pc,h12.sp] <;> rfl
  let s13 := {s12 with pc := pcAt e (if True then 56 else 52)}
  have cpu12 : cpuStep s12 (br 0 0 8 .BEQ) = s13 := by
    have target : s12.pc + (8#13).signExtend 64 = pcAt e 56 := by
      rw [h12.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s12.reg 0 = s12.reg 0) then
        {s12 with pc := s12.pc + (8#13).signExtend 64} else cpuAdvance s12 4) = _
    unfold s13
    simp only [decide_eq_true_eq,ite_true,target]
  change StateAgrees e.canRead m13 (cpuStep s12 (br 0 0 8 .BEQ)) at ag13
  rw [cpu12] at ag13
  have h13 : Ready e (if True then 56 else 52) m13 s13 :=
    ⟨rfl,h12.mem,h12.saved,ag13,bd13⟩
  have tail := found ha he m13 s13 h13 0 (by decide) (putSelf s11 4 5 _ (by decide))
  exact extend (e := e) st11 ag12 cpu11 rfl obs11 sys11
    (extend (e := e) st12 ag13 cpu12 rfl obs12 sys12
    (tail))

private theorem success {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (m13 : SailMachine) (s13 : CPU) (h13 : Ready e 52 m13 s13) :
    Runs e m a m13 s13 1 (quiet e 52 :: finishLog e a 56) := by
  obtain ⟨m14,rt13,bd14,ag14,sys13⟩ :=
    retireAddi m13 s13 h13.agree h13.board 5 0 1
  have st13 := step32 h13.agree h13.board (h13.code ha) 52 (by decide) (by decide) h13.pc
    (addi 5 0 1) (by decide) (decode52 m13 h13.board) rt13
  have obs13 : (⟨s13.pc,s13.reg 2,accesses s13 (addi 5 0 1),none⟩ : Event) =
      quiet e 52 := by
    rw [h13.pc,h13.sp] <;> rfl
  let s14 := cpuPut (cpuAdvance s13 4) 5 (addr 1)
  have cpu13 : cpuStep s13 (addi 5 0 1) = s14 := rfl
  change StateAgrees e.canRead m14 (cpuStep s13 (addi 5 0 1)) at ag14
  rw [cpu13] at ag14
  have h14 : Ready e 56 m14 s14 := h13.update 5 _ (by decide) ag14 bd14
  have tail := found ha he m14 s14 h14 1 (by decide) (putSelf s13 4 5 _ (by decide))
  exact extend (e := e) st13 ag14 cpu13 rfl obs13 sys13
    (tail)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)  (i n : Nat)
    (next : Chain e m a (i+1) n) (m7 : SailMachine) (s7 : CPU) (h7 : Ready e 28 m7 s7)
    (l : s7.reg 10 = addr (a.left + i)) (r : s7.reg 12 = addr (a.right + i))
    (c : s7.reg 11 = addr (n+1)) :
    Runs e m a m7 s7 (search m a (i+1) n)
      (quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) n) := by
  obtain ⟨m8,rt7,bd8,ag8,sys7⟩ :=
    retireAddi m7 s7 h7.agree h7.board 10 10 1
  have st7 := step32 h7.agree h7.board (h7.code ha) 28 (by decide) (by decide) h7.pc
    (addi 10 10 1) (by decide) (decode28 m7 h7.board) rt7
  have obs7 : (⟨s7.pc,s7.reg 2,accesses s7 (addi 10 10 1),none⟩ : Event) =
      quiet e 28 := by
    rw [h7.pc,h7.sp] <;> rfl
  let s8 := cpuPut (cpuAdvance s7 4) 10 (addr (a.left+(i+1)))
  have cpu7 : cpuStep s7 (addi 10 10 1) = s8 := by
    change cpuPut (cpuAdvance s7 4) 10 (s7.reg 10 + 1) = _
    unfold s8
    rw [l,← Nat.add_assoc,show addr (a.left+ i)+1 = addr (a.left+ i+1) from (BitVec.ofNat_add ..).symm]

  change StateAgrees e.canRead m8 (cpuStep s7 (addi 10 10 1)) at ag8
  rw [cpu7] at ag8
  have h8 : Ready e 32 m8 s8 := h7.update 10 _ (by decide) ag8 bd8
  have r8 : s8.reg 12 = addr (a.right + i) := (putOther s7 4 10 12 _ (by decide)).trans r
  obtain ⟨m9,rt8,bd9,ag9,sys8⟩ :=
    retireAddi m8 s8 h8.agree h8.board 12 12 1
  have st8 := step32 h8.agree h8.board (h8.code ha) 32 (by decide) (by decide) h8.pc
    (addi 12 12 1) (by decide) (decode32 m8 h8.board) rt8
  have obs8 : (⟨s8.pc,s8.reg 2,accesses s8 (addi 12 12 1),none⟩ : Event) =
      quiet e 32 := by
    rw [h8.pc,h8.sp] <;> rfl
  let s9 := cpuPut (cpuAdvance s8 4) 12 (addr (a.right+(i+1)))
  have cpu8 : cpuStep s8 (addi 12 12 1) = s9 := by
    change cpuPut (cpuAdvance s8 4) 12 (s8.reg 12 + 1) = _
    unfold s9
    rw [r8,← Nat.add_assoc,show addr (a.right+ i)+1 = addr (a.right+ i+1) from (BitVec.ofNat_add ..).symm]

  change StateAgrees e.canRead m9 (cpuStep s8 (addi 12 12 1)) at ag9
  rw [cpu8] at ag9
  have h9 : Ready e 36 m9 s9 := h8.update 12 _ (by decide) ag9 bd9
  have c9 : s9.reg 11 = addr (n+1) := (putOther s8 4 12 11 _ (by decide)).trans
    ((putOther s7 4 10 11 _ (by decide)).trans c)
  obtain ⟨m10,rt9,bd10,ag10,sys9⟩ :=
    retireAddi m9 s9 h9.agree h9.board 11 11 (-1)
  have st9 := step32 h9.agree h9.board (h9.code ha) 36 (by decide) (by decide) h9.pc
    (addi 11 11 (-1)) (by decide) (decode36 m9 h9.board) rt9
  have obs9 : (⟨s9.pc,s9.reg 2,accesses s9 (addi 11 11 (-1)),none⟩ : Event) =
      quiet e 36 := by
    rw [h9.pc,h9.sp] <;> rfl
  let s10 := cpuPut (cpuAdvance s9 4) 11 (addr n)
  have cpu9 : cpuStep s9 (addi 11 11 (-1)) = s10 := by
    change cpuPut (cpuAdvance s9 4) 11 (s9.reg 11 + (-1)) = _
    have eq : addr (n+1) + (-1) = addr n := by unfold addr; rw [BitVec.ofNat_add];bv_omega
    rw [c9,eq]

  change StateAgrees e.canRead m10 (cpuStep s9 (addi 11 11 (-1))) at ag10
  rw [cpu9] at ag10
  have h10 : Ready e 40 m10 s10 := h9.update 11 _ (by decide) ag10 bd10
  have even10 : s10.pc.toNat % 2 = 0 := by
    rw [h10.pc,pcAt,pcNat (h10.code ha) (by decide)]
    have := (h10.code ha).aligned
    omega
  obtain ⟨m11,rt10,bd11,ag11,sys10⟩ :=
    NodeStreamList.retireBeq m10 s10 h10.agree h10.board 0 0 (-28) (by decide) even10
  have st10 := step32 h10.agree h10.board (h10.code ha) 40 (by decide) (by decide) h10.pc
    (br 0 0 (-28) .BEQ) (by decide) (decode40 m10 h10.board) rt10
  have obs10 : (⟨s10.pc,s10.reg 2,accesses s10 (br 0 0 (-28) .BEQ),none⟩ : Event) =
      quiet e 40 := by
    rw [h10.pc,h10.sp] <;> rfl
  let s11 := {s10 with pc := pcAt e (if True then 12 else 44)}
  have cpu10 : cpuStep s10 (br 0 0 (-28) .BEQ) = s11 := by
    have target : s10.pc + (-28#13).signExtend 64 = pcAt e 12 := by
      rw [h10.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s10.reg 0 = s10.reg 0) then
        {s10 with pc := s10.pc + (-28#13).signExtend 64} else cpuAdvance s10 4) = _
    unfold s11
    simp only [decide_eq_true_eq,ite_true,target]
  change StateAgrees e.canRead m11 (cpuStep s10 (br 0 0 (-28) .BEQ)) at ag11
  rw [cpu10] at ag11
  have h11 : Ready e (if True then 12 else 44) m11 s11 :=
    ⟨rfl,h10.mem,h10.saved,ag11,bd11⟩
  have tail := next m11 s11 h11
    ((putOther s9 4 11 10 (addr n) (by decide)).trans ((putOther s8 4 12 10 (addr (a.right+(i+1))) (by decide)).trans
      (putSelf s7 4 10 _ (by decide))))
    ((putOther s9 4 11 12 (addr n) (by decide)).trans (putSelf s8 4 12 _ (by decide)))
    (putSelf s9 4 11 _ (by decide))
  exact extend (e := e) st7 ag8 cpu7 rfl obs7 sys7
    (extend (e := e) st8 ag9 cpu8 rfl obs8 sys8
    (extend (e := e) st9 ag10 cpu9 rfl obs9 sys9
    (extend (e := e) st10 ag11 cpu10 rfl obs10 sys10
    (tail))))

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p + i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem compare {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n+1 = a.count)
    (same : a.count = a.other) (next : Chain e m a (i+1) n) (m4 : SailMachine) (s4 : CPU) (h4 : Ready e 16 m4 s4)
    (l : s4.reg 10 = addr (a.left + i)) (r : s4.reg 12 = addr (a.right + i))
    (c : s4.reg 11 = addr (n+1)) :
    Runs e m a m4 s4 (search m a i (n+1))
      (byteLog e 16 (a.left + i) :: byteLog e 20 (a.right + i) :: quiet e 24 ::
      (if hit m a i then quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) n
       else failLog e a)) := by
  let s5 := cpuPut (cpuAdvance s4 4) 5 ((m (addr (a.left + i))).zeroExtend 64)
  obtain ⟨m5,rt4,bd5,ag5,sys4,cpu4,acc4⟩ :=
    loadByte h4 ha 5 10 (a.left + i) l (Or.inl (byteWithin he.leftFit (by omega)))
  change StateAgrees e.canRead m5 s5 at ag5
  change cpuStep s4 (octet 5 10) = s5 at cpu4
  change accesses s4 (octet 5 10) = _ at acc4
  have h5 : Ready e 20 m5 s5 := h4.update 5 _ (by decide) ag5 bd5
  have st4 := step32 h4.agree h4.board (h4.code ha) 16 (by decide) (by decide) h4.pc
    (octet 5 10) (by decide) (decode16 m4 h4.board) rt4
  have obs4 : (⟨s4.pc,s4.reg 2,accesses s4 (octet 5 10),none⟩ : Event) =
      byteLog e 16 (a.left + i) := by
    rw [h4.pc,h4.sp,acc4] <;> rfl
  have r5 : s5.reg 12 = addr (a.right + i) := (putOther s4 4 5 12 _ (by decide)).trans r
  let s6 := cpuPut (cpuAdvance s5 4) 6 ((m (addr (a.right + i))).zeroExtend 64)
  obtain ⟨m6,rt5,bd6,ag6,sys5,cpu5,acc5⟩ :=
    loadByte h5 ha 6 12 (a.right + i) r5 (Or.inr (Or.inr (byteWithin he.rightFit (by omega))))
  change StateAgrees e.canRead m6 s6 at ag6
  change cpuStep s5 (octet 6 12) = s6 at cpu5
  change accesses s5 (octet 6 12) = _ at acc5
  have h6 : Ready e 24 m6 s6 := h5.update 6 _ (by decide) ag6 bd6
  have st5 := step32 h5.agree h5.board (h5.code ha) 20 (by decide) (by decide) h5.pc
    (octet 6 12) (by decide) (decode20 m5 h5.board) rt5
  have obs5 : (⟨s5.pc,s5.reg 2,accesses s5 (octet 6 12),none⟩ : Event) =
      byteLog e 20 (a.right + i) := by
    rw [h5.pc,h5.sp,acc5] <;> rfl
  have v : s6.reg 5 = (m (addr (a.left + i))).zeroExtend 64 :=
    (putOther s5 4 6 5 ((m (addr (a.right + i))).zeroExtend 64) (by decide)).trans (putSelf s4 4 5 _ (by decide))
  have u : s6.reg 6 = (m (addr (a.right + i))).zeroExtend 64 := putSelf s5 4 6 _ (by decide)
  have flag6 : s6.reg 5 ≠ s6.reg 6 ↔ ¬ hit m a i := by
    rw [v,u];unfold hit;bv_omega
  have even6 : s6.pc.toNat % 2 = 0 := by
    rw [h6.pc,pcAt,pcNat (h6.code ha) (by decide)]
    have := (h6.code ha).aligned
    omega
  obtain ⟨m7,rt6,bd7,ag7,sys6⟩ :=
    retireBne m6 s6 h6.agree h6.board 5 6 (20) (by decide) even6
  have st6 := step32 h6.agree h6.board (h6.code ha) 24 (by decide) (by decide) h6.pc
    (br 5 6 20 .BNE) (by decide) (decode24 m6 h6.board) rt6
  have obs6 : (⟨s6.pc,s6.reg 2,accesses s6 (br 5 6 20 .BNE),none⟩ : Event) =
      quiet e 24 := by
    rw [h6.pc,h6.sp] <;> rfl
  let s7 := {s6 with pc := pcAt e (if ¬ hit m a i then 44 else 28)}
  have cpu6 : cpuStep s6 (br 5 6 20 .BNE) = s7 := by
    have target : s6.pc + (20#13).signExtend 64 = pcAt e 44 := by
      rw [h6.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s6.reg 5 ≠ s6.reg 6) then
        {s6 with pc := s6.pc + (20#13).signExtend 64} else cpuAdvance s6 4) = _
    unfold s7
    simp only [decide_eq_true_eq,flag6,target]
    split
    · rfl
    · have eq : (cpuAdvance s6 4).pc = pcAt e 28 := advanceAt (s := s6) h6.pc 4
      rw [← eq]; rfl
  change StateAgrees e.canRead m7 (cpuStep s6 (br 5 6 20 .BNE)) at ag7
  rw [cpu6] at ag7
  have h7 : Ready e (if ¬ hit m a i then 44 else 28) m7 s7 :=
    ⟨rfl,h6.mem,h6.saved,ag7,bd7⟩
  rw [search]
  by_cases ok : hit m a i
  · simp only [ok,not_true_eq_false,↓reduceIte] at h7 ⊢
    have tail := advance ha i n next m7 s7 h7
      ((putOther s5 4 6 10 ((m (addr (a.right + i))).zeroExtend 64) (by decide)).trans
        ((putOther s4 4 5 10 ((m (addr (a.left + i))).zeroExtend 64) (by decide)).trans l))
      ((putOther s5 4 6 12 ((m (addr (a.right + i))).zeroExtend 64) (by decide)).trans r5)
      ((putOther s5 4 6 11 ((m (addr (a.right + i))).zeroExtend 64) (by decide)).trans
        ((putOther s4 4 5 11 ((m (addr (a.left + i))).zeroExtend 64) (by decide)).trans c))
    exact extend (e := e) st4 ag5 cpu4 rfl obs4 sys4
      (extend (e := e) st5 ag6 cpu5 rfl obs5 sys5
      (extend (e := e) st6 ag7 cpu6 rfl obs6 sys6
      (tail)))
  · simp only [ok,not_false_eq_true,↓reduceIte] at h7 ⊢
    have tail := miss ha he m7 s7 h7
    exact extend (e := e) st4 ag5 cpu4 rfl obs4 sys4
      (extend (e := e) st5 ag6 cpu5 rfl obs5 sys5
      (extend (e := e) st6 ag7 cpu6 rfl obs6 sys6
      (tail)))

private theorem check {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n = a.count)
    (same : a.count = a.other) (next : ∀ k, n = k+1 → Chain e m a (i+1) k)
    (m3 : SailMachine) (s3 : CPU) (h3 : Ready e 12 m3 s3)
    (l : s3.reg 10 = addr (a.left + i)) (r : s3.reg 12 = addr (a.right + i))
    (c : s3.reg 11 = addr n) :
    Runs e m a m3 s3 (search m a i n) (scan e m a i n) := by
  have flag3 : s3.reg 11 = s3.reg 0 ↔ n = 0 := by
    rw [c,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := countBound he;omega : n < 2^64)]
    rfl
  have even3 : s3.pc.toNat % 2 = 0 := by
    rw [h3.pc,pcAt,pcNat (h3.code ha) (by decide)]
    have := (h3.code ha).aligned
    omega
  obtain ⟨m4,rt3,bd4,ag4,sys3⟩ :=
    NodeStreamList.retireBeq m3 s3 h3.agree h3.board 11 0 (40) (by decide) even3
  have st3 := step32 h3.agree h3.board (h3.code ha) 12 (by decide) (by decide) h3.pc
    (br 11 0 40 .BEQ) (by decide) (decode12 m3 h3.board) rt3
  have obs3 : (⟨s3.pc,s3.reg 2,accesses s3 (br 11 0 40 .BEQ),none⟩ : Event) =
      quiet e 12 := by
    rw [h3.pc,h3.sp] <;> rfl
  let s4 := {s3 with pc := pcAt e (if n = 0 then 52 else 16)}
  have cpu3 : cpuStep s3 (br 11 0 40 .BEQ) = s4 := by
    have target : s3.pc + (40#13).signExtend 64 = pcAt e 52 := by
      rw [h3.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s3.reg 11 = s3.reg 0) then
        {s3 with pc := s3.pc + (40#13).signExtend 64} else cpuAdvance s3 4) = _
    unfold s4
    simp only [decide_eq_true_eq,flag3,target]
    split
    · rfl
    · have eq : (cpuAdvance s3 4).pc = pcAt e 16 := advanceAt (s := s3) h3.pc 4
      rw [← eq]; rfl
  change StateAgrees e.canRead m4 (cpuStep s3 (br 11 0 40 .BEQ)) at ag4
  rw [cpu3] at ag4
  have h4 : Ready e (if n = 0 then 52 else 16) m4 s4 :=
    ⟨rfl,h3.mem,h3.saved,ag4,bd4⟩
  cases n with
  | zero =>
    rw [scan,search]
    have tail := success ha he m4 s4 h4
    exact extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail)
  | succ k =>
    rw [scan]
    have tail := compare ha he i k (by omega) same (next k rfl) m4 s4 h4 l r c
    exact extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail)

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (same : a.count = a.other)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check ha he i 0 total same (by intro k hk;omega)
  | succ k ih =>
    apply check ha he i (k+1) total same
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
  have h0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have q : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
  have mem : s0.mem = m := funext h.memory
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.query+8)))
  obtain ⟨m1,rt0,bd1,ag1,sys0,cpu0,acc0⟩ :=
    loadField ha h0.agree h0.board 11 a.query 16 q mem he.queryFit he.queryAligned
      ha.2.2.2.2.1 (fun _ hq => Or.inr (Or.inl hq)) 5 8 (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  change cpuStep s0 (readAt 5 11 8) = s1 at cpu0
  change accesses s0 (readAt 5 11 8) = _ at acc0
  have h1 : Ready e 4 m1 s1 := h0.update 5 _ (by decide) ag1 bd1
  have st0 := step32 h0.agree h0.board (h0.code ha) 0 (by decide) (by decide) h0.pc
    (readAt 5 11 8) (by decide) (decode0 m0 h0.board) rt0
  have obs0 : (⟨s0.pc,s0.reg 2,accesses s0 (readAt 5 11 8),none⟩ : Event) =
      readLog e 0 (a.query+8) := by
    rw [h0.pc,h0.sp,acc0] <;> rfl
  have q1 : s1.reg 11 = addr a.query := (putOther s0 4 5 11 _ (by decide)).trans q
  let s2 := cpuPut (cpuAdvance s1 4) 11 (addr (u64At m a.query))
  obtain ⟨m2,rt1,bd2,ag2,sys1,cpu1,acc1⟩ :=
    loadField ha h1.agree h1.board 11 a.query 16 q1 (h1.mem.trans mem) he.queryFit he.queryAligned
      ha.2.2.2.2.1 (fun _ hq => Or.inr (Or.inl hq)) 11 0 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 11 11 0) = s2 at cpu1
  change accesses s1 (readAt 11 11 0) = _ at acc1
  have h2 : Ready e 8 m2 s2 := h1.update 11 _ (by decide) ag2 bd2
  have st1 := step32 h1.agree h1.board (h1.code ha) 4 (by decide) (by decide) h1.pc
    (readAt 11 11 0) (by decide) (decode4 m1 h1.board) rt1
  have obs1 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 11 11 0),none⟩ : Event) =
      readLog e 4 a.query := by
    rw [h1.pc,h1.sp,acc1] <;> rfl
  have c : s2.reg 11 = addr a.count := by rw [← he.countEq];exact putSelf s1 4 11 _ (by decide)
  have o : s2.reg 5 = addr a.other := by
    rw [← he.otherEq]
    exact (putOther s1 4 11 5 (addr (u64At m a.query)) (by decide)).trans (putSelf s0 4 5 _ (by decide))
  have flag2 : s2.reg 11 ≠ s2.reg 5 ↔ a.count ≠ a.other := by
    rw [c,o,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound he),Nat.mod_eq_of_lt (otherBound he)]
  have even2 : s2.pc.toNat % 2 = 0 := by
    rw [h2.pc,pcAt,pcNat (h2.code ha) (by decide)]
    have := (h2.code ha).aligned
    omega
  obtain ⟨m3,rt2,bd3,ag3,sys2⟩ :=
    retireBne m2 s2 h2.agree h2.board 11 5 (36) (by decide) even2
  have st2 := step32 h2.agree h2.board (h2.code ha) 8 (by decide) (by decide) h2.pc
    (br 11 5 36 .BNE) (by decide) (decode8 m2 h2.board) rt2
  have obs2 : (⟨s2.pc,s2.reg 2,accesses s2 (br 11 5 36 .BNE),none⟩ : Event) =
      quiet e 8 := by
    rw [h2.pc,h2.sp] <;> rfl
  let s3 := {s2 with pc := pcAt e (if a.count ≠ a.other then 44 else 12)}
  have cpu2 : cpuStep s2 (br 11 5 36 .BNE) = s3 := by
    have target : s2.pc + (36#13).signExtend 64 = pcAt e 44 := by
      rw [h2.pc,pcAt,BitVec.add_assoc];rfl
    change (if decide (s2.reg 11 ≠ s2.reg 5) then
        {s2 with pc := s2.pc + (36#13).signExtend 64} else cpuAdvance s2 4) = _
    unfold s3
    simp only [decide_eq_true_eq,flag2,target]
    split
    · rfl
    · have eq : (cpuAdvance s2 4).pc = pcAt e 12 := advanceAt (s := s2) h2.pc 4
      rw [← eq]; rfl
  change StateAgrees e.canRead m3 (cpuStep s2 (br 11 5 36 .BNE)) at ag3
  rw [cpu2] at ag3
  have h3 : Ready e (if a.count ≠ a.other then 44 else 12) m3 s3 :=
    ⟨rfl,h2.mem,h2.saved,ag3,bd3⟩
  rw [ref_eq,footprint]
  by_cases same : a.count = a.other
  · rw [ite_eq_left same,ite_eq_left same]
    rw [ite_eq_right (fun ne => ne same)] at h3
    have tail := loop ha he same a.count 0 (Nat.zero_add _) m3 s3 h3
      ((putOther s1 4 11 10 (addr (u64At m a.query)) (by decide)).trans
        ((putOther s0 4 5 10 (addr (u64At m (a.query+8))) (by decide)).trans (h.argRegs 0 (by simp [argsList]))))
      ((putOther s1 4 11 12 (addr (u64At m a.query)) (by decide)).trans
        ((putOther s0 4 5 12 (addr (u64At m (a.query+8))) (by decide)).trans (h.argRegs 2 (by simp [argsList])))) c
    exact extend (e := e) st0 ag1 cpu0 rfl obs0 sys0
      (extend (e := e) st1 ag2 cpu1 rfl obs1 sys1
      (extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (tail)))
  · rw [ite_eq_right same,ite_eq_right same]
    rw [ite_eq_left same] at h3
    have tail := miss ha he m3 s3 h3
    exact extend (e := e) st0 ag1 cpu0 rfl obs0 sys0
      (extend (e := e) st1 ag2 cpu1 rfl obs1 sys1
      (extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (tail)))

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

end Lantern.Proofs.RISCV64.AppNameIs
