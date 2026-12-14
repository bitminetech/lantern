import LanternProofs.RISCV64.AppNameIs.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.DbWord.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.DbWord

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbWord
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def finishLog (e : Env) (a : Args) :=
  let i := 56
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
    Runs e m a mL sL n (finishLog e a) := by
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
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 56 (by decide) (by decide) pcL
    publish (by decide) (decode56 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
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
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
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

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by rw [h.mem,← ha.1.placed];exact ha.2.1.placed

private theorem Ready.update {e : Env} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.mem,?_,ag,bd⟩
  intro k x y z w
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w)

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
  obtain ⟨v,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h.agree h.board 4 (octet rd base) rd _ run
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

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩

def scan (e : Env) (a : Args) : Nat → List Event
  | 0 => quiet e 28 :: finishLog e a
  | i+1 => quiet e 28 :: quiet e 32 :: quiet e 36 :: byteLog e 40 (a.table + i) ::
    quiet e 44 :: quiet e 48 :: quiet e 52 :: scan e a i

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 4 a.query :: quiet e 8 :: quiet e 12 ::
    if a.count < 8 then scan e a a.bytes else
      quiet e 16 :: quiet e 20 ::
        if a.count < 2^63 then quiet e 24 :: scan e a a.bytes else finishLog e a

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i : Nat) (hi : i+1 ≤ a.bytes)
    (m8 : SailMachine) (s8 : CPU) (h8 : Ready e 32 m8 s8)
    (base : s8.reg 10 = addr a.table) (ix : s8.reg 6 = addr (i+1))
    (acc : s8.reg 5 = addr (suffix m a (i+1)))
    (ih : ∀ u s, Ready e 28 u s → s.reg 10 = addr a.table → s.reg 6 = addr i →
      s.reg 5 = addr (suffix m a i) → Runs e m a u s (ref m a) (scan e a i)) :
    Runs e m a m8 s8 (ref m a) (quiet e 32 :: quiet e 36 :: byteLog e 40 (a.table + i) ::
      quiet e 44 :: quiet e 48 :: quiet e 52 :: scan e a i) := by
  let s9 := cpuPut (cpuAdvance s8 4) 6 (addr i)
  obtain ⟨m9,rt8,bd9,ag9,sys8⟩ :=
    retireAddi m8 s8 h8.agree h8.board 6 6 (-1)
  have st8 := step32 h8.agree h8.board (h8.code ha) 32 (by decide) (by decide) h8.pc
    (addi 6 6 (-1)) (by decide) (decode32 m8 h8.board) rt8
  have obs8 : (⟨s8.pc,s8.reg 2,accesses s8 (addi 6 6 (-1)),none⟩ : Event) =
      quiet e 32 := by
    rw [h8.pc,h8.sp] <;> rfl
  have cpu8 : cpuStep s8 (addi 6 6 (-1)) = s9 := by
    change cpuPut (cpuAdvance s8 4) 6 (s8.reg 6 + (-1)) = _
    rw [ix,show addr (i+1) = addr i + 1 from BitVec.ofNat_add ..,BitVec.add_assoc]
    rw [show (1 : Addr) + (-1) = 0#64 by decide,BitVec.add_zero]
  change StateAgrees e.canRead m9 (cpuStep s8 (addi 6 6 (-1))) at ag9
  rw [cpu8] at ag9
  have h9 : Ready e 36 m9 s9 := h8.update 6 _ (by decide) ag9 bd9
  have base9 := (putOther s8 4 6 10 (addr i) (by decide)).trans base
  have ix9 : s9.reg 6 = addr i := putSelf s8 4 6 _ (by decide)
  let s10 := cpuPut (cpuAdvance s9 4) 7 (addr (a.table + i))
  obtain ⟨m10,rt9,bd10,ag10,sys9⟩ :=
    retireAdd m9 s9 h9.agree h9.board 7 10 6
  have st9 := step32 h9.agree h9.board (h9.code ha) 36 (by decide) (by decide) h9.pc
    (alu 7 10 6 .ADD) (by decide) (decode36 m9 h9.board) rt9
  have obs9 : (⟨s9.pc,s9.reg 2,accesses s9 (alu 7 10 6 .ADD),none⟩ : Event) =
      quiet e 36 := by
    rw [h9.pc,h9.sp] <;> rfl
  have cpu9 : cpuStep s9 (alu 7 10 6 .ADD) = s10 := by
    change cpuPut (cpuAdvance s9 4) 7 (s9.reg 10 + s9.reg 6) = _
    rw [show s9.reg 10 = _ from base9,ix9,← BitVec.ofNat_add]
  change StateAgrees e.canRead m10 (cpuStep s9 (alu 7 10 6 .ADD)) at ag10
  rw [cpu9] at ag10
  have h10 : Ready e 40 m10 s10 := h9.update 7 _ (by decide) ag10 bd10
  let s11 := cpuPut (cpuAdvance s10 4) 7 ((m (addr (a.table + i))).zeroExtend 64)
  obtain ⟨m11,rt10,bd11,ag11,sys10,cpu10,acc10⟩ :=
    loadByte h10 ha 7 7 (a.table + i) (putSelf s9 4 7 _ (by decide)) (Or.inl (byteWithin he.tableFit hi))
  change StateAgrees e.canRead m11 s11 at ag11
  change cpuStep s10 (octet 7 7) = s11 at cpu10
  change accesses s10 (octet 7 7) = _ at acc10
  have st10 := step32 h10.agree h10.board (h10.code ha) 40 (by decide) (by decide) h10.pc
    (octet 7 7) (by decide) (decode40 m10 h10.board) rt10
  have obs10 : (⟨s10.pc,s10.reg 2,accesses s10 (octet 7 7),none⟩ : Event) =
      byteLog e 40 (a.table + i) := by
    rw [h10.pc,h10.sp,acc10] <;> rfl
  have h11 : Ready e 44 m11 s11 := h10.update 7 _ (by decide) ag11 bd11
  let s12 := cpuPut (cpuAdvance s11 4) 5 (s11.reg 5 <<< 8)
  obtain ⟨m12,rt11,bd12,ag12,sys11⟩ :=
    retireSll m11 s11 h11.agree h11.board 5 5 8
  have st11 := step32 h11.agree h11.board (h11.code ha) 44 (by decide) (by decide) h11.pc
    (shift 5 5 8 .SLLI) (by decide) (decode44 m11 h11.board) rt11
  have obs11 : (⟨s11.pc,s11.reg 2,accesses s11 (shift 5 5 8 .SLLI),none⟩ : Event) =
      quiet e 44 := by
    rw [h11.pc,h11.sp] <;> rfl
  have cpu11 : cpuStep s11 (shift 5 5 8 .SLLI) = s12 := rfl
  change StateAgrees e.canRead m12 (cpuStep s11 (shift 5 5 8 .SLLI)) at ag12
  rw [cpu11] at ag12
  have h12 : Ready e 48 m12 s12 := h11.update 5 _ (by decide) ag12 bd12
  have val : s11.reg 5 = addr (suffix m a (i+1)) :=
    (putOther s10 4 7 5 _ (by decide)).trans ((putOther s9 4 7 5 _ (by decide)).trans
      ((putOther s8 4 6 5 _ (by decide)).trans acc))
  have byte : s12.reg 7 = (m (addr (a.table + i))).zeroExtend 64 :=
    (putOther s11 4 5 7 _ (by decide)).trans (putSelf s10 4 7 _ (by decide))
  let s13 := cpuPut (cpuAdvance s12 4) 5 (addr (suffix m a i))
  obtain ⟨m13,rt12,bd13,ag13,sys12⟩ :=
    retireAdd m12 s12 h12.agree h12.board 5 5 7
  have st12 := step32 h12.agree h12.board (h12.code ha) 48 (by decide) (by decide) h12.pc
    (alu 5 5 7 .ADD) (by decide) (decode48 m12 h12.board) rt12
  have obs12 : (⟨s12.pc,s12.reg 2,accesses s12 (alu 5 5 7 .ADD),none⟩ : Event) =
      quiet e 48 := by
    rw [h12.pc,h12.sp] <;> rfl
  have cpu12 : cpuStep s12 (alu 5 5 7 .ADD) = s13 := by
    change cpuPut (cpuAdvance s12 4) 5 (s12.reg 5 + s12.reg 7) = _
    rw [show s12.reg 5 = s11.reg 5 <<< 8 from putSelf s11 4 5 _ (by decide),val,byte,suffix_step hi]
  change StateAgrees e.canRead m13 (cpuStep s12 (alu 5 5 7 .ADD)) at ag13
  rw [cpu12] at ag13
  have h13 : Ready e 52 m13 s13 := h12.update 5 _ (by decide) ag13 bd13
  have target13 : s13.pc + ((-24) : BitVec 13).signExtend 64 = pcAt e 28 := by
    rw [h13.pc,pcAt,BitVec.add_assoc];rfl
  have even13 : s13.pc.toNat % 2 = 0 := by
    rw [h13.pc,pcAt,pcNat (h13.code ha) (by decide)]
    have := (h13.code ha).aligned
    omega
  obtain ⟨m14,rt13,bd14,ag14,sys13⟩ :=
    NodeStreamList.retireBeq m13 s13 h13.agree h13.board 0 0 (-24) (by decide) even13
  have st13 := step32 h13.agree h13.board (h13.code ha) 52 (by decide) (by decide) h13.pc
    (br 0 0 (-24) .BEQ) (by decide) (decode52 m13 h13.board) rt13
  have obs13 : (⟨s13.pc,s13.reg 2,accesses s13 (br 0 0 (-24) .BEQ),none⟩ : Event) =
      quiet e 52 := by
    rw [h13.pc,h13.sp] <;> rfl
  let s14 := {s13 with pc := pcAt e 28}
  have cpu13 : cpuStep s13 (br 0 0 (-24) .BEQ) = s14 := by
    change (if decide (s13.reg 0 = s13.reg 0) then
        {s13 with pc := s13.pc + ((-24) : BitVec 13).signExtend 64} else cpuAdvance s13 4) = _
    unfold s14
    simp only [decide_eq_true_eq,ite_true,target13]
  change StateAgrees e.canRead m14 (cpuStep s13 (br 0 0 (-24) .BEQ)) at ag14
  rw [cpu13] at ag14
  have h14 : Ready e 28 m14 s14 := ⟨rfl,h13.mem,h13.saved,ag14,bd14⟩
  have base14 : s14.reg 10 = addr a.table :=
    (putOther s12 4 5 10 (addr (suffix m a i)) (by decide)).trans ((putOther s11 4 5 10 (s11.reg 5 <<< 8) (by decide)).trans
      ((putOther s10 4 7 10 ((m (addr (a.table + i))).zeroExtend 64) (by decide)).trans ((putOther s9 4 7 10 (addr (a.table + i)) (by decide)).trans base9)))
  have k : s14.reg 6 = addr i :=
    (putOther s12 4 5 6 (addr (suffix m a i)) (by decide)).trans ((putOther s11 4 5 6 (s11.reg 5 <<< 8) (by decide)).trans
      ((putOther s10 4 7 6 ((m (addr (a.table + i))).zeroExtend 64) (by decide)).trans ((putOther s9 4 7 6 (addr (a.table + i)) (by decide)).trans ix9)))
  exact extend (e := e) st8 ag9 cpu8 rfl obs8 sys8
    (extend (e := e) st9 ag10 cpu9 rfl obs9 sys9
    (extend (e := e) st10 ag11 cpu10 rfl obs10 sys10
    (extend (e := e) st11 ag12 cpu11 rfl obs11 sys11
    (extend (e := e) st12 ag13 cpu12 rfl obs12 sys12
    (extend (e := e) st13 ag14 cpu13 rfl obs13 sys13
    (ih m14 s14 h14 base14 k (putSelf s12 4 5 _ (by decide))))))))

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i : Nat) (hi : i ≤ a.bytes)
    (m7 : SailMachine) (s7 : CPU) (h7 : Ready e 28 m7 s7)
    (base : s7.reg 10 = addr a.table) (ix : s7.reg 6 = addr i) (acc : s7.reg 5 = addr (suffix m a i)) :
    Runs e m a m7 s7 (ref m a) (scan e a i) := by
  suffices step : (∀ k, i = k+1 → ∀ u s, Ready e 28 u s → s.reg 10 = addr a.table → s.reg 6 = addr k →
      s.reg 5 = addr (suffix m a k) → Runs e m a u s (ref m a) (scan e a k)) →
      Runs e m a m7 s7 (ref m a) (scan e a i) by
    apply step
    intro k hk
    subst i
    exact loop ha he k (by omega)
  intro next
  have flag7 : s7.reg 6 = s7.reg 0 ↔ i = 0 := by
    rw [ix,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := bytes_le a;omega : i < 2^64)]
    rfl
  have target7 : s7.pc + (28 : BitVec 13).signExtend 64 = pcAt e 56 := by
    rw [h7.pc,pcAt,BitVec.add_assoc];rfl
  have even7 : s7.pc.toNat % 2 = 0 := by
    rw [h7.pc,pcAt,pcNat (h7.code ha) (by decide)]
    have := (h7.code ha).aligned
    omega
  obtain ⟨m8,rt7,bd8,ag8,sys7⟩ :=
    NodeStreamList.retireBeq m7 s7 h7.agree h7.board 6 0 28 (by decide) even7
  have st7 := step32 h7.agree h7.board (h7.code ha) 28 (by decide) (by decide) h7.pc
    (br 6 0 28 .BEQ) (by decide) (decode28 m7 h7.board) rt7
  have obs7 : (⟨s7.pc,s7.reg 2,accesses s7 (br 6 0 28 .BEQ),none⟩ : Event) =
      quiet e 28 := by
    rw [h7.pc,h7.sp] <;> rfl
  let s8 := {s7 with pc := pcAt e (if i = 0 then 56 else 32)}
  have cpu7 : cpuStep s7 (br 6 0 28 .BEQ) = s8 := by
    change (if decide (s7.reg 6 = s7.reg 0) then
        {s7 with pc := s7.pc + (28 : BitVec 13).signExtend 64} else cpuAdvance s7 4) = _
    unfold s8
    simp only [decide_eq_true_eq,flag7,target7]
    split
    · rfl
    · have eq : (cpuAdvance s7 4).pc = pcAt e 32 := advanceAt (s := s7) h7.pc 4
      rw [← eq];rfl
  change StateAgrees e.canRead m8 (cpuStep s7 (br 6 0 28 .BEQ)) at ag8
  rw [cpu7] at ag8
  have h8 : Ready e (if i = 0 then 56 else 32) m8 s8 := ⟨rfl,h7.mem,h7.saved,ag8,bd8⟩
  cases i with
  | zero =>
    rw [ite_eq_left rfl] at h8
    rw [suffix_start he] at acc
    exact extend (e := e) st7 ag8 cpu7 rfl obs7 sys7 (found ha he _ _ h8 _ (ref_bound he) acc)
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)] at h8
    exact extend (e := e) st7 ag8 cpu7 rfl obs7 sys7 (advance ha he i hi m8 s8 h8 base ix acc (next i rfl))
termination_by i

private theorem large {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (short : ¬a.count < 8)
    (m4 : SailMachine) (s4 : CPU) (h4 : Ready e 16 m4 s4)
    (base : s4.reg 10 = addr a.table) (ix : s4.reg 6 = addr a.count)
    (acc : s4.reg 5 = addr (suffix m a a.bytes)) :
    Runs e m a m4 s4 (ref m a) (quiet e 16 :: quiet e 20 ::
        if a.count < 2^63 then quiet e 24 :: scan e a a.bytes else finishLog e a) := by
  let s5 := cpuPut (cpuAdvance s4 4) 7 (s4.reg 6 >>> 63)
  obtain ⟨m5,rt4,bd5,ag5,sys4⟩ :=
    retireSrl m4 s4 h4.agree h4.board 7 6 63
  have st4 := step32 h4.agree h4.board (h4.code ha) 16 (by decide) (by decide) h4.pc
    (shift 7 6 63 .SRLI) (by decide) (decode16 m4 h4.board) rt4
  have obs4 : (⟨s4.pc,s4.reg 2,accesses s4 (shift 7 6 63 .SRLI),none⟩ : Event) =
      quiet e 16 := by
    rw [h4.pc,h4.sp] <;> rfl
  have cpu4 : cpuStep s4 (shift 7 6 63 .SRLI) = s5 := rfl
  change StateAgrees e.canRead m5 (cpuStep s4 (shift 7 6 63 .SRLI)) at ag5
  rw [cpu4] at ag5
  have h5 : Ready e 20 m5 s5 := h4.update 7 _ (by decide) ag5 bd5
  have top : s5.reg 7 = s5.reg 0 ↔ a.count < 2^63 := by
    rw [show s5.reg 7 = s4.reg 6 >>> 63 from putSelf s4 4 7 _ (by decide),ix]
    exact topBit (countBound he)
  have flag5 : s5.reg 7 ≠ s5.reg 0 ↔ ¬a.count < 2^63 := not_congr top
  have target5 : s5.pc + (36 : BitVec 13).signExtend 64 = pcAt e 56 := by
    rw [h5.pc,pcAt,BitVec.add_assoc];rfl
  have even5 : s5.pc.toNat % 2 = 0 := by
    rw [h5.pc,pcAt,pcNat (h5.code ha) (by decide)]
    have := (h5.code ha).aligned
    omega
  obtain ⟨m6,rt5,bd6,ag6,sys5⟩ :=
    retireBne m5 s5 h5.agree h5.board 7 0 36 (by decide) even5
  have st5 := step32 h5.agree h5.board (h5.code ha) 20 (by decide) (by decide) h5.pc
    (br 7 0 36 .BNE) (by decide) (decode20 m5 h5.board) rt5
  have obs5 : (⟨s5.pc,s5.reg 2,accesses s5 (br 7 0 36 .BNE),none⟩ : Event) =
      quiet e 20 := by
    rw [h5.pc,h5.sp] <;> rfl
  let s6 := {s5 with pc := pcAt e (if ¬a.count < 2^63 then 56 else 24)}
  have cpu5 : cpuStep s5 (br 7 0 36 .BNE) = s6 := by
    change (if decide (s5.reg 7 ≠ s5.reg 0) then
        {s5 with pc := s5.pc + (36 : BitVec 13).signExtend 64} else cpuAdvance s5 4) = _
    unfold s6
    simp only [decide_eq_true_eq,flag5,target5]
    split
    · rfl
    · have eq : (cpuAdvance s5 4).pc = pcAt e 24 := advanceAt (s := s5) h5.pc 4
      rw [← eq];rfl
  change StateAgrees e.canRead m6 (cpuStep s5 (br 7 0 36 .BNE)) at ag6
  rw [cpu5] at ag6
  have h6 : Ready e (if ¬a.count < 2^63 then 56 else 24) m6 s6 := ⟨rfl,h5.mem,h5.saved,ag6,bd6⟩
  have acc6 : s6.reg 5 = addr (suffix m a a.bytes) :=
    (putOther s4 4 7 5 (s4.reg 6 >>> 63) (by decide)).trans acc
  by_cases pos : a.count < 2^63
  · rw [ite_eq_right (fun h => h pos)] at h6
    rw [ite_eq_left pos]
    let s7 := cpuPut (cpuAdvance s6 4) 6 (addr 8)
    obtain ⟨m7,rt6,bd7,ag7,sys6⟩ :=
      retireAddi m6 s6 h6.agree h6.board 6 0 8
    have st6 := step32 h6.agree h6.board (h6.code ha) 24 (by decide) (by decide) h6.pc
      (addi 6 0 8) (by decide) (decode24 m6 h6.board) rt6
    have obs6 : (⟨s6.pc,s6.reg 2,accesses s6 (addi 6 0 8),none⟩ : Event) =
        quiet e 24 := by
      rw [h6.pc,h6.sp] <;> rfl
    have cpu6 : cpuStep s6 (addi 6 0 8) = s7 := rfl
    change StateAgrees e.canRead m7 (cpuStep s6 (addi 6 0 8)) at ag7
    rw [cpu6] at ag7
    have h7 : Ready e 28 m7 s7 := h6.update 6 _ (by decide) ag7 bd7
    have base7 : s7.reg 10 = addr a.table :=
      (putOther s6 4 6 10 (addr 8) (by decide)).trans
        ((putOther s4 4 7 10 (s4.reg 6 >>> 63) (by decide)).trans base)
    have ix7 : s7.reg 6 = addr a.bytes := by
      rw [full short pos];exact putSelf s6 4 6 _ (by decide)
    have tail := loop ha he _ (Nat.le_refl _) m7 s7 h7 base7 ix7
      ((putOther s6 4 6 5 (addr 8) (by decide)).trans acc6)
    exact extend (e := e) st4 ag5 cpu4 rfl obs4 sys4
      (extend (e := e) st5 ag6 cpu5 rfl obs5 sys5
      (extend (e := e) st6 ag7 cpu6 rfl obs6 sys6
      (tail)))
  · rw [ite_eq_left pos] at h6
    rw [ite_eq_right pos]
    rw [negative pos,suffix_start he] at acc6
    have tail := found ha he m6 s6 h6 _ (ref_bound he) acc6
    exact extend (e := e) st4 ag5 cpu4 rfl obs4 sys4
      (extend (e := e) st5 ag6 cpu5 rfl obs5 sys5
      (tail))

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
  have h0 : Ready e 0 m0 s0 := ⟨pc0,rfl,fun _ _ _ _ _ => rfl,ag0,bd0⟩
  let s1 := cpuPut (cpuAdvance s0 4) 5 (addr 0)
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ :=
    retireAddi m0 s0 h0.agree h0.board 5 0 0
  have st0 := step32 h0.agree h0.board (h0.code ha) 0 (by decide) (by decide) h0.pc
    (addi 5 0 0) (by decide) (decode0 m0 h0.board) rt0
  have obs0 : (⟨s0.pc,s0.reg 2,accesses s0 (addi 5 0 0),none⟩ : Event) =
      quiet e 0 := by
    rw [h0.pc,h0.sp] <;> rfl
  have cpu0 : cpuStep s0 (addi 5 0 0) = s1 := rfl
  change StateAgrees e.canRead m1 (cpuStep s0 (addi 5 0 0)) at ag1
  rw [cpu0] at ag1
  have h1 : Ready e 4 m1 s1 := h0.update 5 _ (by decide) ag1 bd1
  have q : s1.reg 11 = addr a.query :=
    (h1.saved 11 (by decide) (by decide) (by decide) (by decide)).trans (h.argRegs 1 (by simp [argsList]))
  let s2 := cpuPut (cpuAdvance s1 4) 6 (addr (u64At m a.query))
  obtain ⟨m2,rt1,bd2,ag2,sys1,cpu1,acc1⟩ :=
    loadField ha h1.agree h1.board 11 a.query 8 q (h1.mem.trans (funext ha.2.1.memory))
      he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 0 (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  change cpuStep s1 (readAt 6 11 0) = s2 at cpu1
  change accesses s1 (readAt 6 11 0) = _ at acc1
  have st1 := step32 h1.agree h1.board (h1.code ha) 4 (by decide) (by decide) h1.pc
    (readAt 6 11 0) (by decide) (decode4 m1 h1.board) rt1
  have obs1 : (⟨s1.pc,s1.reg 2,accesses s1 (readAt 6 11 0),none⟩ : Event) =
      readLog e 4 a.query := by
    rw [h1.pc,h1.sp,acc1] <;> rfl
  have h2 : Ready e 8 m2 s2 := h1.update 6 _ (by decide) ag2 bd2
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr 8)
  obtain ⟨m3,rt2,bd3,ag3,sys2⟩ :=
    retireAddi m2 s2 h2.agree h2.board 7 0 8
  have st2 := step32 h2.agree h2.board (h2.code ha) 8 (by decide) (by decide) h2.pc
    (addi 7 0 8) (by decide) (decode8 m2 h2.board) rt2
  have obs2 : (⟨s2.pc,s2.reg 2,accesses s2 (addi 7 0 8),none⟩ : Event) =
      quiet e 8 := by
    rw [h2.pc,h2.sp] <;> rfl
  have cpu2 : cpuStep s2 (addi 7 0 8) = s3 := rfl
  change StateAgrees e.canRead m3 (cpuStep s2 (addi 7 0 8)) at ag3
  rw [cpu2] at ag3
  have h3 : Ready e 12 m3 s3 := h2.update 7 _ (by decide) ag3 bd3
  have ix : s3.reg 6 = addr a.count :=
    (putOther s2 4 7 6 (addr 8) (by decide)).trans
      ((putSelf s1 4 6 (addr (u64At m a.query)) (by decide)).trans (congrArg addr he.countEq))
  have flag3 : (s3.reg 6).toNat < (s3.reg 7).toNat ↔ a.count < 8 := by
    rw [ix,show s3.reg 7 = addr 8 from putSelf s2 4 7 _ (by decide),
      show (addr a.count).toNat = a.count from Nat.mod_eq_of_lt (countBound he)]
    rfl
  have target3 : s3.pc + (16 : BitVec 13).signExtend 64 = pcAt e 28 := by
    rw [h3.pc,pcAt,BitVec.add_assoc];rfl
  have low3 : Sail.BitVec.access (s3.pc + (16 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [target3,pcAt,pcNat (h3.code ha) (by decide)]
    have := (h3.code ha).aligned
    omega
  obtain ⟨m4,rt3,bd4,ag4,sys3⟩ :=
    retireBltu m3 s3 h3.agree h3.board 6 7 16 low3
  have st3 := step32 h3.agree h3.board (h3.code ha) 12 (by decide) (by decide) h3.pc
    (br 6 7 16 .BLTU) (by decide) (decode12 m3 h3.board) rt3
  have obs3 : (⟨s3.pc,s3.reg 2,accesses s3 (br 6 7 16 .BLTU),none⟩ : Event) =
      quiet e 12 := by
    rw [h3.pc,h3.sp] <;> rfl
  let s4 := {s3 with pc := pcAt e (if a.count < 8 then 28 else 16)}
  have cpu3 : cpuStep s3 (br 6 7 16 .BLTU) = s4 := by
    change (if decide ((s3.reg 6).toNat < (s3.reg 7).toNat) then
        {s3 with pc := s3.pc + (16 : BitVec 13).signExtend 64} else cpuAdvance s3 4) = _
    unfold s4
    simp only [decide_eq_true_eq,flag3,target3]
    split
    · rfl
    · have eq : (cpuAdvance s3 4).pc = pcAt e 16 := advanceAt (s := s3) h3.pc 4
      rw [← eq];rfl
  change StateAgrees e.canRead m4 (cpuStep s3 (br 6 7 16 .BLTU)) at ag4
  rw [cpu3] at ag4
  have h4 : Ready e (if a.count < 8 then 28 else 16) m4 s4 := ⟨rfl,h3.mem,h3.saved,ag4,bd4⟩
  have base : s4.reg 10 = addr a.table :=
    (putOther s2 4 7 10 (addr 8) (by decide)).trans
      ((putOther s1 4 6 10 (addr (u64At m a.query)) (by decide)).trans
        ((putOther s0 4 5 10 (addr 0) (by decide)).trans (h.argRegs 0 (by simp [argsList]))))
  have acc : s4.reg 5 = addr (suffix m a a.bytes) := by
    rw [suffix_end]
    exact (putOther s2 4 7 5 (addr 8) (by decide)).trans
      ((putOther s1 4 6 5 (addr (u64At m a.query)) (by decide)).trans (putSelf s0 4 5 _ (by decide)))
  unfold footprint
  by_cases short : a.count < 8
  · rw [ite_eq_left short] at h4 ⊢
    have tail := loop ha he _ (Nat.le_refl _) m4 s4 h4 base (by rw [small short];exact ix) acc
    exact extend (e := e) st0 ag1 cpu0 rfl obs0 sys0
      (extend (e := e) st1 ag2 cpu1 rfl obs1 sys1
      (extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail))))
  · rw [ite_eq_right short] at h4 ⊢
    have tail := large ha he short m4 s4 h4 base ix acc
    exact extend (e := e) st0 ag1 cpu0 rfl obs0 sys0
      (extend (e := e) st1 ag2 cpu1 rfl obs1 sys1
      (extend (e := e) st2 ag3 cpu2 rfl obs2 sys2
      (extend (e := e) st3 ag4 cpu3 rfl obs3 sys3
      (tail))))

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

end Lantern.Proofs.RISCV64.DbWord
