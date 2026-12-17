import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_get_validator_from_deposit.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorFromDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro i dest
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [ptr,show addr (p+off) = addr p + addr off from BitVec.ofNat_add ..]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (read _ (addr_within_sub hf ok hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At s.mem (p + off)) := by
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr


private structure Ready (e : Env) (p : Bool) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Bool}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post m a (f.cpu.reg 10).toNat f.cpu.mem

def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩

private def Fragment (e : Env) (u : SailMachine) (s : CPU)
    (v : SailMachine) (t : CPU) (ev : Event) :=
  (∀ mf sf es, SailWalk e.canRead v t mf sf es → SailWalk e.canRead u s mf sf (ev :: es)) ∧
    SystemRegistersAgree u v

variable {e : Env} {u v : SailMachine} {s t : CPU} {k : Nat} {ev : Event}
  {m : Lantern.Reference.Memory} {a : Args}

private theorem Fragment.pre (frag : Fragment e u s v t ev) {log : List Event}
    (run : Runs e m a v t log) : Runs e m a u s (ev :: log) := by
  obtain ⟨f,walk,returned,sys,post⟩ := run
  exact ⟨f,frag.1 _ _ _ walk,returned,frag.2.trans sys,post⟩

private theorem Ready.unchanged (h : Ready e p k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ lengthOf p) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e (modern a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (modern a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17)
    (wide : isRVC (half (modern a) k) = false) (dec : Dec32 (modern a) u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (modern a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e (modern a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (modern a))
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half (modern a) k) = false) (dec : Dec32 (modern a) u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e (modern a) (k+4) v dest ∧ Write s.mem p val post := by
  intro post dest
  have aligned : (addr p).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
    exact hal
  have rt : Retired e.canRead u s 4 (publish src base off) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 src base off (ptr.symm ▸ ram) (ptr.symm ▸ aligned)
  have cpu : cpuStep s (publish src base off) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg src) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish src base off),none⟩ : Event) = writeLog e k p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within p 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed (modern a) e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (allow _ w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec rt rfl cpu obs (j := k+4)
    (advanceAt (s := s) (i := k) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 1800000
private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (wide : isRVC (half p k) = false) (dec : Dec32 p u k wideRet) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireWide u s h.agree h.board even
  have step := step32 h.agree h.board h.code k evenK lim h.pc wideRet wide dec rt
  let final : Final := ⟨v,cpuStep s wideRet⟩
  have obs : (⟨s.pc,s.reg 2,accesses s wideRet,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩


private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl



private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl


private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : Mutable a x 8) :
    RAMWindow (addr x) 8 := by
  unfold Mutable at h
  rw [show addr x = addr a.out + addr (x-a.out) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.2.2.2.offset (by omega)


private theorem dataRAM (ha : admitted e m a) {x : Nat} (h : Inside a x 8) :
    RAMWindow (addr x) 8 := by
  rcases h with h|h|h
  · rw [show addr x = addr a.key + addr (x-a.key) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
    exact ha.2.2.1.offset (by omega)
  · rw [show addr x = addr a.credentials + addr (x-a.credentials) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
    exact ha.2.2.2.1.offset (by omega)
  · rw [show addr x = addr a.amount + addr (x-a.amount) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
    exact ha.2.2.2.2.1.offset (by omega)

def tailLog (e : Env) (a : Args) : List Event :=
  writeLog e 136 (a.out+80) :: writeLog e 140 (a.out+88) :: quiet e 144 :: writeLog e 148 (a.out+96) :: writeLog e 152 (a.out+104) :: writeLog e 156 (a.out+112) :: writeLog e 160 (a.out+120) :: quiet e 164 :: quiet e 168 :: []

def copyLog (e : Env) (a : Args) :=
  readLog e 56 (source a 0) :: writeLog e 60 (a.out+0) :: readLog e 64 (source a 1) :: writeLog e 68 (a.out+8) :: readLog e 72 (source a 2) :: writeLog e 76 (a.out+16) :: readLog e 80 (source a 3) :: writeLog e 84 (a.out+24) :: readLog e 88 (source a 4) :: writeLog e 92 (a.out+32) :: readLog e 96 (source a 5) :: writeLog e 100 (a.out+40) :: readLog e 104 (source a 6) :: writeLog e 108 (a.out+48) :: readLog e 112 (source a 7) :: writeLog e 116 (a.out+56) :: readLog e 120 (source a 8) :: writeLog e 124 (a.out+64) :: readLog e 128 (source a 9) :: writeLog e 132 (a.out+72) :: tailLog e a

def applyLog (e : Env) (a : Args) := quiet e 52 :: copyLog e a

def minLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 44 :: if units m a < limit m a then applyLog e a else quiet e 48 :: applyLog e a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.amount) :: quiet e 4 :: quiet e 8 :: quiet e 12 :: readLog e 16 (a.credentials) :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: if tag m a = 2 then quiet e 36 :: quiet e 40 :: minLog e m a else minLog e m a

private theorem publishFields (ha : admitted e m a) (he : Entry m a)
    (s136 : CPU) (H136 : Ready e (modern a) 136 u s136) (p10 : Prefix m a 10 s136.mem)
    (out : s136.reg 13 = addr a.out) (bal : s136.reg 5 = addr (balance m a)) :
    Runs e m a u s136 (tailLog e a) := by
  have dst10 := outInside a (i := 10) (by decide)
  have out136 : s136.reg 13 = addr a.out := by exact out
  obtain ⟨u136,step136,H140,w136⟩ := write (s := s136) ha H136 (by decide) (by first | decide | (unfold lengthOf;decide))
    5 13 80 (a.out+80) (value m a 10)
    (by change s136.reg 13 + addr 80 = _;rw [out136,← BitVec.ofNat_add])
    (bal) (dst10.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst10) (value_lt ..) dst10.wr (by cases modern a <;> decide) (decode136 _ _ H136.board)
  let s140 := {cpuAdvance s136 4 with mem := store64Mem s136.mem (addr (a.out+80)) (addr (value m a 10))}
  have p11 : Prefix m a 11 s140.mem := p10.next he (by decide) w136
  have dst11 := outInside a (i := 11) (by decide)
  have out140 : s140.reg 13 = addr a.out := by exact out
  obtain ⟨u140,step140,H144,w140⟩ := write (s := s140) ha H140 (by decide) (by first | decide | (unfold lengthOf;decide))
    0 13 88 (a.out+88) (value m a 11)
    (by change s140.reg 13 + addr 88 = _;rw [out140,← BitVec.ofNat_add])
    (rfl) (dst11.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst11) (value_lt ..) dst11.wr (by cases modern a <;> decide) (decode140 _ _ H140.board)
  let s144 := {cpuAdvance s140 4 with mem := store64Mem s140.mem (addr (a.out+88)) (addr (value m a 11))}
  have p12 : Prefix m a 12 s144.mem := p11.next he (by decide) w140
  obtain ⟨u144,step144,H148⟩ := setReg (s := s144) H144 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 7 0 (-1))
    (by cases (modern a) <;> decide) (decode144 _ _ H144.board) (retireAddi _ _ H144.agree H144.board _ _ _) rfl
    7 (addr (2^64-1)) (by decide) (by change cpuPut _ 7 (0#64 + ((-1 : BitVec 12).signExtend 64)) = _;rw [show 0#64 + ((-1 : BitVec 12).signExtend 64) = addr (2^64-1) by decide])
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 7 (addr (2^64-1))
  have dst12 := outInside a (i := 12) (by decide)
  have out148 : s148.reg 13 = addr a.out := by simp (config := {decide := true}) only [s148, s144, s140, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u148,step148,H152,w148⟩ := write (s := s148) ha H148 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 96 (a.out+96) (value m a 12)
    (by change s148.reg 13 + addr 96 = _;rw [out148,← BitVec.ofNat_add])
    (rfl) (dst12.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst12) (value_lt ..) dst12.wr (by cases modern a <;> decide) (decode148 _ _ H148.board)
  let s152 := {cpuAdvance s148 4 with mem := store64Mem s148.mem (addr (a.out+96)) (addr (value m a 12))}
  have p13 : Prefix m a 13 s152.mem := p12.next he (by decide) w148
  have dst13 := outInside a (i := 13) (by decide)
  have out152 : s152.reg 13 = addr a.out := by simp (config := {decide := true}) only [s152, s148, s144, s140, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u152,step152,H156,w152⟩ := write (s := s152) ha H152 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 104 (a.out+104) (value m a 13)
    (by change s152.reg 13 + addr 104 = _;rw [out152,← BitVec.ofNat_add])
    (rfl) (dst13.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst13) (value_lt ..) dst13.wr (by cases modern a <;> decide) (decode152 _ _ H152.board)
  let s156 := {cpuAdvance s152 4 with mem := store64Mem s152.mem (addr (a.out+104)) (addr (value m a 13))}
  have p14 : Prefix m a 14 s156.mem := p13.next he (by decide) w152
  have dst14 := outInside a (i := 14) (by decide)
  have out156 : s156.reg 13 = addr a.out := by simp (config := {decide := true}) only [s156, s152, s148, s144, s140, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u156,step156,H160,w156⟩ := write (s := s156) ha H156 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 112 (a.out+112) (value m a 14)
    (by change s156.reg 13 + addr 112 = _;rw [out156,← BitVec.ofNat_add])
    (rfl) (dst14.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst14) (value_lt ..) dst14.wr (by cases modern a <;> decide) (decode156 _ _ H156.board)
  let s160 := {cpuAdvance s156 4 with mem := store64Mem s156.mem (addr (a.out+112)) (addr (value m a 14))}
  have p15 : Prefix m a 15 s160.mem := p14.next he (by decide) w156
  have dst15 := outInside a (i := 15) (by decide)
  have out160 : s160.reg 13 = addr a.out := by simp (config := {decide := true}) only [s160, s156, s152, s148, s144, s140, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u160,step160,H164,w160⟩ := write (s := s160) ha H160 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 120 (a.out+120) (value m a 15)
    (by change s160.reg 13 + addr 120 = _;rw [out160,← BitVec.ofNat_add])
    (rfl) (dst15.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst15) (value_lt ..) dst15.wr (by cases modern a <;> decide) (decode160 _ _ H160.board)
  let s164 := {cpuAdvance s160 4 with mem := store64Mem s160.mem (addr (a.out+120)) (addr (value m a 15))}
  have p16 : Prefix m a 16 s164.mem := p15.next he (by decide) w160
  obtain ⟨u164,step164,H168⟩ := setReg (s := s164) H164 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 10 0 0)
    (by cases (modern a) <;> decide) (decode164 _ _ H164.board) (retireAddi _ _ H164.agree H164.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  let s168 := cpuPut (cpuAdvance s164 4) 10 (0)
  have rest := closeWide ha H168 p16.finish
    (by decide) (by first | decide | (unfold lengthOf;decide)) (by cases modern a <;> decide) (decode168 _ _ H168.board)
  exact step136.pre (step140.pre (step144.pre (step148.pre (step152.pre (step156.pre (step160.pre (step164.pre (rest))))))))

private theorem copy6 (ha : admitted e m a) (he : Entry m a)
    (s104 : CPU) (H104 : Ready e (modern a) 104 u s104) (p6 : Prefix m a 6 s104.mem)
    (out : s104.reg 13 = addr a.out) (bal : s104.reg 5 = addr (balance m a))
    (cred : s104.reg 11 = addr a.credentials)
    : Runs e m a u s104 (readLog e 104 (source a 6) :: writeLog e 108 (a.out+48) :: readLog e 112 (source a 7) :: writeLog e 116 (a.out+56) :: readLog e 120 (source a 8) :: writeLog e 124 (a.out+64) :: readLog e 128 (source a 9) :: writeLog e 132 (a.out+72) :: tailLog e a) := by
  have cred104 : s104.reg 11 = addr a.credentials := by exact cred
  have src6 := srcInside a (i := 6) (by decide)
  obtain ⟨u104,step104,H108⟩ := read (s := s104) ha H104 (by decide) (by first | decide | (unfold lengthOf;decide))
    11 (source a 6) 8 0 (src6.fits he)
    (by change (a.credentials+0+0)%8 = 0;have := he.credAligned;omega) (dataRAM ha src6) src6.rd
    7 (by decide) 0 (by change s104.reg 11 + addr 0 = _;rw [cred104,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode104 _ _ H104.board)
  let s108 := cpuPut (cpuAdvance s104 4) 7 (addr (u64At s104.mem (source a 6)))
  have dst6 := outInside a (i := 6) (by decide)
  have out108 : s108.reg 13 = addr a.out := by simp (config := {decide := true}) only [s108, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u108,step108,H112,w108⟩ := write (s := s108) ha H108 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 48 (a.out+48) (value m a 6)
    (by change s108.reg 13 + addr 48 = _;rw [out108,← BitVec.ofNat_add])
    (by change addr (u64At s104.mem (source a 6)) = _;rw [p6.input he src6];rfl) (dst6.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst6) (value_lt ..) dst6.wr (by cases modern a <;> decide) (decode108 _ _ H108.board)
  let s112 := {cpuAdvance s108 4 with mem := store64Mem s108.mem (addr (a.out+48)) (addr (value m a 6))}
  have p7 : Prefix m a 7 s112.mem := p6.next he (by decide) w108
  have cred112 : s112.reg 11 = addr a.credentials := by simp (config := {decide := true}) only [s112, s108, putOther, putSelf, regPC, keep, cred104] <;> rfl
  have src7 := srcInside a (i := 7) (by decide)
  obtain ⟨u112,step112,H116⟩ := read (s := s112) ha H112 (by decide) (by first | decide | (unfold lengthOf;decide))
    11 (source a 7) 8 0 (src7.fits he)
    (by change (a.credentials+8+0)%8 = 0;have := he.credAligned;omega) (dataRAM ha src7) src7.rd
    7 (by decide) 8 (by change s112.reg 11 + addr 8 = _;rw [cred112,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode112 _ _ H112.board)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (addr (u64At s112.mem (source a 7)))
  have dst7 := outInside a (i := 7) (by decide)
  have out116 : s116.reg 13 = addr a.out := by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, keep, out108] <;> rfl
  obtain ⟨u116,step116,H120,w116⟩ := write (s := s116) ha H116 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 56 (a.out+56) (value m a 7)
    (by change s116.reg 13 + addr 56 = _;rw [out116,← BitVec.ofNat_add])
    (by change addr (u64At s112.mem (source a 7)) = _;rw [p7.input he src7];rfl) (dst7.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst7) (value_lt ..) dst7.wr (by cases modern a <;> decide) (decode116 _ _ H116.board)
  let s120 := {cpuAdvance s116 4 with mem := store64Mem s116.mem (addr (a.out+56)) (addr (value m a 7))}
  have p8 : Prefix m a 8 s120.mem := p7.next he (by decide) w116
  have cred120 : s120.reg 11 = addr a.credentials := by simp (config := {decide := true}) only [s120, s116, putOther, putSelf, regPC, keep, cred112] <;> rfl
  have src8 := srcInside a (i := 8) (by decide)
  obtain ⟨u120,step120,H124⟩ := read (s := s120) ha H120 (by decide) (by first | decide | (unfold lengthOf;decide))
    11 (source a 8) 8 0 (src8.fits he)
    (by change (a.credentials+16+0)%8 = 0;have := he.credAligned;omega) (dataRAM ha src8) src8.rd
    7 (by decide) 16 (by change s120.reg 11 + addr 16 = _;rw [cred120,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode120 _ _ H120.board)
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr (u64At s120.mem (source a 8)))
  have dst8 := outInside a (i := 8) (by decide)
  have out124 : s124.reg 13 = addr a.out := by simp (config := {decide := true}) only [s124, s120, putOther, putSelf, regPC, keep, out116] <;> rfl
  obtain ⟨u124,step124,H128,w124⟩ := write (s := s124) ha H124 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 64 (a.out+64) (value m a 8)
    (by change s124.reg 13 + addr 64 = _;rw [out124,← BitVec.ofNat_add])
    (by change addr (u64At s120.mem (source a 8)) = _;rw [p8.input he src8];rfl) (dst8.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst8) (value_lt ..) dst8.wr (by cases modern a <;> decide) (decode124 _ _ H124.board)
  let s128 := {cpuAdvance s124 4 with mem := store64Mem s124.mem (addr (a.out+64)) (addr (value m a 8))}
  have p9 : Prefix m a 9 s128.mem := p8.next he (by decide) w124
  have cred128 : s128.reg 11 = addr a.credentials := by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, keep, cred120] <;> rfl
  have src9 := srcInside a (i := 9) (by decide)
  obtain ⟨u128,step128,H132⟩ := read (s := s128) ha H128 (by decide) (by first | decide | (unfold lengthOf;decide))
    11 (source a 9) 8 0 (src9.fits he)
    (by change (a.credentials+24+0)%8 = 0;have := he.credAligned;omega) (dataRAM ha src9) src9.rd
    7 (by decide) 24 (by change s128.reg 11 + addr 24 = _;rw [cred128,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode128 _ _ H128.board)
  let s132 := cpuPut (cpuAdvance s128 4) 7 (addr (u64At s128.mem (source a 9)))
  have dst9 := outInside a (i := 9) (by decide)
  have out132 : s132.reg 13 = addr a.out := by simp (config := {decide := true}) only [s132, s128, putOther, putSelf, regPC, keep, out124] <;> rfl
  obtain ⟨u132,step132,H136,w132⟩ := write (s := s132) ha H132 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 72 (a.out+72) (value m a 9)
    (by change s132.reg 13 + addr 72 = _;rw [out132,← BitVec.ofNat_add])
    (by change addr (u64At s128.mem (source a 9)) = _;rw [p9.input he src9];rfl) (dst9.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst9) (value_lt ..) dst9.wr (by cases modern a <;> decide) (decode132 _ _ H132.board)
  let s136 := {cpuAdvance s132 4 with mem := store64Mem s132.mem (addr (a.out+72)) (addr (value m a 9))}
  have p10 : Prefix m a 10 s136.mem := p9.next he (by decide) w132
  have rest := publishFields ha he s136 H136 p10 (by simp (config := {decide := true}) only [s136, putOther, putSelf, regPC, keep, out132] <;> rfl) (by simp (config := {decide := true}) only [s136, s132, s128, s124, s120, s116, s112, s108, putOther, putSelf, regPC, keep, bal] <;> rfl)
  exact step104.pre (step108.pre (step112.pre (step116.pre (step120.pre (step124.pre (step128.pre (step132.pre (rest))))))))

private theorem copy0 (ha : admitted e m a) (he : Entry m a)
    (s56 : CPU) (H56 : Ready e (modern a) 56 u s56) (p0 : Prefix m a 0 s56.mem)
    (out : s56.reg 13 = addr a.out) (bal : s56.reg 5 = addr (balance m a))
    (cred : s56.reg 11 = addr a.credentials)
    (key : s56.reg 10 = addr a.key)
    : Runs e m a u s56 (readLog e 56 (source a 0) :: writeLog e 60 (a.out+0) :: readLog e 64 (source a 1) :: writeLog e 68 (a.out+8) :: readLog e 72 (source a 2) :: writeLog e 76 (a.out+16) :: readLog e 80 (source a 3) :: writeLog e 84 (a.out+24) :: readLog e 88 (source a 4) :: writeLog e 92 (a.out+32) :: readLog e 96 (source a 5) :: writeLog e 100 (a.out+40) :: readLog e 104 (source a 6) :: writeLog e 108 (a.out+48) :: readLog e 112 (source a 7) :: writeLog e 116 (a.out+56) :: readLog e 120 (source a 8) :: writeLog e 124 (a.out+64) :: readLog e 128 (source a 9) :: writeLog e 132 (a.out+72) :: tailLog e a) := by
  have key56 : s56.reg 10 = addr a.key := by exact key
  have src0 := srcInside a (i := 0) (by decide)
  obtain ⟨u56,step56,H60⟩ := read (s := s56) ha H56 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 0) 8 0 (src0.fits he)
    (by change (a.key+0+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src0) src0.rd
    7 (by decide) 0 (by change s56.reg 10 + addr 0 = _;rw [key56,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode56 _ _ H56.board)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (u64At s56.mem (source a 0)))
  have dst0 := outInside a (i := 0) (by decide)
  have out60 : s60.reg 13 = addr a.out := by simp (config := {decide := true}) only [s60, putOther, putSelf, regPC, keep, out] <;> rfl
  obtain ⟨u60,step60,H64,w60⟩ := write (s := s60) ha H60 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 0 (a.out+0) (value m a 0)
    (by change s60.reg 13 + addr 0 = _;rw [out60,← BitVec.ofNat_add])
    (by change addr (u64At s56.mem (source a 0)) = _;rw [p0.input he src0];rfl) (dst0.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst0) (value_lt ..) dst0.wr (by cases modern a <;> decide) (decode60 _ _ H60.board)
  let s64 := {cpuAdvance s60 4 with mem := store64Mem s60.mem (addr (a.out+0)) (addr (value m a 0))}
  have p1 : Prefix m a 1 s64.mem := p0.next he (by decide) w60
  have key64 : s64.reg 10 = addr a.key := by simp (config := {decide := true}) only [s64, s60, putOther, putSelf, regPC, keep, key56] <;> rfl
  have src1 := srcInside a (i := 1) (by decide)
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 1) 8 0 (src1.fits he)
    (by change (a.key+8+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src1) src1.rd
    7 (by decide) 8 (by change s64.reg 10 + addr 8 = _;rw [key64,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode64 _ _ H64.board)
  let s68 := cpuPut (cpuAdvance s64 4) 7 (addr (u64At s64.mem (source a 1)))
  have dst1 := outInside a (i := 1) (by decide)
  have out68 : s68.reg 13 = addr a.out := by simp (config := {decide := true}) only [s68, s64, putOther, putSelf, regPC, keep, out60] <;> rfl
  obtain ⟨u68,step68,H72,w68⟩ := write (s := s68) ha H68 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 8 (a.out+8) (value m a 1)
    (by change s68.reg 13 + addr 8 = _;rw [out68,← BitVec.ofNat_add])
    (by change addr (u64At s64.mem (source a 1)) = _;rw [p1.input he src1];rfl) (dst1.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst1) (value_lt ..) dst1.wr (by cases modern a <;> decide) (decode68 _ _ H68.board)
  let s72 := {cpuAdvance s68 4 with mem := store64Mem s68.mem (addr (a.out+8)) (addr (value m a 1))}
  have p2 : Prefix m a 2 s72.mem := p1.next he (by decide) w68
  have key72 : s72.reg 10 = addr a.key := by simp (config := {decide := true}) only [s72, s68, putOther, putSelf, regPC, keep, key64] <;> rfl
  have src2 := srcInside a (i := 2) (by decide)
  obtain ⟨u72,step72,H76⟩ := read (s := s72) ha H72 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 2) 8 0 (src2.fits he)
    (by change (a.key+16+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src2) src2.rd
    7 (by decide) 16 (by change s72.reg 10 + addr 16 = _;rw [key72,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode72 _ _ H72.board)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (addr (u64At s72.mem (source a 2)))
  have dst2 := outInside a (i := 2) (by decide)
  have out76 : s76.reg 13 = addr a.out := by simp (config := {decide := true}) only [s76, s72, putOther, putSelf, regPC, keep, out68] <;> rfl
  obtain ⟨u76,step76,H80,w76⟩ := write (s := s76) ha H76 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 16 (a.out+16) (value m a 2)
    (by change s76.reg 13 + addr 16 = _;rw [out76,← BitVec.ofNat_add])
    (by change addr (u64At s72.mem (source a 2)) = _;rw [p2.input he src2];rfl) (dst2.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst2) (value_lt ..) dst2.wr (by cases modern a <;> decide) (decode76 _ _ H76.board)
  let s80 := {cpuAdvance s76 4 with mem := store64Mem s76.mem (addr (a.out+16)) (addr (value m a 2))}
  have p3 : Prefix m a 3 s80.mem := p2.next he (by decide) w76
  have key80 : s80.reg 10 = addr a.key := by simp (config := {decide := true}) only [s80, s76, putOther, putSelf, regPC, keep, key72] <;> rfl
  have src3 := srcInside a (i := 3) (by decide)
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 3) 8 0 (src3.fits he)
    (by change (a.key+24+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src3) src3.rd
    7 (by decide) 24 (by change s80.reg 10 + addr 24 = _;rw [key80,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode80 _ _ H80.board)
  let s84 := cpuPut (cpuAdvance s80 4) 7 (addr (u64At s80.mem (source a 3)))
  have dst3 := outInside a (i := 3) (by decide)
  have out84 : s84.reg 13 = addr a.out := by simp (config := {decide := true}) only [s84, s80, putOther, putSelf, regPC, keep, out76] <;> rfl
  obtain ⟨u84,step84,H88,w84⟩ := write (s := s84) ha H84 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 24 (a.out+24) (value m a 3)
    (by change s84.reg 13 + addr 24 = _;rw [out84,← BitVec.ofNat_add])
    (by change addr (u64At s80.mem (source a 3)) = _;rw [p3.input he src3];rfl) (dst3.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst3) (value_lt ..) dst3.wr (by cases modern a <;> decide) (decode84 _ _ H84.board)
  let s88 := {cpuAdvance s84 4 with mem := store64Mem s84.mem (addr (a.out+24)) (addr (value m a 3))}
  have p4 : Prefix m a 4 s88.mem := p3.next he (by decide) w84
  have key88 : s88.reg 10 = addr a.key := by simp (config := {decide := true}) only [s88, s84, putOther, putSelf, regPC, keep, key80] <;> rfl
  have src4 := srcInside a (i := 4) (by decide)
  obtain ⟨u88,step88,H92⟩ := read (s := s88) ha H88 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 4) 8 0 (src4.fits he)
    (by change (a.key+32+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src4) src4.rd
    7 (by decide) 32 (by change s88.reg 10 + addr 32 = _;rw [key88,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode88 _ _ H88.board)
  let s92 := cpuPut (cpuAdvance s88 4) 7 (addr (u64At s88.mem (source a 4)))
  have dst4 := outInside a (i := 4) (by decide)
  have out92 : s92.reg 13 = addr a.out := by simp (config := {decide := true}) only [s92, s88, putOther, putSelf, regPC, keep, out84] <;> rfl
  obtain ⟨u92,step92,H96,w92⟩ := write (s := s92) ha H92 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 32 (a.out+32) (value m a 4)
    (by change s92.reg 13 + addr 32 = _;rw [out92,← BitVec.ofNat_add])
    (by change addr (u64At s88.mem (source a 4)) = _;rw [p4.input he src4];rfl) (dst4.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst4) (value_lt ..) dst4.wr (by cases modern a <;> decide) (decode92 _ _ H92.board)
  let s96 := {cpuAdvance s92 4 with mem := store64Mem s92.mem (addr (a.out+32)) (addr (value m a 4))}
  have p5 : Prefix m a 5 s96.mem := p4.next he (by decide) w92
  have key96 : s96.reg 10 = addr a.key := by simp (config := {decide := true}) only [s96, s92, putOther, putSelf, regPC, keep, key88] <;> rfl
  have src5 := srcInside a (i := 5) (by decide)
  obtain ⟨u96,step96,H100⟩ := read (s := s96) ha H96 (by decide) (by first | decide | (unfold lengthOf;decide))
    10 (source a 5) 8 0 (src5.fits he)
    (by change (a.key+40+0)%8 = 0;have := he.keyAligned;omega) (dataRAM ha src5) src5.rd
    7 (by decide) 40 (by change s96.reg 10 + addr 40 = _;rw [key96,← BitVec.ofNat_add];rfl)
    (by decide) (by cases modern a <;> decide) (decode96 _ _ H96.board)
  let s100 := cpuPut (cpuAdvance s96 4) 7 (addr (u64At s96.mem (source a 5)))
  have dst5 := outInside a (i := 5) (by decide)
  have out100 : s100.reg 13 = addr a.out := by simp (config := {decide := true}) only [s100, s96, putOther, putSelf, regPC, keep, out92] <;> rfl
  obtain ⟨u100,step100,H104,w100⟩ := write (s := s100) ha H100 (by decide) (by first | decide | (unfold lengthOf;decide))
    7 13 40 (a.out+40) (value m a 5)
    (by change s100.reg 13 + addr 40 = _;rw [out100,← BitVec.ofNat_add])
    (by change addr (u64At s96.mem (source a 5)) = _;rw [p5.input he src5];rfl) (dst5.fits he) (by have := he.outAligned;omega)
    (stateRAM ha dst5) (value_lt ..) dst5.wr (by cases modern a <;> decide) (decode100 _ _ H100.board)
  let s104 := {cpuAdvance s100 4 with mem := store64Mem s100.mem (addr (a.out+40)) (addr (value m a 5))}
  have p6 : Prefix m a 6 s104.mem := p5.next he (by decide) w100
  have rest := copy6 ha he s104 H104 p6 (by simp (config := {decide := true}) only [s104, putOther, putSelf, regPC, keep, out100] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, bal] <;> rfl) (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, s84, s80, s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, cred] <;> rfl)
  exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (rest))))))))))))

private theorem applyBalance (ha : admitted e m a) (he : Entry m a)
    (s52 : CPU) (H52 : Ready e (modern a) 52 u s52) (mem : s52.mem = m)
    (out : s52.reg 13 = addr a.out) (cred : s52.reg 11 = addr a.credentials) (key : s52.reg 10 = addr a.key)
    (inc : s52.reg 6 = addr 1000000000)
    (n : s52.reg 5 = addr (min (units m a) (limit m a))) :
    Runs e m a u s52 (applyLog e a) := by
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by first | decide | (unfold lengthOf;decide)) (mulInst)
    (by cases (modern a) <;> decide) (decode52 _ _ H52.board) (retireMul _ _ H52.agree H52.board ) rfl
    5 (addr (balance m a)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s52.reg 5) (s52.reg 6) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,n,inc,← BitVec.ofNat_mul];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 5 (addr (balance m a))
  have p : Prefix m a 0 s56.mem := by change Prefix m a 0 s52.mem;rw [mem];exact start m a
  have rest : Runs e m a u52 s56 (copyLog e a) := by
    apply copy0 ha he _ H56 p
    · simp (config := {decide := true}) only [s56, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s56, putOther, putSelf, regPC] <;> rfl
    · simp (config := {decide := true}) only [s56, putOther, putSelf, regPC, cred] <;> rfl
    · simp (config := {decide := true}) only [s56, putOther, putSelf, regPC, key] <;> rfl
  exact step52.pre rest

private theorem minimum (ha : admitted e m a) (he : Entry m a)
    (s44 : CPU) (H44 : Ready e (modern a) 44 u s44) (mem : s44.mem = m)
    (out : s44.reg 13 = addr a.out) (cred : s44.reg 11 = addr a.credentials) (key : s44.reg 10 = addr a.key)
    (inc : s44.reg 6 = addr 1000000000)
    (n : s44.reg 5 = addr (units m a)) (capReg : s44.reg 7 = addr (limit m a)) :
    Runs e m a u s44 (minLog e m a) := by
  unfold minLog
  have flag44 : (s44.reg 5).toNat < (s44.reg 7).toNat ↔ units m a < limit m a := by
    have h : amount m a < 2^64 := GetValidatorFromDeposit.u64At_lt ..
    have l : limit m a < 2^64 := by unfold limit cap;repeat' first | split | decide
    rw [n,capReg,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l,
      Nat.mod_eq_of_lt (by unfold units;omega)]
  have taken44 : s44.pc + (8#13).signExtend 64 = pcAt e 52 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 5 7 8 .BLTU) = {s44 with pc := pcAt e (if units m a < limit m a then 52 else 48)} := by
    change (if decide ((s44.reg 5).toNat < (s44.reg 7).toNat) then {s44 with pc := s44.pc + (8#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by first | decide | (unfold lengthOf;decide)) (br 5 7 8 .BLTU)
    (by cases (modern a) <;> decide) (decode44 _ _ H44.board)
    (retireBltu _ s44 H44.agree H44.board 5 7 8
      (by change Sail.BitVec.access (s44.pc + (8#13).signExtend 64) 0 = 0#1;rw [taken44];exact pc_access_even e.base 172 52 H44.code.aligned H44.code.window.noWrap (by decide) (by first | decide | (unfold lengthOf;decide)))) rfl _ cpu44 rfl
  generalize pcAt e (if units m a < limit m a then 52 else 48) = pc44 at step44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (modern a) (if units m a < limit m a then 52 else 48) u44 s48 at H48
  by_cases fit : units m a < limit m a
  · rw [ite_eq_left fit] at H48 ⊢
    have rest := applyBalance ha he s48 H48 mem out cred key inc (by rw [Nat.min_eq_left (Nat.le_of_lt fit)];exact n)
    exact step44.pre rest
  rw [ite_eq_right fit] at H48 ⊢
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 5 7 0)
    (by cases (modern a) <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    5 (addr (limit m a)) (by decide) (by change cpuPut _ 5 (s48.reg 7 + 0#64) = _;rw [BitVec.add_zero];exact congrArg (cpuPut _ 5) capReg)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (limit m a))
  have rest : Runs e m a u48 s52 (applyLog e a) := by
    apply applyBalance ha he _ H52 mem
    · simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC, cred] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC, key] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC, inc] <;> rfl
    · rw [Nat.min_eq_right (Nat.le_of_not_gt fit)];simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC] <;> rfl
  exact step44.pre (step48.pre rest)

private theorem chooseCap (ha : admitted e m a) (he : Entry m a)
    (s32 : CPU) (H32 : Ready e (modern a) 32 u s32) (mem : s32.mem = m)
    (out : s32.reg 13 = addr a.out) (cred : s32.reg 11 = addr a.credentials) (key : s32.reg 10 = addr a.key)
    (inc : s32.reg 6 = addr 1000000000)
    (n : s32.reg 5 = addr (units m a)) (tagReg : s32.reg 14 = addr (tag m a).toNat)
    (two : s32.reg 15 = 2) (standard : s32.reg 7 = addr 32) :
    Runs e m a u s32 (if tag m a = 2 then quiet e 32 :: quiet e 36 :: quiet e 40 :: minLog e m a
      else quiet e 32 :: minLog e m a) := by
  have flag32 : s32.reg 14 ≠ s32.reg 15 ↔ tag m a ≠ 2 := by
    rw [tagReg,two]
    apply not_congr
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (tag m a).toNat < 2^64 by omega)]
    change (tag m a).toNat = (2#8).toNat ↔ _
    exact BitVec.toNat_inj
  have taken32 : s32.pc + (12#13).signExtend 64 = pcAt e 44 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu32 : cpuStep s32 (br 14 15 12 .BNE) = {s32 with pc := pcAt e (if tag m a ≠ 2 then 44 else 36)} := by
    change (if decide (s32.reg 14 ≠ s32.reg 15) then {s32 with pc := s32.pc + (12#13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,flag32,taken32]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u32,step32,H36⟩ := branch (s := s32) H32 (by decide) (by first | decide | (unfold lengthOf;decide)) (br 14 15 12 .BNE)
    (by cases (modern a) <;> decide) (decode32 _ _ H32.board)
    (retireBne _ s32 H32.agree H32.board 14 15 12 (by decide) (H32.even (by decide) (by first | decide | (unfold lengthOf;decide)))) rfl _ cpu32 rfl
  generalize pcAt e (if tag m a ≠ 2 then 44 else 36) = pc32 at step32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e (modern a) (if tag m a ≠ 2 then 44 else 36) u32 s36 at H36
  by_cases eq : tag m a = 2
  case neg =>
    rw [ite_eq_right eq]
    rw [ite_eq_left eq] at H36
    have rest := minimum ha he s36 H36 mem out cred key inc n (by rw [limit,ite_eq_right eq];exact standard)
    exact step32.pre rest
  rw [ite_eq_left eq]
  rw [ite_eq_right (fun h => h eq)] at H36
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 7 0 1)
    (by cases (modern a) <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    7 (addr 1) (by decide) (rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 7 (addr 1)
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by first | decide | (unfold lengthOf;decide)) (lantern_store_size.shift 7 7 (shiftBits (modern a)) .SLLI)
    (by cases (modern a) <;> decide) (decode40 _ _ H40.board) (retireSll _ _ H40.agree H40.board _ _ _) rfl
    7 (addr (cap (modern a))) (by decide) (by
      have one : s40.reg 7 = addr 1 := by simp (config := {decide := true}) only [s40, putOther, putSelf, regPC] <;> rfl
      change cpuPut _ 7 (s40.reg 7 <<< (shiftBits (modern a)).toNat) = _
      rw [one];cases modern a <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 7 (addr (cap (modern a)))
  have rest : Runs e m a u40 s44 (minLog e m a) := by
    apply minimum ha he _ H44 mem
    · simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC, cred] <;> rfl
    · simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC, key] <;> rfl
    · simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC, inc] <;> rfl
    · simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC, n] <;> rfl
    · rw [limit,ite_eq_left eq];simp (config := {decide := true}) only [s44, s40, s36, putOther, putSelf, regPC] <;> rfl
  exact step32.pre (step36.pre (step40.pre (rest)))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (modern a) 0 u s0) (mem : s0.mem = m)
    (key : s0.reg 10 = addr a.key) (cred : s0.reg 11 = addr a.credentials)
    (amt : s0.reg 12 = addr a.amount) (out : s0.reg 13 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by
  have ai := amountInside a
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by first | decide | (unfold lengthOf;decide))
    12 a.amount 8 0 he.amountFit he.amountAligned (dataRAM ha ai) ai.rd 5 (by decide) 0
    (by change s0.reg 12 + 0#64 = _;rw [amt,BitVec.add_zero];rfl)
    (by decide) (by cases modern a <;> decide) (decode0 _ _ H0.board)
  rw [mem] at step0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (amount m a))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by first | decide | (unfold lengthOf;decide)) (high 6 1000000000)
    (by cases (modern a) <;> decide) (decode4 _ _ H4.board) (retireHigh 6 1000000000 _ _ H4.agree H4.board ) rfl
    6 ((upper 1000000000 +++ 0#12).signExtend 64) (by decide) (rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 6 ((upper 1000000000 +++ 0#12).signExtend 64)
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 6 6 (lower 1000000000))
    (by cases (modern a) <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    6 (addr 1000000000) (by decide) (by
      change cpuPut _ 6 (s8.reg 6 + (lower 1000000000).signExtend 64) = _
      rw [show s8.reg 6 = (upper 1000000000 +++ 0#12).signExtend 64 by simp (config := {decide := true}) only [s8, putOther, putSelf, regPC] <;> rfl]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr 1000000000)
  have divisor : s12.reg 6 = addr 1000000000 := by simp (config := {decide := true}) only [s12, putOther, putSelf, regPC] <;> rfl
  have nz : s12.reg 6 ≠ 0 := by rw [divisor];decide
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by first | decide | (unfold lengthOf;decide)) (divInst)
    (by cases (modern a) <;> decide) (decode12 _ _ H12.board) (retireDiv _ _ H12.agree H12.board nz) rfl
    5 (addr (units m a)) (by decide) (by
      change cpuPut _ 5 (addr ((s12.reg 5).toNat / (s12.reg 6).toNat)) = _
      have t : s12.reg 5 = addr (amount m a) := by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show amount m a < 2^64 from GetValidatorFromDeposit.u64At_lt ..)]
      rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (units m a))
  have ci := tagInside a
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by first | decide | (unfold lengthOf;decide))
    11 a.credentials 8 0 (ci.fits he) he.credAligned (dataRAM ha ci) ci.rd 14 (by decide) 0
    (by change s16.reg 11 + 0#64 = _;simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, cred, BitVec.add_zero] <;> rfl)
    (by decide) (by cases modern a <;> decide) (decode16 _ _ H16.board)
  have read : u64At s16.mem (a.credentials+0) = u64At m a.credentials := by
    change u64At s0.mem _ = _;rw [mem];rfl
  rw [read] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 14 (addr (u64At m a.credentials))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by first | decide | (unfold lengthOf;decide)) (maskInst)
    (by cases (modern a) <;> decide) (decode20 _ _ H20.board) (retireMask _ _ H20.agree H20.board ) rfl
    14 (addr (tag m a).toNat) (by decide) (by
      change cpuPut _ 14 (s20.reg 14 &&& 255#64) = _
      have c : s20.reg 14 = addr (u64At m a.credentials) := by simp (config := {decide := true}) only [s20, putOther, putSelf, regPC] <;> rfl
      have mask (x : Nat) : addr x &&& 255#64 = addr (x%256) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        change x % 2^64 &&& (2^8-1) = x % 256 % 2^64
        rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64),
          Nat.mod_eq_of_lt (by omega : x%256 < 2^64)]
      rw [c,mask,lowTag])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 14 (addr (tag m a).toNat)
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 15 0 2)
    (by cases (modern a) <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    15 (2) (by decide) (rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 15 (2)
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by first | decide | (unfold lengthOf;decide)) (addi 7 0 32)
    (by cases (modern a) <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    7 (addr 32) (by decide) (rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 7 (addr 32)
  have rest := chooseCap ha he s32 H32 mem
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, cred] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, key] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, divisor] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, divisor] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, divisor] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, divisor] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, divisor] <;> rfl)
  have tail : Runs e m a u28 s32 (quiet e 32 :: if tag m a = 2 then
      quiet e 36 :: quiet e 40 :: minLog e m a else minLog e m a) := by
    split <;> simp_all only [ite_true,ite_false]
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (tail))))))))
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
  have code : Placed (modern a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e (modern a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.key := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.credentials := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.amount := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  have run := startBody ha he s0 H0 mem arg0 arg1 arg2 arg3
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit
