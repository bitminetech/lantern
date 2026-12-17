import LanternProofs.ValidateMergeBlock
import LanternProofs.RISCV64.lantern_seen_size.Products
import LanternProofs.RISCV64.lantern_db_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_validate_merge_block.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_validate_merge_block

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ValidateMergeBlock
open Lantern.Proofs.ValidateMergeBlock
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 := by decide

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

private structure Ready (e : Env) (p : Shape) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post m a (f.cpu.reg 10).toNat f.cpu.mem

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2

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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11)

private theorem read (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (shape a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩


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

open lantern_seen_size (imm)

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]


private theorem finish (ha : admitted e m a) (h : Ready e p k u s) {status : Nat} (small : status < 2^64) (ok : Post m a status s.mem)
    (even : k%2 = 0) (lim : k+8 ≤ lengthOf p) (wide : isRVC (half p k) = false)
    (wide' : isRVC (half p (k+4)) = false) {imm : BitVec 12} (val : imm.signExtend 64 = addr status) (zero : Dec32 p u k (addi 10 0 imm))
    (ret : ∀ v, ScalarBoard v → Dec32 p v (k+4) wideRet) :
    Runs e m a u s [quiet e k,quiet e (k+4)] := by
  obtain ⟨v,t,hv⟩ := setReg h even (by omega) _ wide zero
    (retireAddi _ _ h.agree h.board _ _ _) rfl 10 (addr status) (by decide) (by change cpuPut _ 10 ((0 : Addr) + imm.signExtend 64) = _;rw [val];exact congrArg (cpuPut (cpuAdvance s 4) 10) (BitVec.zero_add _))
    (ev := quiet e k) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact t.pre (closeWide ha hv (by rw [putSelf _ _ _ _ (by decide)];rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact ok)
    (by omega) lim wide' (ret v hv.board))
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem window (ha : admitted e m a) (_he : Entry m a) {p val : Nat}
    (c : Cell m a p val) : RAMWindow (addr p) 8 := by
  have hf := c.fit
  unfold Fits at hf
  have r := ha.1.readableRAM _ (ha.2.1.readPerm _ (c.permit 7 (by decide)))
  have l := ha.1.readableRAM _ (ha.2.1.readPerm _ (c.permit 0 (by decide)))
  unfold RAMWindow at r l ⊢
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at r l
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def pathBad (e : Env) :=
  quiet e 272 :: quiet e 276 ::
    []

def pathOk (e : Env) :=
  quiet e 344 :: quiet e 348 ::
    []

def pathOverride3 (e : Env) (a : Args) :=
  readLog e 332 ((payload a)+32) :: readLog e 336 (a.config+1008) :: quiet e 340 ::
    (if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e)

def pathOverride2 (e : Env) (a : Args) :=
  readLog e 320 ((payload a)+24) :: readLog e 324 (a.config+1000) :: quiet e 328 ::
    (if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a)

def pathOverride1 (e : Env) (a : Args) :=
  readLog e 308 ((payload a)+16) :: readLog e 312 (a.config+992) :: quiet e 316 ::
    (if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a)

def pathOverride0 (e : Env) (a : Args) :=
  readLog e 296 ((payload a)+8) :: readLog e 300 (a.config+984) :: quiet e 304 ::
    (if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a)

def pathActivation (e : Env) (a : Args) :=
  readLog e 280 (a.block+8) :: quiet e 284 :: readLog e 288 (a.config+1016) :: quiet e 292 ::
    (if epoch a < a.activation then pathBad e else pathOverride0 e a)

def pathPrior0 (e : Env) (a : Args) :=
  readLog e 260 (a.parent+64) :: readLog e 264 (a.config+952) :: quiet e 268 ::
    (if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e)

def pathPrior1 (e : Env) (a : Args) :=
  readLog e 244 (a.parent+72) :: readLog e 248 (a.config+960) :: quiet e 252 ::
    (if a.earlier.w1 < a.threshold.w1 then pathOk e else quiet e 256 :: (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a))

def pathPrior2 (e : Env) (a : Args) :=
  readLog e 228 (a.parent+80) :: readLog e 232 (a.config+968) :: quiet e 236 ::
    (if a.earlier.w2 < a.threshold.w2 then pathOk e else quiet e 240 :: (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a))

def pathPrior3 (e : Env) (a : Args) :=
  readLog e 212 (a.parent+88) :: readLog e 216 (a.config+976) :: quiet e 220 ::
    (if a.earlier.w3 < a.threshold.w3 then pathOk e else quiet e 224 :: (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a))

def pathReached0 (e : Env) (a : Args) :=
  readLog e 200 (a.terminal+64) :: readLog e 204 (a.config+952) :: quiet e 208 ::
    (if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a)

def pathReached1 (e : Env) (a : Args) :=
  readLog e 184 (a.terminal+72) :: readLog e 188 (a.config+960) :: quiet e 192 ::
    (if a.total.w1 < a.threshold.w1 then pathBad e else quiet e 196 :: (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a))

def pathReached2 (e : Env) (a : Args) :=
  readLog e 168 (a.terminal+80) :: readLog e 172 (a.config+968) :: quiet e 176 ::
    (if a.total.w2 < a.threshold.w2 then pathBad e else quiet e 180 :: (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a))

def pathReached3 (e : Env) (a : Args) :=
  readLog e 152 (a.terminal+88) :: readLog e 156 (a.config+976) :: quiet e 160 ::
    (if a.total.w3 < a.threshold.w3 then pathBad e else quiet e 164 :: (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a))

def pathSecond3 (e : Env) (a : Args) :=
  readLog e 140 (a.terminal+56) :: readLog e 144 (a.parent+24) :: quiet e 148 ::
    (if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a)

def pathSecond2 (e : Env) (a : Args) :=
  readLog e 128 (a.terminal+48) :: readLog e 132 (a.parent+16) :: quiet e 136 ::
    (if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a)

def pathSecond1 (e : Env) (a : Args) :=
  readLog e 116 (a.terminal+40) :: readLog e 120 (a.parent+8) :: quiet e 124 ::
    (if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a)

def pathSecond0 (e : Env) (a : Args) :=
  readLog e 104 (a.terminal+32) :: readLog e 108 a.parent :: quiet e 112 ::
    (if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a)

def pathFirst3 (e : Env) (a : Args) :=
  readLog e 92 ((payload a)+32) :: readLog e 96 (a.terminal+24) :: quiet e 100 ::
    (if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a)

def pathFirst2 (e : Env) (a : Args) :=
  readLog e 80 ((payload a)+24) :: readLog e 84 (a.terminal+16) :: quiet e 88 ::
    (if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a)

def pathFirst1 (e : Env) (a : Args) :=
  readLog e 68 ((payload a)+16) :: readLog e 72 (a.terminal+8) :: quiet e 76 ::
    (if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a)

def pathFirst0 (e : Env) (a : Args) :=
  readLog e 56 ((payload a)+8) :: readLog e 60 a.terminal :: quiet e 64 ::
    (if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a)

def pathParentPresent (e : Env) (a : Args) :=
  quiet e 52 ::
    (if a.parent = 0 then pathBad e else pathFirst0 e a)

def pathBlockPresent (e : Env) (a : Args) :=
  quiet e 48 ::
    (if a.terminal = 0 then pathBad e else pathParentPresent e a)

def pathHash3 (e : Env) (a : Args) :=
  readLog e 40 (a.config+1008) :: quiet e 44 ::
    (if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a)

def pathHash2 (e : Env) (a : Args) :=
  readLog e 32 (a.config+1000) :: quiet e 36 ::
    (if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a)

def pathHash1 (e : Env) (a : Args) :=
  readLog e 24 (a.config+992) :: quiet e 28 ::
    (if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a)

def pathHash0 (e : Env) (a : Args) :=
  readLog e 16 (a.config+984) :: quiet e 20 ::
    (if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a)

def pathStart (e : Env) (a : Args) :=
  readLog e 0 (a.block+88) :: quiet e 4 :: readLog e 8 (body a + payloadField a.preset) :: quiet e 12 ::
    pathHash0 e a

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) := pathStart e a

private theorem stageOverride3 (ha : admitted e m a) (he : Entry m a)
    (s332 : CPU) (H332 : Ready e (shape a) 332 u s332) (mem : s332.mem = m)
    (_v0 : s332.reg 10 = addr a.block)
    (_v1 : s332.reg 11 = addr a.terminal)
    (_v2 : s332.reg 12 = addr a.parent)
    (v3 : s332.reg 13 = addr a.config)
    (v4 : s332.reg 5 = addr (payload a))
    (ok : Post m a (resultOverride3 a) m)
    : Runs e m a u s332 (pathOverride3 e a) := by
  unfold pathOverride3 resultOverride3 at *
  have c332 := (readPayloadHash3 he)
  obtain ⟨u336,f332,H336⟩ := read ha (s := s332) H332 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+32) 8 0 c332.fit c332.aligned (window ha he c332)
    c332.allow 6 (by decide) 32
    (by change s332.reg 5 + addr 32 = _;rw [(show s332.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode332 _ _ H332.board)
  have val332 : u64At s332.mem (((payload a)+32)+0) = a.payloadHash.w3 := by
    rw [show s332.mem = m from mem];exact c332.value
  rw [val332] at f332 H336
  let s336 := cpuPut (cpuAdvance s332 4) 6 (addr a.payloadHash.w3)
  have c336 := (readOverrideHash3 he)
  obtain ⟨u340,f336,H340⟩ := read ha (s := s336) H336 (by decide) (by unfold lengthOf;decide)
    13 (a.config+1008) 8 0 c336.fit c336.aligned (window ha he c336)
    c336.allow 7 (by decide) 1008
    (by change s336.reg 13 + addr 1008 = _;rw [(show s336.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode336 _ _ H336.board)
  have val336 : u64At s336.mem ((a.config+1008)+0) = a.overrideHash.w3 := by
    rw [show s336.mem = m from mem];exact c336.value
  rw [val336] at f336 H340
  let s340 := cpuPut (cpuAdvance s336 4) 7 (addr a.overrideHash.w3)
  have taken340 : s340.pc + (8124 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s340.pc = pcAt e 340 from H340.pc,pcAt,BitVec.add_assoc];rfl
  have cpu340 : cpuStep s340 (br 6 7 8124 .BNE) = {s340 with pc := pcAt e (if a.payloadHash.w3 ≠ a.overrideHash.w3 then 272 else 344)} := by
    have eq : (s340.reg 6 ≠ s340.reg 7) ↔ a.payloadHash.w3 ≠ a.overrideHash.w3 := by
      rw [(show s340.reg 6 = addr a.payloadHash.w3 from rfl),(show s340.reg 7 = addr a.overrideHash.w3 from rfl),ne_eq,natEq _ _ (readPayloadHash3 he).bound (readOverrideHash3 he).bound]
    change (if decide (s340.reg 6 ≠ s340.reg 7) then {s340 with pc := s340.pc + (8124 : BitVec 13).signExtend 64} else cpuAdvance s340 4) = _
    simp only [decide_eq_true_eq,eq,taken340]
    split
    · rfl
    · exact congrArg (fun p => {s340 with pc := p}) (advanceAt (s := s340) H340.pc 4)
  obtain ⟨u344,f340,H344⟩ := branch (s := s340) H340 (by decide) (by unfold lengthOf;decide) (br 6 7 8124 .BNE)
    (by cases shape a <;> decide) (decode340 _ _ H340.board)
    (retireBne _ s340 H340.agree H340.board 6 7 8124 (by decide) (H340.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu340 rfl
  generalize pcAt e (if a.payloadHash.w3 ≠ a.overrideHash.w3 then 272 else 344) = pc340 at f340 H344
  let s344 := {s340 with pc := pc340}
  change Ready e (shape a) (if a.payloadHash.w3 ≠ a.overrideHash.w3 then 272 else 344) u344 s344 at H344
  refine f332.pre (f336.pre (f340.pre (?_)))
  by_cases no340 : a.payloadHash.w3 ≠ a.overrideHash.w3
  · rw [ite_eq_left no340] at H344 ok ⊢
    exact finish ha H344 (by decide : 47 < 2^64)
      (show Post m a 47 s332.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H344.board) (decode276 _)
  rw [ite_eq_right no340] at H344 ok ⊢
  exact finish ha H344 (by decide : 0 < 2^64)
      (show Post m a 0 s332.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
      (decode344 _ _ H344.board) (decode348 _)

private theorem stageOverride2 (ha : admitted e m a) (he : Entry m a)
    (s320 : CPU) (H320 : Ready e (shape a) 320 u s320) (mem : s320.mem = m)
    (v0 : s320.reg 10 = addr a.block)
    (v1 : s320.reg 11 = addr a.terminal)
    (v2 : s320.reg 12 = addr a.parent)
    (v3 : s320.reg 13 = addr a.config)
    (v4 : s320.reg 5 = addr (payload a))
    (ok : Post m a (resultOverride2 a) m)
    : Runs e m a u s320 (pathOverride2 e a) := by
  unfold pathOverride2 resultOverride2 at *
  have c320 := (readPayloadHash2 he)
  obtain ⟨u324,f320,H324⟩ := read ha (s := s320) H320 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+24) 8 0 c320.fit c320.aligned (window ha he c320)
    c320.allow 6 (by decide) 24
    (by change s320.reg 5 + addr 24 = _;rw [(show s320.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode320 _ _ H320.board)
  have val320 : u64At s320.mem (((payload a)+24)+0) = a.payloadHash.w2 := by
    rw [show s320.mem = m from mem];exact c320.value
  rw [val320] at f320 H324
  let s324 := cpuPut (cpuAdvance s320 4) 6 (addr a.payloadHash.w2)
  have c324 := (readOverrideHash2 he)
  obtain ⟨u328,f324,H328⟩ := read ha (s := s324) H324 (by decide) (by unfold lengthOf;decide)
    13 (a.config+1000) 8 0 c324.fit c324.aligned (window ha he c324)
    c324.allow 7 (by decide) 1000
    (by change s324.reg 13 + addr 1000 = _;rw [(show s324.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode324 _ _ H324.board)
  have val324 : u64At s324.mem ((a.config+1000)+0) = a.overrideHash.w2 := by
    rw [show s324.mem = m from mem];exact c324.value
  rw [val324] at f324 H328
  let s328 := cpuPut (cpuAdvance s324 4) 7 (addr a.overrideHash.w2)
  have taken328 : s328.pc + (8136 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s328.pc = pcAt e 328 from H328.pc,pcAt,BitVec.add_assoc];rfl
  have cpu328 : cpuStep s328 (br 6 7 8136 .BNE) = {s328 with pc := pcAt e (if a.payloadHash.w2 ≠ a.overrideHash.w2 then 272 else 332)} := by
    have eq : (s328.reg 6 ≠ s328.reg 7) ↔ a.payloadHash.w2 ≠ a.overrideHash.w2 := by
      rw [(show s328.reg 6 = addr a.payloadHash.w2 from rfl),(show s328.reg 7 = addr a.overrideHash.w2 from rfl),ne_eq,natEq _ _ (readPayloadHash2 he).bound (readOverrideHash2 he).bound]
    change (if decide (s328.reg 6 ≠ s328.reg 7) then {s328 with pc := s328.pc + (8136 : BitVec 13).signExtend 64} else cpuAdvance s328 4) = _
    simp only [decide_eq_true_eq,eq,taken328]
    split
    · rfl
    · exact congrArg (fun p => {s328 with pc := p}) (advanceAt (s := s328) H328.pc 4)
  obtain ⟨u332,f328,H332⟩ := branch (s := s328) H328 (by decide) (by unfold lengthOf;decide) (br 6 7 8136 .BNE)
    (by cases shape a <;> decide) (decode328 _ _ H328.board)
    (retireBne _ s328 H328.agree H328.board 6 7 8136 (by decide) (H328.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu328 rfl
  generalize pcAt e (if a.payloadHash.w2 ≠ a.overrideHash.w2 then 272 else 332) = pc328 at f328 H332
  let s332 := {s328 with pc := pc328}
  change Ready e (shape a) (if a.payloadHash.w2 ≠ a.overrideHash.w2 then 272 else 332) u332 s332 at H332
  refine f320.pre (f324.pre (f328.pre (?_)))
  by_cases no328 : a.payloadHash.w2 ≠ a.overrideHash.w2
  · rw [ite_eq_left no328] at H332 ok ⊢
    exact finish ha H332 (by decide : 47 < 2^64)
      (show Post m a 47 s320.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H332.board) (decode276 _)
  rw [ite_eq_right no328] at H332 ok ⊢
  exact stageOverride3 ha he s332 H332 mem v0 v1 v2 v3 v4 ok

private theorem stageOverride1 (ha : admitted e m a) (he : Entry m a)
    (s308 : CPU) (H308 : Ready e (shape a) 308 u s308) (mem : s308.mem = m)
    (v0 : s308.reg 10 = addr a.block)
    (v1 : s308.reg 11 = addr a.terminal)
    (v2 : s308.reg 12 = addr a.parent)
    (v3 : s308.reg 13 = addr a.config)
    (v4 : s308.reg 5 = addr (payload a))
    (ok : Post m a (resultOverride1 a) m)
    : Runs e m a u s308 (pathOverride1 e a) := by
  unfold pathOverride1 resultOverride1 at *
  have c308 := (readPayloadHash1 he)
  obtain ⟨u312,f308,H312⟩ := read ha (s := s308) H308 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+16) 8 0 c308.fit c308.aligned (window ha he c308)
    c308.allow 6 (by decide) 16
    (by change s308.reg 5 + addr 16 = _;rw [(show s308.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode308 _ _ H308.board)
  have val308 : u64At s308.mem (((payload a)+16)+0) = a.payloadHash.w1 := by
    rw [show s308.mem = m from mem];exact c308.value
  rw [val308] at f308 H312
  let s312 := cpuPut (cpuAdvance s308 4) 6 (addr a.payloadHash.w1)
  have c312 := (readOverrideHash1 he)
  obtain ⟨u316,f312,H316⟩ := read ha (s := s312) H312 (by decide) (by unfold lengthOf;decide)
    13 (a.config+992) 8 0 c312.fit c312.aligned (window ha he c312)
    c312.allow 7 (by decide) 992
    (by change s312.reg 13 + addr 992 = _;rw [(show s312.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode312 _ _ H312.board)
  have val312 : u64At s312.mem ((a.config+992)+0) = a.overrideHash.w1 := by
    rw [show s312.mem = m from mem];exact c312.value
  rw [val312] at f312 H316
  let s316 := cpuPut (cpuAdvance s312 4) 7 (addr a.overrideHash.w1)
  have taken316 : s316.pc + (8148 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s316.pc = pcAt e 316 from H316.pc,pcAt,BitVec.add_assoc];rfl
  have cpu316 : cpuStep s316 (br 6 7 8148 .BNE) = {s316 with pc := pcAt e (if a.payloadHash.w1 ≠ a.overrideHash.w1 then 272 else 320)} := by
    have eq : (s316.reg 6 ≠ s316.reg 7) ↔ a.payloadHash.w1 ≠ a.overrideHash.w1 := by
      rw [(show s316.reg 6 = addr a.payloadHash.w1 from rfl),(show s316.reg 7 = addr a.overrideHash.w1 from rfl),ne_eq,natEq _ _ (readPayloadHash1 he).bound (readOverrideHash1 he).bound]
    change (if decide (s316.reg 6 ≠ s316.reg 7) then {s316 with pc := s316.pc + (8148 : BitVec 13).signExtend 64} else cpuAdvance s316 4) = _
    simp only [decide_eq_true_eq,eq,taken316]
    split
    · rfl
    · exact congrArg (fun p => {s316 with pc := p}) (advanceAt (s := s316) H316.pc 4)
  obtain ⟨u320,f316,H320⟩ := branch (s := s316) H316 (by decide) (by unfold lengthOf;decide) (br 6 7 8148 .BNE)
    (by cases shape a <;> decide) (decode316 _ _ H316.board)
    (retireBne _ s316 H316.agree H316.board 6 7 8148 (by decide) (H316.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu316 rfl
  generalize pcAt e (if a.payloadHash.w1 ≠ a.overrideHash.w1 then 272 else 320) = pc316 at f316 H320
  let s320 := {s316 with pc := pc316}
  change Ready e (shape a) (if a.payloadHash.w1 ≠ a.overrideHash.w1 then 272 else 320) u320 s320 at H320
  refine f308.pre (f312.pre (f316.pre (?_)))
  by_cases no316 : a.payloadHash.w1 ≠ a.overrideHash.w1
  · rw [ite_eq_left no316] at H320 ok ⊢
    exact finish ha H320 (by decide : 47 < 2^64)
      (show Post m a 47 s308.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H320.board) (decode276 _)
  rw [ite_eq_right no316] at H320 ok ⊢
  exact stageOverride2 ha he s320 H320 mem v0 v1 v2 v3 v4 ok

private theorem stageOverride0 (ha : admitted e m a) (he : Entry m a)
    (s296 : CPU) (H296 : Ready e (shape a) 296 u s296) (mem : s296.mem = m)
    (v0 : s296.reg 10 = addr a.block)
    (v1 : s296.reg 11 = addr a.terminal)
    (v2 : s296.reg 12 = addr a.parent)
    (v3 : s296.reg 13 = addr a.config)
    (v4 : s296.reg 5 = addr (payload a))
    (ok : Post m a (resultOverride0 a) m)
    : Runs e m a u s296 (pathOverride0 e a) := by
  unfold pathOverride0 resultOverride0 at *
  have c296 := (readPayloadHash0 he)
  obtain ⟨u300,f296,H300⟩ := read ha (s := s296) H296 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+8) 8 0 c296.fit c296.aligned (window ha he c296)
    c296.allow 6 (by decide) 8
    (by change s296.reg 5 + addr 8 = _;rw [(show s296.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode296 _ _ H296.board)
  have val296 : u64At s296.mem (((payload a)+8)+0) = a.payloadHash.w0 := by
    rw [show s296.mem = m from mem];exact c296.value
  rw [val296] at f296 H300
  let s300 := cpuPut (cpuAdvance s296 4) 6 (addr a.payloadHash.w0)
  have c300 := (readOverrideHash0 he)
  obtain ⟨u304,f300,H304⟩ := read ha (s := s300) H300 (by decide) (by unfold lengthOf;decide)
    13 (a.config+984) 8 0 c300.fit c300.aligned (window ha he c300)
    c300.allow 7 (by decide) 984
    (by change s300.reg 13 + addr 984 = _;rw [(show s300.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode300 _ _ H300.board)
  have val300 : u64At s300.mem ((a.config+984)+0) = a.overrideHash.w0 := by
    rw [show s300.mem = m from mem];exact c300.value
  rw [val300] at f300 H304
  let s304 := cpuPut (cpuAdvance s300 4) 7 (addr a.overrideHash.w0)
  have taken304 : s304.pc + (8160 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s304.pc = pcAt e 304 from H304.pc,pcAt,BitVec.add_assoc];rfl
  have cpu304 : cpuStep s304 (br 6 7 8160 .BNE) = {s304 with pc := pcAt e (if a.payloadHash.w0 ≠ a.overrideHash.w0 then 272 else 308)} := by
    have eq : (s304.reg 6 ≠ s304.reg 7) ↔ a.payloadHash.w0 ≠ a.overrideHash.w0 := by
      rw [(show s304.reg 6 = addr a.payloadHash.w0 from rfl),(show s304.reg 7 = addr a.overrideHash.w0 from rfl),ne_eq,natEq _ _ (readPayloadHash0 he).bound (readOverrideHash0 he).bound]
    change (if decide (s304.reg 6 ≠ s304.reg 7) then {s304 with pc := s304.pc + (8160 : BitVec 13).signExtend 64} else cpuAdvance s304 4) = _
    simp only [decide_eq_true_eq,eq,taken304]
    split
    · rfl
    · exact congrArg (fun p => {s304 with pc := p}) (advanceAt (s := s304) H304.pc 4)
  obtain ⟨u308,f304,H308⟩ := branch (s := s304) H304 (by decide) (by unfold lengthOf;decide) (br 6 7 8160 .BNE)
    (by cases shape a <;> decide) (decode304 _ _ H304.board)
    (retireBne _ s304 H304.agree H304.board 6 7 8160 (by decide) (H304.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu304 rfl
  generalize pcAt e (if a.payloadHash.w0 ≠ a.overrideHash.w0 then 272 else 308) = pc304 at f304 H308
  let s308 := {s304 with pc := pc304}
  change Ready e (shape a) (if a.payloadHash.w0 ≠ a.overrideHash.w0 then 272 else 308) u308 s308 at H308
  refine f296.pre (f300.pre (f304.pre (?_)))
  by_cases no304 : a.payloadHash.w0 ≠ a.overrideHash.w0
  · rw [ite_eq_left no304] at H308 ok ⊢
    exact finish ha H308 (by decide : 47 < 2^64)
      (show Post m a 47 s296.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H308.board) (decode276 _)
  rw [ite_eq_right no304] at H308 ok ⊢
  exact stageOverride1 ha he s308 H308 mem v0 v1 v2 v3 v4 ok

private theorem stageActivation (ha : admitted e m a) (he : Entry m a)
    (s280 : CPU) (H280 : Ready e (shape a) 280 u s280) (mem : s280.mem = m)
    (v0 : s280.reg 10 = addr a.block)
    (v1 : s280.reg 11 = addr a.terminal)
    (v2 : s280.reg 12 = addr a.parent)
    (v3 : s280.reg 13 = addr a.config)
    (v4 : s280.reg 5 = addr (payload a))
    (ok : Post m a (resultActivation a) m)
    : Runs e m a u s280 (pathActivation e a) := by
  unfold pathActivation resultActivation at *
  have c280 := (readSlot he)
  obtain ⟨u284,f280,H284⟩ := read ha (s := s280) H280 (by decide) (by unfold lengthOf;decide)
    10 (a.block+8) 8 0 c280.fit c280.aligned (window ha he c280)
    c280.allow 6 (by decide) 8
    (by change s280.reg 10 + addr 8 = _;rw [(show s280.reg 10 = addr a.block from v0),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode280 _ _ H280.board)
  have val280 : u64At s280.mem ((a.block+8)+0) = a.slot := by
    rw [show s280.mem = m from mem];exact c280.value
  rw [val280] at f280 H284
  let s284 := cpuPut (cpuAdvance s280 4) 6 (addr a.slot)
  obtain ⟨u288,f284,H288⟩ := setReg (s := s284) H284 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset)) .SRLI)
    (by cases shape a <;> decide) (decode284 _ _ H284.board) (retireSrl _ _ H284.agree H284.board _ _ _) rfl
    6 (addr (epoch a)) (by decide) (by
      have eq := epochShift he
      rw [← eq]
      cases a.preset <;> rfl)
    (ev := quiet e 284) (Event.mk.injEq .. |>.mpr ⟨H284.pc,H284.sp,rfl,rfl⟩)
  let s288 := cpuPut (cpuAdvance s284 4) 6 (addr (epoch a))
  have c288 := (readActivation he)
  obtain ⟨u292,f288,H292⟩ := read ha (s := s288) H288 (by decide) (by unfold lengthOf;decide)
    13 (a.config+1016) 8 0 c288.fit c288.aligned (window ha he c288)
    c288.allow 7 (by decide) 1016
    (by change s288.reg 13 + addr 1016 = _;rw [(show s288.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode288 _ _ H288.board)
  have val288 : u64At s288.mem ((a.config+1016)+0) = a.activation := by
    rw [show s288.mem = m from mem];exact c288.value
  rw [val288] at f288 H292
  let s292 := cpuPut (cpuAdvance s288 4) 7 (addr a.activation)
  have taken292 : s292.pc + (8172 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s292.pc = pcAt e 292 from H292.pc,pcAt,BitVec.add_assoc];rfl
  have cpu292 : cpuStep s292 (br 6 7 8172 .BLTU) = {s292 with pc := pcAt e (if epoch a < a.activation then 272 else 296)} := by
    have eq : ((s292.reg 6).toNat < (s292.reg 7).toNat) ↔ epoch a < a.activation := by
      rw [(show s292.reg 6 = addr (epoch a) from rfl),(show s292.reg 7 = addr a.activation from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (epochBound he),Nat.mod_eq_of_lt (readActivation he).bound]
    change (if decide ((s292.reg 6).toNat < (s292.reg 7).toNat) then {s292 with pc := s292.pc + (8172 : BitVec 13).signExtend 64} else cpuAdvance s292 4) = _
    simp only [decide_eq_true_eq,eq,taken292]
    split
    · rfl
    · exact congrArg (fun p => {s292 with pc := p}) (advanceAt (s := s292) H292.pc 4)
  obtain ⟨u296,f292,H296⟩ := branch (s := s292) H292 (by decide) (by unfold lengthOf;decide) (br 6 7 8172 .BLTU)
    (by cases shape a <;> decide) (decode292 _ _ H292.board)
    (retireBltu _ s292 H292.agree H292.board 6 7 8172 (by
      rw [taken292]
      apply access0_of_mod2
      rw [pcAt,pcNat H292.code (by unfold lengthOf;decide)]
      have := H292.code.aligned
      omega)) rfl _ cpu292 rfl
  generalize pcAt e (if epoch a < a.activation then 272 else 296) = pc292 at f292 H296
  let s296 := {s292 with pc := pc292}
  change Ready e (shape a) (if epoch a < a.activation then 272 else 296) u296 s296 at H296
  refine f280.pre (f284.pre (f288.pre (f292.pre (?_))))
  by_cases no292 : epoch a < a.activation
  · rw [ite_eq_left no292] at H296 ok ⊢
    exact finish ha H296 (by decide : 47 < 2^64)
      (show Post m a 47 s280.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H296.board) (decode276 _)
  rw [ite_eq_right no292] at H296 ok ⊢
  exact stageOverride0 ha he s296 H296 mem v0 v1 v2 v3 v4 ok

private theorem stagePrior0 (ha : admitted e m a) (he : Entry m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s260 : CPU) (H260 : Ready e (shape a) 260 u s260) (mem : s260.mem = m)
    (_v0 : s260.reg 10 = addr a.block)
    (_v1 : s260.reg 11 = addr a.terminal)
    (v2 : s260.reg 12 = addr a.parent)
    (v3 : s260.reg 13 = addr a.config)
    (_v4 : s260.reg 5 = addr (payload a))
    (ok : Post m a (resultPrior0 a) m)
    : Runs e m a u s260 (pathPrior0 e a) := by
  unfold pathPrior0 resultPrior0 at *
  have c260 := (readEarlier0 he hp)
  obtain ⟨u264,f260,H264⟩ := read ha (s := s260) H260 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+64) 8 0 c260.fit c260.aligned (window ha he c260)
    c260.allow 6 (by decide) 64
    (by change s260.reg 12 + addr 64 = _;rw [(show s260.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode260 _ _ H260.board)
  have val260 : u64At s260.mem ((a.parent+64)+0) = a.earlier.w0 := by
    rw [show s260.mem = m from mem];exact c260.value
  rw [val260] at f260 H264
  let s264 := cpuPut (cpuAdvance s260 4) 6 (addr a.earlier.w0)
  have c264 := (readThreshold0 he)
  obtain ⟨u268,f264,H268⟩ := read ha (s := s264) H264 (by decide) (by unfold lengthOf;decide)
    13 (a.config+952) 8 0 c264.fit c264.aligned (window ha he c264)
    c264.allow 7 (by decide) 952
    (by change s264.reg 13 + addr 952 = _;rw [(show s264.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode264 _ _ H264.board)
  have val264 : u64At s264.mem ((a.config+952)+0) = a.threshold.w0 := by
    rw [show s264.mem = m from mem];exact c264.value
  rw [val264] at f264 H268
  let s268 := cpuPut (cpuAdvance s264 4) 7 (addr a.threshold.w0)
  have taken268 : s268.pc + (76 : BitVec 13).signExtend 64 = pcAt e 344 := by
    rw [show s268.pc = pcAt e 268 from H268.pc,pcAt,BitVec.add_assoc];rfl
  have cpu268 : cpuStep s268 (br 6 7 76 .BLTU) = {s268 with pc := pcAt e (if a.earlier.w0 < a.threshold.w0 then 344 else 272)} := by
    have eq : ((s268.reg 6).toNat < (s268.reg 7).toNat) ↔ a.earlier.w0 < a.threshold.w0 := by
      rw [(show s268.reg 6 = addr a.earlier.w0 from rfl),(show s268.reg 7 = addr a.threshold.w0 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readEarlier0 he hp).bound,Nat.mod_eq_of_lt (readThreshold0 he).bound]
    change (if decide ((s268.reg 6).toNat < (s268.reg 7).toNat) then {s268 with pc := s268.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s268 4) = _
    simp only [decide_eq_true_eq,eq,taken268]
    split
    · rfl
    · exact congrArg (fun p => {s268 with pc := p}) (advanceAt (s := s268) H268.pc 4)
  obtain ⟨u272,f268,H272⟩ := branch (s := s268) H268 (by decide) (by unfold lengthOf;decide) (br 6 7 76 .BLTU)
    (by cases shape a <;> decide) (decode268 _ _ H268.board)
    (retireBltu _ s268 H268.agree H268.board 6 7 76 (by
      rw [taken268]
      apply access0_of_mod2
      rw [pcAt,pcNat H268.code (by unfold lengthOf;decide)]
      have := H268.code.aligned
      omega)) rfl _ cpu268 rfl
  generalize pcAt e (if a.earlier.w0 < a.threshold.w0 then 344 else 272) = pc268 at f268 H272
  let s272 := {s268 with pc := pc268}
  change Ready e (shape a) (if a.earlier.w0 < a.threshold.w0 then 344 else 272) u272 s272 at H272
  refine f260.pre (f264.pre (f268.pre (?_)))
  by_cases no268 : a.earlier.w0 < a.threshold.w0
  · rw [ite_eq_left no268] at H272 ok ⊢
    exact finish ha H272 (by decide : 0 < 2^64)
      (show Post m a 0 s260.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
      (decode344 _ _ H272.board) (decode348 _)
  rw [ite_eq_right no268] at H272 ok ⊢
  exact finish ha H272 (by decide : 47 < 2^64)
      (show Post m a 47 s260.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H272.board) (decode276 _)

private theorem stagePrior1 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s244 : CPU) (H244 : Ready e (shape a) 244 u s244) (mem : s244.mem = m)
    (v0 : s244.reg 10 = addr a.block)
    (v1 : s244.reg 11 = addr a.terminal)
    (v2 : s244.reg 12 = addr a.parent)
    (v3 : s244.reg 13 = addr a.config)
    (v4 : s244.reg 5 = addr (payload a))
    (ok : Post m a (resultPrior1 a) m)
    : Runs e m a u s244 (pathPrior1 e a) := by
  unfold pathPrior1 resultPrior1 at *
  have c244 := (readEarlier1 he hp)
  obtain ⟨u248,f244,H248⟩ := read ha (s := s244) H244 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+72) 8 0 c244.fit c244.aligned (window ha he c244)
    c244.allow 6 (by decide) 72
    (by change s244.reg 12 + addr 72 = _;rw [(show s244.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode244 _ _ H244.board)
  have val244 : u64At s244.mem ((a.parent+72)+0) = a.earlier.w1 := by
    rw [show s244.mem = m from mem];exact c244.value
  rw [val244] at f244 H248
  let s248 := cpuPut (cpuAdvance s244 4) 6 (addr a.earlier.w1)
  have c248 := (readThreshold1 he)
  obtain ⟨u252,f248,H252⟩ := read ha (s := s248) H248 (by decide) (by unfold lengthOf;decide)
    13 (a.config+960) 8 0 c248.fit c248.aligned (window ha he c248)
    c248.allow 7 (by decide) 960
    (by change s248.reg 13 + addr 960 = _;rw [(show s248.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode248 _ _ H248.board)
  have val248 : u64At s248.mem ((a.config+960)+0) = a.threshold.w1 := by
    rw [show s248.mem = m from mem];exact c248.value
  rw [val248] at f248 H252
  let s252 := cpuPut (cpuAdvance s248 4) 7 (addr a.threshold.w1)
  have taken252 : s252.pc + (92 : BitVec 13).signExtend 64 = pcAt e 344 := by
    rw [show s252.pc = pcAt e 252 from H252.pc,pcAt,BitVec.add_assoc];rfl
  have cpu252 : cpuStep s252 (br 6 7 92 .BLTU) = {s252 with pc := pcAt e (if a.earlier.w1 < a.threshold.w1 then 344 else 256)} := by
    have eq : ((s252.reg 6).toNat < (s252.reg 7).toNat) ↔ a.earlier.w1 < a.threshold.w1 := by
      rw [(show s252.reg 6 = addr a.earlier.w1 from rfl),(show s252.reg 7 = addr a.threshold.w1 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readEarlier1 he hp).bound,Nat.mod_eq_of_lt (readThreshold1 he).bound]
    change (if decide ((s252.reg 6).toNat < (s252.reg 7).toNat) then {s252 with pc := s252.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s252 4) = _
    simp only [decide_eq_true_eq,eq,taken252]
    split
    · rfl
    · exact congrArg (fun p => {s252 with pc := p}) (advanceAt (s := s252) H252.pc 4)
  obtain ⟨u256,f252,H256⟩ := branch (s := s252) H252 (by decide) (by unfold lengthOf;decide) (br 6 7 92 .BLTU)
    (by cases shape a <;> decide) (decode252 _ _ H252.board)
    (retireBltu _ s252 H252.agree H252.board 6 7 92 (by
      rw [taken252]
      apply access0_of_mod2
      rw [pcAt,pcNat H252.code (by unfold lengthOf;decide)]
      have := H252.code.aligned
      omega)) rfl _ cpu252 rfl
  generalize pcAt e (if a.earlier.w1 < a.threshold.w1 then 344 else 256) = pc252 at f252 H256
  let s256 := {s252 with pc := pc252}
  change Ready e (shape a) (if a.earlier.w1 < a.threshold.w1 then 344 else 256) u256 s256 at H256
  refine f244.pre (f248.pre (f252.pre (?_)))
  by_cases no252 : a.earlier.w1 < a.threshold.w1
  · rw [ite_eq_left no252] at H256 ok ⊢
    exact finish ha H256 (by decide : 0 < 2^64)
      (show Post m a 0 s244.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
      (decode344 _ _ H256.board) (decode348 _)
  rw [ite_eq_right no252] at H256 ok ⊢
  have taken256 : s256.pc + (16 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s256.pc = pcAt e 256 from H256.pc,pcAt,BitVec.add_assoc];rfl
  have cpu256 : cpuStep s256 (br 6 7 16 .BNE) = {s256 with pc := pcAt e (if a.threshold.w1 < a.earlier.w1 then 272 else 260)} := by
    have eq : (s256.reg 6 ≠ s256.reg 7) ↔ a.threshold.w1 < a.earlier.w1 := by
      rw [(show s256.reg 6 = addr a.earlier.w1 from rfl),(show s256.reg 7 = addr a.threshold.w1 from rfl),ne_eq,natEq _ _ (readEarlier1 he hp).bound (readThreshold1 he).bound];omega
    change (if decide (s256.reg 6 ≠ s256.reg 7) then {s256 with pc := s256.pc + (16 : BitVec 13).signExtend 64} else cpuAdvance s256 4) = _
    simp only [decide_eq_true_eq,eq,taken256]
    split
    · rfl
    · exact congrArg (fun p => {s256 with pc := p}) (advanceAt (s := s256) H256.pc 4)
  obtain ⟨u260,f256,H260⟩ := branch (s := s256) H256 (by decide) (by unfold lengthOf;decide) (br 6 7 16 .BNE)
    (by cases shape a <;> decide) (decode256 _ _ H256.board)
    (retireBne _ s256 H256.agree H256.board 6 7 16 (by decide) (H256.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu256 rfl
  generalize pcAt e (if a.threshold.w1 < a.earlier.w1 then 272 else 260) = pc256 at f256 H260
  let s260 := {s256 with pc := pc256}
  change Ready e (shape a) (if a.threshold.w1 < a.earlier.w1 then 272 else 260) u260 s260 at H260
  refine f256.pre (?_)
  by_cases no256 : a.threshold.w1 < a.earlier.w1
  · rw [ite_eq_left no256] at H260 ok ⊢
    exact finish ha H260 (by decide : 47 < 2^64)
      (show Post m a 47 s244.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H260.board) (decode276 _)
  rw [ite_eq_right no256] at H260 ok ⊢
  exact stagePrior0 ha he ht hp s260 H260 mem v0 v1 v2 v3 v4 ok

private theorem stagePrior2 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s228 : CPU) (H228 : Ready e (shape a) 228 u s228) (mem : s228.mem = m)
    (v0 : s228.reg 10 = addr a.block)
    (v1 : s228.reg 11 = addr a.terminal)
    (v2 : s228.reg 12 = addr a.parent)
    (v3 : s228.reg 13 = addr a.config)
    (v4 : s228.reg 5 = addr (payload a))
    (ok : Post m a (resultPrior2 a) m)
    : Runs e m a u s228 (pathPrior2 e a) := by
  unfold pathPrior2 resultPrior2 at *
  have c228 := (readEarlier2 he hp)
  obtain ⟨u232,f228,H232⟩ := read ha (s := s228) H228 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+80) 8 0 c228.fit c228.aligned (window ha he c228)
    c228.allow 6 (by decide) 80
    (by change s228.reg 12 + addr 80 = _;rw [(show s228.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode228 _ _ H228.board)
  have val228 : u64At s228.mem ((a.parent+80)+0) = a.earlier.w2 := by
    rw [show s228.mem = m from mem];exact c228.value
  rw [val228] at f228 H232
  let s232 := cpuPut (cpuAdvance s228 4) 6 (addr a.earlier.w2)
  have c232 := (readThreshold2 he)
  obtain ⟨u236,f232,H236⟩ := read ha (s := s232) H232 (by decide) (by unfold lengthOf;decide)
    13 (a.config+968) 8 0 c232.fit c232.aligned (window ha he c232)
    c232.allow 7 (by decide) 968
    (by change s232.reg 13 + addr 968 = _;rw [(show s232.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode232 _ _ H232.board)
  have val232 : u64At s232.mem ((a.config+968)+0) = a.threshold.w2 := by
    rw [show s232.mem = m from mem];exact c232.value
  rw [val232] at f232 H236
  let s236 := cpuPut (cpuAdvance s232 4) 7 (addr a.threshold.w2)
  have taken236 : s236.pc + (108 : BitVec 13).signExtend 64 = pcAt e 344 := by
    rw [show s236.pc = pcAt e 236 from H236.pc,pcAt,BitVec.add_assoc];rfl
  have cpu236 : cpuStep s236 (br 6 7 108 .BLTU) = {s236 with pc := pcAt e (if a.earlier.w2 < a.threshold.w2 then 344 else 240)} := by
    have eq : ((s236.reg 6).toNat < (s236.reg 7).toNat) ↔ a.earlier.w2 < a.threshold.w2 := by
      rw [(show s236.reg 6 = addr a.earlier.w2 from rfl),(show s236.reg 7 = addr a.threshold.w2 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readEarlier2 he hp).bound,Nat.mod_eq_of_lt (readThreshold2 he).bound]
    change (if decide ((s236.reg 6).toNat < (s236.reg 7).toNat) then {s236 with pc := s236.pc + (108 : BitVec 13).signExtend 64} else cpuAdvance s236 4) = _
    simp only [decide_eq_true_eq,eq,taken236]
    split
    · rfl
    · exact congrArg (fun p => {s236 with pc := p}) (advanceAt (s := s236) H236.pc 4)
  obtain ⟨u240,f236,H240⟩ := branch (s := s236) H236 (by decide) (by unfold lengthOf;decide) (br 6 7 108 .BLTU)
    (by cases shape a <;> decide) (decode236 _ _ H236.board)
    (retireBltu _ s236 H236.agree H236.board 6 7 108 (by
      rw [taken236]
      apply access0_of_mod2
      rw [pcAt,pcNat H236.code (by unfold lengthOf;decide)]
      have := H236.code.aligned
      omega)) rfl _ cpu236 rfl
  generalize pcAt e (if a.earlier.w2 < a.threshold.w2 then 344 else 240) = pc236 at f236 H240
  let s240 := {s236 with pc := pc236}
  change Ready e (shape a) (if a.earlier.w2 < a.threshold.w2 then 344 else 240) u240 s240 at H240
  refine f228.pre (f232.pre (f236.pre (?_)))
  by_cases no236 : a.earlier.w2 < a.threshold.w2
  · rw [ite_eq_left no236] at H240 ok ⊢
    exact finish ha H240 (by decide : 0 < 2^64)
      (show Post m a 0 s228.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
      (decode344 _ _ H240.board) (decode348 _)
  rw [ite_eq_right no236] at H240 ok ⊢
  have taken240 : s240.pc + (32 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s240.pc = pcAt e 240 from H240.pc,pcAt,BitVec.add_assoc];rfl
  have cpu240 : cpuStep s240 (br 6 7 32 .BNE) = {s240 with pc := pcAt e (if a.threshold.w2 < a.earlier.w2 then 272 else 244)} := by
    have eq : (s240.reg 6 ≠ s240.reg 7) ↔ a.threshold.w2 < a.earlier.w2 := by
      rw [(show s240.reg 6 = addr a.earlier.w2 from rfl),(show s240.reg 7 = addr a.threshold.w2 from rfl),ne_eq,natEq _ _ (readEarlier2 he hp).bound (readThreshold2 he).bound];omega
    change (if decide (s240.reg 6 ≠ s240.reg 7) then {s240 with pc := s240.pc + (32 : BitVec 13).signExtend 64} else cpuAdvance s240 4) = _
    simp only [decide_eq_true_eq,eq,taken240]
    split
    · rfl
    · exact congrArg (fun p => {s240 with pc := p}) (advanceAt (s := s240) H240.pc 4)
  obtain ⟨u244,f240,H244⟩ := branch (s := s240) H240 (by decide) (by unfold lengthOf;decide) (br 6 7 32 .BNE)
    (by cases shape a <;> decide) (decode240 _ _ H240.board)
    (retireBne _ s240 H240.agree H240.board 6 7 32 (by decide) (H240.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu240 rfl
  generalize pcAt e (if a.threshold.w2 < a.earlier.w2 then 272 else 244) = pc240 at f240 H244
  let s244 := {s240 with pc := pc240}
  change Ready e (shape a) (if a.threshold.w2 < a.earlier.w2 then 272 else 244) u244 s244 at H244
  refine f240.pre (?_)
  by_cases no240 : a.threshold.w2 < a.earlier.w2
  · rw [ite_eq_left no240] at H244 ok ⊢
    exact finish ha H244 (by decide : 47 < 2^64)
      (show Post m a 47 s228.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H244.board) (decode276 _)
  rw [ite_eq_right no240] at H244 ok ⊢
  exact stagePrior1 ha he ht hp s244 H244 mem v0 v1 v2 v3 v4 ok

private theorem stagePrior3 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s212 : CPU) (H212 : Ready e (shape a) 212 u s212) (mem : s212.mem = m)
    (v0 : s212.reg 10 = addr a.block)
    (v1 : s212.reg 11 = addr a.terminal)
    (v2 : s212.reg 12 = addr a.parent)
    (v3 : s212.reg 13 = addr a.config)
    (v4 : s212.reg 5 = addr (payload a))
    (ok : Post m a (resultPrior3 a) m)
    : Runs e m a u s212 (pathPrior3 e a) := by
  unfold pathPrior3 resultPrior3 at *
  have c212 := (readEarlier3 he hp)
  obtain ⟨u216,f212,H216⟩ := read ha (s := s212) H212 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+88) 8 0 c212.fit c212.aligned (window ha he c212)
    c212.allow 6 (by decide) 88
    (by change s212.reg 12 + addr 88 = _;rw [(show s212.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode212 _ _ H212.board)
  have val212 : u64At s212.mem ((a.parent+88)+0) = a.earlier.w3 := by
    rw [show s212.mem = m from mem];exact c212.value
  rw [val212] at f212 H216
  let s216 := cpuPut (cpuAdvance s212 4) 6 (addr a.earlier.w3)
  have c216 := (readThreshold3 he)
  obtain ⟨u220,f216,H220⟩ := read ha (s := s216) H216 (by decide) (by unfold lengthOf;decide)
    13 (a.config+976) 8 0 c216.fit c216.aligned (window ha he c216)
    c216.allow 7 (by decide) 976
    (by change s216.reg 13 + addr 976 = _;rw [(show s216.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode216 _ _ H216.board)
  have val216 : u64At s216.mem ((a.config+976)+0) = a.threshold.w3 := by
    rw [show s216.mem = m from mem];exact c216.value
  rw [val216] at f216 H220
  let s220 := cpuPut (cpuAdvance s216 4) 7 (addr a.threshold.w3)
  have taken220 : s220.pc + (124 : BitVec 13).signExtend 64 = pcAt e 344 := by
    rw [show s220.pc = pcAt e 220 from H220.pc,pcAt,BitVec.add_assoc];rfl
  have cpu220 : cpuStep s220 (br 6 7 124 .BLTU) = {s220 with pc := pcAt e (if a.earlier.w3 < a.threshold.w3 then 344 else 224)} := by
    have eq : ((s220.reg 6).toNat < (s220.reg 7).toNat) ↔ a.earlier.w3 < a.threshold.w3 := by
      rw [(show s220.reg 6 = addr a.earlier.w3 from rfl),(show s220.reg 7 = addr a.threshold.w3 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readEarlier3 he hp).bound,Nat.mod_eq_of_lt (readThreshold3 he).bound]
    change (if decide ((s220.reg 6).toNat < (s220.reg 7).toNat) then {s220 with pc := s220.pc + (124 : BitVec 13).signExtend 64} else cpuAdvance s220 4) = _
    simp only [decide_eq_true_eq,eq,taken220]
    split
    · rfl
    · exact congrArg (fun p => {s220 with pc := p}) (advanceAt (s := s220) H220.pc 4)
  obtain ⟨u224,f220,H224⟩ := branch (s := s220) H220 (by decide) (by unfold lengthOf;decide) (br 6 7 124 .BLTU)
    (by cases shape a <;> decide) (decode220 _ _ H220.board)
    (retireBltu _ s220 H220.agree H220.board 6 7 124 (by
      rw [taken220]
      apply access0_of_mod2
      rw [pcAt,pcNat H220.code (by unfold lengthOf;decide)]
      have := H220.code.aligned
      omega)) rfl _ cpu220 rfl
  generalize pcAt e (if a.earlier.w3 < a.threshold.w3 then 344 else 224) = pc220 at f220 H224
  let s224 := {s220 with pc := pc220}
  change Ready e (shape a) (if a.earlier.w3 < a.threshold.w3 then 344 else 224) u224 s224 at H224
  refine f212.pre (f216.pre (f220.pre (?_)))
  by_cases no220 : a.earlier.w3 < a.threshold.w3
  · rw [ite_eq_left no220] at H224 ok ⊢
    exact finish ha H224 (by decide : 0 < 2^64)
      (show Post m a 0 s212.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl
      (decode344 _ _ H224.board) (decode348 _)
  rw [ite_eq_right no220] at H224 ok ⊢
  have taken224 : s224.pc + (48 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s224.pc = pcAt e 224 from H224.pc,pcAt,BitVec.add_assoc];rfl
  have cpu224 : cpuStep s224 (br 6 7 48 .BNE) = {s224 with pc := pcAt e (if a.threshold.w3 < a.earlier.w3 then 272 else 228)} := by
    have eq : (s224.reg 6 ≠ s224.reg 7) ↔ a.threshold.w3 < a.earlier.w3 := by
      rw [(show s224.reg 6 = addr a.earlier.w3 from rfl),(show s224.reg 7 = addr a.threshold.w3 from rfl),ne_eq,natEq _ _ (readEarlier3 he hp).bound (readThreshold3 he).bound];omega
    change (if decide (s224.reg 6 ≠ s224.reg 7) then {s224 with pc := s224.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s224 4) = _
    simp only [decide_eq_true_eq,eq,taken224]
    split
    · rfl
    · exact congrArg (fun p => {s224 with pc := p}) (advanceAt (s := s224) H224.pc 4)
  obtain ⟨u228,f224,H228⟩ := branch (s := s224) H224 (by decide) (by unfold lengthOf;decide) (br 6 7 48 .BNE)
    (by cases shape a <;> decide) (decode224 _ _ H224.board)
    (retireBne _ s224 H224.agree H224.board 6 7 48 (by decide) (H224.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu224 rfl
  generalize pcAt e (if a.threshold.w3 < a.earlier.w3 then 272 else 228) = pc224 at f224 H228
  let s228 := {s224 with pc := pc224}
  change Ready e (shape a) (if a.threshold.w3 < a.earlier.w3 then 272 else 228) u228 s228 at H228
  refine f224.pre (?_)
  by_cases no224 : a.threshold.w3 < a.earlier.w3
  · rw [ite_eq_left no224] at H228 ok ⊢
    exact finish ha H228 (by decide : 47 < 2^64)
      (show Post m a 47 s212.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H228.board) (decode276 _)
  rw [ite_eq_right no224] at H228 ok ⊢
  exact stagePrior2 ha he ht hp s228 H228 mem v0 v1 v2 v3 v4 ok

private theorem stageReached0 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s200 : CPU) (H200 : Ready e (shape a) 200 u s200) (mem : s200.mem = m)
    (v0 : s200.reg 10 = addr a.block)
    (v1 : s200.reg 11 = addr a.terminal)
    (v2 : s200.reg 12 = addr a.parent)
    (v3 : s200.reg 13 = addr a.config)
    (v4 : s200.reg 5 = addr (payload a))
    (ok : Post m a (resultReached0 a) m)
    : Runs e m a u s200 (pathReached0 e a) := by
  unfold pathReached0 resultReached0 at *
  have c200 := (readTotal0 he ht)
  obtain ⟨u204,f200,H204⟩ := read ha (s := s200) H200 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+64) 8 0 c200.fit c200.aligned (window ha he c200)
    c200.allow 6 (by decide) 64
    (by change s200.reg 11 + addr 64 = _;rw [(show s200.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode200 _ _ H200.board)
  have val200 : u64At s200.mem ((a.terminal+64)+0) = a.total.w0 := by
    rw [show s200.mem = m from mem];exact c200.value
  rw [val200] at f200 H204
  let s204 := cpuPut (cpuAdvance s200 4) 6 (addr a.total.w0)
  have c204 := (readThreshold0 he)
  obtain ⟨u208,f204,H208⟩ := read ha (s := s204) H204 (by decide) (by unfold lengthOf;decide)
    13 (a.config+952) 8 0 c204.fit c204.aligned (window ha he c204)
    c204.allow 7 (by decide) 952
    (by change s204.reg 13 + addr 952 = _;rw [(show s204.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode204 _ _ H204.board)
  have val204 : u64At s204.mem ((a.config+952)+0) = a.threshold.w0 := by
    rw [show s204.mem = m from mem];exact c204.value
  rw [val204] at f204 H208
  let s208 := cpuPut (cpuAdvance s204 4) 7 (addr a.threshold.w0)
  have taken208 : s208.pc + (64 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s208.pc = pcAt e 208 from H208.pc,pcAt,BitVec.add_assoc];rfl
  have cpu208 : cpuStep s208 (br 6 7 64 .BLTU) = {s208 with pc := pcAt e (if a.total.w0 < a.threshold.w0 then 272 else 212)} := by
    have eq : ((s208.reg 6).toNat < (s208.reg 7).toNat) ↔ a.total.w0 < a.threshold.w0 := by
      rw [(show s208.reg 6 = addr a.total.w0 from rfl),(show s208.reg 7 = addr a.threshold.w0 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readTotal0 he ht).bound,Nat.mod_eq_of_lt (readThreshold0 he).bound]
    change (if decide ((s208.reg 6).toNat < (s208.reg 7).toNat) then {s208 with pc := s208.pc + (64 : BitVec 13).signExtend 64} else cpuAdvance s208 4) = _
    simp only [decide_eq_true_eq,eq,taken208]
    split
    · rfl
    · exact congrArg (fun p => {s208 with pc := p}) (advanceAt (s := s208) H208.pc 4)
  obtain ⟨u212,f208,H212⟩ := branch (s := s208) H208 (by decide) (by unfold lengthOf;decide) (br 6 7 64 .BLTU)
    (by cases shape a <;> decide) (decode208 _ _ H208.board)
    (retireBltu _ s208 H208.agree H208.board 6 7 64 (by
      rw [taken208]
      apply access0_of_mod2
      rw [pcAt,pcNat H208.code (by unfold lengthOf;decide)]
      have := H208.code.aligned
      omega)) rfl _ cpu208 rfl
  generalize pcAt e (if a.total.w0 < a.threshold.w0 then 272 else 212) = pc208 at f208 H212
  let s212 := {s208 with pc := pc208}
  change Ready e (shape a) (if a.total.w0 < a.threshold.w0 then 272 else 212) u212 s212 at H212
  refine f200.pre (f204.pre (f208.pre (?_)))
  by_cases no208 : a.total.w0 < a.threshold.w0
  · rw [ite_eq_left no208] at H212 ok ⊢
    exact finish ha H212 (by decide : 47 < 2^64)
      (show Post m a 47 s200.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H212.board) (decode276 _)
  rw [ite_eq_right no208] at H212 ok ⊢
  exact stagePrior3 ha he ht hp s212 H212 mem v0 v1 v2 v3 v4 ok

private theorem stageReached1 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s184 : CPU) (H184 : Ready e (shape a) 184 u s184) (mem : s184.mem = m)
    (v0 : s184.reg 10 = addr a.block)
    (v1 : s184.reg 11 = addr a.terminal)
    (v2 : s184.reg 12 = addr a.parent)
    (v3 : s184.reg 13 = addr a.config)
    (v4 : s184.reg 5 = addr (payload a))
    (ok : Post m a (resultReached1 a) m)
    : Runs e m a u s184 (pathReached1 e a) := by
  unfold pathReached1 resultReached1 at *
  have c184 := (readTotal1 he ht)
  obtain ⟨u188,f184,H188⟩ := read ha (s := s184) H184 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+72) 8 0 c184.fit c184.aligned (window ha he c184)
    c184.allow 6 (by decide) 72
    (by change s184.reg 11 + addr 72 = _;rw [(show s184.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode184 _ _ H184.board)
  have val184 : u64At s184.mem ((a.terminal+72)+0) = a.total.w1 := by
    rw [show s184.mem = m from mem];exact c184.value
  rw [val184] at f184 H188
  let s188 := cpuPut (cpuAdvance s184 4) 6 (addr a.total.w1)
  have c188 := (readThreshold1 he)
  obtain ⟨u192,f188,H192⟩ := read ha (s := s188) H188 (by decide) (by unfold lengthOf;decide)
    13 (a.config+960) 8 0 c188.fit c188.aligned (window ha he c188)
    c188.allow 7 (by decide) 960
    (by change s188.reg 13 + addr 960 = _;rw [(show s188.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode188 _ _ H188.board)
  have val188 : u64At s188.mem ((a.config+960)+0) = a.threshold.w1 := by
    rw [show s188.mem = m from mem];exact c188.value
  rw [val188] at f188 H192
  let s192 := cpuPut (cpuAdvance s188 4) 7 (addr a.threshold.w1)
  have taken192 : s192.pc + (80 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s192.pc = pcAt e 192 from H192.pc,pcAt,BitVec.add_assoc];rfl
  have cpu192 : cpuStep s192 (br 6 7 80 .BLTU) = {s192 with pc := pcAt e (if a.total.w1 < a.threshold.w1 then 272 else 196)} := by
    have eq : ((s192.reg 6).toNat < (s192.reg 7).toNat) ↔ a.total.w1 < a.threshold.w1 := by
      rw [(show s192.reg 6 = addr a.total.w1 from rfl),(show s192.reg 7 = addr a.threshold.w1 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readTotal1 he ht).bound,Nat.mod_eq_of_lt (readThreshold1 he).bound]
    change (if decide ((s192.reg 6).toNat < (s192.reg 7).toNat) then {s192 with pc := s192.pc + (80 : BitVec 13).signExtend 64} else cpuAdvance s192 4) = _
    simp only [decide_eq_true_eq,eq,taken192]
    split
    · rfl
    · exact congrArg (fun p => {s192 with pc := p}) (advanceAt (s := s192) H192.pc 4)
  obtain ⟨u196,f192,H196⟩ := branch (s := s192) H192 (by decide) (by unfold lengthOf;decide) (br 6 7 80 .BLTU)
    (by cases shape a <;> decide) (decode192 _ _ H192.board)
    (retireBltu _ s192 H192.agree H192.board 6 7 80 (by
      rw [taken192]
      apply access0_of_mod2
      rw [pcAt,pcNat H192.code (by unfold lengthOf;decide)]
      have := H192.code.aligned
      omega)) rfl _ cpu192 rfl
  generalize pcAt e (if a.total.w1 < a.threshold.w1 then 272 else 196) = pc192 at f192 H196
  let s196 := {s192 with pc := pc192}
  change Ready e (shape a) (if a.total.w1 < a.threshold.w1 then 272 else 196) u196 s196 at H196
  refine f184.pre (f188.pre (f192.pre (?_)))
  by_cases no192 : a.total.w1 < a.threshold.w1
  · rw [ite_eq_left no192] at H196 ok ⊢
    exact finish ha H196 (by decide : 47 < 2^64)
      (show Post m a 47 s184.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H196.board) (decode276 _)
  rw [ite_eq_right no192] at H196 ok ⊢
  have taken196 : s196.pc + (16 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s196.pc = pcAt e 196 from H196.pc,pcAt,BitVec.add_assoc];rfl
  have cpu196 : cpuStep s196 (br 6 7 16 .BNE) = {s196 with pc := pcAt e (if a.threshold.w1 < a.total.w1 then 212 else 200)} := by
    have eq : (s196.reg 6 ≠ s196.reg 7) ↔ a.threshold.w1 < a.total.w1 := by
      rw [(show s196.reg 6 = addr a.total.w1 from rfl),(show s196.reg 7 = addr a.threshold.w1 from rfl),ne_eq,natEq _ _ (readTotal1 he ht).bound (readThreshold1 he).bound];omega
    change (if decide (s196.reg 6 ≠ s196.reg 7) then {s196 with pc := s196.pc + (16 : BitVec 13).signExtend 64} else cpuAdvance s196 4) = _
    simp only [decide_eq_true_eq,eq,taken196]
    split
    · rfl
    · exact congrArg (fun p => {s196 with pc := p}) (advanceAt (s := s196) H196.pc 4)
  obtain ⟨u200,f196,H200⟩ := branch (s := s196) H196 (by decide) (by unfold lengthOf;decide) (br 6 7 16 .BNE)
    (by cases shape a <;> decide) (decode196 _ _ H196.board)
    (retireBne _ s196 H196.agree H196.board 6 7 16 (by decide) (H196.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu196 rfl
  generalize pcAt e (if a.threshold.w1 < a.total.w1 then 212 else 200) = pc196 at f196 H200
  let s200 := {s196 with pc := pc196}
  change Ready e (shape a) (if a.threshold.w1 < a.total.w1 then 212 else 200) u200 s200 at H200
  refine f196.pre (?_)
  by_cases no196 : a.threshold.w1 < a.total.w1
  · rw [ite_eq_left no196] at H200 ok ⊢
    exact stagePrior3 ha he ht hp s200 H200 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no196] at H200 ok ⊢
  exact stageReached0 ha he ht hp s200 H200 mem v0 v1 v2 v3 v4 ok

private theorem stageReached2 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s168 : CPU) (H168 : Ready e (shape a) 168 u s168) (mem : s168.mem = m)
    (v0 : s168.reg 10 = addr a.block)
    (v1 : s168.reg 11 = addr a.terminal)
    (v2 : s168.reg 12 = addr a.parent)
    (v3 : s168.reg 13 = addr a.config)
    (v4 : s168.reg 5 = addr (payload a))
    (ok : Post m a (resultReached2 a) m)
    : Runs e m a u s168 (pathReached2 e a) := by
  unfold pathReached2 resultReached2 at *
  have c168 := (readTotal2 he ht)
  obtain ⟨u172,f168,H172⟩ := read ha (s := s168) H168 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+80) 8 0 c168.fit c168.aligned (window ha he c168)
    c168.allow 6 (by decide) 80
    (by change s168.reg 11 + addr 80 = _;rw [(show s168.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode168 _ _ H168.board)
  have val168 : u64At s168.mem ((a.terminal+80)+0) = a.total.w2 := by
    rw [show s168.mem = m from mem];exact c168.value
  rw [val168] at f168 H172
  let s172 := cpuPut (cpuAdvance s168 4) 6 (addr a.total.w2)
  have c172 := (readThreshold2 he)
  obtain ⟨u176,f172,H176⟩ := read ha (s := s172) H172 (by decide) (by unfold lengthOf;decide)
    13 (a.config+968) 8 0 c172.fit c172.aligned (window ha he c172)
    c172.allow 7 (by decide) 968
    (by change s172.reg 13 + addr 968 = _;rw [(show s172.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode172 _ _ H172.board)
  have val172 : u64At s172.mem ((a.config+968)+0) = a.threshold.w2 := by
    rw [show s172.mem = m from mem];exact c172.value
  rw [val172] at f172 H176
  let s176 := cpuPut (cpuAdvance s172 4) 7 (addr a.threshold.w2)
  have taken176 : s176.pc + (96 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s176.pc = pcAt e 176 from H176.pc,pcAt,BitVec.add_assoc];rfl
  have cpu176 : cpuStep s176 (br 6 7 96 .BLTU) = {s176 with pc := pcAt e (if a.total.w2 < a.threshold.w2 then 272 else 180)} := by
    have eq : ((s176.reg 6).toNat < (s176.reg 7).toNat) ↔ a.total.w2 < a.threshold.w2 := by
      rw [(show s176.reg 6 = addr a.total.w2 from rfl),(show s176.reg 7 = addr a.threshold.w2 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readTotal2 he ht).bound,Nat.mod_eq_of_lt (readThreshold2 he).bound]
    change (if decide ((s176.reg 6).toNat < (s176.reg 7).toNat) then {s176 with pc := s176.pc + (96 : BitVec 13).signExtend 64} else cpuAdvance s176 4) = _
    simp only [decide_eq_true_eq,eq,taken176]
    split
    · rfl
    · exact congrArg (fun p => {s176 with pc := p}) (advanceAt (s := s176) H176.pc 4)
  obtain ⟨u180,f176,H180⟩ := branch (s := s176) H176 (by decide) (by unfold lengthOf;decide) (br 6 7 96 .BLTU)
    (by cases shape a <;> decide) (decode176 _ _ H176.board)
    (retireBltu _ s176 H176.agree H176.board 6 7 96 (by
      rw [taken176]
      apply access0_of_mod2
      rw [pcAt,pcNat H176.code (by unfold lengthOf;decide)]
      have := H176.code.aligned
      omega)) rfl _ cpu176 rfl
  generalize pcAt e (if a.total.w2 < a.threshold.w2 then 272 else 180) = pc176 at f176 H180
  let s180 := {s176 with pc := pc176}
  change Ready e (shape a) (if a.total.w2 < a.threshold.w2 then 272 else 180) u180 s180 at H180
  refine f168.pre (f172.pre (f176.pre (?_)))
  by_cases no176 : a.total.w2 < a.threshold.w2
  · rw [ite_eq_left no176] at H180 ok ⊢
    exact finish ha H180 (by decide : 47 < 2^64)
      (show Post m a 47 s168.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H180.board) (decode276 _)
  rw [ite_eq_right no176] at H180 ok ⊢
  have taken180 : s180.pc + (32 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s180.pc = pcAt e 180 from H180.pc,pcAt,BitVec.add_assoc];rfl
  have cpu180 : cpuStep s180 (br 6 7 32 .BNE) = {s180 with pc := pcAt e (if a.threshold.w2 < a.total.w2 then 212 else 184)} := by
    have eq : (s180.reg 6 ≠ s180.reg 7) ↔ a.threshold.w2 < a.total.w2 := by
      rw [(show s180.reg 6 = addr a.total.w2 from rfl),(show s180.reg 7 = addr a.threshold.w2 from rfl),ne_eq,natEq _ _ (readTotal2 he ht).bound (readThreshold2 he).bound];omega
    change (if decide (s180.reg 6 ≠ s180.reg 7) then {s180 with pc := s180.pc + (32 : BitVec 13).signExtend 64} else cpuAdvance s180 4) = _
    simp only [decide_eq_true_eq,eq,taken180]
    split
    · rfl
    · exact congrArg (fun p => {s180 with pc := p}) (advanceAt (s := s180) H180.pc 4)
  obtain ⟨u184,f180,H184⟩ := branch (s := s180) H180 (by decide) (by unfold lengthOf;decide) (br 6 7 32 .BNE)
    (by cases shape a <;> decide) (decode180 _ _ H180.board)
    (retireBne _ s180 H180.agree H180.board 6 7 32 (by decide) (H180.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu180 rfl
  generalize pcAt e (if a.threshold.w2 < a.total.w2 then 212 else 184) = pc180 at f180 H184
  let s184 := {s180 with pc := pc180}
  change Ready e (shape a) (if a.threshold.w2 < a.total.w2 then 212 else 184) u184 s184 at H184
  refine f180.pre (?_)
  by_cases no180 : a.threshold.w2 < a.total.w2
  · rw [ite_eq_left no180] at H184 ok ⊢
    exact stagePrior3 ha he ht hp s184 H184 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no180] at H184 ok ⊢
  exact stageReached1 ha he ht hp s184 H184 mem v0 v1 v2 v3 v4 ok

private theorem stageReached3 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s152 : CPU) (H152 : Ready e (shape a) 152 u s152) (mem : s152.mem = m)
    (v0 : s152.reg 10 = addr a.block)
    (v1 : s152.reg 11 = addr a.terminal)
    (v2 : s152.reg 12 = addr a.parent)
    (v3 : s152.reg 13 = addr a.config)
    (v4 : s152.reg 5 = addr (payload a))
    (ok : Post m a (resultReached3 a) m)
    : Runs e m a u s152 (pathReached3 e a) := by
  unfold pathReached3 resultReached3 at *
  have c152 := (readTotal3 he ht)
  obtain ⟨u156,f152,H156⟩ := read ha (s := s152) H152 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+88) 8 0 c152.fit c152.aligned (window ha he c152)
    c152.allow 6 (by decide) 88
    (by change s152.reg 11 + addr 88 = _;rw [(show s152.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode152 _ _ H152.board)
  have val152 : u64At s152.mem ((a.terminal+88)+0) = a.total.w3 := by
    rw [show s152.mem = m from mem];exact c152.value
  rw [val152] at f152 H156
  let s156 := cpuPut (cpuAdvance s152 4) 6 (addr a.total.w3)
  have c156 := (readThreshold3 he)
  obtain ⟨u160,f156,H160⟩ := read ha (s := s156) H156 (by decide) (by unfold lengthOf;decide)
    13 (a.config+976) 8 0 c156.fit c156.aligned (window ha he c156)
    c156.allow 7 (by decide) 976
    (by change s156.reg 13 + addr 976 = _;rw [(show s156.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode156 _ _ H156.board)
  have val156 : u64At s156.mem ((a.config+976)+0) = a.threshold.w3 := by
    rw [show s156.mem = m from mem];exact c156.value
  rw [val156] at f156 H160
  let s160 := cpuPut (cpuAdvance s156 4) 7 (addr a.threshold.w3)
  have taken160 : s160.pc + (112 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s160.pc = pcAt e 160 from H160.pc,pcAt,BitVec.add_assoc];rfl
  have cpu160 : cpuStep s160 (br 6 7 112 .BLTU) = {s160 with pc := pcAt e (if a.total.w3 < a.threshold.w3 then 272 else 164)} := by
    have eq : ((s160.reg 6).toNat < (s160.reg 7).toNat) ↔ a.total.w3 < a.threshold.w3 := by
      rw [(show s160.reg 6 = addr a.total.w3 from rfl),(show s160.reg 7 = addr a.threshold.w3 from rfl),BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readTotal3 he ht).bound,Nat.mod_eq_of_lt (readThreshold3 he).bound]
    change (if decide ((s160.reg 6).toNat < (s160.reg 7).toNat) then {s160 with pc := s160.pc + (112 : BitVec 13).signExtend 64} else cpuAdvance s160 4) = _
    simp only [decide_eq_true_eq,eq,taken160]
    split
    · rfl
    · exact congrArg (fun p => {s160 with pc := p}) (advanceAt (s := s160) H160.pc 4)
  obtain ⟨u164,f160,H164⟩ := branch (s := s160) H160 (by decide) (by unfold lengthOf;decide) (br 6 7 112 .BLTU)
    (by cases shape a <;> decide) (decode160 _ _ H160.board)
    (retireBltu _ s160 H160.agree H160.board 6 7 112 (by
      rw [taken160]
      apply access0_of_mod2
      rw [pcAt,pcNat H160.code (by unfold lengthOf;decide)]
      have := H160.code.aligned
      omega)) rfl _ cpu160 rfl
  generalize pcAt e (if a.total.w3 < a.threshold.w3 then 272 else 164) = pc160 at f160 H164
  let s164 := {s160 with pc := pc160}
  change Ready e (shape a) (if a.total.w3 < a.threshold.w3 then 272 else 164) u164 s164 at H164
  refine f152.pre (f156.pre (f160.pre (?_)))
  by_cases no160 : a.total.w3 < a.threshold.w3
  · rw [ite_eq_left no160] at H164 ok ⊢
    exact finish ha H164 (by decide : 47 < 2^64)
      (show Post m a 47 s152.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H164.board) (decode276 _)
  rw [ite_eq_right no160] at H164 ok ⊢
  have taken164 : s164.pc + (48 : BitVec 13).signExtend 64 = pcAt e 212 := by
    rw [show s164.pc = pcAt e 164 from H164.pc,pcAt,BitVec.add_assoc];rfl
  have cpu164 : cpuStep s164 (br 6 7 48 .BNE) = {s164 with pc := pcAt e (if a.threshold.w3 < a.total.w3 then 212 else 168)} := by
    have eq : (s164.reg 6 ≠ s164.reg 7) ↔ a.threshold.w3 < a.total.w3 := by
      rw [(show s164.reg 6 = addr a.total.w3 from rfl),(show s164.reg 7 = addr a.threshold.w3 from rfl),ne_eq,natEq _ _ (readTotal3 he ht).bound (readThreshold3 he).bound];omega
    change (if decide (s164.reg 6 ≠ s164.reg 7) then {s164 with pc := s164.pc + (48 : BitVec 13).signExtend 64} else cpuAdvance s164 4) = _
    simp only [decide_eq_true_eq,eq,taken164]
    split
    · rfl
    · exact congrArg (fun p => {s164 with pc := p}) (advanceAt (s := s164) H164.pc 4)
  obtain ⟨u168,f164,H168⟩ := branch (s := s164) H164 (by decide) (by unfold lengthOf;decide) (br 6 7 48 .BNE)
    (by cases shape a <;> decide) (decode164 _ _ H164.board)
    (retireBne _ s164 H164.agree H164.board 6 7 48 (by decide) (H164.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu164 rfl
  generalize pcAt e (if a.threshold.w3 < a.total.w3 then 212 else 168) = pc164 at f164 H168
  let s168 := {s164 with pc := pc164}
  change Ready e (shape a) (if a.threshold.w3 < a.total.w3 then 212 else 168) u168 s168 at H168
  refine f164.pre (?_)
  by_cases no164 : a.threshold.w3 < a.total.w3
  · rw [ite_eq_left no164] at H168 ok ⊢
    exact stagePrior3 ha he ht hp s168 H168 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no164] at H168 ok ⊢
  exact stageReached2 ha he ht hp s168 H168 mem v0 v1 v2 v3 v4 ok

private theorem stageSecond3 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s140 : CPU) (H140 : Ready e (shape a) 140 u s140) (mem : s140.mem = m)
    (v0 : s140.reg 10 = addr a.block)
    (v1 : s140.reg 11 = addr a.terminal)
    (v2 : s140.reg 12 = addr a.parent)
    (v3 : s140.reg 13 = addr a.config)
    (v4 : s140.reg 5 = addr (payload a))
    (ok : Post m a (resultSecond3 a) m)
    : Runs e m a u s140 (pathSecond3 e a) := by
  unfold pathSecond3 resultSecond3 at *
  have c140 := (readLinkHash3 he ht)
  obtain ⟨u144,f140,H144⟩ := read ha (s := s140) H140 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+56) 8 0 c140.fit c140.aligned (window ha he c140)
    c140.allow 6 (by decide) 56
    (by change s140.reg 11 + addr 56 = _;rw [(show s140.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode140 _ _ H140.board)
  have val140 : u64At s140.mem ((a.terminal+56)+0) = a.linkHash.w3 := by
    rw [show s140.mem = m from mem];exact c140.value
  rw [val140] at f140 H144
  let s144 := cpuPut (cpuAdvance s140 4) 6 (addr a.linkHash.w3)
  have c144 := (readPriorHash3 he hp)
  obtain ⟨u148,f144,H148⟩ := read ha (s := s144) H144 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+24) 8 0 c144.fit c144.aligned (window ha he c144)
    c144.allow 7 (by decide) 24
    (by change s144.reg 12 + addr 24 = _;rw [(show s144.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode144 _ _ H144.board)
  have val144 : u64At s144.mem ((a.parent+24)+0) = a.priorHash.w3 := by
    rw [show s144.mem = m from mem];exact c144.value
  rw [val144] at f144 H148
  let s148 := cpuPut (cpuAdvance s144 4) 7 (addr a.priorHash.w3)
  have taken148 : s148.pc + (124 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s148.pc = pcAt e 148 from H148.pc,pcAt,BitVec.add_assoc];rfl
  have cpu148 : cpuStep s148 (br 6 7 124 .BNE) = {s148 with pc := pcAt e (if a.linkHash.w3 ≠ a.priorHash.w3 then 272 else 152)} := by
    have eq : (s148.reg 6 ≠ s148.reg 7) ↔ a.linkHash.w3 ≠ a.priorHash.w3 := by
      rw [(show s148.reg 6 = addr a.linkHash.w3 from rfl),(show s148.reg 7 = addr a.priorHash.w3 from rfl),ne_eq,natEq _ _ (readLinkHash3 he ht).bound (readPriorHash3 he hp).bound]
    change (if decide (s148.reg 6 ≠ s148.reg 7) then {s148 with pc := s148.pc + (124 : BitVec 13).signExtend 64} else cpuAdvance s148 4) = _
    simp only [decide_eq_true_eq,eq,taken148]
    split
    · rfl
    · exact congrArg (fun p => {s148 with pc := p}) (advanceAt (s := s148) H148.pc 4)
  obtain ⟨u152,f148,H152⟩ := branch (s := s148) H148 (by decide) (by unfold lengthOf;decide) (br 6 7 124 .BNE)
    (by cases shape a <;> decide) (decode148 _ _ H148.board)
    (retireBne _ s148 H148.agree H148.board 6 7 124 (by decide) (H148.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu148 rfl
  generalize pcAt e (if a.linkHash.w3 ≠ a.priorHash.w3 then 272 else 152) = pc148 at f148 H152
  let s152 := {s148 with pc := pc148}
  change Ready e (shape a) (if a.linkHash.w3 ≠ a.priorHash.w3 then 272 else 152) u152 s152 at H152
  refine f140.pre (f144.pre (f148.pre (?_)))
  by_cases no148 : a.linkHash.w3 ≠ a.priorHash.w3
  · rw [ite_eq_left no148] at H152 ok ⊢
    exact finish ha H152 (by decide : 47 < 2^64)
      (show Post m a 47 s140.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H152.board) (decode276 _)
  rw [ite_eq_right no148] at H152 ok ⊢
  exact stageReached3 ha he ht hp s152 H152 mem v0 v1 v2 v3 v4 ok

private theorem stageSecond2 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s128 : CPU) (H128 : Ready e (shape a) 128 u s128) (mem : s128.mem = m)
    (v0 : s128.reg 10 = addr a.block)
    (v1 : s128.reg 11 = addr a.terminal)
    (v2 : s128.reg 12 = addr a.parent)
    (v3 : s128.reg 13 = addr a.config)
    (v4 : s128.reg 5 = addr (payload a))
    (ok : Post m a (resultSecond2 a) m)
    : Runs e m a u s128 (pathSecond2 e a) := by
  unfold pathSecond2 resultSecond2 at *
  have c128 := (readLinkHash2 he ht)
  obtain ⟨u132,f128,H132⟩ := read ha (s := s128) H128 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+48) 8 0 c128.fit c128.aligned (window ha he c128)
    c128.allow 6 (by decide) 48
    (by change s128.reg 11 + addr 48 = _;rw [(show s128.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode128 _ _ H128.board)
  have val128 : u64At s128.mem ((a.terminal+48)+0) = a.linkHash.w2 := by
    rw [show s128.mem = m from mem];exact c128.value
  rw [val128] at f128 H132
  let s132 := cpuPut (cpuAdvance s128 4) 6 (addr a.linkHash.w2)
  have c132 := (readPriorHash2 he hp)
  obtain ⟨u136,f132,H136⟩ := read ha (s := s132) H132 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+16) 8 0 c132.fit c132.aligned (window ha he c132)
    c132.allow 7 (by decide) 16
    (by change s132.reg 12 + addr 16 = _;rw [(show s132.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode132 _ _ H132.board)
  have val132 : u64At s132.mem ((a.parent+16)+0) = a.priorHash.w2 := by
    rw [show s132.mem = m from mem];exact c132.value
  rw [val132] at f132 H136
  let s136 := cpuPut (cpuAdvance s132 4) 7 (addr a.priorHash.w2)
  have taken136 : s136.pc + (136 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s136.pc = pcAt e 136 from H136.pc,pcAt,BitVec.add_assoc];rfl
  have cpu136 : cpuStep s136 (br 6 7 136 .BNE) = {s136 with pc := pcAt e (if a.linkHash.w2 ≠ a.priorHash.w2 then 272 else 140)} := by
    have eq : (s136.reg 6 ≠ s136.reg 7) ↔ a.linkHash.w2 ≠ a.priorHash.w2 := by
      rw [(show s136.reg 6 = addr a.linkHash.w2 from rfl),(show s136.reg 7 = addr a.priorHash.w2 from rfl),ne_eq,natEq _ _ (readLinkHash2 he ht).bound (readPriorHash2 he hp).bound]
    change (if decide (s136.reg 6 ≠ s136.reg 7) then {s136 with pc := s136.pc + (136 : BitVec 13).signExtend 64} else cpuAdvance s136 4) = _
    simp only [decide_eq_true_eq,eq,taken136]
    split
    · rfl
    · exact congrArg (fun p => {s136 with pc := p}) (advanceAt (s := s136) H136.pc 4)
  obtain ⟨u140,f136,H140⟩ := branch (s := s136) H136 (by decide) (by unfold lengthOf;decide) (br 6 7 136 .BNE)
    (by cases shape a <;> decide) (decode136 _ _ H136.board)
    (retireBne _ s136 H136.agree H136.board 6 7 136 (by decide) (H136.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu136 rfl
  generalize pcAt e (if a.linkHash.w2 ≠ a.priorHash.w2 then 272 else 140) = pc136 at f136 H140
  let s140 := {s136 with pc := pc136}
  change Ready e (shape a) (if a.linkHash.w2 ≠ a.priorHash.w2 then 272 else 140) u140 s140 at H140
  refine f128.pre (f132.pre (f136.pre (?_)))
  by_cases no136 : a.linkHash.w2 ≠ a.priorHash.w2
  · rw [ite_eq_left no136] at H140 ok ⊢
    exact finish ha H140 (by decide : 47 < 2^64)
      (show Post m a 47 s128.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H140.board) (decode276 _)
  rw [ite_eq_right no136] at H140 ok ⊢
  exact stageSecond3 ha he ht hp s140 H140 mem v0 v1 v2 v3 v4 ok

private theorem stageSecond1 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s116 : CPU) (H116 : Ready e (shape a) 116 u s116) (mem : s116.mem = m)
    (v0 : s116.reg 10 = addr a.block)
    (v1 : s116.reg 11 = addr a.terminal)
    (v2 : s116.reg 12 = addr a.parent)
    (v3 : s116.reg 13 = addr a.config)
    (v4 : s116.reg 5 = addr (payload a))
    (ok : Post m a (resultSecond1 a) m)
    : Runs e m a u s116 (pathSecond1 e a) := by
  unfold pathSecond1 resultSecond1 at *
  have c116 := (readLinkHash1 he ht)
  obtain ⟨u120,f116,H120⟩ := read ha (s := s116) H116 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+40) 8 0 c116.fit c116.aligned (window ha he c116)
    c116.allow 6 (by decide) 40
    (by change s116.reg 11 + addr 40 = _;rw [(show s116.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode116 _ _ H116.board)
  have val116 : u64At s116.mem ((a.terminal+40)+0) = a.linkHash.w1 := by
    rw [show s116.mem = m from mem];exact c116.value
  rw [val116] at f116 H120
  let s120 := cpuPut (cpuAdvance s116 4) 6 (addr a.linkHash.w1)
  have c120 := (readPriorHash1 he hp)
  obtain ⟨u124,f120,H124⟩ := read ha (s := s120) H120 (by decide) (by unfold lengthOf;decide)
    12 (a.parent+8) 8 0 c120.fit c120.aligned (window ha he c120)
    c120.allow 7 (by decide) 8
    (by change s120.reg 12 + addr 8 = _;rw [(show s120.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode120 _ _ H120.board)
  have val120 : u64At s120.mem ((a.parent+8)+0) = a.priorHash.w1 := by
    rw [show s120.mem = m from mem];exact c120.value
  rw [val120] at f120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr a.priorHash.w1)
  have taken124 : s124.pc + (148 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s124.pc = pcAt e 124 from H124.pc,pcAt,BitVec.add_assoc];rfl
  have cpu124 : cpuStep s124 (br 6 7 148 .BNE) = {s124 with pc := pcAt e (if a.linkHash.w1 ≠ a.priorHash.w1 then 272 else 128)} := by
    have eq : (s124.reg 6 ≠ s124.reg 7) ↔ a.linkHash.w1 ≠ a.priorHash.w1 := by
      rw [(show s124.reg 6 = addr a.linkHash.w1 from rfl),(show s124.reg 7 = addr a.priorHash.w1 from rfl),ne_eq,natEq _ _ (readLinkHash1 he ht).bound (readPriorHash1 he hp).bound]
    change (if decide (s124.reg 6 ≠ s124.reg 7) then {s124 with pc := s124.pc + (148 : BitVec 13).signExtend 64} else cpuAdvance s124 4) = _
    simp only [decide_eq_true_eq,eq,taken124]
    split
    · rfl
    · exact congrArg (fun p => {s124 with pc := p}) (advanceAt (s := s124) H124.pc 4)
  obtain ⟨u128,f124,H128⟩ := branch (s := s124) H124 (by decide) (by unfold lengthOf;decide) (br 6 7 148 .BNE)
    (by cases shape a <;> decide) (decode124 _ _ H124.board)
    (retireBne _ s124 H124.agree H124.board 6 7 148 (by decide) (H124.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu124 rfl
  generalize pcAt e (if a.linkHash.w1 ≠ a.priorHash.w1 then 272 else 128) = pc124 at f124 H128
  let s128 := {s124 with pc := pc124}
  change Ready e (shape a) (if a.linkHash.w1 ≠ a.priorHash.w1 then 272 else 128) u128 s128 at H128
  refine f116.pre (f120.pre (f124.pre (?_)))
  by_cases no124 : a.linkHash.w1 ≠ a.priorHash.w1
  · rw [ite_eq_left no124] at H128 ok ⊢
    exact finish ha H128 (by decide : 47 < 2^64)
      (show Post m a 47 s116.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H128.board) (decode276 _)
  rw [ite_eq_right no124] at H128 ok ⊢
  exact stageSecond2 ha he ht hp s128 H128 mem v0 v1 v2 v3 v4 ok

private theorem stageSecond0 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s104 : CPU) (H104 : Ready e (shape a) 104 u s104) (mem : s104.mem = m)
    (v0 : s104.reg 10 = addr a.block)
    (v1 : s104.reg 11 = addr a.terminal)
    (v2 : s104.reg 12 = addr a.parent)
    (v3 : s104.reg 13 = addr a.config)
    (v4 : s104.reg 5 = addr (payload a))
    (ok : Post m a (resultSecond0 a) m)
    : Runs e m a u s104 (pathSecond0 e a) := by
  unfold pathSecond0 resultSecond0 at *
  have c104 := (readLinkHash0 he ht)
  obtain ⟨u108,f104,H108⟩ := read ha (s := s104) H104 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+32) 8 0 c104.fit c104.aligned (window ha he c104)
    c104.allow 6 (by decide) 32
    (by change s104.reg 11 + addr 32 = _;rw [(show s104.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode104 _ _ H104.board)
  have val104 : u64At s104.mem ((a.terminal+32)+0) = a.linkHash.w0 := by
    rw [show s104.mem = m from mem];exact c104.value
  rw [val104] at f104 H108
  let s108 := cpuPut (cpuAdvance s104 4) 6 (addr a.linkHash.w0)
  have c108 := (readPriorHash0 he hp)
  obtain ⟨u112,f108,H112⟩ := read ha (s := s108) H108 (by decide) (by unfold lengthOf;decide)
    12 a.parent 8 0 c108.fit c108.aligned (window ha he c108)
    c108.allow 7 (by decide) 0
    (by change s108.reg 12 + addr 0 = _;rw [(show s108.reg 12 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode108 _ _ H108.board)
  have val108 : u64At s108.mem (a.parent+0) = a.priorHash.w0 := by
    rw [show s108.mem = m from mem];exact c108.value
  rw [val108] at f108 H112
  let s112 := cpuPut (cpuAdvance s108 4) 7 (addr a.priorHash.w0)
  have taken112 : s112.pc + (160 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s112.pc = pcAt e 112 from H112.pc,pcAt,BitVec.add_assoc];rfl
  have cpu112 : cpuStep s112 (br 6 7 160 .BNE) = {s112 with pc := pcAt e (if a.linkHash.w0 ≠ a.priorHash.w0 then 272 else 116)} := by
    have eq : (s112.reg 6 ≠ s112.reg 7) ↔ a.linkHash.w0 ≠ a.priorHash.w0 := by
      rw [(show s112.reg 6 = addr a.linkHash.w0 from rfl),(show s112.reg 7 = addr a.priorHash.w0 from rfl),ne_eq,natEq _ _ (readLinkHash0 he ht).bound (readPriorHash0 he hp).bound]
    change (if decide (s112.reg 6 ≠ s112.reg 7) then {s112 with pc := s112.pc + (160 : BitVec 13).signExtend 64} else cpuAdvance s112 4) = _
    simp only [decide_eq_true_eq,eq,taken112]
    split
    · rfl
    · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) H112.pc 4)
  obtain ⟨u116,f112,H116⟩ := branch (s := s112) H112 (by decide) (by unfold lengthOf;decide) (br 6 7 160 .BNE)
    (by cases shape a <;> decide) (decode112 _ _ H112.board)
    (retireBne _ s112 H112.agree H112.board 6 7 160 (by decide) (H112.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu112 rfl
  generalize pcAt e (if a.linkHash.w0 ≠ a.priorHash.w0 then 272 else 116) = pc112 at f112 H116
  let s116 := {s112 with pc := pc112}
  change Ready e (shape a) (if a.linkHash.w0 ≠ a.priorHash.w0 then 272 else 116) u116 s116 at H116
  refine f104.pre (f108.pre (f112.pre (?_)))
  by_cases no112 : a.linkHash.w0 ≠ a.priorHash.w0
  · rw [ite_eq_left no112] at H116 ok ⊢
    exact finish ha H116 (by decide : 47 < 2^64)
      (show Post m a 47 s104.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H116.board) (decode276 _)
  rw [ite_eq_right no112] at H116 ok ⊢
  exact stageSecond1 ha he ht hp s116 H116 mem v0 v1 v2 v3 v4 ok

private theorem stageFirst3 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s92 : CPU) (H92 : Ready e (shape a) 92 u s92) (mem : s92.mem = m)
    (v0 : s92.reg 10 = addr a.block)
    (v1 : s92.reg 11 = addr a.terminal)
    (v2 : s92.reg 12 = addr a.parent)
    (v3 : s92.reg 13 = addr a.config)
    (v4 : s92.reg 5 = addr (payload a))
    (ok : Post m a (resultFirst3 a) m)
    : Runs e m a u s92 (pathFirst3 e a) := by
  unfold pathFirst3 resultFirst3 at *
  have c92 := (readPayloadHash3 he)
  obtain ⟨u96,f92,H96⟩ := read ha (s := s92) H92 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+32) 8 0 c92.fit c92.aligned (window ha he c92)
    c92.allow 6 (by decide) 32
    (by change s92.reg 5 + addr 32 = _;rw [(show s92.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode92 _ _ H92.board)
  have val92 : u64At s92.mem (((payload a)+32)+0) = a.payloadHash.w3 := by
    rw [show s92.mem = m from mem];exact c92.value
  rw [val92] at f92 H96
  let s96 := cpuPut (cpuAdvance s92 4) 6 (addr a.payloadHash.w3)
  have c96 := (readTerminalHash3 he ht)
  obtain ⟨u100,f96,H100⟩ := read ha (s := s96) H96 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+24) 8 0 c96.fit c96.aligned (window ha he c96)
    c96.allow 7 (by decide) 24
    (by change s96.reg 11 + addr 24 = _;rw [(show s96.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode96 _ _ H96.board)
  have val96 : u64At s96.mem ((a.terminal+24)+0) = a.terminalHash.w3 := by
    rw [show s96.mem = m from mem];exact c96.value
  rw [val96] at f96 H100
  let s100 := cpuPut (cpuAdvance s96 4) 7 (addr a.terminalHash.w3)
  have taken100 : s100.pc + (172 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s100.pc = pcAt e 100 from H100.pc,pcAt,BitVec.add_assoc];rfl
  have cpu100 : cpuStep s100 (br 6 7 172 .BNE) = {s100 with pc := pcAt e (if a.payloadHash.w3 ≠ a.terminalHash.w3 then 272 else 104)} := by
    have eq : (s100.reg 6 ≠ s100.reg 7) ↔ a.payloadHash.w3 ≠ a.terminalHash.w3 := by
      rw [(show s100.reg 6 = addr a.payloadHash.w3 from rfl),(show s100.reg 7 = addr a.terminalHash.w3 from rfl),ne_eq,natEq _ _ (readPayloadHash3 he).bound (readTerminalHash3 he ht).bound]
    change (if decide (s100.reg 6 ≠ s100.reg 7) then {s100 with pc := s100.pc + (172 : BitVec 13).signExtend 64} else cpuAdvance s100 4) = _
    simp only [decide_eq_true_eq,eq,taken100]
    split
    · rfl
    · exact congrArg (fun p => {s100 with pc := p}) (advanceAt (s := s100) H100.pc 4)
  obtain ⟨u104,f100,H104⟩ := branch (s := s100) H100 (by decide) (by unfold lengthOf;decide) (br 6 7 172 .BNE)
    (by cases shape a <;> decide) (decode100 _ _ H100.board)
    (retireBne _ s100 H100.agree H100.board 6 7 172 (by decide) (H100.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu100 rfl
  generalize pcAt e (if a.payloadHash.w3 ≠ a.terminalHash.w3 then 272 else 104) = pc100 at f100 H104
  let s104 := {s100 with pc := pc100}
  change Ready e (shape a) (if a.payloadHash.w3 ≠ a.terminalHash.w3 then 272 else 104) u104 s104 at H104
  refine f92.pre (f96.pre (f100.pre (?_)))
  by_cases no100 : a.payloadHash.w3 ≠ a.terminalHash.w3
  · rw [ite_eq_left no100] at H104 ok ⊢
    exact finish ha H104 (by decide : 47 < 2^64)
      (show Post m a 47 s92.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H104.board) (decode276 _)
  rw [ite_eq_right no100] at H104 ok ⊢
  exact stageSecond0 ha he ht hp s104 H104 mem v0 v1 v2 v3 v4 ok

private theorem stageFirst2 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s80 : CPU) (H80 : Ready e (shape a) 80 u s80) (mem : s80.mem = m)
    (v0 : s80.reg 10 = addr a.block)
    (v1 : s80.reg 11 = addr a.terminal)
    (v2 : s80.reg 12 = addr a.parent)
    (v3 : s80.reg 13 = addr a.config)
    (v4 : s80.reg 5 = addr (payload a))
    (ok : Post m a (resultFirst2 a) m)
    : Runs e m a u s80 (pathFirst2 e a) := by
  unfold pathFirst2 resultFirst2 at *
  have c80 := (readPayloadHash2 he)
  obtain ⟨u84,f80,H84⟩ := read ha (s := s80) H80 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+24) 8 0 c80.fit c80.aligned (window ha he c80)
    c80.allow 6 (by decide) 24
    (by change s80.reg 5 + addr 24 = _;rw [(show s80.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode80 _ _ H80.board)
  have val80 : u64At s80.mem (((payload a)+24)+0) = a.payloadHash.w2 := by
    rw [show s80.mem = m from mem];exact c80.value
  rw [val80] at f80 H84
  let s84 := cpuPut (cpuAdvance s80 4) 6 (addr a.payloadHash.w2)
  have c84 := (readTerminalHash2 he ht)
  obtain ⟨u88,f84,H88⟩ := read ha (s := s84) H84 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+16) 8 0 c84.fit c84.aligned (window ha he c84)
    c84.allow 7 (by decide) 16
    (by change s84.reg 11 + addr 16 = _;rw [(show s84.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode84 _ _ H84.board)
  have val84 : u64At s84.mem ((a.terminal+16)+0) = a.terminalHash.w2 := by
    rw [show s84.mem = m from mem];exact c84.value
  rw [val84] at f84 H88
  let s88 := cpuPut (cpuAdvance s84 4) 7 (addr a.terminalHash.w2)
  have taken88 : s88.pc + (184 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu88 : cpuStep s88 (br 6 7 184 .BNE) = {s88 with pc := pcAt e (if a.payloadHash.w2 ≠ a.terminalHash.w2 then 272 else 92)} := by
    have eq : (s88.reg 6 ≠ s88.reg 7) ↔ a.payloadHash.w2 ≠ a.terminalHash.w2 := by
      rw [(show s88.reg 6 = addr a.payloadHash.w2 from rfl),(show s88.reg 7 = addr a.terminalHash.w2 from rfl),ne_eq,natEq _ _ (readPayloadHash2 he).bound (readTerminalHash2 he ht).bound]
    change (if decide (s88.reg 6 ≠ s88.reg 7) then {s88 with pc := s88.pc + (184 : BitVec 13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,eq,taken88]
    split
    · rfl
    · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
  obtain ⟨u92,f88,H92⟩ := branch (s := s88) H88 (by decide) (by unfold lengthOf;decide) (br 6 7 184 .BNE)
    (by cases shape a <;> decide) (decode88 _ _ H88.board)
    (retireBne _ s88 H88.agree H88.board 6 7 184 (by decide) (H88.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu88 rfl
  generalize pcAt e (if a.payloadHash.w2 ≠ a.terminalHash.w2 then 272 else 92) = pc88 at f88 H92
  let s92 := {s88 with pc := pc88}
  change Ready e (shape a) (if a.payloadHash.w2 ≠ a.terminalHash.w2 then 272 else 92) u92 s92 at H92
  refine f80.pre (f84.pre (f88.pre (?_)))
  by_cases no88 : a.payloadHash.w2 ≠ a.terminalHash.w2
  · rw [ite_eq_left no88] at H92 ok ⊢
    exact finish ha H92 (by decide : 47 < 2^64)
      (show Post m a 47 s80.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H92.board) (decode276 _)
  rw [ite_eq_right no88] at H92 ok ⊢
  exact stageFirst3 ha he ht hp s92 H92 mem v0 v1 v2 v3 v4 ok

private theorem stageFirst1 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s68 : CPU) (H68 : Ready e (shape a) 68 u s68) (mem : s68.mem = m)
    (v0 : s68.reg 10 = addr a.block)
    (v1 : s68.reg 11 = addr a.terminal)
    (v2 : s68.reg 12 = addr a.parent)
    (v3 : s68.reg 13 = addr a.config)
    (v4 : s68.reg 5 = addr (payload a))
    (ok : Post m a (resultFirst1 a) m)
    : Runs e m a u s68 (pathFirst1 e a) := by
  unfold pathFirst1 resultFirst1 at *
  have c68 := (readPayloadHash1 he)
  obtain ⟨u72,f68,H72⟩ := read ha (s := s68) H68 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+16) 8 0 c68.fit c68.aligned (window ha he c68)
    c68.allow 6 (by decide) 16
    (by change s68.reg 5 + addr 16 = _;rw [(show s68.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode68 _ _ H68.board)
  have val68 : u64At s68.mem (((payload a)+16)+0) = a.payloadHash.w1 := by
    rw [show s68.mem = m from mem];exact c68.value
  rw [val68] at f68 H72
  let s72 := cpuPut (cpuAdvance s68 4) 6 (addr a.payloadHash.w1)
  have c72 := (readTerminalHash1 he ht)
  obtain ⟨u76,f72,H76⟩ := read ha (s := s72) H72 (by decide) (by unfold lengthOf;decide)
    11 (a.terminal+8) 8 0 c72.fit c72.aligned (window ha he c72)
    c72.allow 7 (by decide) 8
    (by change s72.reg 11 + addr 8 = _;rw [(show s72.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode72 _ _ H72.board)
  have val72 : u64At s72.mem ((a.terminal+8)+0) = a.terminalHash.w1 := by
    rw [show s72.mem = m from mem];exact c72.value
  rw [val72] at f72 H76
  let s76 := cpuPut (cpuAdvance s72 4) 7 (addr a.terminalHash.w1)
  have taken76 : s76.pc + (196 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu76 : cpuStep s76 (br 6 7 196 .BNE) = {s76 with pc := pcAt e (if a.payloadHash.w1 ≠ a.terminalHash.w1 then 272 else 80)} := by
    have eq : (s76.reg 6 ≠ s76.reg 7) ↔ a.payloadHash.w1 ≠ a.terminalHash.w1 := by
      rw [(show s76.reg 6 = addr a.payloadHash.w1 from rfl),(show s76.reg 7 = addr a.terminalHash.w1 from rfl),ne_eq,natEq _ _ (readPayloadHash1 he).bound (readTerminalHash1 he ht).bound]
    change (if decide (s76.reg 6 ≠ s76.reg 7) then {s76 with pc := s76.pc + (196 : BitVec 13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,eq,taken76]
    split
    · rfl
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
  obtain ⟨u80,f76,H80⟩ := branch (s := s76) H76 (by decide) (by unfold lengthOf;decide) (br 6 7 196 .BNE)
    (by cases shape a <;> decide) (decode76 _ _ H76.board)
    (retireBne _ s76 H76.agree H76.board 6 7 196 (by decide) (H76.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu76 rfl
  generalize pcAt e (if a.payloadHash.w1 ≠ a.terminalHash.w1 then 272 else 80) = pc76 at f76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e (shape a) (if a.payloadHash.w1 ≠ a.terminalHash.w1 then 272 else 80) u80 s80 at H80
  refine f68.pre (f72.pre (f76.pre (?_)))
  by_cases no76 : a.payloadHash.w1 ≠ a.terminalHash.w1
  · rw [ite_eq_left no76] at H80 ok ⊢
    exact finish ha H80 (by decide : 47 < 2^64)
      (show Post m a 47 s68.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H80.board) (decode276 _)
  rw [ite_eq_right no76] at H80 ok ⊢
  exact stageFirst2 ha he ht hp s80 H80 mem v0 v1 v2 v3 v4 ok

private theorem stageFirst0 (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s56 : CPU) (H56 : Ready e (shape a) 56 u s56) (mem : s56.mem = m)
    (v0 : s56.reg 10 = addr a.block)
    (v1 : s56.reg 11 = addr a.terminal)
    (v2 : s56.reg 12 = addr a.parent)
    (v3 : s56.reg 13 = addr a.config)
    (v4 : s56.reg 5 = addr (payload a))
    (ok : Post m a (resultFirst0 a) m)
    : Runs e m a u s56 (pathFirst0 e a) := by
  unfold pathFirst0 resultFirst0 at *
  have c56 := (readPayloadHash0 he)
  obtain ⟨u60,f56,H60⟩ := read ha (s := s56) H56 (by decide) (by unfold lengthOf;decide)
    5 ((payload a)+8) 8 0 c56.fit c56.aligned (window ha he c56)
    c56.allow 6 (by decide) 8
    (by change s56.reg 5 + addr 8 = _;rw [(show s56.reg 5 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode56 _ _ H56.board)
  have val56 : u64At s56.mem (((payload a)+8)+0) = a.payloadHash.w0 := by
    rw [show s56.mem = m from mem];exact c56.value
  rw [val56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr a.payloadHash.w0)
  have c60 := (readTerminalHash0 he ht)
  obtain ⟨u64,f60,H64⟩ := read ha (s := s60) H60 (by decide) (by unfold lengthOf;decide)
    11 a.terminal 8 0 c60.fit c60.aligned (window ha he c60)
    c60.allow 7 (by decide) 0
    (by change s60.reg 11 + addr 0 = _;rw [(show s60.reg 11 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode60 _ _ H60.board)
  have val60 : u64At s60.mem (a.terminal+0) = a.terminalHash.w0 := by
    rw [show s60.mem = m from mem];exact c60.value
  rw [val60] at f60 H64
  let s64 := cpuPut (cpuAdvance s60 4) 7 (addr a.terminalHash.w0)
  have taken64 : s64.pc + (208 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
  have cpu64 : cpuStep s64 (br 6 7 208 .BNE) = {s64 with pc := pcAt e (if a.payloadHash.w0 ≠ a.terminalHash.w0 then 272 else 68)} := by
    have eq : (s64.reg 6 ≠ s64.reg 7) ↔ a.payloadHash.w0 ≠ a.terminalHash.w0 := by
      rw [(show s64.reg 6 = addr a.payloadHash.w0 from rfl),(show s64.reg 7 = addr a.terminalHash.w0 from rfl),ne_eq,natEq _ _ (readPayloadHash0 he).bound (readTerminalHash0 he ht).bound]
    change (if decide (s64.reg 6 ≠ s64.reg 7) then {s64 with pc := s64.pc + (208 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [decide_eq_true_eq,eq,taken64]
    split
    · rfl
    · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 6 7 208 .BNE)
    (by cases shape a <;> decide) (decode64 _ _ H64.board)
    (retireBne _ s64 H64.agree H64.board 6 7 208 (by decide) (H64.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu64 rfl
  generalize pcAt e (if a.payloadHash.w0 ≠ a.terminalHash.w0 then 272 else 68) = pc64 at f64 H68
  let s68 := {s64 with pc := pc64}
  change Ready e (shape a) (if a.payloadHash.w0 ≠ a.terminalHash.w0 then 272 else 68) u68 s68 at H68
  refine f56.pre (f60.pre (f64.pre (?_)))
  by_cases no64 : a.payloadHash.w0 ≠ a.terminalHash.w0
  · rw [ite_eq_left no64] at H68 ok ⊢
    exact finish ha H68 (by decide : 47 < 2^64)
      (show Post m a 47 s56.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H68.board) (decode276 _)
  rw [ite_eq_right no64] at H68 ok ⊢
  exact stageFirst1 ha he ht hp s68 H68 mem v0 v1 v2 v3 v4 ok

private theorem stageParentPresent (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0)
    (s52 : CPU) (H52 : Ready e (shape a) 52 u s52) (mem : s52.mem = m)
    (v0 : s52.reg 10 = addr a.block)
    (v1 : s52.reg 11 = addr a.terminal)
    (v2 : s52.reg 12 = addr a.parent)
    (v3 : s52.reg 13 = addr a.config)
    (v4 : s52.reg 5 = addr (payload a))
    (ok : Post m a (resultParentPresent a) m)
    : Runs e m a u s52 (pathParentPresent e a) := by
  unfold pathParentPresent resultParentPresent at *
  have taken52 : s52.pc + (220 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s52.pc = pcAt e 52 from H52.pc,pcAt,BitVec.add_assoc];rfl
  have cpu52 : cpuStep s52 (br 12 0 220 .BEQ) = {s52 with pc := pcAt e (if a.parent = 0 then 272 else 56)} := by
    have eq : (s52.reg 12 = 0#64) ↔ a.parent = 0 := by
      rw [(show s52.reg 12 = addr a.parent from v2)];exact (natEq _ _ (parentBound he) (show 0 < 2^64 by decide))
    change (if decide (s52.reg 12 = 0#64) then {s52 with pc := s52.pc + (220 : BitVec 13).signExtend 64} else cpuAdvance s52 4) = _
    simp only [decide_eq_true_eq,eq,taken52]
    split
    · rfl
    · exact congrArg (fun p => {s52 with pc := p}) (advanceAt (s := s52) H52.pc 4)
  obtain ⟨u56,f52,H56⟩ := branch (s := s52) H52 (by decide) (by unfold lengthOf;decide) (br 12 0 220 .BEQ)
    (by cases shape a <;> decide) (decode52 _ _ H52.board)
    (retireBeq _ s52 H52.agree H52.board 12 0 220 (by decide) (H52.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu52 rfl
  generalize pcAt e (if a.parent = 0 then 272 else 56) = pc52 at f52 H56
  let s56 := {s52 with pc := pc52}
  change Ready e (shape a) (if a.parent = 0 then 272 else 56) u56 s56 at H56
  refine f52.pre (?_)
  by_cases hp : a.parent = 0
  · rw [ite_eq_left hp] at H56 ok ⊢
    exact finish ha H56 (by decide : 47 < 2^64)
      (show Post m a 47 s52.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H56.board) (decode276 _)
  rw [ite_eq_right hp] at H56 ok ⊢
  exact stageFirst0 ha he ht hp s56 H56 mem v0 v1 v2 v3 v4 ok

private theorem stageBlockPresent (ha : admitted e m a) (he : Entry m a)
    (s48 : CPU) (H48 : Ready e (shape a) 48 u s48) (mem : s48.mem = m)
    (v0 : s48.reg 10 = addr a.block)
    (v1 : s48.reg 11 = addr a.terminal)
    (v2 : s48.reg 12 = addr a.parent)
    (v3 : s48.reg 13 = addr a.config)
    (v4 : s48.reg 5 = addr (payload a))
    (ok : Post m a (resultBlockPresent a) m)
    : Runs e m a u s48 (pathBlockPresent e a) := by
  unfold pathBlockPresent resultBlockPresent at *
  have taken48 : s48.pc + (224 : BitVec 13).signExtend 64 = pcAt e 272 := by
    rw [show s48.pc = pcAt e 48 from H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 11 0 224 .BEQ) = {s48 with pc := pcAt e (if a.terminal = 0 then 272 else 52)} := by
    have eq : (s48.reg 11 = 0#64) ↔ a.terminal = 0 := by
      rw [(show s48.reg 11 = addr a.terminal from v1)];exact (natEq _ _ (terminalBound he) (show 0 < 2^64 by decide))
    change (if decide (s48.reg 11 = 0#64) then {s48 with pc := s48.pc + (224 : BitVec 13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,eq,taken48]
    split
    · rfl
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u52,f48,H52⟩ := branch (s := s48) H48 (by decide) (by unfold lengthOf;decide) (br 11 0 224 .BEQ)
    (by cases shape a <;> decide) (decode48 _ _ H48.board)
    (retireBeq _ s48 H48.agree H48.board 11 0 224 (by decide) (H48.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu48 rfl
  generalize pcAt e (if a.terminal = 0 then 272 else 52) = pc48 at f48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e (shape a) (if a.terminal = 0 then 272 else 52) u52 s52 at H52
  refine f48.pre (?_)
  by_cases ht : a.terminal = 0
  · rw [ite_eq_left ht] at H52 ok ⊢
    exact finish ha H52 (by decide : 47 < 2^64)
      (show Post m a 47 s48.mem by rw [mem];exact ok) (by decide) (by unfold lengthOf;decide)
      (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 47) rfl
      (decode272 _ _ H52.board) (decode276 _)
  rw [ite_eq_right ht] at H52 ok ⊢
  exact stageParentPresent ha he ht s52 H52 mem v0 v1 v2 v3 v4 ok

private theorem stageHash3 (ha : admitted e m a) (he : Entry m a)
    (s40 : CPU) (H40 : Ready e (shape a) 40 u s40) (mem : s40.mem = m)
    (v0 : s40.reg 10 = addr a.block)
    (v1 : s40.reg 11 = addr a.terminal)
    (v2 : s40.reg 12 = addr a.parent)
    (v3 : s40.reg 13 = addr a.config)
    (v4 : s40.reg 5 = addr (payload a))
    (ok : Post m a (resultHash3 a) m)
    : Runs e m a u s40 (pathHash3 e a) := by
  unfold pathHash3 resultHash3 at *
  have c40 := (readOverrideHash3 he)
  obtain ⟨u44,f40,H44⟩ := read ha (s := s40) H40 (by decide) (by unfold lengthOf;decide)
    13 (a.config+1008) 8 0 c40.fit c40.aligned (window ha he c40)
    c40.allow 6 (by decide) 1008
    (by change s40.reg 13 + addr 1008 = _;rw [(show s40.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode40 _ _ H40.board)
  have val40 : u64At s40.mem ((a.config+1008)+0) = a.overrideHash.w3 := by
    rw [show s40.mem = m from mem];exact c40.value
  rw [val40] at f40 H44
  let s44 := cpuPut (cpuAdvance s40 4) 6 (addr a.overrideHash.w3)
  have taken44 : s44.pc + (236 : BitVec 13).signExtend 64 = pcAt e 280 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 6 0 236 .BNE) = {s44 with pc := pcAt e (if a.overrideHash.w3 ≠ 0 then 280 else 48)} := by
    have eq : (s44.reg 6 ≠ 0#64) ↔ a.overrideHash.w3 ≠ 0 := by
      rw [(show s44.reg 6 = addr a.overrideHash.w3 from rfl)];exact not_congr (natEq _ _ (readOverrideHash3 he).bound (show 0 < 2^64 by decide))
    change (if decide (s44.reg 6 ≠ 0#64) then {s44 with pc := s44.pc + (236 : BitVec 13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,eq,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 6 0 236 .BNE)
    (by cases shape a <;> decide) (decode44 _ _ H44.board)
    (retireBne _ s44 H44.agree H44.board 6 0 236 (by decide) (H44.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu44 rfl
  generalize pcAt e (if a.overrideHash.w3 ≠ 0 then 280 else 48) = pc44 at f44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (shape a) (if a.overrideHash.w3 ≠ 0 then 280 else 48) u48 s48 at H48
  refine f40.pre (f44.pre (?_))
  by_cases no44 : a.overrideHash.w3 ≠ 0
  · rw [ite_eq_left no44] at H48 ok ⊢
    exact stageActivation ha he s48 H48 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no44] at H48 ok ⊢
  exact stageBlockPresent ha he s48 H48 mem v0 v1 v2 v3 v4 ok

private theorem stageHash2 (ha : admitted e m a) (he : Entry m a)
    (s32 : CPU) (H32 : Ready e (shape a) 32 u s32) (mem : s32.mem = m)
    (v0 : s32.reg 10 = addr a.block)
    (v1 : s32.reg 11 = addr a.terminal)
    (v2 : s32.reg 12 = addr a.parent)
    (v3 : s32.reg 13 = addr a.config)
    (v4 : s32.reg 5 = addr (payload a))
    (ok : Post m a (resultHash2 a) m)
    : Runs e m a u s32 (pathHash2 e a) := by
  unfold pathHash2 resultHash2 at *
  have c32 := (readOverrideHash2 he)
  obtain ⟨u36,f32,H36⟩ := read ha (s := s32) H32 (by decide) (by unfold lengthOf;decide)
    13 (a.config+1000) 8 0 c32.fit c32.aligned (window ha he c32)
    c32.allow 6 (by decide) 1000
    (by change s32.reg 13 + addr 1000 = _;rw [(show s32.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode32 _ _ H32.board)
  have val32 : u64At s32.mem ((a.config+1000)+0) = a.overrideHash.w2 := by
    rw [show s32.mem = m from mem];exact c32.value
  rw [val32] at f32 H36
  let s36 := cpuPut (cpuAdvance s32 4) 6 (addr a.overrideHash.w2)
  have taken36 : s36.pc + (244 : BitVec 13).signExtend 64 = pcAt e 280 := by
    rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
  have cpu36 : cpuStep s36 (br 6 0 244 .BNE) = {s36 with pc := pcAt e (if a.overrideHash.w2 ≠ 0 then 280 else 40)} := by
    have eq : (s36.reg 6 ≠ 0#64) ↔ a.overrideHash.w2 ≠ 0 := by
      rw [(show s36.reg 6 = addr a.overrideHash.w2 from rfl)];exact not_congr (natEq _ _ (readOverrideHash2 he).bound (show 0 < 2^64 by decide))
    change (if decide (s36.reg 6 ≠ 0#64) then {s36 with pc := s36.pc + (244 : BitVec 13).signExtend 64} else cpuAdvance s36 4) = _
    simp only [decide_eq_true_eq,eq,taken36]
    split
    · rfl
    · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
  obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (br 6 0 244 .BNE)
    (by cases shape a <;> decide) (decode36 _ _ H36.board)
    (retireBne _ s36 H36.agree H36.board 6 0 244 (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu36 rfl
  generalize pcAt e (if a.overrideHash.w2 ≠ 0 then 280 else 40) = pc36 at f36 H40
  let s40 := {s36 with pc := pc36}
  change Ready e (shape a) (if a.overrideHash.w2 ≠ 0 then 280 else 40) u40 s40 at H40
  refine f32.pre (f36.pre (?_))
  by_cases no36 : a.overrideHash.w2 ≠ 0
  · rw [ite_eq_left no36] at H40 ok ⊢
    exact stageActivation ha he s40 H40 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no36] at H40 ok ⊢
  exact stageHash3 ha he s40 H40 mem v0 v1 v2 v3 v4 ok

private theorem stageHash1 (ha : admitted e m a) (he : Entry m a)
    (s24 : CPU) (H24 : Ready e (shape a) 24 u s24) (mem : s24.mem = m)
    (v0 : s24.reg 10 = addr a.block)
    (v1 : s24.reg 11 = addr a.terminal)
    (v2 : s24.reg 12 = addr a.parent)
    (v3 : s24.reg 13 = addr a.config)
    (v4 : s24.reg 5 = addr (payload a))
    (ok : Post m a (resultHash1 a) m)
    : Runs e m a u s24 (pathHash1 e a) := by
  unfold pathHash1 resultHash1 at *
  have c24 := (readOverrideHash1 he)
  obtain ⟨u28,f24,H28⟩ := read ha (s := s24) H24 (by decide) (by unfold lengthOf;decide)
    13 (a.config+992) 8 0 c24.fit c24.aligned (window ha he c24)
    c24.allow 6 (by decide) 992
    (by change s24.reg 13 + addr 992 = _;rw [(show s24.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode24 _ _ H24.board)
  have val24 : u64At s24.mem ((a.config+992)+0) = a.overrideHash.w1 := by
    rw [show s24.mem = m from mem];exact c24.value
  rw [val24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 6 (addr a.overrideHash.w1)
  have taken28 : s28.pc + (252 : BitVec 13).signExtend 64 = pcAt e 280 := by
    rw [show s28.pc = pcAt e 28 from H28.pc,pcAt,BitVec.add_assoc];rfl
  have cpu28 : cpuStep s28 (br 6 0 252 .BNE) = {s28 with pc := pcAt e (if a.overrideHash.w1 ≠ 0 then 280 else 32)} := by
    have eq : (s28.reg 6 ≠ 0#64) ↔ a.overrideHash.w1 ≠ 0 := by
      rw [(show s28.reg 6 = addr a.overrideHash.w1 from rfl)];exact not_congr (natEq _ _ (readOverrideHash1 he).bound (show 0 < 2^64 by decide))
    change (if decide (s28.reg 6 ≠ 0#64) then {s28 with pc := s28.pc + (252 : BitVec 13).signExtend 64} else cpuAdvance s28 4) = _
    simp only [decide_eq_true_eq,eq,taken28]
    split
    · rfl
    · exact congrArg (fun p => {s28 with pc := p}) (advanceAt (s := s28) H28.pc 4)
  obtain ⟨u32,f28,H32⟩ := branch (s := s28) H28 (by decide) (by unfold lengthOf;decide) (br 6 0 252 .BNE)
    (by cases shape a <;> decide) (decode28 _ _ H28.board)
    (retireBne _ s28 H28.agree H28.board 6 0 252 (by decide) (H28.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu28 rfl
  generalize pcAt e (if a.overrideHash.w1 ≠ 0 then 280 else 32) = pc28 at f28 H32
  let s32 := {s28 with pc := pc28}
  change Ready e (shape a) (if a.overrideHash.w1 ≠ 0 then 280 else 32) u32 s32 at H32
  refine f24.pre (f28.pre (?_))
  by_cases no28 : a.overrideHash.w1 ≠ 0
  · rw [ite_eq_left no28] at H32 ok ⊢
    exact stageActivation ha he s32 H32 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no28] at H32 ok ⊢
  exact stageHash2 ha he s32 H32 mem v0 v1 v2 v3 v4 ok

private theorem stageHash0 (ha : admitted e m a) (he : Entry m a)
    (s16 : CPU) (H16 : Ready e (shape a) 16 u s16) (mem : s16.mem = m)
    (v0 : s16.reg 10 = addr a.block)
    (v1 : s16.reg 11 = addr a.terminal)
    (v2 : s16.reg 12 = addr a.parent)
    (v3 : s16.reg 13 = addr a.config)
    (v4 : s16.reg 5 = addr (payload a))
    (ok : Post m a (resultHash0 a) m)
    : Runs e m a u s16 (pathHash0 e a) := by
  unfold pathHash0 resultHash0 at *
  have c16 := (readOverrideHash0 he)
  obtain ⟨u20,f16,H20⟩ := read ha (s := s16) H16 (by decide) (by unfold lengthOf;decide)
    13 (a.config+984) 8 0 c16.fit c16.aligned (window ha he c16)
    c16.allow 6 (by decide) 984
    (by change s16.reg 13 + addr 984 = _;rw [(show s16.reg 13 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  have val16 : u64At s16.mem ((a.config+984)+0) = a.overrideHash.w0 := by
    rw [show s16.mem = m from mem];exact c16.value
  rw [val16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr a.overrideHash.w0)
  have taken20 : s20.pc + (260 : BitVec 13).signExtend 64 = pcAt e 280 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 6 0 260 .BNE) = {s20 with pc := pcAt e (if a.overrideHash.w0 ≠ 0 then 280 else 24)} := by
    have eq : (s20.reg 6 ≠ 0#64) ↔ a.overrideHash.w0 ≠ 0 := by
      rw [(show s20.reg 6 = addr a.overrideHash.w0 from rfl)];exact not_congr (natEq _ _ (readOverrideHash0 he).bound (show 0 < 2^64 by decide))
    change (if decide (s20.reg 6 ≠ 0#64) then {s20 with pc := s20.pc + (260 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,eq,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H24⟩ := branch (s := s20) H20 (by decide) (by unfold lengthOf;decide) (br 6 0 260 .BNE)
    (by cases shape a <;> decide) (decode20 _ _ H20.board)
    (retireBne _ s20 H20.agree H20.board 6 0 260 (by decide) (H20.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu20 rfl
  generalize pcAt e (if a.overrideHash.w0 ≠ 0 then 280 else 24) = pc20 at f20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e (shape a) (if a.overrideHash.w0 ≠ 0 then 280 else 24) u24 s24 at H24
  refine f16.pre (f20.pre (?_))
  by_cases no20 : a.overrideHash.w0 ≠ 0
  · rw [ite_eq_left no20] at H24 ok ⊢
    exact stageActivation ha he s24 H24 mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no20] at H24 ok ⊢
  exact stageHash1 ha he s24 H24 mem v0 v1 v2 v3 v4 ok

private theorem stageStart (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (v0 : s0.reg 10 = addr a.block)
    (v1 : s0.reg 11 = addr a.terminal)
    (v2 : s0.reg 12 = addr a.parent)
    (v3 : s0.reg 13 = addr a.config)
    : Runs e m a u s0 (pathStart e a) := by
  unfold pathStart
  have c0 := (readBodyOff he)
  obtain ⟨u4,f0,H4⟩ := read ha (s := s0) H0 (by decide) (by unfold lengthOf;decide)
    10 (a.block+88) 8 0 c0.fit c0.aligned (window ha he c0)
    c0.allow 5 (by decide) 88
    (by change s0.reg 10 + addr 88 = _;rw [(show s0.reg 10 = addr a.block from v0),← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem ((a.block+88)+0) = a.bodyOff := by
    rw [show s0.mem = m from mem];exact c0.value
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.bodyOff)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (alu 5 5 10 .ADD)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
    5 (addr (body a)) (by decide) (by
      change cpuPut _ 5 (s4.reg 5 + s4.reg 10) = _
      rw [(show s4.reg 5 = addr a.bodyOff from rfl),(show s4.reg 10 = addr a.block from v0),← BitVec.ofNat_add, Nat.add_comm a.bodyOff]; rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (body a))
  have c8 := (readPayloadOff he)
  obtain ⟨u12,f8,H12⟩ := read ha (s := s8) H8 (by decide) (by unfold lengthOf;decide)
    5 (body a + payloadField a.preset) 8 0 c8.fit c8.aligned (window ha he c8)
    c8.allow 6 (by decide) (BitVec.ofNat 12 (payloadField a.preset))
    (by rw [(show s8.reg 5 = addr (body a) from rfl),show (BitVec.ofNat 12 (payloadField a.preset)).signExtend 64 = addr (payloadField a.preset) by cases a.preset <;> decide,← BitVec.ofNat_add]; rfl)
    (by decide) (by cases shape a <;> decide) (decode8 _ _ H8.board)
  have val8 : u64At s8.mem ((body a + payloadField a.preset)+0) = a.payloadOff := by
    rw [show s8.mem = m from mem];exact c8.value
  rw [val8] at f8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr a.payloadOff)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (alu 5 5 6 .ADD)
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireAdd _ _ H12.agree H12.board _ _ _) rfl
    5 (addr (payload a)) (by decide) (by
      change cpuPut _ 5 (s12.reg 5 + s12.reg 6) = _
      rw [(show s12.reg 5 = addr (body a) from rfl),(show s12.reg 6 = addr a.payloadOff from rfl),← BitVec.ofNat_add]; rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (addr (payload a))
  exact f0.pre (f4.pre (f8.pre (f12.pre (stageHash0 ha he s16 H16 mem v0 v1 v2 v3 rfl (post m a)))))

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
  have code : Placed (shape a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e (shape a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory

  have arg0 : s0.reg 10 = addr a.block := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.terminal := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.parent := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.config := h.argRegs 3 (by simp [argsList])
  obtain ⟨out,walk,ret,sys,post⟩ := stageStart ha he s0 H0 mem arg0 arg1 arg2 arg3
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_validate_merge_block
