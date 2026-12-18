import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.SortU64.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.SortU64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SortU64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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
private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 15 → r ≠ 16 → r ≠ 31 →  s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)

def wr (e : Env) (i p : Nat) : Event :=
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

private theorem Ready.unchanged (h : Ready e k u s) (r : Reg)
    (hr : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 31) : s.reg r = e.cpu.reg r := by
  obtain ⟨n5,n6,n7,n10,n29,n28,n11,n13,n14,n15,n16,n31⟩ := hr
  exact h.saved r n5 n6 n7 n10 n29 n28 n11 n13 n14 n15 n16 n31

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 164) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 164)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 15 → r ≠ 16 → r ≠ 31 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 164)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 11 ∨ dst = 12 ∨ dst = 13 ∨ dst = 15 ∨ dst = 16 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16 w31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16 w31)

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+4 ≤ 164)
    (wide : isRVC (half k) = false) (dec : Dec32 u k wideRet) :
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

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 164)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem finishStatus (ha : admitted e m a) (h : Ready e 156 u s)
    (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 156,quiet e 160] := by
  obtain ⟨v,frag,rdy⟩ := setReg h (by decide) (by decide) (addi 10 0 0) (by decide)
    (decode156 _ h.board) (retireAddi _ _ h.agree h.board 10 0 0) rfl 10 0 (by decide)
    rfl (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact frag.pre (close ha rdy (by exact ok) (by decide) (by decide) (by decide) (decode160 _ rdy.board))

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl


variable {xs : Values}

private theorem window (ha : admitted e m a) {n : Nat} (hn : n < a.xs.length) :
    RAMWindow (addr (cell a n)) 8 := by
  rw [show addr (cell a n) = addr a.entries + addr (8*n) from BitVec.ofNat_add ..]
  exact ha.2.2.1.offset (by omega)

private theorem aligned (he : Entry m a) {n : Nat} (hn : n < a.xs.length) :
    (addr (cell a n)).toNat % 8 = 0 := by
  have hf := cellFit he hn
  unfold Fits at hf
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : cell a n < 2^64)]
  have := he.entriesAligned
  unfold cell
  omega

private theorem loadWord (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 164) (d x : Reg) (imm : BitVec 12)
    (p n : Nat) (ptr : s.reg x + imm.signExtend 64 = addr p)
    (fit : Fits p 8) (win : RAMWindow (addr p) 8) (al : (addr p).toNat % 8 = 0)
    (allow : ∀ q, Within p 8 q → Readable a q) (eq : u64At s.mem p = n)
    (small : d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 29)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt d x imm)) :
    let dest := cpuPut (cpuAdvance s 4) d (addr n)
    ∃ v, Fragment e u s v dest (rd e k p) ∧ Ready e (k+4) v dest := by
  have hr : canReadSpan e.canRead (s.reg x + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _
      (allow _ (addr_within_sub fit (by decide : 0+8 ≤ 8) hj)))
  have rt : Retired e.canRead u s 4 (readAt d x imm) := NodeForkLimit.retire_load_8 u s
    h.agree h.board 4 x d imm (ptr.symm ▸ win) (ptr.symm ▸ al) hr
  apply setReg h even lim _ wide dec rt rfl d _ (by rcases small with rfl|rfl|rfl|rfl <;> decide)
  · change cpuPut _ _ (read64Mem s.mem (s.reg x + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit,eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩

private theorem storeCell (ha : admitted e m a) (he : Entry m a)
    (h : Ready e k u s) (mem : Kept m a xs s.mem)
    (even : k%2 = 0) (lim : k+4 ≤ 164) (d x : Reg) (n : Nat) (hn : n < a.xs.length)
    (ptr : s.reg x + (0#12).signExtend 64 = addr (cell a n))
    (y : EthLib.Consensus.ValidatorIndex) (value : s.reg d = addr y.toNat)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (writeAt d x)) :
    ∃ v t, Fragment e u s v t (wr e k (cell a n)) ∧ Ready e (k+4) v t ∧
      Kept m a (xs.set n y) t.mem ∧ t.reg = s.reg := by
  let post := store64Mem s.mem (addr (cell a n)) (addr y.toNat)
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := cellFit he hn
  have rt : Retired e.canRead u s 4 (writeAt d x) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 d x 0
      (ptr.symm ▸ window ha hn) (ptr.symm ▸ aligned he hn)
  have cpu : cpuStep s (writeAt d x) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg x + (0#12).signExtend 64) (s.reg d) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (writeAt d x),none⟩ : Event) = wr e k (cell a n) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within (cell a n) 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (inside hn w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec rt rfl cpu obs
    (j := k+4) (advanceAt (s := s) (i := k) h.pc 4) code h.saved
  exact ⟨v,dest,frag,rdy,mem.put he hn y ((u64At_store64Mem _ _ _ hf).trans
    (Nat.mod_eq_of_lt (UInt64.toNat_lt _))) frame,rfl⟩

def observe (e : Env) (a : Args) (r : Row) :=
  match r.2 with
  | .quiet => quiet e (4*r.1)
  | .count => rd e (4*r.1) a.count
  | .rd j => rd e (4*r.1) (cell a j)
  | .wr j => wr e (4*r.1) (cell a j)

noncomputable def footprint (e : Env) (a : Args) := (schedule a .rv).map (observe e a)

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun xs p rows => match p with
  | .p0 => ∀ u s, Ready e 0 u s → Kept m a xs s.mem →
      s.mem = m →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (a.count) →
      Runs e m a u s (rows.map (observe e a))
  | .p1 k n => ∀ u s, Ready e 8 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) →
      Runs e m a u s (rows.map (observe e a))
  | .p2 k n => ∀ u s, Ready e 12 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k+1) →
      Runs e m a u s (rows.map (observe e a))
  | .p3 n => ∀ u s, Ready e 24 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (0) →
      Runs e m a u s (rows.map (observe e a))
  | .p4 n => ∀ u s, Ready e 32 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n+1) →
      s.reg 12 = addr (0) →
      Runs e m a u s (rows.map (observe e a))
  | .p5 k n r => ∀ u s, Ready e 64 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) → s.reg 13 = addr (r) →
      Runs e m a u s (rows.map (observe e a))
  | .p6 k n r l => ∀ u s, Ready e 76 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) → s.reg 13 = addr (r) →
      s.reg 5 = addr (l) →
      Runs e m a u s (rows.map (observe e a))
  | .p7 k n r l => ∀ u s, Ready e 96 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) → s.reg 13 = addr (r) →
      s.reg 5 = addr (l) → s.reg 7 = addr (val xs l) →
      s.reg 6 = addr (l+1) → s.reg 28 = addr (cell a l) →
      Runs e m a u s (rows.map (observe e a))
  | .p8 k n r c => ∀ u s, Ready e 112 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) → s.reg 13 = addr (r) →
      s.reg 5 = addr (c) → s.reg 7 = addr (val xs c) →
      Runs e m a u s (rows.map (observe e a))
  | .p9 k n r c => ∀ u s, Ready e 128 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) → s.reg 13 = addr (r) →
      s.reg 5 = addr (c) → s.reg 7 = addr (val xs c) →
      s.reg 29 = addr (val xs r) → s.reg 28 = addr (cell a r) →
      Runs e m a u s (rows.map (observe e a))
  | .p10 k n => ∀ u s, Ready e 152 u s → Kept m a xs s.mem →
      s.reg 10 = addr (a.entries) → s.reg 11 = addr (n) →
      s.reg 12 = addr (k) →
      Runs e m a u s (rows.map (observe e a))
  | .p11 => ∀ u s, Ready e 156 u s → Kept m a xs s.mem →
      Runs e m a u s (rows.map (observe e a))


private theorem minus (n : Nat) : addr (n+1) + (4095#12).signExtend 64 = addr n := by
  rw [show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..]
  rw [BitVec.add_assoc,show (1 : Addr) + (4095#12).signExtend 64 = 0#64 from rfl,BitVec.add_zero]

private theorem cellNext (a : Args) (j : Nat) : addr (cell a j) + addr 8 = addr (cell a (j+1)) := by
  rw [← BitVec.ofNat_add]
  unfold cell
  congr 1
private theorem beginRun (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) a.xs (.p1 (a.xs.length/2) a.xs.length) tail) :
    (W e m a) a.xs (.p0) (beginSort .rv ++ tail) := by
  intro u0 s0 H0 M0 mem R0_10 R0_11
  have fit := he.countFit
  unfold Fits at fit
  have al : (addr a.count).toNat % 8 = 0 := by
    rw [addrVal (by omega)];exact he.countAligned
  have eq : u64At s0.mem a.count = a.xs.length := by rw [mem,he.size]
  obtain ⟨u1,F1,H1⟩ := loadWord ha (s := s0) H0 (by decide) (by decide) 11 11 0 a.count a.xs.length
    ((BitVec.add_zero _).trans R0_11) he.countFit ha.2.2.2 al (fun _ h => .inr h) eq
    (by decide) (by decide) (decode0 _ H0.board)
  let s1 := cpuPut (cpuAdvance s0 4) 11 (addr (a.xs.length))
  obtain ⟨u2,F2,H2⟩ := setReg (s := s1) H1 (by decide) (by decide) (shift 12 11 1 .SRLI)
    (by decide) (decode4 _ H1.board) (retireSrl _ s1 H1.agree H1.board 12 11 1) rfl
    12 (addr (a.xs.length/2)) (by decide) (by
      change cpuPut (cpuAdvance s1 4) 12 (s1.reg 11 >>> (1 : Nat)) = _
      simp (config := {decide := true}) only [s1, putSelf, putOther, regPC, R0_11, Lantern.Reference.SortU64.half _ (by have := he.sizeBound;omega : a.xs.length < 2^64)] <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 12 (addr (a.xs.length/2))
  exact F1.pre (F2.pre (rest u2 s2 H2 M0
    (by simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC, R0_10] <;> rfl)
    (by simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC, R0_11] <;> rfl)
    (by simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl)))

private theorem buildMore (_ha : admitted e m a) (he : Entry m a) {xs : Values} {k n : Nat}
    (h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p2 k n) tail) :
    (W e m a) xs (.p1 (k+1) n) (testBuild .rv ++ tail) := by
  intro u2 s2 H2 M2 R2_10 R2_11 R2_12
  have V12 : s2.reg 12 = addr (k+1) := R2_12
  have V0 : s2.reg 0 = addr (0) := rfl
  have test2 : ¬(s2.reg 12 = s2.reg 0) := by
    rw [V12,V0]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (k+1) < 2^64), addrVal (by omega : (0) < 2^64)]
    omega
  obtain ⟨u3,F3,H3⟩ := branch (s := s2) H2 (by decide) (by decide) (br 12 0 16 .BEQ)
    (by decide) (decode8 _ H2.board) (retireBeq _ s2 H2.agree H2.board 12 0 16 (by decide) (H2.even (by decide) (by decide))) rfl 12 (by
      change (if decide (s2.reg 12 = s2.reg 0) then {s2 with pc := s2.pc + (16#13).signExtend 64} else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test2]
      exact congrArg (fun pc => {s2 with pc := pc}) (advanceAt (s := s2) H2.pc 4)) rfl
  let s3 := {s2 with pc := pcAt e 12}
  exact F3.pre (rest u3 s3 H3 M2
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_10] <;> rfl)
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_11] <;> rfl)
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_12] <;> rfl))

private theorem buildDone (_ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p3 n) tail) :
    (W e m a) xs (.p1 0 n) (testBuild .rv ++ tail) := by
  intro u2 s2 H2 M2 R2_10 R2_11 R2_12
  have V12 : s2.reg 12 = addr (0) := R2_12
  have V0 : s2.reg 0 = addr (0) := rfl
  have test2 : (s2.reg 12 = s2.reg 0) := by
    rw [V12,V0]
    <;> rfl
  obtain ⟨u3,F3,H3⟩ := branch (s := s2) H2 (by decide) (by decide) (br 12 0 16 .BEQ)
    (by decide) (decode8 _ H2.board) (retireBeq _ s2 H2.agree H2.board 12 0 16 (by decide) (H2.even (by decide) (by decide))) rfl 24 (by
      change (if decide (s2.reg 12 = s2.reg 0) then {s2 with pc := s2.pc + (16#13).signExtend 64} else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test2]
      rw [H2.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s3 := {s2 with pc := pcAt e 24}
  exact F3.pre (rest u3 s3 H3 M2
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_10] <;> rfl)
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_11] <;> rfl)
    (by simp (config := {decide := true}) only [s3, putSelf, putOther, regPC, R2_12] <;> rfl))

private theorem decStart (_ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    (_h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p5 k n k) tail) :
    (W e m a) xs (.p2 k n) (startBuild .rv ++ tail) := by
  intro u3 s3 H3 M3 R3_10 R3_11 R3_12
  obtain ⟨u4,F4,H4⟩ := setReg (s := s3) H3 (by decide) (by decide) (addi 12 12 4095)
    (by decide) (decode12 _ H3.board) (retireAddi _ s3 H3.agree H3.board 12 12 4095) rfl
    12 (addr (k)) (by decide) (by
      change cpuPut (cpuAdvance s3 4) 12 (s3.reg 12 + (4095#12).signExtend 64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R3_12, minus] <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 4) 12 (addr (k))
  obtain ⟨u5,F5,H5⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 13 12 0)
    (by decide) (decode16 _ H4.board) (retireAddi _ s4 H4.agree H4.board 13 12 0) rfl
    13 (addr (k)) (by decide) (by
      change cpuPut (cpuAdvance s4 4) 13 (s4.reg 12 + 0#64) = _
      simp (config := {decide := true}) only [s4, putSelf, putOther, regPC, R3_12, BitVec.add_zero] <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s5 := cpuPut (cpuAdvance s4 4) 13 (addr (k))
  obtain ⟨u6,F6,H6⟩ := branch (s := s5) H5 (by decide) (by decide) (jump (44))
    (by decide) (decode20 _ H5.board) (retireJump _ s5 H5.agree H5.board (44) (by decide) (H5.even (by decide) (by decide))) rfl 64 (by
      change {s5 with pc := s5.pc + ((44) : BitVec 21).signExtend 64} = _
      rw [H5.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s6 := {s5 with pc := pcAt e 64}
  exact F4.pre (F5.pre (F6.pre (rest u6 s6 H6 M3
    (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC, R3_10] <;> rfl)
    (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC, R3_11] <;> rfl)
    (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC, R3_12] <;> rfl)
    (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC] <;> rfl))))

private theorem small (_ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    (h0 : n < 2)
    {tail : List Row} (rest : (W e m a) xs (.p11) tail) :
    (W e m a) xs (.p3 n) (testEnd .rv ++ tail) := by
  intro u6 s6 H6 M6 R6_10 R6_11 R6_12
  obtain ⟨u7,F7,H7⟩ := setReg (s := s6) H6 (by decide) (by decide) (addi 5 0 2)
    (by decide) (decode24 _ H6.board) (retireAddi _ s6 H6.agree H6.board 5 0 2) rfl
    5 (addr (2)) (by decide) rfl
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  let s7 := cpuPut (cpuAdvance s6 4) 5 (addr (2))
  have V11 : s7.reg 11 = addr (n) := (by simp (config := {decide := true}) only [s7, putSelf, putOther, regPC, R6_11] <;> rfl)
  have V5 : s7.reg 5 = addr (2) := (by simp (config := {decide := true}) only [s7, putSelf, putOther, regPC] <;> rfl)
  have test7 : ((s7.reg 11).toNat < (s7.reg 5).toNat) := by
    rw [V11,V5]
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (n) < 2^64), addrVal (by omega : (2) < 2^64)]
    omega
  obtain ⟨u8,F8,H8⟩ := branch (s := s7) H7 (by decide) (by decide) (br 11 5 128 .BLTU)
    (by decide) (decode28 _ H7.board) (retireBltu _ s7 H7.agree H7.board 11 5 128 (by
        apply access0_of_mod2
        change (s7.pc + (128#13).signExtend 64).toNat % 2 = 0
        rw [H7.pc,pcAt,BitVec.add_assoc,show addr 28 + (128#13).signExtend 64 = addr 156 from rfl,
          pcNat H7.code (by decide)]
        have := H7.code.aligned
        omega)) rfl 156 (by
      change (if decide ((s7.reg 11).toNat < (s7.reg 5).toNat) then {s7 with pc := s7.pc + (128#13).signExtend 64} else cpuAdvance s7 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test7]
      rw [H7.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s8 := {s7 with pc := pcAt e 156}
  exact F7.pre (F8.pre (rest u8 s8 H8 M6))

private theorem unsorted (_ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p4 n) tail) :
    (W e m a) xs (.p3 (n+1)) (testEnd .rv ++ tail) := by
  intro u6 s6 H6 M6 R6_10 R6_11 R6_12
  obtain ⟨u7,F7,H7⟩ := setReg (s := s6) H6 (by decide) (by decide) (addi 5 0 2)
    (by decide) (decode24 _ H6.board) (retireAddi _ s6 H6.agree H6.board 5 0 2) rfl
    5 (addr (2)) (by decide) rfl
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  let s7 := cpuPut (cpuAdvance s6 4) 5 (addr (2))
  have V11 : s7.reg 11 = addr (n+1) := (by simp (config := {decide := true}) only [s7, putSelf, putOther, regPC, R6_11] <;> rfl)
  have V5 : s7.reg 5 = addr (2) := (by simp (config := {decide := true}) only [s7, putSelf, putOther, regPC] <;> rfl)
  have test7 : ¬((s7.reg 11).toNat < (s7.reg 5).toNat) := by
    rw [V11,V5]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (n+1) < 2^64), addrVal (by omega : (2) < 2^64)]
    omega
  obtain ⟨u8,F8,H8⟩ := branch (s := s7) H7 (by decide) (by decide) (br 11 5 128 .BLTU)
    (by decide) (decode28 _ H7.board) (retireBltu _ s7 H7.agree H7.board 11 5 128 (by
        apply access0_of_mod2
        change (s7.pc + (128#13).signExtend 64).toNat % 2 = 0
        rw [H7.pc,pcAt,BitVec.add_assoc,show addr 28 + (128#13).signExtend 64 = addr 156 from rfl,
          pcNat H7.code (by decide)]
        have := H7.code.aligned
        omega)) rfl 32 (by
      change (if decide ((s7.reg 11).toNat < (s7.reg 5).toNat) then {s7 with pc := s7.pc + (128#13).signExtend 64} else cpuAdvance s7 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test7]
      exact congrArg (fun pc => {s7 with pc := pc}) (advanceAt (s := s7) H7.pc 4)) rfl
  let s8 := {s7 with pc := pcAt e 32}
  exact F7.pre (F8.pre (rest u8 s8 H8 M6
    (by simp (config := {decide := true}) only [s8, s7, putSelf, putOther, regPC, R6_10] <;> rfl)
    (by simp (config := {decide := true}) only [s8, s7, putSelf, putOther, regPC, R6_11] <;> rfl)
    (by simp (config := {decide := true}) only [s8, s7, putSelf, putOther, regPC, R6_12] <;> rfl)))

private theorem removeMax (ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs 0 n) (.p5 0 n 0) tail) :
    (W e m a) xs (.p4 n) (pull n .rv ++ tail) := by
  intro u8 s8 H8 M8 R8_10 R8_11 R8_12
  obtain ⟨u9,F9,H9⟩ := setReg (s := s8) H8 (by decide) (by decide) (addi 11 11 4095)
    (by decide) (decode32 _ H8.board) (retireAddi _ s8 H8.agree H8.board 11 11 4095) rfl
    11 (addr (n)) (by decide) (by
      change cpuPut (cpuAdvance s8 4) 11 (s8.reg 11 + (4095#12).signExtend 64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R8_11, minus] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s9 := cpuPut (cpuAdvance s8 4) 11 (addr (n))
  have loc10 : s9.reg 10 + (0#12).signExtend 64 = addr (cell a 0) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s9, putSelf, putOther, regPC, R8_10] <;> rfl)
  have valid10 : 0 < a.xs.length := by omega
  obtain ⟨u10,F10,H10⟩ := loadWord ha (s := s9) H9 (by decide) (by decide) 5 10 0
    (cell a 0) (val xs 0) loc10 (cellFit he valid10) (window ha valid10) (aligned he valid10)
    (fun _ h => .inl (inside valid10 h)) (M8.read valid10) (by decide)
    (by decide) (decode36 _ H9.board)
  let s10 := cpuPut (cpuAdvance s9 4) 5 (addr (val xs 0))
  obtain ⟨u11,F11,H11⟩ := setReg (s := s10) H10 (by decide) (by decide) (shift 6 11 3 .SLLI)
    (by decide) (decode40 _ H10.board) (retireSll _ s10 H10.agree H10.board 6 11 3) rfl
    6 (addr (8*n)) (by decide) (by
      change cpuPut (cpuAdvance s10 4) 6 (s10.reg 11 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [s10, s9, putSelf, putOther, regPC, R8_11, stride] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  let s11 := cpuPut (cpuAdvance s10 4) 6 (addr (8*n))
  obtain ⟨u12,F12,H12⟩ := setReg (s := s11) H11 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by decide) (decode44 _ H11.board) (retireAdd _ s11 H11.agree H11.board 6 10 6) rfl
    6 (addr (cell a n)) (by decide) (by
      change cpuPut (cpuAdvance s11 4) 6 (s11.reg 10 + s11.reg 6) = _
      simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC, R8_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s11 4) 6 (addr (cell a n))
  have loc13 : s12.reg 6 + (0#12).signExtend 64 = addr (cell a n) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s12, s11, s10, s9, putSelf, putOther, regPC] <;> rfl)
  have valid13 : n < a.xs.length := by omega
  obtain ⟨u13,F13,H13⟩ := loadWord ha (s := s12) H12 (by decide) (by decide) 7 6 0
    (cell a n) (val xs n) loc13 (cellFit he valid13) (window ha valid13) (aligned he valid13)
    (fun _ h => .inl (inside valid13 h)) (M8.read valid13) (by decide)
    (by decide) (decode48 _ H12.board)
  let s13 := cpuPut (cpuAdvance s12 4) 7 (addr (val xs n))
  have loc14 : s13.reg 10 + (0#12).signExtend 64 = addr (cell a 0) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, putSelf, putOther, regPC, R8_10] <;> rfl)
  have valid14 : 0 < a.xs.length := by omega
  obtain ⟨u14,s14,F14,H14,M14,K14⟩ := storeCell ha he H13 M8
    (by decide) (by decide) 7 10 0 valid14 loc14 (Lantern.Reference.SortU64.word xs n)
    (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, putSelf, putOther, regPC] <;> rfl) (by decide) (decode52 _ H13.board)
  have loc15 : s14.reg 6 + (0#12).signExtend 64 = addr (cell a n) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC] <;> rfl)
  have valid15 : n < a.xs.length := by omega
  obtain ⟨u15,s15,F15,H15,M15,K15⟩ := storeCell ha he H14 M14
    (by decide) (by decide) 5 6 n valid15 loc15 (Lantern.Reference.SortU64.word xs 0)
    (by simp (config := {decide := true}) only [K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC] <;> rfl) (by decide) (decode56 _ H14.board)
  obtain ⟨u16,F16,H16⟩ := setReg (s := s15) H15 (by decide) (by decide) (addi 13 0 0)
    (by decide) (decode60 _ H15.board) (retireAddi _ s15 H15.agree H15.board 13 0 0) rfl
    13 (addr (0)) (by decide) rfl
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s15 4) 13 (addr (0))
  exact F9.pre (F10.pre (F11.pre (F12.pre (F13.pre (F14.pre (F15.pre (F16.pre (rest u16 s16 H16 M15
    (by simp (config := {decide := true}) only [s16, K15, K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC, R8_10] <;> rfl)
    (by simp (config := {decide := true}) only [s16, K15, K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC, R8_11] <;> rfl)
    (by simp (config := {decide := true}) only [s16, K15, K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC, R8_12] <;> rfl)
    (by simp (config := {decide := true}) only [s16, K15, K14, s13, s12, s11, s10, s9, putSelf, putOther, regPC] <;> rfl)))))))))

private theorem leaf (_ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : r < n) (h2 : n ≤ 2*r+1)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .rv ++ tail) := by
  intro u16 s16 H16 M16 R16_10 R16_11 R16_12 R16_13
  obtain ⟨u17,F17,H17⟩ := setReg (s := s16) H16 (by decide) (by decide) (shift 5 13 1 .SLLI)
    (by decide) (decode64 _ H16.board) (retireSll _ s16 H16.agree H16.board 5 13 1) rfl
    5 (addr (2*r)) (by decide) (by
      change cpuPut (cpuAdvance s16 4) 5 (s16.reg 13 <<< (1 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R16_13, double] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s17 := cpuPut (cpuAdvance s16 4) 5 (addr (2*r))
  obtain ⟨u18,F18,H18⟩ := setReg (s := s17) H17 (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode68 _ H17.board) (retireAddi _ s17 H17.agree H17.board 5 5 1) rfl
    5 (addr (2*r+1)) (by decide) (by
      change cpuPut (cpuAdvance s17 4) 5 (s17.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s17, putSelf, putOther, regPC, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s17 4) 5 (addr (2*r+1))
  have V5 : s18.reg 5 = addr (2*r+1) := (by simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl)
  have V11 : s18.reg 11 = addr (n) := (by simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC, R16_11] <;> rfl)
  have test18 : ((s18.reg 11).toNat ≤ (s18.reg 5).toNat) := by
    rw [V5,V11]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)]
    omega
  obtain ⟨u19,F19,H19⟩ := branch (s := s18) H18 (by decide) (by decide) (br 5 11 80 .BGEU)
    (by decide) (decode72 _ H18.board) (retireBgeu _ s18 H18.agree H18.board 5 11 80 (by decide) (H18.even (by decide) (by decide))) rfl 152 (by
      change (if decide ((s18.reg 11).toNat ≤ (s18.reg 5).toNat) then {s18 with pc := s18.pc + (80#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test18]
      rw [H18.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s19 := {s18 with pc := pcAt e 152}
  exact F17.pre (F18.pre (F19.pre (rest u19 s19 H19 M16
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_10] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_11] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_12] <;> rfl))))

private theorem hasLeft (_ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : 2*r+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p6 k n r (2*r+1)) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .rv ++ tail) := by
  intro u16 s16 H16 M16 R16_10 R16_11 R16_12 R16_13
  obtain ⟨u17,F17,H17⟩ := setReg (s := s16) H16 (by decide) (by decide) (shift 5 13 1 .SLLI)
    (by decide) (decode64 _ H16.board) (retireSll _ s16 H16.agree H16.board 5 13 1) rfl
    5 (addr (2*r)) (by decide) (by
      change cpuPut (cpuAdvance s16 4) 5 (s16.reg 13 <<< (1 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R16_13, double] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s17 := cpuPut (cpuAdvance s16 4) 5 (addr (2*r))
  obtain ⟨u18,F18,H18⟩ := setReg (s := s17) H17 (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode68 _ H17.board) (retireAddi _ s17 H17.agree H17.board 5 5 1) rfl
    5 (addr (2*r+1)) (by decide) (by
      change cpuPut (cpuAdvance s17 4) 5 (s17.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s17, putSelf, putOther, regPC, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s17 4) 5 (addr (2*r+1))
  have V5 : s18.reg 5 = addr (2*r+1) := (by simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl)
  have V11 : s18.reg 11 = addr (n) := (by simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC, R16_11] <;> rfl)
  have test18 : ¬((s18.reg 11).toNat ≤ (s18.reg 5).toNat) := by
    rw [V5,V11]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)]
    omega
  obtain ⟨u19,F19,H19⟩ := branch (s := s18) H18 (by decide) (by decide) (br 5 11 80 .BGEU)
    (by decide) (decode72 _ H18.board) (retireBgeu _ s18 H18.agree H18.board 5 11 80 (by decide) (H18.even (by decide) (by decide))) rfl 76 (by
      change (if decide ((s18.reg 11).toNat ≤ (s18.reg 5).toNat) then {s18 with pc := s18.pc + (80#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test18]
      exact congrArg (fun pc => {s18 with pc := pc}) (advanceAt (s := s18) H18.pc 4)) rfl
  let s19 := {s18 with pc := pcAt e 76}
  exact F17.pre (F18.pre (F19.pre (rest u19 s19 H19 M16
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_10] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_11] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_12] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16_13] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC] <;> rfl))))

private theorem onlyLeft (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l < n) (h2 : n ≤ l+1)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .rv ++ tail) := by
  intro u19 s19 H19 M19 R19_10 R19_11 R19_12 R19_13 R19_5
  obtain ⟨u20,F20,H20⟩ := setReg (s := s19) H19 (by decide) (by decide) (shift 28 5 3 .SLLI)
    (by decide) (decode76 _ H19.board) (retireSll _ s19 H19.agree H19.board 28 5 3) rfl
    28 (addr (8*l)) (by decide) (by
      change cpuPut (cpuAdvance s19 4) 28 (s19.reg 5 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R19_5, stride] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 4) 28 (addr (8*l))
  obtain ⟨u21,F21,H21⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by decide) (decode80 _ H20.board) (retireAdd _ s20 H20.agree H20.board 28 10 28) rfl
    28 (addr (cell a l)) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 28 (s20.reg 10 + s20.reg 28) = _
      simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s21 := cpuPut (cpuAdvance s20 4) 28 (addr (cell a l))
  have loc22 : s21.reg 28 + (0#12).signExtend 64 = addr (cell a l) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have valid22 : l < a.xs.length := by omega
  obtain ⟨u22,F22,H22⟩ := loadWord ha (s := s21) H21 (by decide) (by decide) 7 28 0
    (cell a l) (val xs l) loc22 (cellFit he valid22) (window ha valid22) (aligned he valid22)
    (fun _ h => .inl (inside valid22 h)) (M19.read valid22) (by decide)
    (by decide) (decode84 _ H21.board)
  let s22 := cpuPut (cpuAdvance s21 4) 7 (addr (val xs l))
  obtain ⟨u23,F23,H23⟩ := setReg (s := s22) H22 (by decide) (by decide) (addi 6 5 1)
    (by decide) (decode88 _ H22.board) (retireAddi _ s22 H22.agree H22.board 6 5 1) rfl
    6 (addr (l+1)) (by decide) (by
      change cpuPut (cpuAdvance s22 4) 6 (s22.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_5, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  let s23 := cpuPut (cpuAdvance s22 4) 6 (addr (l+1))
  have V6 : s23.reg 6 = addr (l+1) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have V11 : s23.reg 11 = addr (n) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC, R19_11] <;> rfl)
  have test23 : ((s23.reg 11).toNat ≤ (s23.reg 6).toNat) := by
    rw [V6,V11]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)]
    omega
  obtain ⟨u24,F24,H24⟩ := branch (s := s23) H23 (by decide) (by decide) (br 6 11 20 .BGEU)
    (by decide) (decode92 _ H23.board) (retireBgeu _ s23 H23.agree H23.board 6 11 20 (by decide) (H23.even (by decide) (by decide))) rfl 112 (by
      change (if decide ((s23.reg 11).toNat ≤ (s23.reg 6).toNat) then {s23 with pc := s23.pc + (20#13).signExtend 64} else cpuAdvance s23 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test23]
      rw [H23.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s24 := {s23 with pc := pcAt e 112}
  exact F20.pre (F21.pre (F22.pre (F23.pre (F24.pre (rest u24 s24 H24 M19
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_11] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl))))))

private theorem both (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p7 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .rv ++ tail) := by
  intro u19 s19 H19 M19 R19_10 R19_11 R19_12 R19_13 R19_5
  obtain ⟨u20,F20,H20⟩ := setReg (s := s19) H19 (by decide) (by decide) (shift 28 5 3 .SLLI)
    (by decide) (decode76 _ H19.board) (retireSll _ s19 H19.agree H19.board 28 5 3) rfl
    28 (addr (8*l)) (by decide) (by
      change cpuPut (cpuAdvance s19 4) 28 (s19.reg 5 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R19_5, stride] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 4) 28 (addr (8*l))
  obtain ⟨u21,F21,H21⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by decide) (decode80 _ H20.board) (retireAdd _ s20 H20.agree H20.board 28 10 28) rfl
    28 (addr (cell a l)) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 28 (s20.reg 10 + s20.reg 28) = _
      simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s21 := cpuPut (cpuAdvance s20 4) 28 (addr (cell a l))
  have loc22 : s21.reg 28 + (0#12).signExtend 64 = addr (cell a l) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have valid22 : l < a.xs.length := by omega
  obtain ⟨u22,F22,H22⟩ := loadWord ha (s := s21) H21 (by decide) (by decide) 7 28 0
    (cell a l) (val xs l) loc22 (cellFit he valid22) (window ha valid22) (aligned he valid22)
    (fun _ h => .inl (inside valid22 h)) (M19.read valid22) (by decide)
    (by decide) (decode84 _ H21.board)
  let s22 := cpuPut (cpuAdvance s21 4) 7 (addr (val xs l))
  obtain ⟨u23,F23,H23⟩ := setReg (s := s22) H22 (by decide) (by decide) (addi 6 5 1)
    (by decide) (decode88 _ H22.board) (retireAddi _ s22 H22.agree H22.board 6 5 1) rfl
    6 (addr (l+1)) (by decide) (by
      change cpuPut (cpuAdvance s22 4) 6 (s22.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_5, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  let s23 := cpuPut (cpuAdvance s22 4) 6 (addr (l+1))
  have V6 : s23.reg 6 = addr (l+1) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have V11 : s23.reg 11 = addr (n) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC, R19_11] <;> rfl)
  have test23 : ¬((s23.reg 11).toNat ≤ (s23.reg 6).toNat) := by
    rw [V6,V11]
    have lim := he.sizeBound
    simp only [← BitVec.toNat_inj,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)]
    omega
  obtain ⟨u24,F24,H24⟩ := branch (s := s23) H23 (by decide) (by decide) (br 6 11 20 .BGEU)
    (by decide) (decode92 _ H23.board) (retireBgeu _ s23 H23.agree H23.board 6 11 20 (by decide) (H23.even (by decide) (by decide))) rfl 96 (by
      change (if decide ((s23.reg 11).toNat ≤ (s23.reg 6).toNat) then {s23 with pc := s23.pc + (20#13).signExtend 64} else cpuAdvance s23 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test23]
      exact congrArg (fun pc => {s23 with pc := pc}) (advanceAt (s := s23) H23.pc 4)) rfl
  let s24 := {s23 with pc := pcAt e 96}
  exact F20.pre (F21.pre (F22.pre (F23.pre (F24.pre (rest u24 s24 H24 M19
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_11] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl))))))

private theorem larger (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : val xs l < val xs (l+1))
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r (l+1)) tail) :
    (W e m a) xs (.p7 k n r l) (loadRight l .rv ++ tail) := by
  intro u24 s24 H24 M24 R24_10 R24_11 R24_12 R24_13 R24_5 R24_7 R24_6 R24_28
  have loc25 : s24.reg 28 + (8#12).signExtend 64 = addr (cell a (l+1)) := by
    change s24.reg 28 + addr 8 = _
    rw [R24_28,cellNext]
  have valid25 : (l+1) < a.xs.length := by omega
  obtain ⟨u25,F25,H25⟩ := loadWord ha (s := s24) H24 (by decide) (by decide) 29 28 8
    (cell a (l+1)) (val xs (l+1)) loc25 (cellFit he valid25) (window ha valid25) (aligned he valid25)
    (fun _ h => .inl (inside valid25 h)) (M24.read valid25) (by decide)
    (by decide) (decode96 _ H24.board)
  let s25 := cpuPut (cpuAdvance s24 4) 29 (addr (val xs (l+1)))
  have V7 : s25.reg 7 = addr (val xs l) := (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R24_7] <;> rfl)
  have V29 : s25.reg 29 = addr (val xs (l+1)) := (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC] <;> rfl)
  have test25 : ¬((s25.reg 29).toNat ≤ (s25.reg 7).toNat) := by
    rw [V7,V29]
    simp only [← BitVec.toNat_inj,
      addrVal (val_lt xs l), addrVal (val_lt xs (l+1))]
    omega
  obtain ⟨u26,F26,H26⟩ := branch (s := s25) H25 (by decide) (by decide) (br 7 29 12 .BGEU)
    (by decide) (decode100 _ H25.board) (retireBgeu _ s25 H25.agree H25.board 7 29 12 (by decide) (H25.even (by decide) (by decide))) rfl 104 (by
      change (if decide ((s25.reg 29).toNat ≤ (s25.reg 7).toNat) then {s25 with pc := s25.pc + (12#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test25]
      exact congrArg (fun pc => {s25 with pc := pc}) (advanceAt (s := s25) H25.pc 4)) rfl
  let s26 := {s25 with pc := pcAt e 104}
  obtain ⟨u27,F27,H27⟩ := setReg (s := s26) H26 (by decide) (by decide) (addi 5 6 0)
    (by decide) (decode104 _ H26.board) (retireAddi _ s26 H26.agree H26.board 5 6 0) rfl
    5 (addr (l+1)) (by decide) (by
      change cpuPut (cpuAdvance s26 4) 5 (s26.reg 6 + 0#64) = _
      simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_6, BitVec.add_zero] <;> rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s27 := cpuPut (cpuAdvance s26 4) 5 (addr (l+1))
  obtain ⟨u28,F28,H28⟩ := setReg (s := s27) H27 (by decide) (by decide) (addi 7 29 0)
    (by decide) (decode108 _ H27.board) (retireAddi _ s27 H27.agree H27.board 7 29 0) rfl
    7 (addr (val xs (l+1))) (by decide) (by
      change cpuPut (cpuAdvance s27 4) 7 (s27.reg 29 + 0#64) = _
      simp (config := {decide := true}) only [s27, s26, s25, putSelf, putOther, regPC, BitVec.add_zero] <;> rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s27 4) 7 (addr (val xs (l+1)))
  exact F25.pre (F26.pre (F27.pre (F28.pre (rest u28 s28 H28 M24
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_10] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_11] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_12] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_13] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_5] <;> rfl)
    (by simp (config := {decide := true}) only [s28, s27, s26, s25, putSelf, putOther, regPC, R24_7] <;> rfl)))))

private theorem smaller (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : val xs (l+1) ≤ val xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p7 k n r l) (loadRightLow l .rv ++ tail) := by
  intro u24 s24 H24 M24 R24_10 R24_11 R24_12 R24_13 R24_5 R24_7 R24_6 R24_28
  have loc25 : s24.reg 28 + (8#12).signExtend 64 = addr (cell a (l+1)) := by
    change s24.reg 28 + addr 8 = _
    rw [R24_28,cellNext]
  have valid25 : (l+1) < a.xs.length := by omega
  obtain ⟨u25,F25,H25⟩ := loadWord ha (s := s24) H24 (by decide) (by decide) 29 28 8
    (cell a (l+1)) (val xs (l+1)) loc25 (cellFit he valid25) (window ha valid25) (aligned he valid25)
    (fun _ h => .inl (inside valid25 h)) (M24.read valid25) (by decide)
    (by decide) (decode96 _ H24.board)
  let s25 := cpuPut (cpuAdvance s24 4) 29 (addr (val xs (l+1)))
  have V7 : s25.reg 7 = addr (val xs l) := (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R24_7] <;> rfl)
  have V29 : s25.reg 29 = addr (val xs (l+1)) := (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC] <;> rfl)
  have test25 : ((s25.reg 29).toNat ≤ (s25.reg 7).toNat) := by
    rw [V7,V29]
    simp only [← BitVec.toNat_inj,
      addrVal (val_lt xs l), addrVal (val_lt xs (l+1))]
    omega
  obtain ⟨u26,F26,H26⟩ := branch (s := s25) H25 (by decide) (by decide) (br 7 29 12 .BGEU)
    (by decide) (decode100 _ H25.board) (retireBgeu _ s25 H25.agree H25.board 7 29 12 (by decide) (H25.even (by decide) (by decide))) rfl 112 (by
      change (if decide ((s25.reg 29).toNat ≤ (s25.reg 7).toNat) then {s25 with pc := s25.pc + (12#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test25]
      rw [H25.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s26 := {s25 with pc := pcAt e 112}
  exact F25.pre (F26.pre (rest u26 s26 H26 M24
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_10] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_11] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_12] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_13] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_5] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, putSelf, putOther, regPC, R24_7] <;> rfl)))

private theorem inOrder (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : val xs c ≤ val xs r)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p8 k n r c) (testRoot r .rv ++ tail) := by
  intro u28 s28 H28 M28 R28_10 R28_11 R28_12 R28_13 R28_5 R28_7
  obtain ⟨u29,F29,H29⟩ := setReg (s := s28) H28 (by decide) (by decide) (shift 28 13 3 .SLLI)
    (by decide) (decode112 _ H28.board) (retireSll _ s28 H28.agree H28.board 28 13 3) rfl
    28 (addr (8*r)) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 28 (s28.reg 13 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R28_13, stride] <;> rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s29 := cpuPut (cpuAdvance s28 4) 28 (addr (8*r))
  obtain ⟨u30,F30,H30⟩ := setReg (s := s29) H29 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by decide) (decode116 _ H29.board) (retireAdd _ s29 H29.agree H29.board 28 10 28) rfl
    28 (addr (cell a r)) (by decide) (by
      change cpuPut (cpuAdvance s29 4) 28 (s29.reg 10 + s29.reg 28) = _
      simp (config := {decide := true}) only [s29, putSelf, putOther, regPC, R28_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 4) 28 (addr (cell a r))
  have loc31 : s30.reg 28 + (0#12).signExtend 64 = addr (cell a r) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s30, s29, putSelf, putOther, regPC] <;> rfl)
  have valid31 : r < a.xs.length := by omega
  obtain ⟨u31,F31,H31⟩ := loadWord ha (s := s30) H30 (by decide) (by decide) 29 28 0
    (cell a r) (val xs r) loc31 (cellFit he valid31) (window ha valid31) (aligned he valid31)
    (fun _ h => .inl (inside valid31 h)) (M28.read valid31) (by decide)
    (by decide) (decode120 _ H30.board)
  let s31 := cpuPut (cpuAdvance s30 4) 29 (addr (val xs r))
  have V29 : s31.reg 29 = addr (val xs r) := (by simp (config := {decide := true}) only [s31, s30, s29, putSelf, putOther, regPC] <;> rfl)
  have V7 : s31.reg 7 = addr (val xs c) := (by simp (config := {decide := true}) only [s31, s30, s29, putSelf, putOther, regPC, R28_7] <;> rfl)
  have test31 : ((s31.reg 7).toNat ≤ (s31.reg 29).toNat) := by
    rw [V29,V7]
    simp only [← BitVec.toNat_inj,
      addrVal (val_lt xs r), addrVal (val_lt xs c)]
    omega
  obtain ⟨u32,F32,H32⟩ := branch (s := s31) H31 (by decide) (by decide) (br 29 7 28 .BGEU)
    (by decide) (decode124 _ H31.board) (retireBgeu _ s31 H31.agree H31.board 29 7 28 (by decide) (H31.even (by decide) (by decide))) rfl 152 (by
      change (if decide ((s31.reg 7).toNat ≤ (s31.reg 29).toNat) then {s31 with pc := s31.pc + (28#13).signExtend 64} else cpuAdvance s31 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test31]
      rw [H31.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s32 := {s31 with pc := pcAt e 152}
  exact F29.pre (F30.pre (F31.pre (F32.pre (rest u32 s32 H32 M28
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_10] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_11] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_12] <;> rfl)))))

private theorem needsSwap (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : val xs r < val xs c)
    {tail : List Row} (rest : (W e m a) xs (.p9 k n r c) tail) :
    (W e m a) xs (.p8 k n r c) (testRoot r .rv ++ tail) := by
  intro u28 s28 H28 M28 R28_10 R28_11 R28_12 R28_13 R28_5 R28_7
  obtain ⟨u29,F29,H29⟩ := setReg (s := s28) H28 (by decide) (by decide) (shift 28 13 3 .SLLI)
    (by decide) (decode112 _ H28.board) (retireSll _ s28 H28.agree H28.board 28 13 3) rfl
    28 (addr (8*r)) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 28 (s28.reg 13 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R28_13, stride] <;> rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s29 := cpuPut (cpuAdvance s28 4) 28 (addr (8*r))
  obtain ⟨u30,F30,H30⟩ := setReg (s := s29) H29 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by decide) (decode116 _ H29.board) (retireAdd _ s29 H29.agree H29.board 28 10 28) rfl
    28 (addr (cell a r)) (by decide) (by
      change cpuPut (cpuAdvance s29 4) 28 (s29.reg 10 + s29.reg 28) = _
      simp (config := {decide := true}) only [s29, putSelf, putOther, regPC, R28_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 4) 28 (addr (cell a r))
  have loc31 : s30.reg 28 + (0#12).signExtend 64 = addr (cell a r) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s30, s29, putSelf, putOther, regPC] <;> rfl)
  have valid31 : r < a.xs.length := by omega
  obtain ⟨u31,F31,H31⟩ := loadWord ha (s := s30) H30 (by decide) (by decide) 29 28 0
    (cell a r) (val xs r) loc31 (cellFit he valid31) (window ha valid31) (aligned he valid31)
    (fun _ h => .inl (inside valid31 h)) (M28.read valid31) (by decide)
    (by decide) (decode120 _ H30.board)
  let s31 := cpuPut (cpuAdvance s30 4) 29 (addr (val xs r))
  have V29 : s31.reg 29 = addr (val xs r) := (by simp (config := {decide := true}) only [s31, s30, s29, putSelf, putOther, regPC] <;> rfl)
  have V7 : s31.reg 7 = addr (val xs c) := (by simp (config := {decide := true}) only [s31, s30, s29, putSelf, putOther, regPC, R28_7] <;> rfl)
  have test31 : ¬((s31.reg 7).toNat ≤ (s31.reg 29).toNat) := by
    rw [V29,V7]
    simp only [← BitVec.toNat_inj,
      addrVal (val_lt xs r), addrVal (val_lt xs c)]
    omega
  obtain ⟨u32,F32,H32⟩ := branch (s := s31) H31 (by decide) (by decide) (br 29 7 28 .BGEU)
    (by decide) (decode124 _ H31.board) (retireBgeu _ s31 H31.agree H31.board 29 7 28 (by decide) (H31.even (by decide) (by decide))) rfl 128 (by
      change (if decide ((s31.reg 7).toNat ≤ (s31.reg 29).toNat) then {s31 with pc := s31.pc + (28#13).signExtend 64} else cpuAdvance s31 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test31]
      exact congrArg (fun pc => {s31 with pc := pc}) (advanceAt (s := s31) H31.pc 4)) rfl
  let s32 := {s31 with pc := pcAt e 128}
  exact F29.pre (F30.pre (F31.pre (F32.pre (rest u32 s32 H32 M28
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_10] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_11] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_12] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_13] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_5] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC, R28_7] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, putSelf, putOther, regPC] <;> rfl)))))

private theorem swapDown (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : c < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs r c) (.p5 k n c) tail) :
    (W e m a) xs (.p9 k n r c) (promote r c .rv ++ tail) := by
  intro u32 s32 H32 M32 R32_10 R32_11 R32_12 R32_13 R32_5 R32_7 R32_29 R32_28
  have loc33 : s32.reg 28 + (0#12).signExtend 64 = addr (cell a r) := by
    exact (BitVec.add_zero _).trans R32_28
  have valid33 : r < a.xs.length := by omega
  obtain ⟨u33,s33,F33,H33,M33,K33⟩ := storeCell ha he H32 M32
    (by decide) (by decide) 7 28 r valid33 loc33 (Lantern.Reference.SortU64.word xs c)
    R32_7 (by decide) (decode128 _ H32.board)
  obtain ⟨u34,F34,H34⟩ := setReg (s := s33) H33 (by decide) (by decide) (shift 6 5 3 .SLLI)
    (by decide) (decode132 _ H33.board) (retireSll _ s33 H33.agree H33.board 6 5 3) rfl
    6 (addr (8*c)) (by decide) (by
      change cpuPut (cpuAdvance s33 4) 6 (s33.reg 5 <<< (3 : Nat)) = _
      simp (config := {decide := true}) only [K33, putSelf, putOther, regPC, R32_5, stride] <;> rfl)
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  let s34 := cpuPut (cpuAdvance s33 4) 6 (addr (8*c))
  obtain ⟨u35,F35,H35⟩ := setReg (s := s34) H34 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by decide) (decode136 _ H34.board) (retireAdd _ s34 H34.agree H34.board 6 10 6) rfl
    6 (addr (cell a c)) (by decide) (by
      change cpuPut (cpuAdvance s34 4) 6 (s34.reg 10 + s34.reg 6) = _
      simp (config := {decide := true}) only [s34, K33, putSelf, putOther, regPC, R32_10, ← BitVec.ofNat_add,cell] <;> rfl)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  let s35 := cpuPut (cpuAdvance s34 4) 6 (addr (cell a c))
  have loc36 : s35.reg 6 + (0#12).signExtend 64 = addr (cell a c) := by
    exact (BitVec.add_zero _).trans (by simp (config := {decide := true}) only [s35, s34, K33, putSelf, putOther, regPC] <;> rfl)
  have valid36 : c < a.xs.length := by omega
  obtain ⟨u36,s36,F36,H36,M36,K36⟩ := storeCell ha he H35 M33
    (by decide) (by decide) 29 6 c valid36 loc36 (Lantern.Reference.SortU64.word xs r)
    (by simp (config := {decide := true}) only [s35, s34, K33, putSelf, putOther, regPC, R32_29] <;> rfl) (by decide) (decode140 _ H35.board)
  obtain ⟨u37,F37,H37⟩ := setReg (s := s36) H36 (by decide) (by decide) (addi 13 5 0)
    (by decide) (decode144 _ H36.board) (retireAddi _ s36 H36.agree H36.board 13 5 0) rfl
    13 (addr (c)) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 13 (s36.reg 5 + 0#64) = _
      simp (config := {decide := true}) only [K36, s35, s34, K33, putSelf, putOther, regPC, R32_5, BitVec.add_zero] <;> rfl)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s37 := cpuPut (cpuAdvance s36 4) 13 (addr (c))
  obtain ⟨u38,F38,H38⟩ := branch (s := s37) H37 (by decide) (by decide) (jump (-84))
    (by decide) (decode148 _ H37.board) (retireJump _ s37 H37.agree H37.board (-84) (by decide) (H37.even (by decide) (by decide))) rfl 64 (by
      change {s37 with pc := s37.pc + ((-84) : BitVec 21).signExtend 64} = _
      rw [H37.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s38 := {s37 with pc := pcAt e 64}
  exact F33.pre (F34.pre (F35.pre (F36.pre (F37.pre (F38.pre (rest u38 s38 H38 M36
    (by simp (config := {decide := true}) only [s38, s37, K36, s35, s34, K33, putSelf, putOther, regPC, R32_10] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, K36, s35, s34, K33, putSelf, putOther, regPC, R32_11] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, K36, s35, s34, K33, putSelf, putOther, regPC, R32_12] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, K36, s35, s34, K33, putSelf, putOther, regPC, R32_13] <;> rfl)))))))

private theorem restart (_ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p1 k n) tail) :
    (W e m a) xs (.p10 k n) (again .rv ++ tail) := by
  intro u38 s38 H38 M38 R38_10 R38_11 R38_12
  obtain ⟨u39,F39,H39⟩ := branch (s := s38) H38 (by decide) (by decide) (jump (-144))
    (by decide) (decode152 _ H38.board) (retireJump _ s38 H38.agree H38.board (-144) (by decide) (H38.even (by decide) (by decide))) rfl 8 (by
      change {s38 with pc := s38.pc + ((-144) : BitVec 21).signExtend 64} = _
      rw [H38.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s39 := {s38 with pc := pcAt e 8}
  exact F39.pre (rest u39 s39 H39 M38
    (by simp (config := {decide := true}) only [s39, putSelf, putOther, regPC, R38_10] <;> rfl)
    (by simp (config := {decide := true}) only [s39, putSelf, putOther, regPC, R38_11] <;> rfl)
    (by simp (config := {decide := true}) only [s39, putSelf, putOther, regPC, R38_12] <;> rfl))

private theorem exitSort (ha : admitted e m a) (_he : Entry m a) :
    (W e m a) (sort a.xs) (.p11) (finishSort .rv) := by
  intro u s h mem
  exact finishStatus ha h ⟨⟨rfl,mem.data⟩,mem.frame⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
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

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have st : Steps a .rv (W e m a) :=
    ⟨beginRun ha he,
     buildMore ha he,
     buildDone ha he,
     decStart ha he,
     small ha he,
     unsorted ha he,
     removeMax ha he,
     leaf ha he,
     hasLeft ha he,
     onlyLeft ha he,
     both ha he,
     larger ha he,
     smaller ha he,
     inOrder ha he,
     needsSwap ha he,
     swapDown ha he,
     restart ha he,
     exitSort ha he⟩
  obtain ⟨final,walk,abi,sys,result,frame⟩ := scheduleRun st m0 s0 H0 (Kept.start he h.memory) mem
    (h.argRegs 0 (by simp [argsList])) (h.argRegs 1 (by simp [argsList]))
  exact ⟨⟨final,walk,⟨abi,sys⟩,result,frame⟩⟩

end Lantern.Proofs.RISCV64.SortU64
