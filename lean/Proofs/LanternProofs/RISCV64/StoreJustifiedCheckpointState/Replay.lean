import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.StoreJustifiedCheckpointState.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.StoreJustifiedCheckpointState

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private structure Ready (e : Env) (preset : Preset) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed preset e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 15 → r ≠ 30 → r ≠ 31 → r ≠ 14 → r ≠ 16 → r ≠ 17 →  s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



variable {preset : Preset}
private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e preset i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q) ∧
    ((f.cpu.reg 10).toNat ≠ 0 → ∀ q, Within a.store a.storeBytes q → f.cpu.mem q = m q)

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

private theorem Ready.unchanged (h : Ready e preset k u s) (r : Reg)
    (hr : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 15 ∧ r ≠ 30 ∧ r ≠ 31 ∧ r ≠ 14 ∧ r ≠ 16 ∧ r ≠ 17) : s.reg r = e.cpu.reg r := by
  obtain ⟨n5,n6,n7,n10,n29,n28,n11,n13,n14,n15,n30,n31,q14,q16,q17⟩ := hr
  exact h.saved r n5 n6 n7 n10 n29 n28 n11 n13 n14 n15 n30 n31 q14 q16 q17

private theorem Ready.even (h : Ready e preset k u s) (hk : k % 2 = 0) (lim : k+4 ≤ lengthOf preset) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega


open lantern_seen_size (cLi cMv cAdd cAddi retireCMv retireCAdd retireCAddi retireCLi)
open lantern_zero_deltas (cjump retireCJump)
private theorem exec32 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = false)
    (dec : Dec32 preset u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed preset e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 15 → r ≠ 30 → r ≠ 31 → r ≠ 14 → r ≠ 16 → r ≠ 17 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e preset j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg4 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = false)
    (dec : Dec32 preset u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 11 ∨ dst = 12 ∨ dst = 13 ∨ dst = 15 ∨ dst = 30 ∨ dst = 31 ∨ dst = 14 ∨ dst = 16 ∨ dst = 17)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e preset (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w30 w31 q14 q16 q17
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w30 w31 q14 q16 q17)

private theorem branch4 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = false)
    (dec : Dec32 preset u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e preset j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem exec16 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = true)
    (dec : Dec16 preset u k op) (rt : Retired e.canRead u s 2 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed preset e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 15 → r ≠ 30 → r ≠ 31 → r ≠ 14 → r ≠ 16 → r ≠ 17 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e preset j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step16 h.agree h.board h.code k even (by omega) h.pc (.inl lim) op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg2 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = true)
    (dec : Dec16 preset u k op) (rt : Retired e.canRead u s 2 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 11 ∨ dst = 12 ∨ dst = 13 ∨ dst = 15 ∨ dst = 30 ∨ dst = 31 ∨ dst = 14 ∨ dst = 16 ∨ dst = 17)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 2) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 2) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e preset (k+2) v dest := by
  refine exec16 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 2
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w30 w31 q14 q16 q17
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w30 w31 q14 q16 q17)

private theorem branch2 (h : Ready e preset k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf preset)
    (op : instruction) (wide : isRVC (half preset k) = true)
    (dec : Dec16 preset u k op) (rt : Retired e.canRead u s 2 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e preset j v {s with pc := pcAt e j} :=
  exec16 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem close (ha : admitted e m a) (h : Ready e preset k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q) ∧
      ((s.reg 10).toNat ≠ 0 → ∀ q, Within a.store a.storeBytes q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ lengthOf preset) (room : k%4 = 2)
    (wide : isRVC (half preset k) = true) (dec : Dec16 preset u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc (.inr room) returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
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

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl



private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private theorem window (ha : admitted e m a) (he : Entry m a)
    {w : Bool} {ptr len : Nat} (g : Grant a w ptr len) (pos : 0 < len) :
    RAMWindow (addr ptr) len := by
  have fit := g.fit
  unfold Fits at fit
  have byte (j : Nat) (hj : j < len) : RAMWindow (addr (ptr+j)) 1 := by
    have ok := g.ok _ (localByte g.fit hj)
    apply ha.1.readableRAM
    apply ha.2.1.readPerm
    cases w
    · exact ok
    · exact Or.inl (Writable.inside he ok)
  have low := byte 0 pos
  have high := byte (len-1) (by omega)
  unfold RAMWindow at low high ⊢
  rw [addrVal (by omega)] at low high ⊢
  omega

private theorem aligned {w : Bool} {ptr : Nat} (g : Grant a w ptr 8) :
    (addr ptr).toNat % 8 = 0 := by
  have := g.fit
  unfold Fits at this
  rw [addrVal (by omega)]
  exact g.aligned

private theorem loadWord (ha : admitted e m a) (he : Entry m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset) (d x : Reg) (imm : BitVec 12)
    (p n : Nat) (ptr : s.reg x + imm.signExtend 64 = addr p)
    (g : Grant a false p 8) (eq : u64At s.mem p = n)
    (small : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 29 ∨ d = 28 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 15 ∨ d = 30 ∨ d = 31 ∨ d = 14 ∨ d = 16 ∨ d = 17)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt d x imm)) :
    let dest := cpuPut (cpuAdvance s 4) d (addr n)
    ∃ v, Fragment e u s v dest (rd e k p) ∧ Ready e a.preset (k+4) v dest := by
  have hr : canReadSpan e.canRead (s.reg x + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _
      (g.byte hj))
  have rt : Retired e.canRead u s 4 (readAt d x imm) := NodeForkLimit.retire_load_8 u s
    h.agree h.board 4 x d imm (ptr.symm ▸ window ha he g (by decide)) (ptr.symm ▸ aligned g) hr
  apply setReg4 h even lim _ wide dec rt rfl d _ small
  · change cpuPut _ _ (read64Mem s.mem (s.reg x + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ g.fit,eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩

private theorem loadByte (ha : admitted e m a) (he : Entry m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset) (d x : Reg) (imm : BitVec 12)
    (p n : Nat) (ptr : s.reg x + imm.signExtend 64 = addr p)
    (g : Grant a false p 1) (eq : (byteAt s.mem p).toNat = n)
    (small : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 29 ∨ d = 28 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 15 ∨ d = 30 ∨ d = 31 ∨ d = 14 ∨ d = 16 ∨ d = 17)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (byteAtReg d x imm)) :
    let dest := cpuPut (cpuAdvance s 4) d (addr n)
    ∃ v, Fragment e u s v dest (⟨pcAt e k,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩ : Event) ∧ Ready e a.preset (k+4) v dest := by
  have hr : canReadSpan e.canRead (s.reg x + imm.signExtend 64) 1 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (g.byte hj))
  have rt : Retired e.canRead u s 4 (byteAtReg d x imm) := lantern_node_aggregate.retire_load_1 u s
    h.agree h.board 4 x d imm (ptr.symm ▸ window ha he g (by decide)) (by omega) hr
  apply setReg4 h even lim _ wide dec rt rfl d _ small
  · change cpuPut _ _ ((s.mem (s.reg x + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr,← eq]
    have val : (s.mem (addr p)).zeroExtend 64 = addr (byteAt s.mem p).toNat := by
      change _ = addr (s.mem (addr p)).toNat
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    rw [val]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 1]) ptr,rfl⟩

private theorem storeCell (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset) (d x : Reg) (imm : BitVec 12)
    (p n : Nat) (ptr : s.reg x + imm.signExtend 64 = addr p)
    (g : Grant a true p 8) (hn : n < 2^64) (value : s.reg d = addr n)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (publish d x imm)) :
    ∃ v t, Fragment e u s v t (wr e k p) ∧ Ready e a.preset (k+4) v t ∧
      Put s.mem t.mem p n ∧ t.reg = s.reg := by
  let post := store64Mem s.mem (addr p) (addr n)
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := g.fit
  have rt : Retired e.canRead u s 4 (publish d x imm) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 d x imm
      (ptr.symm ▸ window ha he g (by decide)) (ptr.symm ▸ aligned g)
  have cpu : cpuStep s (publish d x imm) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg x + imm.signExtend 64) (s.reg d) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish d x imm),none⟩ : Event) = wr e k p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within p 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      have len : lengthOf a.preset ≤ 272 := by cases a.preset <;> decide
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (g.ok _ w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec rt rfl cpu obs
    (j := k+4) (advanceAt (s := s) (i := k) h.pc 4) code h.saved
  exact ⟨v,dest,frag,rdy,⟨(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hn),frame⟩,rfl⟩

private theorem Ready.cast (h : Ready e preset k u s) {k' : Nat} (eq : k = k') :
    Ready e preset k' u s := eq ▸ h


def offsetAt (p : Preset) (i : Nat) := physical p ([0, 4, 8, 10, 14, 18, 20, 24, 28, 32, 34, 38, 40, 44, 48, 52, 54, 56, 58, 62, 64, 68, 72, 76, 80, 84, 88, 90, 94, 98, 100, 104, 106, 110, 112, 114, 118, 122, 126, 128, 132, 134, 138, 142, 146, 148, 152, 154, 158, 162, 166, 170, 174, 178, 180, 184, 188, 192, 196, 200, 204, 208, 210, 212, 216, 220, 224, 228, 232, 236, 240, 244, 248, 252, 256, 260, 262, 264, 266, 268, 270] : List Nat)[i]!

def observe (e : Env) (a : Args) (r : Row) :=
  let k := offsetAt a.preset r.1
  match r.2 with
  | .quiet => quiet e k
  | .pairIn _ | .pairOut _ => quiet e k
  | .entries => rd e k (a.store+280)
  | .count => rd e k (a.store+288)
  | .validators => rd e k (field a)
  | .length => rd e k (field a+8)
  | .slot => rd e k (a.state+48)
  | .total => wr e k (a.store+256)
  | .activation i => rd e k (record a i+104)
  | .exiting i => rd e k (record a i+112)
  | .slashed i => (⟨pcAt e k,e.cpu.reg 2,[⟨false,addr (record a i+88),1⟩],none⟩ : Event)
  | .balance i => rd e k (record a i+80)
  | .flags i => rd e k (row a i+24)
  | .saveBal i => wr e k (row a i+16)
  | .saveFlags i => wr e k (row a i+24)
  | .src i => rd e k (a.store+24+8 * i)
  | .dst i => wr e k (a.store+216+8 * i)

noncomputable def footprint (e : Env) (a : Args) := (schedule a .rv).map (observe e a)

private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun p rows => match p with
  | .p0 => ∀ u s, Ready e a.preset (physical a.preset 0) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 11 = addr (a.state) →
      Runs e m a u s (rows.map (observe e a))
  | .p1 => ∀ u s, Ready e a.preset (physical a.preset 44) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 11 = addr (a.state) →
      s.reg 12 = addr (row a 0) → s.reg 13 = addr (a.count) →
      s.reg 15 = addr (a.size) → s.reg 14 = addr (record a 0) →
      Runs e m a u s (rows.map (observe e a))
  | .p2 i => ∀ u s, Ready e a.preset (physical a.preset 58) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 6 = addr (prefixSum a i) →
      s.reg 28 = addr (record a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p3 i => ∀ u s, Ready e a.preset (physical a.preset 62) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 6 = addr (prefixSum a i) →
      s.reg 28 = addr (record a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p4 i => ∀ u s, Ready e a.preset (physical a.preset 90) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 6 = addr (prefixSum a i) →
      s.reg 28 = addr (record a i) → s.reg 29 = addr (mark a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p5 i => ∀ u s, Ready e a.preset (physical a.preset 106) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 6 = addr (prefixSum a (i+1)) →
      s.reg 28 = addr (record a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p6 => ∀ u s, Ready e a.preset (physical a.preset 114) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 6 = addr (prefixSum a a.size) →
      Runs e m a u s (rows.map (observe e a))
  | .p7 => ∀ u s, Ready e a.preset (physical a.preset 128) u s →
      s.mem = m →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a 0) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a 0) → s.reg 5 = addr (now a) →
      s.reg 6 = addr (total a) →
      Runs e m a u s (rows.map (observe e a))
  | .p8 i => ∀ u s, Ready e a.preset (physical a.preset 134) u s →
      Frame m a s.mem → Filled a i s.mem →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a i) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a (min i a.size)) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) →
      Runs e m a u s (rows.map (observe e a))
  | .p9 i => ∀ u s, Ready e a.preset (physical a.preset 138) u s →
      Frame m a s.mem → Filled a i s.mem →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a i) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a (min i a.size)) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) →
      Runs e m a u s (rows.map (observe e a))
  | .p10 i => ∀ u s, Ready e a.preset (physical a.preset 152) u s →
      Frame m a s.mem → Filled a i s.mem →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a i) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a i) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 31 = addr (keep a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p11 i => ∀ u s, Ready e a.preset (physical a.preset 180) u s →
      Frame m a s.mem → Filled a i s.mem →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a i) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a i) → s.reg 5 = addr (now a) →
      s.reg 29 = addr (mark a i) → s.reg 7 = addr (i) →
      s.reg 31 = addr (keep a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p12 i => ∀ u s, Ready e a.preset (physical a.preset 196) u s →
      Frame m a s.mem → Filled a i s.mem →
      s.reg 10 = addr (a.store) → s.reg 12 = addr (row a i) →
      s.reg 13 = addr (a.count) → s.reg 15 = addr (a.size) →
      s.reg 14 = addr (record a (min (i+1) a.size)) → s.reg 5 = addr (now a) →
      s.reg 7 = addr (i) → s.reg 31 = addr (newFlags a i) →
      s.reg 30 = addr (newBalance a i) →
      Runs e m a u s (rows.map (observe e a))
  | .p13 => ∀ u s, Ready e a.preset (physical a.preset 212) u s →
      Frame m a s.mem → Filled a a.count s.mem →
      s.reg 10 = addr (a.store) →
      Runs e m a u s (rows.map (observe e a))
  | .p14 => ∀ u s, Ready e a.preset (physical a.preset 260) u s →
      Frame m a s.mem → Published a s.mem →
      Runs e m a u s (rows.map (observe e a))
  | .p15 => ∀ u s, Ready e a.preset (physical a.preset 264) u s →
      s.mem = m →
      Runs e m a u s (rows.map (observe e a))
  | .p16 => ∀ u s, Ready e a.preset (physical a.preset 268) u s →
      s.mem = m →
      Runs e m a u s (rows.map (observe e a))


private theorem sumAddr (n j : Nat) : addr n + addr j = addr (n+j) :=
  (BitVec.ofNat_add ..).symm

private theorem maskFlags (x : UInt64) :
    addr x.toNat &&& 26 = addr (x.toNat &&& 26) := by
  change addr x.toNat &&& addr 26 = _
  simp only [addr,BitVec.ofNat_and]

private theorem shiftSlot (a : Args) : addr a.slot.toNat >>> (bits a.preset).toNat = addr (now a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _),
    Nat.shiftRight_eq_div_pow]
  have h := epoch_eq a
  unfold now at h
  cases hp : a.preset <;> rw [hp] at h <;> exact h.symm

private theorem wrap (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [addrVal hx,BitVec.toNat_ofNat]
  by_cases h : 2^64 ≤ x+y
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def Head3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (rows : List Row) :=
  ∀ u s, Ready e a.preset (physical a.preset 10) u s → s.mem = m →
    s.reg 10 = addr (a.store) →
    s.reg 11 = addr (a.state) →
    s.reg 12 = addr (row a 0) →
    s.reg 13 = addr (a.count) →
    Runs e m a u s (rows.map (observe e a))

private def Head7 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (rows : List Row) :=
  ∀ u s, Ready e a.preset (physical a.preset 24) u s → s.mem = m →
    s.reg 10 = addr (a.store) →
    s.reg 11 = addr (a.state) →
    s.reg 12 = addr (row a 0) →
    s.reg 13 = addr (a.count) →
    s.reg 15 = addr (a.size) →
    Runs e m a u s (rows.map (observe e a))

private def Head11 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (rows : List Row) :=
  ∀ u s, Ready e a.preset (physical a.preset 38) u s → s.mem = m →
    s.reg 10 = addr (a.store) →
    s.reg 11 = addr (a.state) →
    s.reg 12 = addr (row a 0) →
    s.reg 13 = addr (a.count) →
    s.reg 15 = addr (a.size) →
    s.reg 14 = addr (a.registry) →
    Runs e m a u s (rows.map (observe e a))

private theorem part0 (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : Head3 e m a tail) :
    (W e m a) .p0 ([(0,.count), (1,.entries), (2,.quiet)] ++ tail) := by
  intro u0 s0 H0 mem R0_10 R0_11
  have V0_10 : s0.reg 10 = addr (a.store) := R0_10
  have A0 : s0.reg 10 + (288#12).signExtend 64 = addr (a.store+288) := by
    rw [V0_10]
    change addr _ + addr 288 = _
    rw [sumAddr]
  obtain ⟨u1,F1,H1⟩ := loadWord ha he (s := s0) H0 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 13 10 288
    (a.store+288) (a.count) A0 (he.grantCount) (by change u64At s0.mem _ = _;rw [mem,he.count]) (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s1 := cpuPut (cpuAdvance s0 4) 13 (addr (a.count))
  have V1_10 : s1.reg 10 = addr (a.store) := (by simp (config := {decide := true}) only [s1, putSelf, putOther, regPC, R0_10] <;> rfl)
  have A1 : s1.reg 10 + (280#12).signExtend 64 = addr (a.store+280) := by
    rw [V1_10]
    change addr _ + addr 280 = _
    rw [sumAddr]
  obtain ⟨u2,F2,H2⟩ := loadWord ha he (s := s1) H1 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 12 10 280
    (a.store+280) (a.offset) A1 (he.grantEntries) (by change u64At s0.mem _ = _;rw [mem,he.entries]) (by decide) (by cases a.preset <;> decide) (decode4 _ _ H1.board)
  let s2 := cpuPut (cpuAdvance s1 4) 12 (addr (a.offset))
  have V2_12 : s2.reg 12 = addr (a.offset) := (by simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl)
  have V2_10 : s2.reg 10 = addr (a.store) := (by simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC, R0_10] <;> rfl)
  obtain ⟨u3,F3,H3⟩ := setReg2 (s := s2) H2 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 12 10)
    (by cases a.preset <;> decide) (decode8 _ _ H2.board) (retireCAdd _ s2 H2.agree H2.board 12 10) rfl 12 (addr (row a 0)) (by decide)
    (by
      change cpuPut (cpuAdvance s2 2) 12 (s2.reg 12 + s2.reg 10) = _
      rw [V2_12,V2_10,sumAddr,Nat.add_comm]
      simp only [row,record,Nat.mul_zero,Nat.add_zero]) (ev := quiet e (physical a.preset 8)) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  let s3 := cpuPut (cpuAdvance s2 2) 12 (addr (row a 0))
  have result := rest u3 s3 H3 mem
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC, R0_10] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC, R0_11] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC] <;> rfl)
  exact F1.pre (F2.pre (F3.pre (result)))

private theorem part3mainnet (hp : a.preset = .mainnet) (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : Head7 e m a tail) :
    Head3 e m a ([(3,.quiet), (4,.quiet), (5,.quiet), (6,.length)] ++ tail) := by
  intro u3 s3 H3 mem R3_10 R3_11 R3_12 R3_13
  obtain ⟨u4,F4,H4⟩ := setReg4 (s := s3) H3 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (high 17 (offset a.preset))
    (by rw [hp];decide) (by rw [hp];exact decode10mainnet _ H3.board) (retireHigh 17 (offset a.preset) _ s3 H3.agree H3.board) rfl 17 (addr (524288)) (by decide)
    (by rw [hp];rfl) (ev := quiet e (physical a.preset 10)) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 4) 17 (addr (524288))
  change Ready e a.preset ((physical a.preset 10)+4) u4 s4 at H4
  have H4 : Ready e a.preset (physical a.preset 14) u4 s4 := H4.cast (by rw [hp];rfl)
  have V4_17 : s4.reg 17 = addr (524288) := (by simp (config := {decide := true}) only [s4, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u5,F5,H5⟩ := setReg4 (s := s4) H4 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 17 17 304)
    (by cases a.preset <;> decide) (decode14 _ _ H4.board) (retireAddi _ s4 H4.agree H4.board 17 17 304) rfl 17 (addr (524592)) (by decide)
    (by
      change cpuPut (cpuAdvance s4 4) 17 (s4.reg 17 + (304#12).signExtend 64) = _
      rw [V4_17]
      rfl) (ev := quiet e (physical a.preset 14)) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s5 := cpuPut (cpuAdvance s4 4) 17 (addr (524592))
  have V5_17 : s5.reg 17 = addr (524592) := (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC] <;> rfl)
  have V5_11 : s5.reg 11 = addr (a.state) := (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R3_11] <;> rfl)
  obtain ⟨u6,F6,H6⟩ := setReg2 (s := s5) H5 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 17 11)
    (by cases a.preset <;> decide) (decode18 _ _ H5.board) (retireCAdd _ s5 H5.agree H5.board 17 11) rfl 17 (addr (field a+8)) (by decide)
    (by
      change cpuPut (cpuAdvance s5 2) 17 (s5.reg 17 + s5.reg 11) = _
      rw [V5_17,V5_11,sumAddr,Nat.add_comm]
      unfold field;rw [hp];rfl) (ev := quiet e (physical a.preset 18)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  let s6 := cpuPut (cpuAdvance s5 2) 17 (addr (field a+8))
  have V6_17 : s6.reg 17 = addr (field a+8) := (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC] <;> rfl)
  have A6 : s6.reg 17 + (0#12).signExtend 64 = addr (field a+8) := by
    rw [V6_17]
    change addr _ + addr 0 = _
    rw [sumAddr]
    <;> simp only [Nat.add_zero]
  obtain ⟨u7,F7,H7⟩ := loadWord ha he (s := s6) H6 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 15 17 0
    (field a+8) (a.size) A6 (he.grantLength) (by change u64At s3.mem _ = _;rw [mem,he.length]) (by decide) (by cases a.preset <;> decide) (decode20 _ _ H6.board)
  let s7 := cpuPut (cpuAdvance s6 4) 15 (addr (a.size))
  have result := rest u7 s7 H7 mem
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_10] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_11] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_12] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_13] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC] <;> rfl)
  exact F4.pre (F5.pre (F6.pre (F7.pre (result))))

private theorem part3minimal (hp : a.preset = .minimal) (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : Head7 e m a tail) :
    Head3 e m a ([(3,.quiet), (4,.quiet), (5,.quiet), (6,.length)] ++ tail) := by
  intro u3 s3 H3 mem R3_10 R3_11 R3_12 R3_13
  obtain ⟨u4,F4,H4⟩ := setReg2 (s := s3) H3 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLui 17 1)
    (by rw [hp];decide) (by rw [hp];exact decode10minimal _ H3.board) (retireCLui _ s3 H3.agree H3.board) rfl 17 (addr (4096)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 10)) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 2) 17 (addr (4096))
  change Ready e a.preset ((physical a.preset 10)+2) u4 s4 at H4
  have H4 : Ready e a.preset (physical a.preset 14) u4 s4 := H4.cast (by rw [hp];rfl)
  have V4_17 : s4.reg 17 = addr (4096) := (by simp (config := {decide := true}) only [s4, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u5,F5,H5⟩ := setReg4 (s := s4) H4 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 17 17 304)
    (by cases a.preset <;> decide) (decode14 _ _ H4.board) (retireAddi _ s4 H4.agree H4.board 17 17 304) rfl 17 (addr (4400)) (by decide)
    (by
      change cpuPut (cpuAdvance s4 4) 17 (s4.reg 17 + (304#12).signExtend 64) = _
      rw [V4_17]
      rfl) (ev := quiet e (physical a.preset 14)) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s5 := cpuPut (cpuAdvance s4 4) 17 (addr (4400))
  have V5_17 : s5.reg 17 = addr (4400) := (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC] <;> rfl)
  have V5_11 : s5.reg 11 = addr (a.state) := (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R3_11] <;> rfl)
  obtain ⟨u6,F6,H6⟩ := setReg2 (s := s5) H5 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 17 11)
    (by cases a.preset <;> decide) (decode18 _ _ H5.board) (retireCAdd _ s5 H5.agree H5.board 17 11) rfl 17 (addr (field a+8)) (by decide)
    (by
      change cpuPut (cpuAdvance s5 2) 17 (s5.reg 17 + s5.reg 11) = _
      rw [V5_17,V5_11,sumAddr,Nat.add_comm]
      unfold field;rw [hp];rfl) (ev := quiet e (physical a.preset 18)) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  let s6 := cpuPut (cpuAdvance s5 2) 17 (addr (field a+8))
  have V6_17 : s6.reg 17 = addr (field a+8) := (by simp (config := {decide := true}) only [s6, s5, s4, putSelf, putOther, regPC] <;> rfl)
  have A6 : s6.reg 17 + (0#12).signExtend 64 = addr (field a+8) := by
    rw [V6_17]
    change addr _ + addr 0 = _
    rw [sumAddr]
    <;> simp only [Nat.add_zero]
  obtain ⟨u7,F7,H7⟩ := loadWord ha he (s := s6) H6 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 15 17 0
    (field a+8) (a.size) A6 (he.grantLength) (by change u64At s3.mem _ = _;rw [mem,he.length]) (by decide) (by cases a.preset <;> decide) (decode20 _ _ H6.board)
  let s7 := cpuPut (cpuAdvance s6 4) 15 (addr (a.size))
  have result := rest u7 s7 H7 mem
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_10] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_11] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_12] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC, R3_13] <;> rfl)
    (by simp (config := {decide := true}) only [s7, s6, s5, s4, putSelf, putOther, regPC] <;> rfl)
  exact F4.pre (F5.pre (F6.pre (F7.pre (result))))

private theorem part7mainnet (hp : a.preset = .mainnet) (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : Head11 e m a tail) :
    Head7 e m a ([(7,.quiet), (8,.quiet), (9,.quiet), (10,.validators)] ++ tail) := by
  intro u7 s7 H7 mem R7_10 R7_11 R7_12 R7_13 R7_15
  obtain ⟨u8,F8,H8⟩ := setReg4 (s := s7) H7 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (high 17 (offset a.preset))
    (by rw [hp];decide) (by rw [hp];exact decode24mainnet _ H7.board) (retireHigh 17 (offset a.preset) _ s7 H7.agree H7.board) rfl 17 (addr (524288)) (by decide)
    (by rw [hp];rfl) (ev := quiet e (physical a.preset 24)) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s7 4) 17 (addr (524288))
  change Ready e a.preset ((physical a.preset 24)+4) u8 s8 at H8
  have H8 : Ready e a.preset (physical a.preset 28) u8 s8 := H8.cast (by rw [hp];rfl)
  have V8_17 : s8.reg 17 = addr (524288) := (by simp (config := {decide := true}) only [s8, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u9,F9,H9⟩ := setReg4 (s := s8) H8 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 17 17 296)
    (by cases a.preset <;> decide) (decode28 _ _ H8.board) (retireAddi _ s8 H8.agree H8.board 17 17 296) rfl 17 (addr (524584)) (by decide)
    (by
      change cpuPut (cpuAdvance s8 4) 17 (s8.reg 17 + (296#12).signExtend 64) = _
      rw [V8_17]
      rfl) (ev := quiet e (physical a.preset 28)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s9 := cpuPut (cpuAdvance s8 4) 17 (addr (524584))
  have V9_17 : s9.reg 17 = addr (524584) := (by simp (config := {decide := true}) only [s9, s8, putSelf, putOther, regPC] <;> rfl)
  have V9_11 : s9.reg 11 = addr (a.state) := (by simp (config := {decide := true}) only [s9, s8, putSelf, putOther, regPC, R7_11] <;> rfl)
  obtain ⟨u10,F10,H10⟩ := setReg2 (s := s9) H9 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 17 11)
    (by cases a.preset <;> decide) (decode32 _ _ H9.board) (retireCAdd _ s9 H9.agree H9.board 17 11) rfl 17 (addr (field a)) (by decide)
    (by
      change cpuPut (cpuAdvance s9 2) 17 (s9.reg 17 + s9.reg 11) = _
      rw [V9_17,V9_11,sumAddr,Nat.add_comm]
      unfold field;rw [hp];rfl) (ev := quiet e (physical a.preset 32)) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  let s10 := cpuPut (cpuAdvance s9 2) 17 (addr (field a))
  have V10_17 : s10.reg 17 = addr (field a) := (by simp (config := {decide := true}) only [s10, s9, s8, putSelf, putOther, regPC] <;> rfl)
  have A10 : s10.reg 17 + (0#12).signExtend 64 = addr (field a) := by
    rw [V10_17]
    change addr _ + addr 0 = _
    rw [sumAddr]
    <;> simp only [Nat.add_zero]
  obtain ⟨u11,F11,H11⟩ := loadWord ha he (s := s10) H10 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 14 17 0
    (field a) (a.registry) A10 (he.grantValidators) (by change u64At s7.mem _ = _;rw [mem,he.validators]) (by decide) (by cases a.preset <;> decide) (decode34 _ _ H10.board)
  let s11 := cpuPut (cpuAdvance s10 4) 14 (addr (a.registry))
  have result := rest u11 s11 H11 mem
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_10] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_11] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_12] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_13] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_15] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC] <;> rfl)
  exact F8.pre (F9.pre (F10.pre (F11.pre (result))))

private theorem part7minimal (hp : a.preset = .minimal) (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : Head11 e m a tail) :
    Head7 e m a ([(7,.quiet), (8,.quiet), (9,.quiet), (10,.validators)] ++ tail) := by
  intro u7 s7 H7 mem R7_10 R7_11 R7_12 R7_13 R7_15
  obtain ⟨u8,F8,H8⟩ := setReg2 (s := s7) H7 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLui 17 1)
    (by rw [hp];decide) (by rw [hp];exact decode24minimal _ H7.board) (retireCLui _ s7 H7.agree H7.board) rfl 17 (addr (4096)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 24)) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s7 2) 17 (addr (4096))
  change Ready e a.preset ((physical a.preset 24)+2) u8 s8 at H8
  have H8 : Ready e a.preset (physical a.preset 28) u8 s8 := H8.cast (by rw [hp];rfl)
  have V8_17 : s8.reg 17 = addr (4096) := (by simp (config := {decide := true}) only [s8, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u9,F9,H9⟩ := setReg4 (s := s8) H8 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 17 17 296)
    (by cases a.preset <;> decide) (decode28 _ _ H8.board) (retireAddi _ s8 H8.agree H8.board 17 17 296) rfl 17 (addr (4392)) (by decide)
    (by
      change cpuPut (cpuAdvance s8 4) 17 (s8.reg 17 + (296#12).signExtend 64) = _
      rw [V8_17]
      rfl) (ev := quiet e (physical a.preset 28)) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s9 := cpuPut (cpuAdvance s8 4) 17 (addr (4392))
  have V9_17 : s9.reg 17 = addr (4392) := (by simp (config := {decide := true}) only [s9, s8, putSelf, putOther, regPC] <;> rfl)
  have V9_11 : s9.reg 11 = addr (a.state) := (by simp (config := {decide := true}) only [s9, s8, putSelf, putOther, regPC, R7_11] <;> rfl)
  obtain ⟨u10,F10,H10⟩ := setReg2 (s := s9) H9 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 17 11)
    (by cases a.preset <;> decide) (decode32 _ _ H9.board) (retireCAdd _ s9 H9.agree H9.board 17 11) rfl 17 (addr (field a)) (by decide)
    (by
      change cpuPut (cpuAdvance s9 2) 17 (s9.reg 17 + s9.reg 11) = _
      rw [V9_17,V9_11,sumAddr,Nat.add_comm]
      unfold field;rw [hp];rfl) (ev := quiet e (physical a.preset 32)) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  let s10 := cpuPut (cpuAdvance s9 2) 17 (addr (field a))
  have V10_17 : s10.reg 17 = addr (field a) := (by simp (config := {decide := true}) only [s10, s9, s8, putSelf, putOther, regPC] <;> rfl)
  have A10 : s10.reg 17 + (0#12).signExtend 64 = addr (field a) := by
    rw [V10_17]
    change addr _ + addr 0 = _
    rw [sumAddr]
    <;> simp only [Nat.add_zero]
  obtain ⟨u11,F11,H11⟩ := loadWord ha he (s := s10) H10 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 14 17 0
    (field a) (a.registry) A10 (he.grantValidators) (by change u64At s7.mem _ = _;rw [mem,he.validators]) (by decide) (by cases a.preset <;> decide) (decode34 _ _ H10.board)
  let s11 := cpuPut (cpuAdvance s10 4) 14 (addr (a.registry))
  have result := rest u11 s11 H11 mem
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_10] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_11] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_12] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_13] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC, R7_15] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, putSelf, putOther, regPC] <;> rfl)
  exact F8.pre (F9.pre (F10.pre (F11.pre (result))))

private theorem part11shortStore (_ha : admitted e m a) (he : Entry m a) (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    Head11 e m a ([(11,.quiet), (12,.quiet)] ++ tail) := by
  intro u11 s11 H11 mem R11_10 R11_11 R11_12 R11_13 R11_15 R11_14
  have V11_14 : s11.reg 14 = addr (a.registry) := R11_14
  have V11_11 : s11.reg 11 = addr (a.state) := R11_11
  obtain ⟨u12,F12,H12⟩ := setReg2 (s := s11) H11 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 14 11)
    (by cases a.preset <;> decide) (decode38 _ _ H11.board) (retireCAdd _ s11 H11.agree H11.board 14 11) rfl 14 (addr (record a 0)) (by decide)
    (by
      change cpuPut (cpuAdvance s11 2) 14 (s11.reg 14 + s11.reg 11) = _
      rw [V11_14,V11_11,sumAddr,Nat.add_comm]
      simp only [row,record,Nat.mul_zero,Nat.add_zero]) (ev := quiet e (physical a.preset 38)) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s11 2) 14 (addr (record a 0))
  have V12_13 : s12.reg 13 = addr (a.count) := (by simp (config := {decide := true}) only [s12, putSelf, putOther, regPC, R11_13] <;> rfl)
  have V12_15 : s12.reg 15 = addr (a.size) := (by simp (config := {decide := true}) only [s12, putSelf, putOther, regPC, R11_15] <;> rfl)
  have test12 : ((s12.reg 13).toNat < (s12.reg 15).toNat) := by
    rw [V12_13,V12_15]
    have lim := he.bounds
    rw [addrVal (by omega : a.count < 2^64), addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u13,F13,H13⟩ := branch4 (s := s12) H12 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 13 15 228 .BLTU)
    (by cases a.preset <;> decide) (decode40 _ _ H12.board) (retireBltu _ s12 H12.agree H12.board 13 15 228 (by
        apply access0_of_mod2
        change (s12.pc + (228#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 40) + (228#13).signExtend 64 = addr (physical a.preset 268) := by cases a.preset <;> rfl
        rw [H12.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 40) + (228#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H12.code (by cases a.preset <;> decide)]
        have := H12.code.aligned
        have : (physical a.preset 268) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 268) (by
      change (if decide ((s12.reg 13).toNat < (s12.reg 15).toNat) then {s12 with pc := s12.pc + (228#13).signExtend 64} else cpuAdvance s12 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test12]
      rw [H12.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s13 := {s12 with pc := pcAt e (physical a.preset 268)}
  have result := rest u13 s13 H13 mem
  exact F12.pre (F13.pre (result))

private theorem part11hasRoom (_ha : admitted e m a) (he : Entry m a) (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    Head11 e m a ([(11,.quiet), (12,.quiet)] ++ tail) := by
  intro u11 s11 H11 mem R11_10 R11_11 R11_12 R11_13 R11_15 R11_14
  have V11_14 : s11.reg 14 = addr (a.registry) := R11_14
  have V11_11 : s11.reg 11 = addr (a.state) := R11_11
  obtain ⟨u12,F12,H12⟩ := setReg2 (s := s11) H11 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 14 11)
    (by cases a.preset <;> decide) (decode38 _ _ H11.board) (retireCAdd _ s11 H11.agree H11.board 14 11) rfl 14 (addr (record a 0)) (by decide)
    (by
      change cpuPut (cpuAdvance s11 2) 14 (s11.reg 14 + s11.reg 11) = _
      rw [V11_14,V11_11,sumAddr,Nat.add_comm]
      simp only [row,record,Nat.mul_zero,Nat.add_zero]) (ev := quiet e (physical a.preset 38)) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s11 2) 14 (addr (record a 0))
  have V12_13 : s12.reg 13 = addr (a.count) := (by simp (config := {decide := true}) only [s12, putSelf, putOther, regPC, R11_13] <;> rfl)
  have V12_15 : s12.reg 15 = addr (a.size) := (by simp (config := {decide := true}) only [s12, putSelf, putOther, regPC, R11_15] <;> rfl)
  have test12 : ¬((s12.reg 13).toNat < (s12.reg 15).toNat) := by
    rw [V12_13,V12_15]
    have lim := he.bounds
    rw [addrVal (by omega : a.count < 2^64), addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u13,F13,H13⟩ := branch4 (s := s12) H12 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 13 15 228 .BLTU)
    (by cases a.preset <;> decide) (decode40 _ _ H12.board) (retireBltu _ s12 H12.agree H12.board 13 15 228 (by
        apply access0_of_mod2
        change (s12.pc + (228#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 40) + (228#13).signExtend 64 = addr (physical a.preset 268) := by cases a.preset <;> rfl
        rw [H12.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 40) + (228#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H12.code (by cases a.preset <;> decide)]
        have := H12.code.aligned
        have : (physical a.preset 268) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 44) (by
      change (if decide ((s12.reg 13).toNat < (s12.reg 15).toNat) then {s12 with pc := s12.pc + (228#13).signExtend 64} else cpuAdvance s12 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test12]
      exact congrArg (fun pc => {s12 with pc := pc}) (advanceAt (s := s12) H12.pc 4)) rfl
  let s13 := {s12 with pc := pcAt e (physical a.preset 44)}
  have result := rest u13 s13 H13 mem
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_10] <;> rfl)
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_11] <;> rfl)
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_12] <;> rfl)
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_13] <;> rfl)
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_15] <;> rfl)
    (by simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC, R11_14] <;> rfl)
  exact F12.pre (F13.pre (result))

private theorem shortStore (ha : admitted e m a) (he : Entry m a)
    (h0 : a.count < a.size)
    {tail : List Row} (rest : (W e m a) (.p16) tail) :
    (W e m a) (.p0) (shortStorePath a.preset .rv ++ tail) := by
  have next := part11shortStore ha he h0 rest
  by_cases hp : a.preset = .mainnet
  · exact part0 ha he (part3mainnet hp ha he (part7mainnet hp ha he next))
  · have hm : a.preset = .minimal := by cases h : a.preset <;> simp_all
    exact part0 ha he (part3minimal hm ha he (part7minimal hm ha he next))

private theorem hasRoom (ha : admitted e m a) (he : Entry m a)
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : (W e m a) (.p1) tail) :
    (W e m a) (.p0) (hasRoomPath a.preset .rv ++ tail) := by
  have next := part11hasRoom ha he h0 rest
  by_cases hp : a.preset = .mainnet
  · exact part0 ha he (part3mainnet hp ha he (part7mainnet hp ha he next))
  · have hm : a.preset = .minimal := by cases h : a.preset <;> simp_all
    exact part0 ha he (part3minimal hm ha he (part7minimal hm ha he next))

private theorem startSum (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p2 0) tail) :
    (W e m a) (.p1) (startSumPath .rv ++ tail) := by
  intro u13 s13 H13 mem R13_10 R13_11 R13_12 R13_13 R13_15 R13_14
  have V13_11 : s13.reg 11 = addr (a.state) := R13_11
  have A13 : s13.reg 11 + (48#12).signExtend 64 = addr (a.state+48) := by
    rw [V13_11]
    change addr _ + addr 48 = _
    rw [sumAddr]
  obtain ⟨u14,F14,H14⟩ := loadWord ha he (s := s13) H13 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 5 11 48
    (a.state+48) (a.slot.toNat) A13 (he.grantSlot) (by change u64At s13.mem _ = _;rw [mem,he.slot]) (by decide) (by cases a.preset <;> decide) (decode44 _ _ H13.board)
  let s14 := cpuPut (cpuAdvance s13 4) 5 (addr (a.slot.toNat))
  have V14_5 : s14.reg 5 = addr (a.slot.toNat) := (by simp (config := {decide := true}) only [s14, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u15,F15,H15⟩ := setReg4 (s := s14) H14 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (shift 5 5 (bits a.preset) .SRLI)
    (by cases a.preset <;> decide) (decode48 _ _ H14.board) (retireSrl _ s14 H14.agree H14.board 5 5 (bits a.preset)) rfl 5 (addr (now a)) (by decide)
    (by change cpuPut (cpuAdvance s14 4) 5 (s14.reg 5 >>> (bits a.preset).toNat) = _;rw [V14_5,shiftSlot]) (ev := quiet e (physical a.preset 48)) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  let s15 := cpuPut (cpuAdvance s14 4) 5 (addr (now a))
  obtain ⟨u16,F16,H16⟩ := setReg2 (s := s15) H15 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 6 0)
    (by cases a.preset <;> decide) (decode52 _ _ H15.board) (retireCLi _ s15 H15.agree H15.board 6 0) rfl 6 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 52)) (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s15 2) 6 (addr (0))
  obtain ⟨u17,F17,H17⟩ := setReg2 (s := s16) H16 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 7 0)
    (by cases a.preset <;> decide) (decode54 _ _ H16.board) (retireCLi _ s16 H16.agree H16.board 7 0) rfl 7 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 54)) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s17 := cpuPut (cpuAdvance s16 2) 7 (addr (0))
  have V17_14 : s17.reg 14 = addr (record a 0) := (by simp (config := {decide := true}) only [s17, s16, s15, s14, putSelf, putOther, regPC, R13_14] <;> rfl)
  obtain ⟨u18,F18,H18⟩ := setReg2 (s := s17) H17 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cMv 28 14)
    (by cases a.preset <;> decide) (decode56 _ _ H17.board) (retireCMv _ s17 H17.agree H17.board 28 14) rfl 28 (addr (record a 0)) (by decide)
    (by change cpuPut (cpuAdvance s17 2) 28 (s17.reg 14) = _;rw [V17_14]) (ev := quiet e (physical a.preset 56)) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s17 2) 28 (addr (record a 0))
  have tailRun := rest u18 s18 H18 mem
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC, R13_10] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC, R13_12] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC, R13_13] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC, R13_15] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC, R13_14] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, putSelf, putOther, regPC] <;> rfl)
  exact F14.pre (F15.pre (F16.pre (F17.pre (F18.pre (tailRun)))))

private theorem scan (_ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p3 i) tail) :
    (W e m a) (.p2 i) (scanPath i .rv ++ tail) := by
  intro u18 s18 H18 mem R18_10 R18_12 R18_13 R18_15 R18_14 R18_5 R18_7 R18_6 R18_28
  have V18_7 : s18.reg 7 = addr (i) := R18_7
  have V18_15 : s18.reg 15 = addr (a.size) := R18_15
  have test18 : ¬((s18.reg 15).toNat ≤ (s18.reg 7).toNat) := by
    rw [V18_7,V18_15]
    have lim := he.bounds
    rw [addrVal (by omega : i < 2^64), addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u19,F19,H19⟩ := branch4 (s := s18) H18 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 15 56 .BGEU)
    (by cases a.preset <;> decide) (decode58 _ _ H18.board) (retireBgeu _ s18 H18.agree H18.board 7 15 56 (by decide) (H18.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 62) (by
      change (if decide ((s18.reg 15).toNat ≤ (s18.reg 7).toNat) then {s18 with pc := s18.pc + (56#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test18]
      exact congrArg (fun pc => {s18 with pc := pc}) (advanceAt (s := s18) H18.pc 4)) rfl
  let s19 := {s18 with pc := pcAt e (physical a.preset 62)}
  have tailRun := rest u19 s19 H19 mem
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_10] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_12] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_13] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_15] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_14] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_5] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_7] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_6] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_28] <;> rfl)
  exact F19.pre (tailRun)

private theorem scanned (_ha : admitted e m a) (he : Entry m a)
    (_h0 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p6) tail) :
    (W e m a) (.p2 a.size) (scannedPath .rv ++ tail) := by
  intro u18 s18 H18 mem R18_10 R18_12 R18_13 R18_15 R18_14 R18_5 R18_7 R18_6 R18_28
  have V18_7 : s18.reg 7 = addr (a.size) := R18_7
  have V18_15 : s18.reg 15 = addr (a.size) := R18_15
  have test18 : ((s18.reg 15).toNat ≤ (s18.reg 7).toNat) := by
    rw [V18_7,V18_15]
    have lim := he.bounds
    rw [addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u19,F19,H19⟩ := branch4 (s := s18) H18 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 15 56 .BGEU)
    (by cases a.preset <;> decide) (decode58 _ _ H18.board) (retireBgeu _ s18 H18.agree H18.board 7 15 56 (by decide) (H18.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 114) (by
      change (if decide ((s18.reg 15).toNat ≤ (s18.reg 7).toNat) then {s18 with pc := s18.pc + (56#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test18]
      rw [H18.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s19 := {s18 with pc := pcAt e (physical a.preset 114)}
  have tailRun := rest u19 s19 H19 mem
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_10] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_12] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_13] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_15] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_14] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_5] <;> rfl)
    (by simp (config := {decide := true}) only [s19, putSelf, putOther, regPC, R18_6] <;> rfl)
  exact F19.pre (tailRun)

private theorem checkFuture (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkFuturePath i .rv ++ tail) := by
  intro u19 s19 H19 mem R19_10 R19_12 R19_13 R19_15 R19_14 R19_5 R19_7 R19_6 R19_28
  have frame : Frame m a s19.mem := ⟨fun q _ => congrFun mem q⟩
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u20,F20,H20⟩ := setReg2 (s := s19) H19 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode62 _ _ H19.board) (retireCLi _ s19 H19.agree H19.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 2) 29 (addr (0))
  have V20_28 : s20.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A20 : s20.reg 28 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V20_28]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u21,F21,H21⟩ := loadWord ha he (s := s20) H20 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 104
    (record a i+104) (act a i) A20 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode64 _ _ H20.board)
  let s21 := cpuPut (cpuAdvance s20 4) 16 (addr (act a i))
  have V21_5 : s21.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V21_16 : s21.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test21 : ((s21.reg 5).toNat < (s21.reg 16).toNat) := by
    rw [V21_5,V21_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u22,F22,H22⟩ := branch4 (s := s21) H21 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode68 _ _ H21.board) (retireBltu _ s21 H21.agree H21.board 5 16 22 (by
        apply access0_of_mod2
        change (s21.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 68) + (22#13).signExtend 64 = addr (physical a.preset 90) := by cases a.preset <;> rfl
        rw [H21.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 68) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H21.code (by cases a.preset <;> decide)]
        have := H21.code.aligned
        have : (physical a.preset 90) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 90) (by
      change (if decide ((s21.reg 5).toNat < (s21.reg 16).toNat) then {s21 with pc := s21.pc + (22#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test21]
      rw [H21.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s22 := {s21 with pc := pcAt e (physical a.preset 90)}
  have tailRun := rest u22 s22 H22 mem
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_15] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_14] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_7] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_6] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC] <;> rfl))
  exact F20.pre (F21.pre (F22.pre (tailRun)))

private theorem checkExited (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkExitedPath i .rv ++ tail) := by
  intro u19 s19 H19 mem R19_10 R19_12 R19_13 R19_15 R19_14 R19_5 R19_7 R19_6 R19_28
  have frame : Frame m a s19.mem := ⟨fun q _ => congrFun mem q⟩
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u20,F20,H20⟩ := setReg2 (s := s19) H19 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode62 _ _ H19.board) (retireCLi _ s19 H19.agree H19.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 2) 29 (addr (0))
  have V20_28 : s20.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A20 : s20.reg 28 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V20_28]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u21,F21,H21⟩ := loadWord ha he (s := s20) H20 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 104
    (record a i+104) (act a i) A20 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode64 _ _ H20.board)
  let s21 := cpuPut (cpuAdvance s20 4) 16 (addr (act a i))
  have V21_5 : s21.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V21_16 : s21.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test21 : ¬((s21.reg 5).toNat < (s21.reg 16).toNat) := by
    rw [V21_5,V21_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u22,F22,H22⟩ := branch4 (s := s21) H21 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode68 _ _ H21.board) (retireBltu _ s21 H21.agree H21.board 5 16 22 (by
        apply access0_of_mod2
        change (s21.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 68) + (22#13).signExtend 64 = addr (physical a.preset 90) := by cases a.preset <;> rfl
        rw [H21.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 68) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H21.code (by cases a.preset <;> decide)]
        have := H21.code.aligned
        have : (physical a.preset 90) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 72) (by
      change (if decide ((s21.reg 5).toNat < (s21.reg 16).toNat) then {s21 with pc := s21.pc + (22#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test21]
      exact congrArg (fun pc => {s21 with pc := pc}) (advanceAt (s := s21) H21.pc 4)) rfl
  let s22 := {s21 with pc := pcAt e (physical a.preset 72)}
  have V22_28 : s22.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A22 : s22.reg 28 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V22_28]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u23,F23,H23⟩ := loadWord ha he (s := s22) H22 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 112
    (record a i+112) (stop a i) A22 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode72 _ _ H22.board)
  let s23 := cpuPut (cpuAdvance s22 4) 16 (addr (stop a i))
  have V23_5 : s23.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V23_16 : s23.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test23 : ((s23.reg 16).toNat ≤ (s23.reg 5).toNat) := by
    rw [V23_5,V23_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u24,F24,H24⟩ := branch4 (s := s23) H23 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode76 _ _ H23.board) (retireBgeu _ s23 H23.agree H23.board 5 16 14 (by decide) (H23.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 90) (by
      change (if decide ((s23.reg 16).toNat ≤ (s23.reg 5).toNat) then {s23 with pc := s23.pc + (14#13).signExtend 64} else cpuAdvance s23 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test23]
      rw [H23.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s24 := {s23 with pc := pcAt e (physical a.preset 90)}
  have tailRun := rest u24 s24 H24 mem
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_15] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_14] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_7] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_6] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl))
  exact F20.pre (F21.pre (F22.pre (F23.pre (F24.pre (tailRun)))))

private theorem checkSlashed (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkSlashedPath i .rv ++ tail) := by
  intro u19 s19 H19 mem R19_10 R19_12 R19_13 R19_15 R19_14 R19_5 R19_7 R19_6 R19_28
  have frame : Frame m a s19.mem := ⟨fun q _ => congrFun mem q⟩
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u20,F20,H20⟩ := setReg2 (s := s19) H19 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode62 _ _ H19.board) (retireCLi _ s19 H19.agree H19.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 2) 29 (addr (0))
  have V20_28 : s20.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A20 : s20.reg 28 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V20_28]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u21,F21,H21⟩ := loadWord ha he (s := s20) H20 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 104
    (record a i+104) (act a i) A20 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode64 _ _ H20.board)
  let s21 := cpuPut (cpuAdvance s20 4) 16 (addr (act a i))
  have V21_5 : s21.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V21_16 : s21.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test21 : ¬((s21.reg 5).toNat < (s21.reg 16).toNat) := by
    rw [V21_5,V21_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u22,F22,H22⟩ := branch4 (s := s21) H21 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode68 _ _ H21.board) (retireBltu _ s21 H21.agree H21.board 5 16 22 (by
        apply access0_of_mod2
        change (s21.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 68) + (22#13).signExtend 64 = addr (physical a.preset 90) := by cases a.preset <;> rfl
        rw [H21.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 68) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H21.code (by cases a.preset <;> decide)]
        have := H21.code.aligned
        have : (physical a.preset 90) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 72) (by
      change (if decide ((s21.reg 5).toNat < (s21.reg 16).toNat) then {s21 with pc := s21.pc + (22#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test21]
      exact congrArg (fun pc => {s21 with pc := pc}) (advanceAt (s := s21) H21.pc 4)) rfl
  let s22 := {s21 with pc := pcAt e (physical a.preset 72)}
  have V22_28 : s22.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A22 : s22.reg 28 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V22_28]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u23,F23,H23⟩ := loadWord ha he (s := s22) H22 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 112
    (record a i+112) (stop a i) A22 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode72 _ _ H22.board)
  let s23 := cpuPut (cpuAdvance s22 4) 16 (addr (stop a i))
  have V23_5 : s23.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V23_16 : s23.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test23 : ¬((s23.reg 16).toNat ≤ (s23.reg 5).toNat) := by
    rw [V23_5,V23_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u24,F24,H24⟩ := branch4 (s := s23) H23 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode76 _ _ H23.board) (retireBgeu _ s23 H23.agree H23.board 5 16 14 (by decide) (H23.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 80) (by
      change (if decide ((s23.reg 16).toNat ≤ (s23.reg 5).toNat) then {s23 with pc := s23.pc + (14#13).signExtend 64} else cpuAdvance s23 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test23]
      exact congrArg (fun pc => {s23 with pc := pc}) (advanceAt (s := s23) H23.pc 4)) rfl
  let s24 := {s23 with pc := pcAt e (physical a.preset 80)}
  have V24_28 : s24.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A24 : s24.reg 28 + (88#12).signExtend 64 = addr (record a i+88) := by
    rw [V24_28]
    change addr _ + addr 88 = _
    rw [sumAddr]
  obtain ⟨u25,F25,H25⟩ := loadByte ha he (s := s24) H24 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 88
    (record a i+88) (slash a i) A24 (he.grantSlashed h0) (frame.byte he h0) (by decide) (by cases a.preset <;> decide) (decode80 _ _ H24.board)
  let s25 := cpuPut (cpuAdvance s24 4) 16 (addr (slash a i))
  have V25_16 : s25.reg 16 = addr (slash a i) := (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have V25_0 : s25.reg 0 = addr (0) := rfl
  have test25 : (s25.reg 16 ≠ s25.reg 0) := by
    rw [V25_16,V25_0]
    have tiny : slash a i < 2^64 := by unfold slash;cases (a.validator i).slashed <;> decide
    simp only [ne_eq,← BitVec.toNat_inj,addrVal tiny,addrVal (by decide : 0 < 2^64)]
    omega
  obtain ⟨u26,F26,H26⟩ := branch4 (s := s25) H25 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 16 0 6 .BNE)
    (by cases a.preset <;> decide) (decode84 _ _ H25.board) (retireBne _ s25 H25.agree H25.board 16 0 6 (by decide) (H25.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 90) (by
      change (if decide (s25.reg 16 ≠ s25.reg 0) then {s25 with pc := s25.pc + (6#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test25]
      rw [H25.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s26 := {s25 with pc := pcAt e (physical a.preset 90)}
  have tailRun := rest u26 s26 H26 mem
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_15] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_14] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_7] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_6] <;> rfl)
    (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl))
  exact F20.pre (F21.pre (F22.pre (F23.pre (F24.pre (F25.pre (F26.pre (tailRun)))))))

private theorem checkActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : (W e m a) (.p4 i) tail) :
    (W e m a) (.p3 i) (checkActivePath i .rv ++ tail) := by
  intro u19 s19 H19 mem R19_10 R19_12 R19_13 R19_15 R19_14 R19_5 R19_7 R19_6 R19_28
  have frame : Frame m a s19.mem := ⟨fun q _ => congrFun mem q⟩
  have liveVal : mark a i = 1 := by rw [mark,(live_eq a i).mpr ⟨h1,h2,h3⟩];rfl
  obtain ⟨u20,F20,H20⟩ := setReg2 (s := s19) H19 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode62 _ _ H19.board) (retireCLi _ s19 H19.agree H19.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 62)) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 2) 29 (addr (0))
  have V20_28 : s20.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A20 : s20.reg 28 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V20_28]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u21,F21,H21⟩ := loadWord ha he (s := s20) H20 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 104
    (record a i+104) (act a i) A20 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode64 _ _ H20.board)
  let s21 := cpuPut (cpuAdvance s20 4) 16 (addr (act a i))
  have V21_5 : s21.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V21_16 : s21.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test21 : ¬((s21.reg 5).toNat < (s21.reg 16).toNat) := by
    rw [V21_5,V21_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u22,F22,H22⟩ := branch4 (s := s21) H21 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode68 _ _ H21.board) (retireBltu _ s21 H21.agree H21.board 5 16 22 (by
        apply access0_of_mod2
        change (s21.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 68) + (22#13).signExtend 64 = addr (physical a.preset 90) := by cases a.preset <;> rfl
        rw [H21.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 68) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H21.code (by cases a.preset <;> decide)]
        have := H21.code.aligned
        have : (physical a.preset 90) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 72) (by
      change (if decide ((s21.reg 5).toNat < (s21.reg 16).toNat) then {s21 with pc := s21.pc + (22#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test21]
      exact congrArg (fun pc => {s21 with pc := pc}) (advanceAt (s := s21) H21.pc 4)) rfl
  let s22 := {s21 with pc := pcAt e (physical a.preset 72)}
  have V22_28 : s22.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A22 : s22.reg 28 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V22_28]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u23,F23,H23⟩ := loadWord ha he (s := s22) H22 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 112
    (record a i+112) (stop a i) A22 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode72 _ _ H22.board)
  let s23 := cpuPut (cpuAdvance s22 4) 16 (addr (stop a i))
  have V23_5 : s23.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
  have V23_16 : s23.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have test23 : ¬((s23.reg 16).toNat ≤ (s23.reg 5).toNat) := by
    rw [V23_5,V23_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u24,F24,H24⟩ := branch4 (s := s23) H23 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode76 _ _ H23.board) (retireBgeu _ s23 H23.agree H23.board 5 16 14 (by decide) (H23.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 80) (by
      change (if decide ((s23.reg 16).toNat ≤ (s23.reg 5).toNat) then {s23 with pc := s23.pc + (14#13).signExtend 64} else cpuAdvance s23 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test23]
      exact congrArg (fun pc => {s23 with pc := pc}) (advanceAt (s := s23) H23.pc 4)) rfl
  let s24 := {s23 with pc := pcAt e (physical a.preset 80)}
  have V24_28 : s24.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
  have A24 : s24.reg 28 + (88#12).signExtend 64 = addr (record a i+88) := by
    rw [V24_28]
    change addr _ + addr 88 = _
    rw [sumAddr]
  obtain ⟨u25,F25,H25⟩ := loadByte ha he (s := s24) H24 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 88
    (record a i+88) (slash a i) A24 (he.grantSlashed h0) (frame.byte he h0) (by decide) (by cases a.preset <;> decide) (decode80 _ _ H24.board)
  let s25 := cpuPut (cpuAdvance s24 4) 16 (addr (slash a i))
  have V25_16 : s25.reg 16 = addr (slash a i) := (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl)
  have V25_0 : s25.reg 0 = addr (0) := rfl
  have test25 : ¬(s25.reg 16 ≠ s25.reg 0) := by
    rw [V25_16,V25_0]
    have tiny : slash a i < 2^64 := by unfold slash;cases (a.validator i).slashed <;> decide
    simp only [ne_eq,← BitVec.toNat_inj,addrVal tiny,addrVal (by decide : 0 < 2^64)]
    omega
  obtain ⟨u26,F26,H26⟩ := branch4 (s := s25) H25 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 16 0 6 .BNE)
    (by cases a.preset <;> decide) (decode84 _ _ H25.board) (retireBne _ s25 H25.agree H25.board 16 0 6 (by decide) (H25.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 88) (by
      change (if decide (s25.reg 16 ≠ s25.reg 0) then {s25 with pc := s25.pc + (6#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test25]
      exact congrArg (fun pc => {s25 with pc := pc}) (advanceAt (s := s25) H25.pc 4)) rfl
  let s26 := {s25 with pc := pcAt e (physical a.preset 88)}
  obtain ⟨u27,F27,H27⟩ := setReg2 (s := s26) H26 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 1)
    (by cases a.preset <;> decide) (decode88 _ _ H26.board) (retireCLi _ s26 H26.agree H26.board 29 1) rfl 29 (addr (1)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 88)) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s27 := cpuPut (cpuAdvance s26 2) 29 (addr (1))
  have tailRun := rest u27 s27 H27 mem
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_10] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_12] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_13] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_15] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_14] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_5] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_7] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_6] <;> rfl)
    (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC, R19_28] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s27, s26, s25, s24, s23, s22, s21, s20, putSelf, putOther, regPC] <;> rfl))
  exact F20.pre (F21.pre (F22.pre (F23.pre (F24.pre (F25.pre (F26.pre (F27.pre (tailRun))))))))

private theorem tagFuture (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagFuturePath i .rv ++ tail) := by
  intro u46 s46 H46 frame data R46_10 R46_12 R46_13 R46_15 R46_14 R46_5 R46_7 R46_31
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u47,F47,H47⟩ := setReg2 (s := s46) H46 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode152 _ _ H46.board) (retireCLi _ s46 H46.agree H46.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 152)) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s47 := cpuPut (cpuAdvance s46 2) 29 (addr (0))
  have V47_14 : s47.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A47 : s47.reg 14 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V47_14]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u48,F48,H48⟩ := loadWord ha he (s := s47) H47 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 104
    (record a i+104) (act a i) A47 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode154 _ _ H47.board)
  let s48 := cpuPut (cpuAdvance s47 4) 16 (addr (act a i))
  have V48_5 : s48.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V48_16 : s48.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test48 : ((s48.reg 5).toNat < (s48.reg 16).toNat) := by
    rw [V48_5,V48_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u49,F49,H49⟩ := branch4 (s := s48) H48 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode158 _ _ H48.board) (retireBltu _ s48 H48.agree H48.board 5 16 22 (by
        apply access0_of_mod2
        change (s48.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 158) + (22#13).signExtend 64 = addr (physical a.preset 180) := by cases a.preset <;> rfl
        rw [H48.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 158) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H48.code (by cases a.preset <;> decide)]
        have := H48.code.aligned
        have : (physical a.preset 180) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 180) (by
      change (if decide ((s48.reg 5).toNat < (s48.reg 16).toNat) then {s48 with pc := s48.pc + (22#13).signExtend 64} else cpuAdvance s48 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test48]
      rw [H48.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s49 := {s48 with pc := pcAt e (physical a.preset 180)}
  have tailRun := rest u49 s49 H49 frame data
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_10] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_12] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_13] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_15] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC] <;> rfl))
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_7] <;> rfl)
    (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_31] <;> rfl)
  exact F47.pre (F48.pre (F49.pre (tailRun)))

private theorem tagExited (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagExitedPath i .rv ++ tail) := by
  intro u46 s46 H46 frame data R46_10 R46_12 R46_13 R46_15 R46_14 R46_5 R46_7 R46_31
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u47,F47,H47⟩ := setReg2 (s := s46) H46 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode152 _ _ H46.board) (retireCLi _ s46 H46.agree H46.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 152)) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s47 := cpuPut (cpuAdvance s46 2) 29 (addr (0))
  have V47_14 : s47.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A47 : s47.reg 14 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V47_14]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u48,F48,H48⟩ := loadWord ha he (s := s47) H47 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 104
    (record a i+104) (act a i) A47 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode154 _ _ H47.board)
  let s48 := cpuPut (cpuAdvance s47 4) 16 (addr (act a i))
  have V48_5 : s48.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V48_16 : s48.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test48 : ¬((s48.reg 5).toNat < (s48.reg 16).toNat) := by
    rw [V48_5,V48_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u49,F49,H49⟩ := branch4 (s := s48) H48 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode158 _ _ H48.board) (retireBltu _ s48 H48.agree H48.board 5 16 22 (by
        apply access0_of_mod2
        change (s48.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 158) + (22#13).signExtend 64 = addr (physical a.preset 180) := by cases a.preset <;> rfl
        rw [H48.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 158) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H48.code (by cases a.preset <;> decide)]
        have := H48.code.aligned
        have : (physical a.preset 180) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 162) (by
      change (if decide ((s48.reg 5).toNat < (s48.reg 16).toNat) then {s48 with pc := s48.pc + (22#13).signExtend 64} else cpuAdvance s48 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test48]
      exact congrArg (fun pc => {s48 with pc := pc}) (advanceAt (s := s48) H48.pc 4)) rfl
  let s49 := {s48 with pc := pcAt e (physical a.preset 162)}
  have V49_14 : s49.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A49 : s49.reg 14 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V49_14]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u50,F50,H50⟩ := loadWord ha he (s := s49) H49 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 112
    (record a i+112) (stop a i) A49 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode162 _ _ H49.board)
  let s50 := cpuPut (cpuAdvance s49 4) 16 (addr (stop a i))
  have V50_5 : s50.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V50_16 : s50.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test50 : ((s50.reg 16).toNat ≤ (s50.reg 5).toNat) := by
    rw [V50_5,V50_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u51,F51,H51⟩ := branch4 (s := s50) H50 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode166 _ _ H50.board) (retireBgeu _ s50 H50.agree H50.board 5 16 14 (by decide) (H50.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 180) (by
      change (if decide ((s50.reg 16).toNat ≤ (s50.reg 5).toNat) then {s50 with pc := s50.pc + (14#13).signExtend 64} else cpuAdvance s50 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test50]
      rw [H50.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s51 := {s50 with pc := pcAt e (physical a.preset 180)}
  have tailRun := rest u51 s51 H51 frame data
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_10] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_12] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_13] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_15] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl))
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_7] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_31] <;> rfl)
  exact F47.pre (F48.pre (F49.pre (F50.pre (F51.pre (tailRun)))))

private theorem tagSlashed (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagSlashedPath i .rv ++ tail) := by
  intro u46 s46 H46 frame data R46_10 R46_12 R46_13 R46_15 R46_14 R46_5 R46_7 R46_31
  have liveVal : mark a i = 0 := by
    have dead : live a i = false := Bool.eq_false_iff.mpr (by intro eq;have := (live_eq a i).mp eq;omega)
    rw [mark,dead];rfl
  obtain ⟨u47,F47,H47⟩ := setReg2 (s := s46) H46 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode152 _ _ H46.board) (retireCLi _ s46 H46.agree H46.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 152)) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s47 := cpuPut (cpuAdvance s46 2) 29 (addr (0))
  have V47_14 : s47.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A47 : s47.reg 14 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V47_14]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u48,F48,H48⟩ := loadWord ha he (s := s47) H47 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 104
    (record a i+104) (act a i) A47 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode154 _ _ H47.board)
  let s48 := cpuPut (cpuAdvance s47 4) 16 (addr (act a i))
  have V48_5 : s48.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V48_16 : s48.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test48 : ¬((s48.reg 5).toNat < (s48.reg 16).toNat) := by
    rw [V48_5,V48_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u49,F49,H49⟩ := branch4 (s := s48) H48 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode158 _ _ H48.board) (retireBltu _ s48 H48.agree H48.board 5 16 22 (by
        apply access0_of_mod2
        change (s48.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 158) + (22#13).signExtend 64 = addr (physical a.preset 180) := by cases a.preset <;> rfl
        rw [H48.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 158) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H48.code (by cases a.preset <;> decide)]
        have := H48.code.aligned
        have : (physical a.preset 180) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 162) (by
      change (if decide ((s48.reg 5).toNat < (s48.reg 16).toNat) then {s48 with pc := s48.pc + (22#13).signExtend 64} else cpuAdvance s48 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test48]
      exact congrArg (fun pc => {s48 with pc := pc}) (advanceAt (s := s48) H48.pc 4)) rfl
  let s49 := {s48 with pc := pcAt e (physical a.preset 162)}
  have V49_14 : s49.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A49 : s49.reg 14 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V49_14]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u50,F50,H50⟩ := loadWord ha he (s := s49) H49 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 112
    (record a i+112) (stop a i) A49 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode162 _ _ H49.board)
  let s50 := cpuPut (cpuAdvance s49 4) 16 (addr (stop a i))
  have V50_5 : s50.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V50_16 : s50.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test50 : ¬((s50.reg 16).toNat ≤ (s50.reg 5).toNat) := by
    rw [V50_5,V50_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u51,F51,H51⟩ := branch4 (s := s50) H50 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode166 _ _ H50.board) (retireBgeu _ s50 H50.agree H50.board 5 16 14 (by decide) (H50.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 170) (by
      change (if decide ((s50.reg 16).toNat ≤ (s50.reg 5).toNat) then {s50 with pc := s50.pc + (14#13).signExtend 64} else cpuAdvance s50 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test50]
      exact congrArg (fun pc => {s50 with pc := pc}) (advanceAt (s := s50) H50.pc 4)) rfl
  let s51 := {s50 with pc := pcAt e (physical a.preset 170)}
  have V51_14 : s51.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A51 : s51.reg 14 + (88#12).signExtend 64 = addr (record a i+88) := by
    rw [V51_14]
    change addr _ + addr 88 = _
    rw [sumAddr]
  obtain ⟨u52,F52,H52⟩ := loadByte ha he (s := s51) H51 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 88
    (record a i+88) (slash a i) A51 (he.grantSlashed h0) (frame.byte he h0) (by decide) (by cases a.preset <;> decide) (decode170 _ _ H51.board)
  let s52 := cpuPut (cpuAdvance s51 4) 16 (addr (slash a i))
  have V52_16 : s52.reg 16 = addr (slash a i) := (by simp (config := {decide := true}) only [s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl)
  have V52_0 : s52.reg 0 = addr (0) := rfl
  have test52 : (s52.reg 16 ≠ s52.reg 0) := by
    rw [V52_16,V52_0]
    have tiny : slash a i < 2^64 := by unfold slash;cases (a.validator i).slashed <;> decide
    simp only [ne_eq,← BitVec.toNat_inj,addrVal tiny,addrVal (by decide : 0 < 2^64)]
    omega
  obtain ⟨u53,F53,H53⟩ := branch4 (s := s52) H52 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 16 0 6 .BNE)
    (by cases a.preset <;> decide) (decode174 _ _ H52.board) (retireBne _ s52 H52.agree H52.board 16 0 6 (by decide) (H52.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 180) (by
      change (if decide (s52.reg 16 ≠ s52.reg 0) then {s52 with pc := s52.pc + (6#13).signExtend 64} else cpuAdvance s52 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test52]
      rw [H52.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s53 := {s52 with pc := pcAt e (physical a.preset 180)}
  have tailRun := rest u53 s53 H53 frame data
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_10] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_12] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_13] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_15] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl))
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_7] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_31] <;> rfl)
  exact F47.pre (F48.pre (F49.pre (F50.pre (F51.pre (F52.pre (F53.pre (tailRun)))))))

private theorem tagActive (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : (W e m a) (.p11 i) tail) :
    (W e m a) (.p10 i) (tagActivePath i .rv ++ tail) := by
  intro u46 s46 H46 frame data R46_10 R46_12 R46_13 R46_15 R46_14 R46_5 R46_7 R46_31
  have liveVal : mark a i = 1 := by rw [mark,(live_eq a i).mpr ⟨h1,h2,h3⟩];rfl
  obtain ⟨u47,F47,H47⟩ := setReg2 (s := s46) H46 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 0)
    (by cases a.preset <;> decide) (decode152 _ _ H46.board) (retireCLi _ s46 H46.agree H46.board 29 0) rfl 29 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 152)) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s47 := cpuPut (cpuAdvance s46 2) 29 (addr (0))
  have V47_14 : s47.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A47 : s47.reg 14 + (104#12).signExtend 64 = addr (record a i+104) := by
    rw [V47_14]
    change addr _ + addr 104 = _
    rw [sumAddr]
  obtain ⟨u48,F48,H48⟩ := loadWord ha he (s := s47) H47 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 104
    (record a i+104) (act a i) A47 (he.grantActivation h0) ((frame.validator he h0 (p := 104) (by decide)).trans (he.activation i h0)) (by decide) (by cases a.preset <;> decide) (decode154 _ _ H47.board)
  let s48 := cpuPut (cpuAdvance s47 4) 16 (addr (act a i))
  have V48_5 : s48.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V48_16 : s48.reg 16 = addr (act a i) := (by simp (config := {decide := true}) only [s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test48 : ¬((s48.reg 5).toNat < (s48.reg 16).toNat) := by
    rw [V48_5,V48_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show act a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u49,F49,H49⟩ := branch4 (s := s48) H48 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 22 .BLTU)
    (by cases a.preset <;> decide) (decode158 _ _ H48.board) (retireBltu _ s48 H48.agree H48.board 5 16 22 (by
        apply access0_of_mod2
        change (s48.pc + (22#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 158) + (22#13).signExtend 64 = addr (physical a.preset 180) := by cases a.preset <;> rfl
        rw [H48.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 158) + (22#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H48.code (by cases a.preset <;> decide)]
        have := H48.code.aligned
        have : (physical a.preset 180) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 162) (by
      change (if decide ((s48.reg 5).toNat < (s48.reg 16).toNat) then {s48 with pc := s48.pc + (22#13).signExtend 64} else cpuAdvance s48 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test48]
      exact congrArg (fun pc => {s48 with pc := pc}) (advanceAt (s := s48) H48.pc 4)) rfl
  let s49 := {s48 with pc := pcAt e (physical a.preset 162)}
  have V49_14 : s49.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A49 : s49.reg 14 + (112#12).signExtend 64 = addr (record a i+112) := by
    rw [V49_14]
    change addr _ + addr 112 = _
    rw [sumAddr]
  obtain ⟨u50,F50,H50⟩ := loadWord ha he (s := s49) H49 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 112
    (record a i+112) (stop a i) A49 (he.grantExiting h0) ((frame.validator he h0 (p := 112) (by decide)).trans (he.exiting i h0)) (by decide) (by cases a.preset <;> decide) (decode162 _ _ H49.board)
  let s50 := cpuPut (cpuAdvance s49 4) 16 (addr (stop a i))
  have V50_5 : s50.reg 5 = addr (now a) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
  have V50_16 : s50.reg 16 = addr (stop a i) := (by simp (config := {decide := true}) only [s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl)
  have test50 : ¬((s50.reg 16).toNat ≤ (s50.reg 5).toNat) := by
    rw [V50_5,V50_16]
    rw [addrVal (show now a < 2^64 from UInt64.toNat_lt _), addrVal (show stop a i < 2^64 from UInt64.toNat_lt _)]
    <;> omega
  obtain ⟨u51,F51,H51⟩ := branch4 (s := s50) H50 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 5 16 14 .BGEU)
    (by cases a.preset <;> decide) (decode166 _ _ H50.board) (retireBgeu _ s50 H50.agree H50.board 5 16 14 (by decide) (H50.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 170) (by
      change (if decide ((s50.reg 16).toNat ≤ (s50.reg 5).toNat) then {s50 with pc := s50.pc + (14#13).signExtend 64} else cpuAdvance s50 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test50]
      exact congrArg (fun pc => {s50 with pc := pc}) (advanceAt (s := s50) H50.pc 4)) rfl
  let s51 := {s50 with pc := pcAt e (physical a.preset 170)}
  have V51_14 : s51.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
  have A51 : s51.reg 14 + (88#12).signExtend 64 = addr (record a i+88) := by
    rw [V51_14]
    change addr _ + addr 88 = _
    rw [sumAddr]
  obtain ⟨u52,F52,H52⟩ := loadByte ha he (s := s51) H51 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 14 88
    (record a i+88) (slash a i) A51 (he.grantSlashed h0) (frame.byte he h0) (by decide) (by cases a.preset <;> decide) (decode170 _ _ H51.board)
  let s52 := cpuPut (cpuAdvance s51 4) 16 (addr (slash a i))
  have V52_16 : s52.reg 16 = addr (slash a i) := (by simp (config := {decide := true}) only [s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl)
  have V52_0 : s52.reg 0 = addr (0) := rfl
  have test52 : ¬(s52.reg 16 ≠ s52.reg 0) := by
    rw [V52_16,V52_0]
    have tiny : slash a i < 2^64 := by unfold slash;cases (a.validator i).slashed <;> decide
    simp only [ne_eq,← BitVec.toNat_inj,addrVal tiny,addrVal (by decide : 0 < 2^64)]
    omega
  obtain ⟨u53,F53,H53⟩ := branch4 (s := s52) H52 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 16 0 6 .BNE)
    (by cases a.preset <;> decide) (decode174 _ _ H52.board) (retireBne _ s52 H52.agree H52.board 16 0 6 (by decide) (H52.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 178) (by
      change (if decide (s52.reg 16 ≠ s52.reg 0) then {s52 with pc := s52.pc + (6#13).signExtend 64} else cpuAdvance s52 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test52]
      exact congrArg (fun pc => {s52 with pc := pc}) (advanceAt (s := s52) H52.pc 4)) rfl
  let s53 := {s52 with pc := pcAt e (physical a.preset 178)}
  obtain ⟨u54,F54,H54⟩ := setReg2 (s := s53) H53 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 29 1)
    (by cases a.preset <;> decide) (decode178 _ _ H53.board) (retireCLi _ s53 H53.agree H53.board 29 1) rfl 29 (addr (1)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 178)) (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩)
  let s54 := cpuPut (cpuAdvance s53 2) 29 (addr (1))
  have tailRun := rest u54 s54 H54 frame data
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_10] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_12] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_13] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_15] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_14] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_5] <;> rfl)
    (by rw [liveVal];exact (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC] <;> rfl))
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_7] <;> rfl)
    (by simp (config := {decide := true}) only [s54, s53, s52, s51, s50, s49, s48, s47, putSelf, putOther, regPC, R46_31] <;> rfl)
  exact F47.pre (F48.pre (F49.pre (F50.pre (F51.pre (F52.pre (F53.pre (F54.pre (tailRun))))))))

private theorem skip (_ha : admitted e m a) (_he : Entry m a) {i : Nat}
    (h0 : live a i = false)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (skipPath i .rv ++ tail) := by
  intro u27 s27 H27 mem R27_10 R27_12 R27_13 R27_15 R27_14 R27_5 R27_7 R27_6 R27_28 R27_29
  have add : prefixSum a (i+1) = prefixSum a i := by simp [prefixSum,weight,h0]
  have V27_29 : s27.reg 29 = addr (mark a i) := R27_29
  have V27_0 : s27.reg 0 = addr (0) := rfl
  have test27 : (s27.reg 29 = s27.reg 0) := by
    rw [V27_29,V27_0]
    rw [mark,h0]
    decide
  obtain ⟨u28,F28,H28⟩ := branch4 (s := s27) H27 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 29 0 16 .BEQ)
    (by cases a.preset <;> decide) (decode90 _ _ H27.board) (retireBeq _ s27 H27.agree H27.board 29 0 16 (by decide) (H27.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 106) (by
      change (if decide (s27.reg 29 = s27.reg 0) then {s27 with pc := s27.pc + (16#13).signExtend 64} else cpuAdvance s27 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test27]
      rw [H27.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s28 := {s27 with pc := pcAt e (physical a.preset 106)}
  have tailRun := rest u28 s28 H28 mem
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_10] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_12] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_13] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_15] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_14] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_5] <;> rfl)
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_7] <;> rfl)
    (by rw [add];exact (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_6] <;> rfl))
    (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_28] <;> rfl)
  exact F28.pre (tailRun)

private theorem includeBalance (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a (i+1) < 2^64)
    {tail : List Row} (rest : (W e m a) (.p5 i) tail) :
    (W e m a) (.p4 i) (includeBalancePath i .rv ++ tail) := by
  intro u27 s27 H27 mem R27_10 R27_12 R27_13 R27_15 R27_14 R27_5 R27_7 R27_6 R27_28 R27_29
  have frame : Frame m a s27.mem := ⟨fun q _ => congrFun mem q⟩
  have add : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  have V27_29 : s27.reg 29 = addr (mark a i) := R27_29
  have V27_0 : s27.reg 0 = addr (0) := rfl
  have test27 : ¬(s27.reg 29 = s27.reg 0) := by
    rw [V27_29,V27_0]
    rw [mark,h1]
    decide
  obtain ⟨u28,F28,H28⟩ := branch4 (s := s27) H27 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 29 0 16 .BEQ)
    (by cases a.preset <;> decide) (decode90 _ _ H27.board) (retireBeq _ s27 H27.agree H27.board 29 0 16 (by decide) (H27.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 94) (by
      change (if decide (s27.reg 29 = s27.reg 0) then {s27 with pc := s27.pc + (16#13).signExtend 64} else cpuAdvance s27 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test27]
      exact congrArg (fun pc => {s27 with pc := pc}) (advanceAt (s := s27) H27.pc 4)) rfl
  let s28 := {s27 with pc := pcAt e (physical a.preset 94)}
  have V28_28 : s28.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_28] <;> rfl)
  have A28 : s28.reg 28 + (80#12).signExtend 64 = addr (record a i+80) := by
    rw [V28_28]
    change addr _ + addr 80 = _
    rw [sumAddr]
  obtain ⟨u29,F29,H29⟩ := loadWord ha he (s := s28) H28 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 30 28 80
    (record a i+80) (bal a i) A28 (he.grantBalance h0) ((frame.validator he h0 (p := 80) (by decide)).trans (he.balance i h0)) (by decide) (by cases a.preset <;> decide) (decode94 _ _ H28.board)
  let s29 := cpuPut (cpuAdvance s28 4) 30 (addr (bal a i))
  have V29_30 : s29.reg 30 = addr (bal a i) := (by simp (config := {decide := true}) only [s29, s28, putSelf, putOther, regPC] <;> rfl)
  have V29_6 : s29.reg 6 = addr (prefixSum a i) := (by simp (config := {decide := true}) only [s29, s28, putSelf, putOther, regPC, R27_6] <;> rfl)
  obtain ⟨u30,F30,H30⟩ := setReg2 (s := s29) H29 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 30 6)
    (by cases a.preset <;> decide) (decode98 _ _ H29.board) (retireCAdd _ s29 H29.agree H29.board 30 6) rfl 30 (addr (prefixSum a (i+1))) (by decide)
    (by
      change cpuPut (cpuAdvance s29 2) 30 (s29.reg 30 + s29.reg 6) = _
      rw [V29_30,V29_6,sumAddr,Nat.add_comm]
      rw [add]) (ev := quiet e (physical a.preset 98)) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 2) 30 (addr (prefixSum a (i+1)))
  have V30_30 : s30.reg 30 = addr (prefixSum a (i+1)) := (by simp (config := {decide := true}) only [s30, s29, s28, putSelf, putOther, regPC] <;> rfl)
  have V30_6 : s30.reg 6 = addr (prefixSum a i) := (by simp (config := {decide := true}) only [s30, s29, s28, putSelf, putOther, regPC, R27_6] <;> rfl)
  have test30 : ¬((s30.reg 30).toNat < (s30.reg 6).toNat) := by
    rw [V30_30,V30_6]
    have no : prefixSum a i < 2^64 := by rw [add] at h2;omega
    rw [add,wrap _ _ no (show bal a i < 2^64 from UInt64.toNat_lt _)]
    rw [add] at h2
    omega
  obtain ⟨u31,F31,H31⟩ := branch4 (s := s30) H30 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 30 6 164 .BLTU)
    (by cases a.preset <;> decide) (decode100 _ _ H30.board) (retireBltu _ s30 H30.agree H30.board 30 6 164 (by
        apply access0_of_mod2
        change (s30.pc + (164#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 100) + (164#13).signExtend 64 = addr (physical a.preset 264) := by cases a.preset <;> rfl
        rw [H30.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 100) + (164#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H30.code (by cases a.preset <;> decide)]
        have := H30.code.aligned
        have : (physical a.preset 264) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 104) (by
      change (if decide ((s30.reg 30).toNat < (s30.reg 6).toNat) then {s30 with pc := s30.pc + (164#13).signExtend 64} else cpuAdvance s30 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test30]
      exact congrArg (fun pc => {s30 with pc := pc}) (advanceAt (s := s30) H30.pc 4)) rfl
  let s31 := {s30 with pc := pcAt e (physical a.preset 104)}
  have V31_30 : s31.reg 30 = addr (prefixSum a (i+1)) := (by simp (config := {decide := true}) only [s31, s30, s29, s28, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u32,F32,H32⟩ := setReg2 (s := s31) H31 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cMv 6 30)
    (by cases a.preset <;> decide) (decode104 _ _ H31.board) (retireCMv _ s31 H31.agree H31.board 6 30) rfl 6 (addr (prefixSum a (i+1))) (by decide)
    (by change cpuPut (cpuAdvance s31 2) 6 (s31.reg 30) = _;rw [V31_30]) (ev := quiet e (physical a.preset 104)) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s31 2) 6 (addr (prefixSum a (i+1)))
  have tailRun := rest u32 s32 H32 mem
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_10] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_12] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_13] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_15] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_14] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_5] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_7] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_6] <;> rfl)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, putSelf, putOther, regPC, R27_28] <;> rfl)
  exact F28.pre (F29.pre (F30.pre (F31.pre (F32.pre (tailRun)))))

private theorem overflow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a i < 2^64) (h3 : 2^64 ≤ prefixSum a (i+1))
    {tail : List Row} (rest : (W e m a) (.p15) tail) :
    (W e m a) (.p4 i) (overflowPath i .rv ++ tail) := by
  intro u27 s27 H27 mem R27_10 R27_12 R27_13 R27_15 R27_14 R27_5 R27_7 R27_6 R27_28 R27_29
  have frame : Frame m a s27.mem := ⟨fun q _ => congrFun mem q⟩
  have add : prefixSum a (i+1) = prefixSum a i + bal a i := by simp [prefixSum,weight,h1,bal]
  have V27_29 : s27.reg 29 = addr (mark a i) := R27_29
  have V27_0 : s27.reg 0 = addr (0) := rfl
  have test27 : ¬(s27.reg 29 = s27.reg 0) := by
    rw [V27_29,V27_0]
    rw [mark,h1]
    decide
  obtain ⟨u28,F28,H28⟩ := branch4 (s := s27) H27 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 29 0 16 .BEQ)
    (by cases a.preset <;> decide) (decode90 _ _ H27.board) (retireBeq _ s27 H27.agree H27.board 29 0 16 (by decide) (H27.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 94) (by
      change (if decide (s27.reg 29 = s27.reg 0) then {s27 with pc := s27.pc + (16#13).signExtend 64} else cpuAdvance s27 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test27]
      exact congrArg (fun pc => {s27 with pc := pc}) (advanceAt (s := s27) H27.pc 4)) rfl
  let s28 := {s27 with pc := pcAt e (physical a.preset 94)}
  have V28_28 : s28.reg 28 = addr (record a i) := (by simp (config := {decide := true}) only [s28, putSelf, putOther, regPC, R27_28] <;> rfl)
  have A28 : s28.reg 28 + (80#12).signExtend 64 = addr (record a i+80) := by
    rw [V28_28]
    change addr _ + addr 80 = _
    rw [sumAddr]
  obtain ⟨u29,F29,H29⟩ := loadWord ha he (s := s28) H28 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 30 28 80
    (record a i+80) (bal a i) A28 (he.grantBalance h0) ((frame.validator he h0 (p := 80) (by decide)).trans (he.balance i h0)) (by decide) (by cases a.preset <;> decide) (decode94 _ _ H28.board)
  let s29 := cpuPut (cpuAdvance s28 4) 30 (addr (bal a i))
  have V29_30 : s29.reg 30 = addr (bal a i) := (by simp (config := {decide := true}) only [s29, s28, putSelf, putOther, regPC] <;> rfl)
  have V29_6 : s29.reg 6 = addr (prefixSum a i) := (by simp (config := {decide := true}) only [s29, s28, putSelf, putOther, regPC, R27_6] <;> rfl)
  obtain ⟨u30,F30,H30⟩ := setReg2 (s := s29) H29 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAdd 30 6)
    (by cases a.preset <;> decide) (decode98 _ _ H29.board) (retireCAdd _ s29 H29.agree H29.board 30 6) rfl 30 (addr (prefixSum a (i+1))) (by decide)
    (by
      change cpuPut (cpuAdvance s29 2) 30 (s29.reg 30 + s29.reg 6) = _
      rw [V29_30,V29_6,sumAddr,Nat.add_comm]
      rw [add]) (ev := quiet e (physical a.preset 98)) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 2) 30 (addr (prefixSum a (i+1)))
  have V30_30 : s30.reg 30 = addr (prefixSum a (i+1)) := (by simp (config := {decide := true}) only [s30, s29, s28, putSelf, putOther, regPC] <;> rfl)
  have V30_6 : s30.reg 6 = addr (prefixSum a i) := (by simp (config := {decide := true}) only [s30, s29, s28, putSelf, putOther, regPC, R27_6] <;> rfl)
  have test30 : ((s30.reg 30).toNat < (s30.reg 6).toNat) := by
    rw [V30_30,V30_6]
    have no : prefixSum a i < 2^64 := h2
    rw [add,wrap _ _ no (show bal a i < 2^64 from UInt64.toNat_lt _)]
    rw [add] at h3
    omega
  obtain ⟨u31,F31,H31⟩ := branch4 (s := s30) H30 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 30 6 164 .BLTU)
    (by cases a.preset <;> decide) (decode100 _ _ H30.board) (retireBltu _ s30 H30.agree H30.board 30 6 164 (by
        apply access0_of_mod2
        change (s30.pc + (164#13).signExtend 64).toNat % 2 = 0
        have eq : addr (physical a.preset 100) + (164#13).signExtend 64 = addr (physical a.preset 264) := by cases a.preset <;> rfl
        rw [H30.pc,pcAt,BitVec.add_assoc]
        change (e.base + (addr (physical a.preset 100) + (164#13).signExtend 64)).toNat % 2 = 0
        rw [eq,pcNat H30.code (by cases a.preset <;> decide)]
        have := H30.code.aligned
        have : (physical a.preset 264) % 2 = 0 := (by cases a.preset <;> decide)
        omega)) rfl (physical a.preset 264) (by
      change (if decide ((s30.reg 30).toNat < (s30.reg 6).toNat) then {s30 with pc := s30.pc + (164#13).signExtend 64} else cpuAdvance s30 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test30]
      rw [H30.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s31 := {s30 with pc := pcAt e (physical a.preset 264)}
  have tailRun := rest u31 s31 H31 mem
  exact F28.pre (F29.pre (F30.pre (F31.pre (tailRun))))

private theorem advanceSum (_ha : admitted e m a) (_he : Entry m a) {i : Nat}
    {tail : List Row} (rest : (W e m a) (.p2 (i+1)) tail) :
    (W e m a) (.p5 i) (advanceSumPath i .rv ++ tail) := by
  intro u32 s32 H32 mem R32_10 R32_12 R32_13 R32_15 R32_14 R32_5 R32_7 R32_6 R32_28
  have V32_28 : s32.reg 28 = addr (record a i) := R32_28
  obtain ⟨u33,F33,H33⟩ := setReg4 (s := s32) H32 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 28 28 128)
    (by cases a.preset <;> decide) (decode106 _ _ H32.board) (retireAddi _ s32 H32.agree H32.board 28 28 128) rfl 28 (addr (record a (i+1))) (by decide)
    (by
      change cpuPut (cpuAdvance s32 4) 28 (s32.reg 28 + (128#12).signExtend 64) = _
      rw [V32_28]
      change cpuPut (cpuAdvance s32 4) 28 (addr _ + addr 128) = _
      rw [sumAddr]
      simp only [row,record,Nat.mul_succ,Nat.add_assoc]) (ev := quiet e (physical a.preset 106)) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s33 := cpuPut (cpuAdvance s32 4) 28 (addr (record a (i+1)))
  have V33_7 : s33.reg 7 = addr (i) := (by simp (config := {decide := true}) only [s33, putSelf, putOther, regPC, R32_7] <;> rfl)
  obtain ⟨u34,F34,H34⟩ := setReg2 (s := s33) H33 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAddi 7 1)
    (by cases a.preset <;> decide) (decode110 _ _ H33.board) (retireCAddi _ s33 H33.agree H33.board 7 1) rfl 7 (addr (i+1)) (by decide)
    (by
      change cpuPut (cpuAdvance s33 2) 7 (s33.reg 7 + (1#6).signExtend 64) = _
      rw [V33_7]
      change cpuPut (cpuAdvance s33 2) 7 (addr _ + addr 1) = _
      rw [sumAddr]) (ev := quiet e (physical a.preset 110)) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  let s34 := cpuPut (cpuAdvance s33 2) 7 (addr (i+1))
  obtain ⟨u35,F35,H35⟩ := branch2 (s := s34) H34 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cjump (-27))
    (by cases a.preset <;> decide) (decode112 _ _ H34.board) (retireCJump _ s34 H34.agree H34.board (-27) (H34.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 58) (by
      change {s34 with pc := s34.pc + (((-27) : BitVec 11).append 0#1).signExtend 64} = _
      rw [H34.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s35 := {s34 with pc := pcAt e (physical a.preset 58)}
  have tailRun := rest u35 s35 H35 mem
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_10] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_12] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_13] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_15] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_14] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_5] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_7] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_6] <;> rfl)
    (by simp (config := {decide := true}) only [s35, s34, s33, putSelf, putOther, regPC, R32_28] <;> rfl)
  exact F33.pre (F34.pre (F35.pre (tailRun)))

private theorem useFloor (_ha : admitted e m a) (_he : Entry m a)
    (h0 : prefixSum a a.size < 1000000000)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useFloorPath .rv ++ tail) := by
  intro u35 s35 H35 mem R35_10 R35_12 R35_13 R35_15 R35_14 R35_5 R35_6
  have totalVal : total a = 1000000000 := by rw [floor_eq,Nat.max_eq_left (by omega)]
  obtain ⟨u36,F36,H36⟩ := setReg4 (s := s35) H35 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (high 28 (1000000000))
    (by cases a.preset <;> decide) (decode114 _ _ H35.board) (retireHigh 28 (1000000000) _ s35 H35.agree H35.board) rfl 28 (addr (1000001536)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 114)) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s35 4) 28 (addr (1000001536))
  have V36_28 : s36.reg 28 = addr (1000001536) := (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u37,F37,H37⟩ := setReg4 (s := s36) H36 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 28 28 2560)
    (by cases a.preset <;> decide) (decode118 _ _ H36.board) (retireAddi _ s36 H36.agree H36.board 28 28 2560) rfl 28 (addr (1000000000)) (by decide)
    (by
      change cpuPut (cpuAdvance s36 4) 28 (s36.reg 28 + (2560#12).signExtend 64) = _
      rw [V36_28]
      rfl) (ev := quiet e (physical a.preset 118)) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s37 := cpuPut (cpuAdvance s36 4) 28 (addr (1000000000))
  have V37_6 : s37.reg 6 = addr (prefixSum a a.size) := (by simp (config := {decide := true}) only [s37, s36, putSelf, putOther, regPC, R35_6] <;> rfl)
  have V37_28 : s37.reg 28 = addr (1000000000) := (by simp (config := {decide := true}) only [s37, s36, putSelf, putOther, regPC] <;> rfl)
  have test37 : ¬((s37.reg 28).toNat ≤ (s37.reg 6).toNat) := by
    rw [V37_6,V37_28]
    rw [addrVal (by omega : prefixSum a a.size < 2^64), addrVal (by omega : 1000000000 < 2^64)]
    <;> omega
  obtain ⟨u38,F38,H38⟩ := branch4 (s := s37) H37 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 6 28 6 .BGEU)
    (by cases a.preset <;> decide) (decode122 _ _ H37.board) (retireBgeu _ s37 H37.agree H37.board 6 28 6 (by decide) (H37.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 126) (by
      change (if decide ((s37.reg 28).toNat ≤ (s37.reg 6).toNat) then {s37 with pc := s37.pc + (6#13).signExtend 64} else cpuAdvance s37 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test37]
      exact congrArg (fun pc => {s37 with pc := pc}) (advanceAt (s := s37) H37.pc 4)) rfl
  let s38 := {s37 with pc := pcAt e (physical a.preset 126)}
  have V38_28 : s38.reg 28 = addr (1000000000) := (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u39,F39,H39⟩ := setReg2 (s := s38) H38 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cMv 6 28)
    (by cases a.preset <;> decide) (decode126 _ _ H38.board) (retireCMv _ s38 H38.agree H38.board 6 28) rfl 6 (addr (1000000000)) (by decide)
    (by change cpuPut (cpuAdvance s38 2) 6 (s38.reg 28) = _;rw [V38_28]) (ev := quiet e (physical a.preset 126)) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  let s39 := cpuPut (cpuAdvance s38 2) 6 (addr (1000000000))
  have tailRun := rest u39 s39 H39 mem
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_10] <;> rfl)
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_12] <;> rfl)
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_13] <;> rfl)
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_15] <;> rfl)
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_14] <;> rfl)
    (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_5] <;> rfl)
    (by rw [totalVal];exact (by simp (config := {decide := true}) only [s39, s38, s37, s36, putSelf, putOther, regPC, R35_6] <;> rfl))
  exact F36.pre (F37.pre (F38.pre (F39.pre (tailRun))))

private theorem useSum (_ha : admitted e m a) (_he : Entry m a)
    (h0 : 1000000000 ≤ prefixSum a a.size) (h1 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : (W e m a) (.p7) tail) :
    (W e m a) (.p6) (useSumPath .rv ++ tail) := by
  intro u35 s35 H35 mem R35_10 R35_12 R35_13 R35_15 R35_14 R35_5 R35_6
  have totalVal : total a = prefixSum a a.size := by rw [floor_eq,Nat.max_eq_right h0]
  obtain ⟨u36,F36,H36⟩ := setReg4 (s := s35) H35 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (high 28 (1000000000))
    (by cases a.preset <;> decide) (decode114 _ _ H35.board) (retireHigh 28 (1000000000) _ s35 H35.agree H35.board) rfl 28 (addr (1000001536)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 114)) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s35 4) 28 (addr (1000001536))
  have V36_28 : s36.reg 28 = addr (1000001536) := (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u37,F37,H37⟩ := setReg4 (s := s36) H36 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 28 28 2560)
    (by cases a.preset <;> decide) (decode118 _ _ H36.board) (retireAddi _ s36 H36.agree H36.board 28 28 2560) rfl 28 (addr (1000000000)) (by decide)
    (by
      change cpuPut (cpuAdvance s36 4) 28 (s36.reg 28 + (2560#12).signExtend 64) = _
      rw [V36_28]
      rfl) (ev := quiet e (physical a.preset 118)) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s37 := cpuPut (cpuAdvance s36 4) 28 (addr (1000000000))
  have V37_6 : s37.reg 6 = addr (prefixSum a a.size) := (by simp (config := {decide := true}) only [s37, s36, putSelf, putOther, regPC, R35_6] <;> rfl)
  have V37_28 : s37.reg 28 = addr (1000000000) := (by simp (config := {decide := true}) only [s37, s36, putSelf, putOther, regPC] <;> rfl)
  have test37 : ((s37.reg 28).toNat ≤ (s37.reg 6).toNat) := by
    rw [V37_6,V37_28]
    rw [addrVal (by omega : prefixSum a a.size < 2^64), addrVal (by omega : 1000000000 < 2^64)]
    <;> omega
  obtain ⟨u38,F38,H38⟩ := branch4 (s := s37) H37 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 6 28 6 .BGEU)
    (by cases a.preset <;> decide) (decode122 _ _ H37.board) (retireBgeu _ s37 H37.agree H37.board 6 28 6 (by decide) (H37.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 128) (by
      change (if decide ((s37.reg 28).toNat ≤ (s37.reg 6).toNat) then {s37 with pc := s37.pc + (6#13).signExtend 64} else cpuAdvance s37 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test37]
      rw [H37.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s38 := {s37 with pc := pcAt e (physical a.preset 128)}
  have tailRun := rest u38 s38 H38 mem
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_10] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_12] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_13] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_15] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_14] <;> rfl)
    (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_5] <;> rfl)
    (by rw [totalVal];exact (by simp (config := {decide := true}) only [s38, s37, s36, putSelf, putOther, regPC, R35_6] <;> rfl))
  exact F36.pre (F37.pre (F38.pre (tailRun)))

private theorem saveTotal (ha : admitted e m a) (he : Entry m a)
    (h0 : total a < 2^64)
    {tail : List Row} (rest : (W e m a) (.p8 0) tail) :
    (W e m a) (.p7) (saveTotalPath .rv ++ tail) := by
  intro u39 s39 H39 mem R39_10 R39_12 R39_13 R39_15 R39_14 R39_5 R39_6
  have frame : Frame m a m := ⟨fun _ _ => rfl⟩
  have V39_10 : s39.reg 10 = addr (a.store) := R39_10
  have A39 : s39.reg 10 + (256#12).signExtend 64 = addr (a.store+256) := by
    rw [V39_10]
    change addr _ + addr 256 = _
    rw [sumAddr]
  have V39_6 : s39.reg 6 = addr (total a) := R39_6
  obtain ⟨u40,s40,F40,H40,w39,G39⟩ := storeCell ha he (s := s39) H39 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 6 10 256
    (a.store+256) (total a) A39 (he.grantTotal) (h0) V39_6 (by cases a.preset <;> decide) (decode128 _ _ H39.board)
  rw [mem] at w39
  have frame := frame.put (he.grantTotal) w39
  have data := Filled.start he w39
  obtain ⟨u41,F41,H41⟩ := setReg2 (s := s40) H40 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 7 0)
    (by cases a.preset <;> decide) (decode132 _ _ H40.board) (retireCLi _ s40 H40.agree H40.board 7 0) rfl 7 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 132)) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s41 := cpuPut (cpuAdvance s40 2) 7 (addr (0))
  have tailRun := rest u41 s41 H41 frame data
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_10] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_12] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_13] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_15] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_14] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC, R39_5] <;> rfl)
    (by simp (config := {decide := true}) only [s41, G39, putSelf, putOther, regPC] <;> rfl)
  exact F40.pre (F41.pre (tailRun))

private theorem emit (_ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p9 i) tail) :
    (W e m a) (.p8 i) (emitPath i .rv ++ tail) := by
  intro u41 s41 H41 frame data R41_10 R41_12 R41_13 R41_15 R41_14 R41_5 R41_7
  have V41_7 : s41.reg 7 = addr (i) := R41_7
  have V41_13 : s41.reg 13 = addr (a.count) := R41_13
  have test41 : ¬((s41.reg 13).toNat ≤ (s41.reg 7).toNat) := by
    rw [V41_7,V41_13]
    have lim := he.bounds
    rw [addrVal (by omega : i < 2^64), addrVal (by omega : a.count < 2^64)]
    <;> omega
  obtain ⟨u42,F42,H42⟩ := branch4 (s := s41) H41 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 13 78 .BGEU)
    (by cases a.preset <;> decide) (decode134 _ _ H41.board) (retireBgeu _ s41 H41.agree H41.board 7 13 78 (by decide) (H41.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 138) (by
      change (if decide ((s41.reg 13).toNat ≤ (s41.reg 7).toNat) then {s41 with pc := s41.pc + (78#13).signExtend 64} else cpuAdvance s41 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test41]
      exact congrArg (fun pc => {s41 with pc := pc}) (advanceAt (s := s41) H41.pc 4)) rfl
  let s42 := {s41 with pc := pcAt e (physical a.preset 138)}
  have tailRun := rest u42 s42 H42 frame data
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_10] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_12] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_13] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_15] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_14] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_5] <;> rfl)
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_7] <;> rfl)
  exact F42.pre (tailRun)

private theorem emitted (_ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p13) tail) :
    (W e m a) (.p8 a.count) (emittedPath .rv ++ tail) := by
  intro u41 s41 H41 frame data R41_10 R41_12 R41_13 R41_15 R41_14 R41_5 R41_7
  have V41_7 : s41.reg 7 = addr (a.count) := R41_7
  have V41_13 : s41.reg 13 = addr (a.count) := R41_13
  have test41 : ((s41.reg 13).toNat ≤ (s41.reg 7).toNat) := by
    rw [V41_7,V41_13]
    have lim := he.bounds
    rw [addrVal (by omega : a.count < 2^64)]
    <;> omega
  obtain ⟨u42,F42,H42⟩ := branch4 (s := s41) H41 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 13 78 .BGEU)
    (by cases a.preset <;> decide) (decode134 _ _ H41.board) (retireBgeu _ s41 H41.agree H41.board 7 13 78 (by decide) (H41.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 212) (by
      change (if decide ((s41.reg 13).toNat ≤ (s41.reg 7).toNat) then {s41 with pc := s41.pc + (78#13).signExtend 64} else cpuAdvance s41 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test41]
      rw [H41.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s42 := {s41 with pc := pcAt e (physical a.preset 212)}
  have tailRun := rest u42 s42 H42 frame data
    (by simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R41_10] <;> rfl)
  exact F42.pre (tailRun)

private theorem outside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : a.size ≤ i)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p9 i) (outsidePath i .rv ++ tail) := by
  intro u42 s42 H42 frame data R42_10 R42_12 R42_13 R42_15 R42_14 R42_5 R42_7
  have V42_12 : s42.reg 12 = addr (row a i) := R42_12
  have A42 : s42.reg 12 + (24#12).signExtend 64 = addr (row a i+24) := by
    rw [V42_12]
    change addr _ + addr 24 = _
    rw [sumAddr]
  obtain ⟨u43,F43,H43⟩ := loadWord ha he (s := s42) H42 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 31 12 24
    (row a i+24) ((a.flags i).toNat) A42 (he.grantFlags h0) (data.pending _ (Nat.le_refl _) h0) (by decide) (by cases a.preset <;> decide) (decode138 _ _ H42.board)
  let s43 := cpuPut (cpuAdvance s42 4) 31 (addr ((a.flags i).toNat))
  have V43_31 : s43.reg 31 = addr ((a.flags i).toNat) := (by simp (config := {decide := true}) only [s43, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u44,F44,H44⟩ := setReg4 (s := s43) H43 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (immediate 31 31 26 .ANDI)
    (by cases a.preset <;> decide) (decode142 _ _ H43.board) (lantern_seen_size.retireAndi _ s43 H43.agree H43.board 31 31 26) rfl 31 (addr (keep a i)) (by decide)
    (by
      change cpuPut (cpuAdvance s43 4) 31 (s43.reg 31 &&& addr 26) = _
      rw [V43_31]
      exact congrArg (fun v => cpuPut (cpuAdvance s43 4) 31 v) (maskFlags _)) (ev := quiet e (physical a.preset 142)) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s43 4) 31 (addr (keep a i))
  obtain ⟨u45,F45,H45⟩ := setReg2 (s := s44) H44 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 30 0)
    (by cases a.preset <;> decide) (decode146 _ _ H44.board) (retireCLi _ s44 H44.agree H44.board 30 0) rfl 30 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 146)) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s45 := cpuPut (cpuAdvance s44 2) 30 (addr (0))
  have V45_7 : s45.reg 7 = addr (i) := (by simp (config := {decide := true}) only [s45, s44, s43, putSelf, putOther, regPC, R42_7] <;> rfl)
  have V45_15 : s45.reg 15 = addr (a.size) := (by simp (config := {decide := true}) only [s45, s44, s43, putSelf, putOther, regPC, R42_15] <;> rfl)
  have test45 : ((s45.reg 15).toNat ≤ (s45.reg 7).toNat) := by
    rw [V45_7,V45_15]
    have lim := he.bounds
    rw [addrVal (by omega : i < 2^64), addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u46,F46,H46⟩ := branch4 (s := s45) H45 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 15 48 .BGEU)
    (by cases a.preset <;> decide) (decode148 _ _ H45.board) (retireBgeu _ s45 H45.agree H45.board 7 15 48 (by decide) (H45.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 196) (by
      change (if decide ((s45.reg 15).toNat ≤ (s45.reg 7).toNat) then {s45 with pc := s45.pc + (48#13).signExtend 64} else cpuAdvance s45 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test45]
      rw [H45.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s46 := {s45 with pc := pcAt e (physical a.preset 196)}
  have tailRun := rest u46 s46 H46 frame data
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_10] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_12] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_13] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_15] <;> rfl)
    (by rw [Nat.min_eq_right (by omega : a.size ≤ i+1)];simpa only [Nat.min_eq_right h1] using (show s46.reg 14 = addr (record a (min i a.size)) from (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_14] <;> rfl)))
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_5] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_7] <;> rfl)
    (by simp only [newBalance,newFlags,Nat.not_lt.mpr h1,ite_false];exact (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC] <;> rfl))
    (by simp only [newBalance,newFlags,Nat.not_lt.mpr h1,ite_false];exact (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC] <;> rfl))
  exact F43.pre (F44.pre (F45.pre (F46.pre (tailRun))))

private theorem inside (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count) (h1 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p10 i) tail) :
    (W e m a) (.p9 i) (insidePath i .rv ++ tail) := by
  intro u42 s42 H42 frame data R42_10 R42_12 R42_13 R42_15 R42_14 R42_5 R42_7
  have V42_12 : s42.reg 12 = addr (row a i) := R42_12
  have A42 : s42.reg 12 + (24#12).signExtend 64 = addr (row a i+24) := by
    rw [V42_12]
    change addr _ + addr 24 = _
    rw [sumAddr]
  obtain ⟨u43,F43,H43⟩ := loadWord ha he (s := s42) H42 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 31 12 24
    (row a i+24) ((a.flags i).toNat) A42 (he.grantFlags h0) (data.pending _ (Nat.le_refl _) h0) (by decide) (by cases a.preset <;> decide) (decode138 _ _ H42.board)
  let s43 := cpuPut (cpuAdvance s42 4) 31 (addr ((a.flags i).toNat))
  have V43_31 : s43.reg 31 = addr ((a.flags i).toNat) := (by simp (config := {decide := true}) only [s43, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u44,F44,H44⟩ := setReg4 (s := s43) H43 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (immediate 31 31 26 .ANDI)
    (by cases a.preset <;> decide) (decode142 _ _ H43.board) (lantern_seen_size.retireAndi _ s43 H43.agree H43.board 31 31 26) rfl 31 (addr (keep a i)) (by decide)
    (by
      change cpuPut (cpuAdvance s43 4) 31 (s43.reg 31 &&& addr 26) = _
      rw [V43_31]
      exact congrArg (fun v => cpuPut (cpuAdvance s43 4) 31 v) (maskFlags _)) (ev := quiet e (physical a.preset 142)) (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s43 4) 31 (addr (keep a i))
  obtain ⟨u45,F45,H45⟩ := setReg2 (s := s44) H44 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 30 0)
    (by cases a.preset <;> decide) (decode146 _ _ H44.board) (retireCLi _ s44 H44.agree H44.board 30 0) rfl 30 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 146)) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s45 := cpuPut (cpuAdvance s44 2) 30 (addr (0))
  have V45_7 : s45.reg 7 = addr (i) := (by simp (config := {decide := true}) only [s45, s44, s43, putSelf, putOther, regPC, R42_7] <;> rfl)
  have V45_15 : s45.reg 15 = addr (a.size) := (by simp (config := {decide := true}) only [s45, s44, s43, putSelf, putOther, regPC, R42_15] <;> rfl)
  have test45 : ¬((s45.reg 15).toNat ≤ (s45.reg 7).toNat) := by
    rw [V45_7,V45_15]
    have lim := he.bounds
    rw [addrVal (by omega : i < 2^64), addrVal (by omega : a.size < 2^64)]
    <;> omega
  obtain ⟨u46,F46,H46⟩ := branch4 (s := s45) H45 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (br 7 15 48 .BGEU)
    (by cases a.preset <;> decide) (decode148 _ _ H45.board) (retireBgeu _ s45 H45.agree H45.board 7 15 48 (by decide) (H45.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 152) (by
      change (if decide ((s45.reg 15).toNat ≤ (s45.reg 7).toNat) then {s45 with pc := s45.pc + (48#13).signExtend 64} else cpuAdvance s45 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test45]
      exact congrArg (fun pc => {s45 with pc := pc}) (advanceAt (s := s45) H45.pc 4)) rfl
  let s46 := {s45 with pc := pcAt e (physical a.preset 152)}
  have tailRun := rest u46 s46 H46 frame data
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_10] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_12] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_13] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_15] <;> rfl)
    (by rw [← Nat.min_eq_left (Nat.le_of_lt h1)];exact (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_14] <;> rfl))
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_5] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC, R42_7] <;> rfl)
    (by simp (config := {decide := true}) only [s46, s45, s44, s43, putSelf, putOther, regPC] <;> rfl)
  exact F43.pre (F44.pre (F45.pre (F46.pre (tailRun))))

private theorem prepare (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : (W e m a) (.p12 i) tail) :
    (W e m a) (.p11 i) (preparePath i .rv ++ tail) := by
  intro u54 s54 H54 frame data R54_10 R54_12 R54_13 R54_15 R54_14 R54_5 R54_29 R54_7 R54_31
  have V54_31 : s54.reg 31 = addr (keep a i) := R54_31
  obtain ⟨u55,F55,H55⟩ := setReg4 (s := s54) H54 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (immediate 31 31 4 .ORI)
    (by cases a.preset <;> decide) (decode180 _ _ H54.board) (retireOri _ s54 H54.agree H54.board 31 31 4) rfl 31 (addr (keep a i ||| 4)) (by decide)
    (by
      change cpuPut (cpuAdvance s54 4) 31 (s54.reg 31 ||| addr 4) = _
      rw [V54_31]
      simp only [addr,BitVec.ofNat_or]) (ev := quiet e (physical a.preset 180)) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  let s55 := cpuPut (cpuAdvance s54 4) 31 (addr (keep a i ||| 4))
  have V55_31 : s55.reg 31 = addr (keep a i ||| 4) := (by simp (config := {decide := true}) only [s55, putSelf, putOther, regPC, R54_31] <;> rfl)
  have V55_29 : s55.reg 29 = addr (mark a i) := (by simp (config := {decide := true}) only [s55, putSelf, putOther, regPC, R54_29] <;> rfl)
  obtain ⟨u56,F56,H56⟩ := setReg4 (s := s55) H55 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (alu 31 31 29 .OR)
    (by cases a.preset <;> decide) (decode184 _ _ H55.board) (lantern_node_aggregate.retireOr _ s55 H55.agree H55.board 31 31 29) rfl 31 (addr ((keep a i ||| 4) ||| mark a i)) (by decide)
    (by
      change cpuPut (cpuAdvance s55 4) 31 (s55.reg 31 ||| s55.reg 29) = _
      rw [V55_31,V55_29]
      simp only [addr,BitVec.ofNat_or]) (ev := quiet e (physical a.preset 184)) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s55 4) 31 (addr ((keep a i ||| 4) ||| mark a i))
  have V56_14 : s56.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s56, s55, putSelf, putOther, regPC, R54_14] <;> rfl)
  have A56 : s56.reg 14 + (80#12).signExtend 64 = addr (record a i+80) := by
    rw [V56_14]
    change addr _ + addr 80 = _
    rw [sumAddr]
  obtain ⟨u57,F57,H57⟩ := loadWord ha he (s := s56) H56 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 30 14 80
    (record a i+80) (bal a i) A56 (he.grantBalance h0) ((frame.validator he h0 (p := 80) (by decide)).trans (he.balance i h0)) (by decide) (by cases a.preset <;> decide) (decode188 _ _ H56.board)
  let s57 := cpuPut (cpuAdvance s56 4) 30 (addr (bal a i))
  have V57_14 : s57.reg 14 = addr (record a i) := (by simp (config := {decide := true}) only [s57, s56, s55, putSelf, putOther, regPC, R54_14] <;> rfl)
  obtain ⟨u58,F58,H58⟩ := setReg4 (s := s57) H57 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 14 14 128)
    (by cases a.preset <;> decide) (decode192 _ _ H57.board) (retireAddi _ s57 H57.agree H57.board 14 14 128) rfl 14 (addr (record a (min (i+1) a.size))) (by decide)
    (by
      change cpuPut (cpuAdvance s57 4) 14 (s57.reg 14 + (128#12).signExtend 64) = _
      rw [V57_14]
      change cpuPut (cpuAdvance s57 4) 14 (addr _ + addr 128) = _
      rw [sumAddr]
      rw [Nat.min_eq_left h0]
      simp only [row,record,Nat.mul_succ,Nat.add_assoc]) (ev := quiet e (physical a.preset 192)) (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩)
  let s58 := cpuPut (cpuAdvance s57 4) 14 (addr (record a (min (i+1) a.size)))
  have tailRun := rest u58 s58 H58 frame data
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_10] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_12] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_13] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_15] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_14] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_5] <;> rfl)
    (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_7] <;> rfl)
    (by simp only [newBalance,newFlags,h0,ite_true];exact (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC, R54_31] <;> rfl))
    (by simp only [newBalance,newFlags,h0,ite_true];exact (by simp (config := {decide := true}) only [s58, s57, s56, s55, putSelf, putOther, regPC] <;> rfl))
  exact F55.pre (F56.pre (F57.pre (F58.pre (tailRun))))

private theorem saveRow (ha : admitted e m a) (he : Entry m a) {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : (W e m a) (.p8 (i+1)) tail) :
    (W e m a) (.p12 i) (saveRowPath i .rv ++ tail) := by
  intro u58 s58 H58 frame data R58_10 R58_12 R58_13 R58_15 R58_14 R58_5 R58_7 R58_31 R58_30
  have V58_12 : s58.reg 12 = addr (row a i) := R58_12
  have A58 : s58.reg 12 + (16#12).signExtend 64 = addr (row a i+16) := by
    rw [V58_12]
    change addr _ + addr 16 = _
    rw [sumAddr]
  have V58_30 : s58.reg 30 = addr (newBalance a i) := R58_30
  obtain ⟨u59,s59,F59,H59,w58,G58⟩ := storeCell ha he (s := s58) H58 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 30 12 16
    (row a i+16) (newBalance a i) A58 (he.grantSavebal h0) (balance_lt a i) V58_30 (by cases a.preset <;> decide) (decode196 _ _ H58.board)
  have frame := frame.put (he.grantSavebal h0) w58
  have V59_12 : s59.reg 12 = addr (row a i) := (by simp (config := {decide := true}) only [G58, putSelf, putOther, regPC, R58_12] <;> rfl)
  have A59 : s59.reg 12 + (24#12).signExtend 64 = addr (row a i+24) := by
    rw [V59_12]
    change addr _ + addr 24 = _
    rw [sumAddr]
  have V59_31 : s59.reg 31 = addr (newFlags a i) := (by simp (config := {decide := true}) only [G58, putSelf, putOther, regPC, R58_31] <;> rfl)
  obtain ⟨u60,s60,F60,H60,w59,G59⟩ := storeCell ha he (s := s59) H59 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 31 12 24
    (row a i+24) (newFlags a i) A59 (he.grantSaveflags h0) (flags_lt a i) V59_31 (by cases a.preset <;> decide) (decode200 _ _ H59.board)
  have frame := frame.put (he.grantSaveflags h0) w59
  have data := data.push he h0 w58 w59
  have V60_12 : s60.reg 12 = addr (row a i) := (by simp (config := {decide := true}) only [G59, G58, putSelf, putOther, regPC, R58_12] <;> rfl)
  obtain ⟨u61,F61,H61⟩ := setReg4 (s := s60) H60 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 12 12 32)
    (by cases a.preset <;> decide) (decode204 _ _ H60.board) (retireAddi _ s60 H60.agree H60.board 12 12 32) rfl 12 (addr (row a (i+1))) (by decide)
    (by
      change cpuPut (cpuAdvance s60 4) 12 (s60.reg 12 + (32#12).signExtend 64) = _
      rw [V60_12]
      change cpuPut (cpuAdvance s60 4) 12 (addr _ + addr 32) = _
      rw [sumAddr]
      simp only [row,record,Nat.mul_succ,Nat.add_assoc]) (ev := quiet e (physical a.preset 204)) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s61 := cpuPut (cpuAdvance s60 4) 12 (addr (row a (i+1)))
  have V61_7 : s61.reg 7 = addr (i) := (by simp (config := {decide := true}) only [s61, G59, G58, putSelf, putOther, regPC, R58_7] <;> rfl)
  obtain ⟨u62,F62,H62⟩ := setReg2 (s := s61) H61 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cAddi 7 1)
    (by cases a.preset <;> decide) (decode208 _ _ H61.board) (retireCAddi _ s61 H61.agree H61.board 7 1) rfl 7 (addr (i+1)) (by decide)
    (by
      change cpuPut (cpuAdvance s61 2) 7 (s61.reg 7 + (1#6).signExtend 64) = _
      rw [V61_7]
      change cpuPut (cpuAdvance s61 2) 7 (addr _ + addr 1) = _
      rw [sumAddr]) (ev := quiet e (physical a.preset 208)) (Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,rfl,rfl⟩)
  let s62 := cpuPut (cpuAdvance s61 2) 7 (addr (i+1))
  obtain ⟨u63,F63,H63⟩ := branch2 (s := s62) H62 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cjump (-38))
    (by cases a.preset <;> decide) (decode210 _ _ H62.board) (retireCJump _ s62 H62.agree H62.board (-38) (H62.even (by cases a.preset <;> decide) (by cases a.preset <;> decide))) rfl (physical a.preset 134) (by
      change {s62 with pc := s62.pc + (((-38) : BitVec 11).append 0#1).signExtend 64} = _
      rw [H62.pc,pcAt,BitVec.add_assoc,pcAt];cases a.preset <;> rfl) rfl
  let s63 := {s62 with pc := pcAt e (physical a.preset 134)}
  have tailRun := rest u63 s63 H63 frame data
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_10] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_12] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_13] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_15] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_14] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_5] <;> rfl)
    (by simp (config := {decide := true}) only [s63, s62, s61, G59, G58, putSelf, putOther, regPC, R58_7] <;> rfl)
  exact F59.pre (F60.pre (F61.pre (F62.pre (F63.pre (tailRun)))))

private theorem copyCheckpoint (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) (.p14) tail) :
    (W e m a) (.p13) (copyCheckpointPath .rv ++ tail) := by
  intro u63 s63 H63 frame data R63_10
  have copy0 : Copied a 0 s63.mem := ⟨data,by intro k hk;omega⟩
  have V63_10 : s63.reg 10 = addr (a.store) := R63_10
  obtain ⟨u64,F64,H64⟩ := setReg4 (s := s63) H63 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 28 10 216)
    (by cases a.preset <;> decide) (decode212 _ _ H63.board) (retireAddi _ s63 H63.agree H63.board 28 10 216) rfl 28 (addr (a.store+216)) (by decide)
    (by
      change cpuPut (cpuAdvance s63 4) 28 (s63.reg 10 + (216#12).signExtend 64) = _
      rw [V63_10]
      change cpuPut (cpuAdvance s63 4) 28 (addr _ + addr 216) = _
      rw [sumAddr]) (ev := quiet e (physical a.preset 212)) (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s63 4) 28 (addr (a.store+216))
  have V64_10 : s64.reg 10 = addr (a.store) := (by simp (config := {decide := true}) only [s64, putSelf, putOther, regPC, R63_10] <;> rfl)
  obtain ⟨u65,F65,H65⟩ := setReg4 (s := s64) H64 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (addi 29 10 24)
    (by cases a.preset <;> decide) (decode216 _ _ H64.board) (retireAddi _ s64 H64.agree H64.board 29 10 24) rfl 29 (addr (a.store+24)) (by decide)
    (by
      change cpuPut (cpuAdvance s64 4) 29 (s64.reg 10 + (24#12).signExtend 64) = _
      rw [V64_10]
      change cpuPut (cpuAdvance s64 4) 29 (addr _ + addr 24) = _
      rw [sumAddr]) (ev := quiet e (physical a.preset 216)) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s65 := cpuPut (cpuAdvance s64 4) 29 (addr (a.store+24))
  have V65_29 : s65.reg 29 = addr (a.store+24) := (by simp (config := {decide := true}) only [s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A65 : s65.reg 29 + (0#12).signExtend 64 = addr (a.store+24+8 * 0) := by
    rw [V65_29]
    change addr _ + addr 0 = _
    rw [sumAddr]
  obtain ⟨u66,F66,H66⟩ := loadWord ha he (s := s65) H65 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 29 0
    (a.store+24+8 * 0) ((a.checkpoint 0).toNat) A65 (he.grantSrc (by decide : 0 < 5)) (frame.source he (by decide : 0 < 5)) (by decide) (by cases a.preset <;> decide) (decode220 _ _ H65.board)
  let s66 := cpuPut (cpuAdvance s65 4) 16 (addr ((a.checkpoint 0).toNat))
  have V66_29 : s66.reg 29 = addr (a.store+24) := (by simp (config := {decide := true}) only [s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A66 : s66.reg 29 + (8#12).signExtend 64 = addr (a.store+24+8 * 1) := by
    rw [V66_29]
    change addr _ + addr 8 = _
    rw [sumAddr]
  obtain ⟨u67,F67,H67⟩ := loadWord ha he (s := s66) H66 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 17 29 8
    (a.store+24+8 * 1) ((a.checkpoint 1).toNat) A66 (he.grantSrc (by decide : 1 < 5)) (frame.source he (by decide : 1 < 5)) (by decide) (by cases a.preset <;> decide) (decode224 _ _ H66.board)
  let s67 := cpuPut (cpuAdvance s66 4) 17 (addr ((a.checkpoint 1).toNat))
  have V67_28 : s67.reg 28 = addr (a.store+216) := (by simp (config := {decide := true}) only [s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A67 : s67.reg 28 + (0#12).signExtend 64 = addr (a.store+216+8 * 0) := by
    rw [V67_28]
    change addr _ + addr 0 = _
    rw [sumAddr]
  have V67_16 : s67.reg 16 = addr ((a.checkpoint 0).toNat) := (by simp (config := {decide := true}) only [s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u68,s68,F68,H68,w67,G67⟩ := storeCell ha he (s := s67) H67 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 0
    (a.store+216+8 * 0) ((a.checkpoint 0).toNat) A67 (he.grantDst (by decide : 0 < 5)) (UInt64.toNat_lt _) V67_16 (by cases a.preset <;> decide) (decode228 _ _ H67.board)
  have frame := frame.put (he.grantDst (by decide : 0 < 5)) w67
  have copy1 : Copied a 1 s68.mem := copy0.next he (by decide) w67
  have V68_28 : s68.reg 28 = addr (a.store+216) := (by simp (config := {decide := true}) only [G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A68 : s68.reg 28 + (8#12).signExtend 64 = addr (a.store+216+8 * 1) := by
    rw [V68_28]
    change addr _ + addr 8 = _
    rw [sumAddr]
  have V68_17 : s68.reg 17 = addr ((a.checkpoint 1).toNat) := (by simp (config := {decide := true}) only [G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u69,s69,F69,H69,w68,G68⟩ := storeCell ha he (s := s68) H68 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 17 28 8
    (a.store+216+8 * 1) ((a.checkpoint 1).toNat) A68 (he.grantDst (by decide : 1 < 5)) (UInt64.toNat_lt _) V68_17 (by cases a.preset <;> decide) (decode232 _ _ H68.board)
  have frame := frame.put (he.grantDst (by decide : 1 < 5)) w68
  have copy2 : Copied a 2 s69.mem := copy1.next he (by decide) w68
  have V69_29 : s69.reg 29 = addr (a.store+24) := (by simp (config := {decide := true}) only [G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A69 : s69.reg 29 + (16#12).signExtend 64 = addr (a.store+24+8 * 2) := by
    rw [V69_29]
    change addr _ + addr 16 = _
    rw [sumAddr]
  obtain ⟨u70,F70,H70⟩ := loadWord ha he (s := s69) H69 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 29 16
    (a.store+24+8 * 2) ((a.checkpoint 2).toNat) A69 (he.grantSrc (by decide : 2 < 5)) (frame.source he (by decide : 2 < 5)) (by decide) (by cases a.preset <;> decide) (decode236 _ _ H69.board)
  let s70 := cpuPut (cpuAdvance s69 4) 16 (addr ((a.checkpoint 2).toNat))
  have V70_29 : s70.reg 29 = addr (a.store+24) := (by simp (config := {decide := true}) only [s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A70 : s70.reg 29 + (24#12).signExtend 64 = addr (a.store+24+8 * 3) := by
    rw [V70_29]
    change addr _ + addr 24 = _
    rw [sumAddr]
  obtain ⟨u71,F71,H71⟩ := loadWord ha he (s := s70) H70 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 17 29 24
    (a.store+24+8 * 3) ((a.checkpoint 3).toNat) A70 (he.grantSrc (by decide : 3 < 5)) (frame.source he (by decide : 3 < 5)) (by decide) (by cases a.preset <;> decide) (decode240 _ _ H70.board)
  let s71 := cpuPut (cpuAdvance s70 4) 17 (addr ((a.checkpoint 3).toNat))
  have V71_28 : s71.reg 28 = addr (a.store+216) := (by simp (config := {decide := true}) only [s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A71 : s71.reg 28 + (16#12).signExtend 64 = addr (a.store+216+8 * 2) := by
    rw [V71_28]
    change addr _ + addr 16 = _
    rw [sumAddr]
  have V71_16 : s71.reg 16 = addr ((a.checkpoint 2).toNat) := (by simp (config := {decide := true}) only [s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u72,s72,F72,H72,w71,G71⟩ := storeCell ha he (s := s71) H71 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 16
    (a.store+216+8 * 2) ((a.checkpoint 2).toNat) A71 (he.grantDst (by decide : 2 < 5)) (UInt64.toNat_lt _) V71_16 (by cases a.preset <;> decide) (decode244 _ _ H71.board)
  have frame := frame.put (he.grantDst (by decide : 2 < 5)) w71
  have copy3 : Copied a 3 s72.mem := copy2.next he (by decide) w71
  have V72_28 : s72.reg 28 = addr (a.store+216) := (by simp (config := {decide := true}) only [G71, s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A72 : s72.reg 28 + (24#12).signExtend 64 = addr (a.store+216+8 * 3) := by
    rw [V72_28]
    change addr _ + addr 24 = _
    rw [sumAddr]
  have V72_17 : s72.reg 17 = addr ((a.checkpoint 3).toNat) := (by simp (config := {decide := true}) only [G71, s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u73,s73,F73,H73,w72,G72⟩ := storeCell ha he (s := s72) H72 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 17 28 24
    (a.store+216+8 * 3) ((a.checkpoint 3).toNat) A72 (he.grantDst (by decide : 3 < 5)) (UInt64.toNat_lt _) V72_17 (by cases a.preset <;> decide) (decode248 _ _ H72.board)
  have frame := frame.put (he.grantDst (by decide : 3 < 5)) w72
  have copy4 : Copied a 4 s73.mem := copy3.next he (by decide) w72
  have V73_29 : s73.reg 29 = addr (a.store+24) := (by simp (config := {decide := true}) only [G72, G71, s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A73 : s73.reg 29 + (32#12).signExtend 64 = addr (a.store+24+8 * 4) := by
    rw [V73_29]
    change addr _ + addr 32 = _
    rw [sumAddr]
  obtain ⟨u74,F74,H74⟩ := loadWord ha he (s := s73) H73 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 29 32
    (a.store+24+8 * 4) ((a.checkpoint 4).toNat) A73 (he.grantSrc (by decide : 4 < 5)) (frame.source he (by decide : 4 < 5)) (by decide) (by cases a.preset <;> decide) (decode252 _ _ H73.board)
  let s74 := cpuPut (cpuAdvance s73 4) 16 (addr ((a.checkpoint 4).toNat))
  have V74_28 : s74.reg 28 = addr (a.store+216) := (by simp (config := {decide := true}) only [s74, G72, G71, s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  have A74 : s74.reg 28 + (32#12).signExtend 64 = addr (a.store+216+8 * 4) := by
    rw [V74_28]
    change addr _ + addr 32 = _
    rw [sumAddr]
  have V74_16 : s74.reg 16 = addr ((a.checkpoint 4).toNat) := (by simp (config := {decide := true}) only [s74, G72, G71, s71, s70, G68, G67, s67, s66, s65, s64, putSelf, putOther, regPC] <;> rfl)
  obtain ⟨u75,s75,F75,H75,w74,G74⟩ := storeCell ha he (s := s74) H74 (by cases a.preset <;> decide) (by cases a.preset <;> decide) 16 28 32
    (a.store+216+8 * 4) ((a.checkpoint 4).toNat) A74 (he.grantDst (by decide : 4 < 5)) (UInt64.toNat_lt _) V74_16 (by cases a.preset <;> decide) (decode256 _ _ H74.board)
  have frame := frame.put (he.grantDst (by decide : 4 < 5)) w74
  have copy5 : Copied a 5 s75.mem := copy4.next he (by decide) w74
  have data := copy5.finish
  have tailRun := rest u75 s75 H75 frame data
  exact F64.pre (F65.pre (F66.pre (F67.pre (F68.pre (F69.pre (F70.pre (F71.pre (F72.pre (F73.pre (F74.pre (F75.pre (tailRun))))))))))))

private theorem succeed (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.OK = status a) :
    (W e m a) (.p14) (succeedPath .rv) := by
  intro u75 s75 H75 frame data
  obtain ⟨u76,F76,H76⟩ := setReg2 (s := s75) H75 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 10 0)
    (by cases a.preset <;> decide) (decode260 _ _ H75.board) (retireCLi _ s75 H75.agree H75.board 10 0) rfl 10 (addr (0)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 260)) (Event.mk.injEq .. |>.mpr ⟨H75.pc,H75.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s75 2) 10 (addr (0))
  have resultVal : (s76.reg 10).toNat = 0 := by
    have hreg : s76.reg 10 = addr 0 := (by simp (config := {decide := true}) only [s76, putSelf, putOther, regPC] <;> rfl)
    rw [hreg];rfl
  apply F76.pre
  apply close ha H76 _ (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode262 _ _ H76.board)
  refine ⟨⟨resultVal.trans h0,?_⟩,?_,?_⟩
  · exact fun _ => data
  · exact frame.outside
  · exact fun ne => (ne resultVal).elim

private theorem failOverflow (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.INVALID_OVERFLOW = status a) :
    (W e m a) (.p15) (failOverflowPath .rv) := by
  intro u77 s77 H77 mem
  obtain ⟨u78,F78,H78⟩ := setReg2 (s := s77) H77 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 10 4)
    (by cases a.preset <;> decide) (decode264 _ _ H77.board) (retireCLi _ s77 H77.agree H77.board 10 4) rfl 10 (addr (4)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 264)) (Event.mk.injEq .. |>.mpr ⟨H77.pc,H77.sp,rfl,rfl⟩)
  let s78 := cpuPut (cpuAdvance s77 2) 10 (addr (4))
  have resultVal : (s78.reg 10).toNat = 4 := by
    have hreg : s78.reg 10 = addr 4 := (by simp (config := {decide := true}) only [s78, putSelf, putOther, regPC] <;> rfl)
    rw [hreg];rfl
  apply F78.pre
  apply close ha H78 _ (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode266 _ _ H78.board)
  refine ⟨⟨resultVal.trans h0,?_⟩,?_,?_⟩
  · rw [resultVal];intro h;contradiction
  · exact fun q _ => congrFun mem q
  · exact fun _ q _ => congrFun mem q

private theorem failShort (ha : admitted e m a) (_he : Entry m a)
    (h0 : Status.BUFFER_TOO_SMALL = status a) :
    (W e m a) (.p16) (failShortPath .rv) := by
  intro u79 s79 H79 mem
  obtain ⟨u80,F80,H80⟩ := setReg2 (s := s79) H79 (by cases a.preset <;> decide) (by cases a.preset <;> decide) (cLi 10 1)
    (by cases a.preset <;> decide) (decode268 _ _ H79.board) (retireCLi _ s79 H79.agree H79.board 10 1) rfl 10 (addr (1)) (by decide)
    (rfl) (ev := quiet e (physical a.preset 268)) (Event.mk.injEq .. |>.mpr ⟨H79.pc,H79.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s79 2) 10 (addr (1))
  have resultVal : (s80.reg 10).toNat = 1 := by
    have hreg : s80.reg 10 = addr 1 := (by simp (config := {decide := true}) only [s80, putSelf, putOther, regPC] <;> rfl)
    rw [hreg];rfl
  apply F80.pre
  apply close ha H80 _ (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode270 _ _ H80.board)
  refine ⟨⟨resultVal.trans h0,?_⟩,?_,?_⟩
  · rw [resultVal];intro h;contradiction
  · exact fun q _ => congrFun mem q
  · exact fun _ q _ => congrFun mem q
structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q
  rollback : (final.cpu.reg 10).toNat ≠ 0 → ∀ q, Within a.store a.storeBytes q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have st : Steps a .rv (W e m a) :=
    ⟨shortStore ha he,
     hasRoom ha he,
     startSum ha he,
     scan ha he,
     scanned ha he,
     checkFuture ha he,
     checkExited ha he,
     checkSlashed ha he,
     checkActive ha he,
     tagFuture ha he,
     tagExited ha he,
     tagSlashed ha he,
     tagActive ha he,
     skip ha he,
     includeBalance ha he,
     overflow ha he,
     advanceSum ha he,
     useFloor ha he,
     useSum ha he,
     saveTotal ha he,
     emit ha he,
     emitted ha he,
     outside ha he,
     inside ha he,
     prepare ha he,
     saveRow ha he,
     copyCheckpoint ha he,
     succeed ha he,
     failOverflow ha he,
     failShort ha he⟩

  obtain ⟨final,walk,abi,sys,result,frame,rollback⟩ := scheduleRun st m0 s0 H0 mem
    (h.argRegs 0 (by simp [argsList])) (h.argRegs 1 (by simp [argsList]))
  exact ⟨⟨final,walk,⟨abi,sys⟩,result,frame,rollback⟩⟩

end Lantern.Proofs.RISCV64.StoreJustifiedCheckpointState
