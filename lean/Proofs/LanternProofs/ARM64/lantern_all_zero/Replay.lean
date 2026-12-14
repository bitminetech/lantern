import LanternProofs.ARM64.lantern_all_zero.Execution

namespace Lantern.Proofs.ARM64.lantern_all_zero

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxRecDepth 4096

def row (e : Env) (off : Nat) (ac : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.state.sp, ac, none⟩

private def startEvents (e : Env) (a : Args) : List Event :=
  [row e 0 [⟨false, addr a.length, 8⟩], row e 4]

private def oneEvents (e : Env) (p : Nat) : List Event :=
  [row e 8, row e 12 [⟨false, addr p, 1⟩], row e 16, row e 20, row e 24]

private def scanEvents (e : Env) (p : Nat) : Nat → List Event
  | 0 => []
  | k+1 => scanEvents e p k ++ oneEvents e (p+k)

private def flagEvents (e : Env) : List Event := [row e 8, row e 28, row e 32]
private def storeEvents (e : Env) (a : Args) : List Event :=
  [row e 36 [⟨true, addr a.out, 8⟩], row e 40, row e 44, row e 48]

def events (e : Env) (a : Args) (n : Nat) : List Event :=
  (startEvents e a ++ scanEvents e a.bytes n) ++ (flagEvents e ++ storeEvents e a)

private def Segment (e : Env) (s : State) (events : List Event) (t : State) : Prop :=
  ∀ f tail, DWalk e.prog e.mkEvent 0 t f tail →
    DWalk e.prog e.mkEvent 0 s f (events ++ tail)

private theorem Segment.nil (e : Env) (s : State) : Segment e s [] s := fun _ _ h => h

private theorem Segment.append {e : Env} {s t u : State} {xs ys : List Event}
    (a : Segment e s xs t) (b : Segment e t ys u) : Segment e s (xs ++ ys) u := by
  intro f tail h
  rw [List.append_assoc]
  exact a _ _ (b _ _ h)

private theorem stepAt (e : Env) (hm : Match e) {s u t : State} (index : Fin 13)
    (i : Instr) (hi : instructions[index.val]! = i)
    (loaded : e.prog.CodeLoaded s.mem) (pc : s.pc = e.base + addr (4 * index.val))
    (sp : s.sp = e.state.sp) (running : s.status = .Running)
    (nr : isReturn i = false) (nc : isCall i = false)
    (step : e.prog.evalInst i s = u)
    (acc : List DataAccess) (hac : dataAccesses i s = acc)
    (hc : (event i s).target = none)
    {tail : List Event} (h : Segment e u tail t) :
    Segment e s (row e (4*index.val) acc :: tail) t := by
  intro f evs walk
  have hf := fetch hm loaded pc
  rw [hi] at hf
  have hev : e.mkEvent i s = row e (4 * index.val) acc := by
    rw [hm.event]
    cases i <;> simp_all [event, row]
  have hw := dwalk_flat_step running hf nr nc (step.symm ▸ h f evs walk)
  rw [hev] at hw
  exact hw

private def Held (j : BitVec 5) : Prop :=
  j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 9#5 ∧ j ≠ 10#5

private instance (j : BitVec 5) : Decidable (Held j) := by unfold Held; infer_instance

private structure Carry (initial s : State) : Prop where
  sp : s.sp = initial.sp
  running : s.status = initial.status
  fp : floatingState s = floatingState initial
  regs : ∀ j, Held j → s.readReg64 (.gpr j) = initial.readReg64 (.gpr j)

private theorem Carry.trans {s t u : State} (a : Carry s t) (b : Carry t u) : Carry s u :=
  ⟨b.sp.trans a.sp, b.running.trans a.running, b.fp.trans a.fp,
    fun j h => (b.regs j h).trans (a.regs j h)⟩

private structure Scan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = e.base + addr 8
  memory : s.mem = e.state.mem
  carry : Carry e.state s
  ptr : s.readReg64 (r 0) = addr (a.bytes + k)
  remaining : s.readReg64 (r 1) = addr (count m a - k)
  acc : s.readReg64 (r 10) = (accumulated m a.bytes k).zeroExtend 64

private theorem read_setPC (s : State) (p : BitVec 64) (i : Reg) :
    (s.setPC p).readReg64 i = s.readReg64 i := rfl

private theorem read_advance (s : State) (i : Reg) :
    s.advancePC.readReg64 i = s.readReg64 i := rfl

private theorem read_setMem (s : State) (mem : Arm64.Memory) (i : Reg) :
    (s.setMem mem).readReg64 i = s.readReg64 i := rfl

private theorem read_setPState (s : State) (p : PState) (i : Reg) :
    (s.setPState p).readReg64 i = s.readReg64 i := rfl

private theorem read_put_same (s : State) (i : Nat) (h : BitVec.ofNat 5 i ≠ 31)
    (v : BitVec 64) : (put s i v).readReg64 (r i) = v :=
  writeReg64_readReg64_same _ _ h _

private theorem read_put_diff (s : State) (i j : Nat) (h : BitVec.ofNat 5 j ≠ BitVec.ofNat 5 i)
    (v : BitVec 64) : (put s i v).readReg64 (r j) = s.readReg64 (r j) :=
  writeReg64_readReg64_diff _ _ _ _ h

private theorem normalizeW32 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem byteOr (x y : BitVec 8) :
    x.zeroExtend 64 ||| y.zeroExtend 64 = (x ||| y).zeroExtend 64 := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_or]

private theorem decAddr {n k : Nat} (hk : k < n) : addr (n-k) - 1#64 = addr (n-(k+1)) := by
  have h : n - k = n - (k+1) + 1 := by omega
  rw [h]
  change BitVec.ofNat 64 (n - (k + 1) + 1) - 1 = _
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem offset_advance (s : State) (base : BitVec 64) (n : Nat)
    (h : s.pc = base + addr n) : s.advancePC.pc = base + addr (n+4) := by
  change s.pc + 4 = _
  rw [h, BitVec.add_assoc]
  change base + (BitVec.ofNat 64 n + 4) = base + BitVec.ofNat 64 (n+4)
  rw [BitVec.ofNat_add]
  rfl

private theorem initScan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m) :
    ∃ s, Segment e e.state (startEvents e a) s ∧ Scan e m a 0 s := by
  have pc : e.state.pc = e.base + addr 0 := by rw [ha.pc, hm.offset]
  have hp : e.state.readReg64 (r 0) = addr a.bytes := ha.argRegs 0 (by change 0 < 3; decide)
  have hl : e.state.readReg64 (r 1) = addr a.length := ha.argRegs 1 (by change 1 < 3; decide)
  have hc : e.state.mem.canRead (e.state.readReg64 (r 1)) 8 = true := by
    rw [hl]
    apply canRead8_of_canRead1
    intro i hi
    exact ha.readPerm _ (.inl (addr_within_sub (off := 0) he.lenFits (by decide) hi))
  have hn : e.state.mem.read64 (e.state.readReg64 (r 1)) = addr (count m a) := by
    rw [hl]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ ha.memory a.length]
    have hb := (e.state.mem.read64 (addr a.length)).isLt
    rw [read64_toNat_eq_u64At _ _ ha.memory a.length] at hb
    exact (Nat.mod_eq_of_lt hb).symm
  let s₁ := (put e.state 1 (addr (count m a))).advancePC
  let s₂ := (put s₁ 10 0).advancePC
  have h₁ : e.prog.evalInst iLoad e.state = s₁ := by rw [load _ _ hc, hn]
  have h₂ : e.prog.evalInst iInit s₁ = s₂ := moveZero _ _ _
  have p₁ : s₁.pc = e.base + addr 4 := offset_advance _ _ 0 pc
  have p₂ : s₂.pc = e.base + addr 8 := offset_advance _ _ 4 p₁
  have hacc : dataAccesses iLoad e.state = [⟨false, addr a.length, 8⟩] := by
    simp [dataAccesses, evalAddrMode, MemWidth.bytes, hl]
  refine ⟨s₂, ?_, ⟨p₂, rfl, ⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_⟩⟩
  · have f₂ := stepAt e hm (s := s₁) (u := s₂) ⟨1, by decide⟩ iInit rfl
      ha.loaded p₁ rfl ha.running rfl rfl h₂ [] rfl rfl (Segment.nil e s₂)
    exact stepAt e hm (s := e.state) (u := s₁) ⟨0, by decide⟩ iLoad rfl
      ha.loaded pc rfl ha.running rfl rfl h₁ _ hacc rfl f₂
  · intro j hj
    simp only [s₂, s₁, read_advance, put, argReg,
      writeReg64_readReg64_diff _ _ _ _ hj.2.2.2, writeReg64_readReg64_diff _ _ _ _ hj.2.1]
  · simpa (disch := decide) only [s₂, s₁, read_advance, read_put_diff, Nat.add_zero] using hp
  · simp (disch := decide) only [s₂, s₁, read_advance, read_put_diff, read_put_same, Nat.sub_zero]
  · simp (disch := decide) [s₂, read_advance, read_put_same, accumulated]

private theorem scanOne (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {k : Nat} (hk : k < count m a) {s : State} (h : Scan e m a k s) :
    ∃ t, Segment e s (oneEvents e (a.bytes + k)) t ∧ Scan e m a (k+1) t := by
  have hr := h.carry.running.trans ha.running
  have hload : e.prog.CodeLoaded s.mem := h.memory ▸ ha.loaded
  have hlt : count m a - k < 2 ^ 64 := by
    have hc := (e.state.mem.read64 (addr a.length)).isLt
    rw [read64_toNat_eq_u64At _ _ ha.memory a.length] at hc
    change count m a < _ at hc
    omega
  have hne : s.readReg64 (r 1) ≠ 0#64 := by
    rw [h.remaining]
    intro hz
    have hz' := congrArg BitVec.toNat hz
    simp [Nat.mod_eq_of_lt hlt] at hz'
    omega
  let s₁ := s.advancePC
  have p₁ : s₁.pc = e.base + addr 12 := offset_advance _ _ 8 h.pc
  have h₁ : e.prog.evalInst iTest s = s₁ := by rw [test, ite_eq_right hne]; rfl
  have hc : s₁.mem.canRead (s₁.readReg64 (r 0)) 1 = true := by
    change s.mem.canRead (s.readReg64 (r 0)) 1 = true
    rw [h.memory, h.ptr]
    exact ha.readPerm _ (.inr (by
      unfold Within
      have hf := he.bytesFits
      unfold Fits at hf
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.bytes+k < 2^64)]
      omega))
  let b := m (addr (a.bytes+k))
  let s₂ := (put (put s₁ 0 (addr (a.bytes+k+1))) 9 (b.zeroExtend 64)).advancePC
  have h₂ : e.prog.evalInst iByte s₁ = s₂ := by
    rw [loadByte _ _ hc]
    change ((put s₁ 0 (s.readReg64 (r 0) + 1)).writeReg .W32 (r 9)
      ((s.mem.read8 (s.readReg64 (r 0))).zeroExtend 64)).advancePC = _
    rw [h.ptr, h.memory, ha.memory]
    simp only [s₂, b, State.writeReg, normalizeW32, put, Nat.add_assoc, BitVec.ofNat_add,
      BitVec.add_assoc]
    rfl
  have p₂ : s₂.pc = e.base + addr 16 := offset_advance _ _ 12 p₁
  let v := (accumulated m a.bytes (k+1)).zeroExtend 64
  let s₃ := (put s₂ 10 v).advancePC
  have h₃ : e.prog.evalInst iOr s₂ = s₃ := by
    rw [accOr]
    have hleft : s₂.readReg64 (r 10) = (accumulated m a.bytes k).zeroExtend 64 := by
      simpa (disch := decide) only [s₂, s₁, read_advance, read_put_diff] using h.acc
    have hright : s₂.readReg64 (r 9) = b.zeroExtend 64 := by
      simp (disch := decide) only [s₂, read_advance, read_put_same]
    rw [hleft, hright, byteOr]
    rfl
  have p₃ : s₃.pc = e.base + addr 20 := offset_advance _ _ 16 p₂
  let s₄ := (put s₃ 1 (addr (count m a - (k+1)))).advancePC
  have hremaining : s₃.readReg64 (r 1) = addr (count m a - k) := by
    simpa (disch := decide) only [s₃, s₂, s₁, read_advance, read_put_diff] using h.remaining
  have h₄ : e.prog.evalInst iDec s₃ = s₄ := by rw [dec, hremaining, decAddr hk]
  have p₄ : s₄.pc = e.base + addr 24 := offset_advance _ _ 20 p₃
  let t := s₄.setPC (e.base + addr 8)
  have h₅ : e.prog.evalInst iBack s₄ = t := by rw [back, p₄, BitVec.add_assoc]; rfl
  have hacc : dataAccesses iByte s₁ = [⟨false, addr (a.bytes+k), 1⟩] := by
    simp only [dataAccesses, evalAddrMode, MemWidth.bytes, s₁, read_advance, h.ptr]
  refine ⟨t, ?_, ⟨rfl, h.memory, ?_, ?_, ?_, ?_⟩⟩
  · have f₅ := stepAt e hm (s := s₄) (u := t) ⟨6, by decide⟩ iBack rfl
      hload p₄ h.carry.sp hr rfl rfl h₅ [] rfl rfl (Segment.nil e t)
    have f₄ := stepAt e hm (s := s₃) (u := s₄) ⟨5, by decide⟩ iDec rfl
      hload p₃ h.carry.sp hr rfl rfl h₄ [] rfl rfl f₅
    have f₃ := stepAt e hm (s := s₂) (u := s₃) ⟨4, by decide⟩ iOr rfl
      hload p₂ h.carry.sp hr rfl rfl h₃ [] rfl rfl f₄
    have f₂ := stepAt e hm (s := s₁) (u := s₂) ⟨3, by decide⟩ iByte rfl
      hload p₁ h.carry.sp hr rfl rfl h₂ _ hacc rfl f₃
    exact stepAt e hm (s := s) (u := s₁) ⟨2, by decide⟩ iTest rfl
      hload h.pc h.carry.sp hr rfl rfl h₁ [] rfl rfl f₂
  · apply h.carry.trans
    refine ⟨rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [t, s₄, s₃, s₂, s₁, read_setPC, read_advance, put, argReg,
      writeReg64_readReg64_diff _ _ _ _ hj.1,
      writeReg64_readReg64_diff _ _ _ _ hj.2.1,
      writeReg64_readReg64_diff _ _ _ _ hj.2.2.1,
      writeReg64_readReg64_diff _ _ _ _ hj.2.2.2]
  · simp (disch := decide) only [t, s₄, s₃, s₂, read_setPC, read_advance, read_put_diff,
      read_put_same, Nat.add_assoc]
  · simp (disch := decide) only [t, s₄, read_setPC, read_advance, read_put_same]
  · simp (disch := decide) only [t, s₄, s₃, read_setPC, read_advance, read_put_diff,
      read_put_same, v]

private theorem scanPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (s : State) (hs : Scan e m a 0 s) (k : Nat) (hk : k ≤ count m a) :
    ∃ t, Segment e s (scanEvents e a.bytes k) t ∧ Scan e m a k t := by
  induction k with
  | zero => exact ⟨s, Segment.nil e s, hs⟩
  | succ k ih =>
    obtain ⟨u, fu, hu⟩ := ih (by omega)
    obtain ⟨t, ft, ht⟩ := scanOne e m a he hm ha (by omega) hu
    exact ⟨t, fu.append ft, ht⟩


private theorem codeLoadedAfterWrite (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (v : BitVec 64) : e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) v) := by
  have hLoad := ha.loaded
  rw [hm.program] at hLoad ⊢
  unfold Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hb : (program e).base = e.base := rfl
  have hlen : (program e).code.length = 52 := by
    rw [program, ofWords_code_length, Array.length_toList, wordsSize]
  have hc := hLoad.2.2 i hi
  have hw : ¬Within a.out 8 (e.base + addr i) := by
    intro hw
    apply ha.dataApart _ hw
    change Within e.base.toNat e.textBytes (e.base + addr i)
    rw [hlen] at hi
    rw [hm.size]
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have hf := ha.placed
    rw [hm.size] at hf
    rw [Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2^64)]
    omega
  rw [hb] at hc ⊢
  exact ⟨by rw [read8_write64_outside _ _ he.outFits _ _ hw]; exact hc.1,
    by rw [perm_write64]; exact hc.2.1, isLazyFree_write64_false _ _ _ _ hc.2.2⟩

private theorem finishFlag (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hm : Match e) (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {s : State} (h : Scan e m a (count m a) s) :
    ∃ t, Segment e s (flagEvents e) t ∧ t.pc = e.base + addr 36 ∧
      t.mem = e.state.mem ∧ Carry e.state t ∧ t.readReg64 (r 10) = addr (flag m a) := by
  have hr := h.carry.running.trans ha.running
  have hload : e.prog.CodeLoaded s.mem := h.memory ▸ ha.loaded
  let s₁ := s.setPC (e.base + addr 28)
  have h₁ : e.prog.evalInst iTest s = s₁ := by
    rw [test, h.remaining, Nat.sub_self, h.pc]
    simp [s₁, BitVec.add_assoc] <;> rfl
  have p₁ : s₁.pc = e.base + addr 28 := rfl
  let v := s.readReg64 (r 10)
  let s₂ := (s₁.setPState (AddWithCarry64 v (~~~0#64) true).2).advancePC
  have p₂ : s₂.pc = e.base + addr 32 := offset_advance _ _ 28 p₁
  have h₂ : e.prog.evalInst iCmp s₁ = s₂ := compare _ _
  have hRef : v = 0 ↔ allZeroBytes m a = true := by
    change s.readReg64 (r 10) = 0 ↔ _
    rw [h.acc, ← accumulated_ref]
    rw [← BitVec.toNat_inj, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    rw [← BitVec.toNat_inj]
    rfl
  have hz : s₂.pstate.z = allZeroBytes m a := by
    change (AddWithCarry64 v (~~~0#64) true).2.z = _
    rw [compareZero]
    exact Bool.eq_iff_iff.mpr (by simpa using hRef)
  let t := (put s₂ 10 (addr (flag m a))).advancePC
  have h₃ : e.prog.evalInst iFlag s₂ = t := by
    rw [setFlag, hz]
    cases hf : allZeroBytes m a <;> simp [t, flag, hf] <;> rfl
  have pt : t.pc = e.base + addr 36 := offset_advance _ _ 32 p₂
  refine ⟨t, ?_, pt, h.memory, ?_, ?_⟩
  · have f₃ := stepAt e hm (s := s₂) (u := t) ⟨8, by decide⟩ iFlag rfl
      hload p₂ h.carry.sp hr rfl rfl h₃ [] rfl rfl (Segment.nil e t)
    have f₂ := stepAt e hm (s := s₁) (u := s₂) ⟨7, by decide⟩ iCmp rfl
      hload p₁ h.carry.sp hr rfl rfl h₂ [] rfl rfl f₃
    exact stepAt e hm (s := s) (u := s₁) ⟨2, by decide⟩ iTest rfl
      hload h.pc h.carry.sp hr rfl rfl h₁ [] rfl rfl f₂
  · apply h.carry.trans
    refine ⟨rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [t, s₂, s₁, read_advance, read_setPState, read_setPC, put, argReg,
      writeReg64_readReg64_diff _ _ _ _ hj.2.2.2]
  · exact read_put_same _ _ (by decide) _

private theorem finishStore (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (s : State) (pc : s.pc = e.base + addr 36) (hmem : s.mem = e.state.mem)
    (hs : Carry e.state s) (hf : s.readReg64 (r 10) = addr (flag m a)) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (storeEvents e a) ∧
      machine.returned e f ∧ f.readReg64 (r 0) = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (addr (flag m a)) := by
  have hr := hs.running.trans ha.running
  have hload : e.prog.CodeLoaded s.mem := hmem ▸ ha.loaded
  have haOut : e.state.readReg64 (r 2) = addr a.out := ha.argRegs 2 (by change 2 < 3; decide)
  have hOut : s.readReg64 (r 2) = addr a.out := (hs.regs 2 (by decide)).trans haOut
  have hCan : s.mem.canWrite (s.readReg64 (r 2)) 8 = true := by
    rw [hmem, hOut]
    apply canWrite8_of_canWrite1
    intro j hj
    exact (ha.writePerm _ (addr_within_sub (off := 0) he.outFits (by decide) hj)).2
  let out := e.state.mem.write64 (addr a.out) (addr (flag m a))
  let s₁ := (s.setMem out).advancePC
  let s₂ := (put s₁ 9 0).advancePC
  let s₃ := (put s₂ 0 0).advancePC
  have h₁ : e.prog.evalInst iStore s = s₁ := by rw [store _ _ hCan, hOut, hf, hmem]
  have h₂ : e.prog.evalInst iClear s₁ = s₂ := moveZero _ _ _
  have h₃ : e.prog.evalInst iOK s₂ = s₃ := moveZero _ _ _
  have p₁ : s₁.pc = e.base + addr 40 := offset_advance _ _ 36 pc
  have p₂ : s₂.pc = e.base + addr 44 := offset_advance _ _ 40 p₁
  have p₃ : s₃.pc = e.base + addr 48 := offset_advance _ _ 44 p₂
  have hload' : e.prog.CodeLoaded out := codeLoadedAfterWrite e m a he hm ha _
  let f := s₃.setPC (s₃.readReg64 (r 30))
  have h₄ : e.prog.evalInst iRet s₃ = f := ret _ _
  have f₄ : DWalk e.prog e.mkEvent 0 s₃ f [row e 48] := by
    have hfetch := fetch hm (s := s₃) (i := ⟨12, by decide⟩) hload' p₃
    change e.prog.fetchMem s₃.mem s₃.pc = some iRet at hfetch
    have hlast := DWalk.last (mkEv := e.mkEvent) (show s₃.status = .Running from hr)
      hfetch (by decide) (show (e.prog.evalInst iRet s₃).status = .Running from h₄.symm ▸ hr)
    have hev : e.mkEvent iRet s₃ = row e 48 := by
      rw [hm.event]
      exact congrArg (fun z => ⟨z, s₃.sp, [], none⟩ : BitVec 64 → Event) p₃ |>.trans
        (congrArg (fun z => ⟨e.base + addr 48, z, [], none⟩ : BitVec 64 → Event) hs.sp)
    rw [h₄, hev] at hlast
    exact hlast
  have hacc : dataAccesses iStore s = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccesses, evalAddrMode, MemWidth.bytes, hOut]
  refine ⟨f, ?_, ?_, read_put_same _ _ (by decide) _, rfl⟩
  · have f₃ := stepAt e hm (s := s₂) (u := s₃) ⟨11, by decide⟩ iOK rfl
      hload' p₂ hs.sp hr rfl rfl h₃ [] rfl rfl (Segment.nil e s₃)
    have f₂ := stepAt e hm (s := s₁) (u := s₂) ⟨10, by decide⟩ iClear rfl
      hload' p₁ hs.sp hr rfl rfl h₂ [] rfl rfl f₃
    have f₁ := stepAt e hm (s := s) (u := s₁) ⟨9, by decide⟩ iStore rfl
      hload pc hs.sp hr rfl rfl h₁ _ hacc rfl f₂
    exact f₁ f [row e 48] f₄
  · have hcf : Carry e.state f := by
      apply hs.trans
      refine ⟨rfl, rfl, rfl, fun j hj => ?_⟩
      simp only [f, s₃, s₂, s₁, read_advance, read_setMem, read_setPC, put, argReg,
        writeReg64_readReg64_diff _ _ _ _ hj.1,
        writeReg64_readReg64_diff _ _ _ _ hj.2.2.1]
    change Returned e f ∧ floatingState f = floatingState e.state ∧ f.readReg64 (r 9) = 0
    have hclear : f.readReg64 (r 9) = 0 := by
      rw [show f.readReg64 (r 9) = s₃.readReg64 (r 9) from rfl,
        show s₃.readReg64 (r 9) = s₂.readReg64 (r 9) from read_put_diff s₂ 0 9 (by decide) 0]
      exact read_put_same _ _ (by decide) _
    refine ⟨⟨hcf.regs 30 (by decide), hcf.sp, ?_, hcf.regs 18 (by decide)⟩, hcf.fp, hclear⟩
    intro k hk hle
    apply hcf.regs
    unfold Held
    have hn (j : Nat) (hj : j < 19) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
      intro hz
      have hnat := congrArg BitVec.toNat hz
      simp [Nat.mod_eq_of_lt (by omega : k < 2^5), Nat.mod_eq_of_lt (by omega : j < 2^5)] at hnat
      omega
    exact ⟨hn 0 (by decide), hn 1 (by decide), hn 9 (by decide), hn 10 (by decide)⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : State) : Prop where
  walked : DWalk e.prog e.mkEvent 0 e.state f (events e a (count m a))
  returned : machine.returned e f
  status : f.readReg64 (r 0) = 0
  memory : f.mem = e.state.mem.write64 (addr a.out) (addr (flag m a))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) (ha : Admit e m a) :
    ∃ f, Replay e m a f := by
  obtain ⟨s, hs, si⟩ := initScan e m a he ha.1 ha.2
  obtain ⟨t, ht, ti⟩ := scanPrefix e m a he ha.1 ha.2 s si _ (Nat.le_refl _)
  obtain ⟨u, hu, up, um, uc, uf⟩ := finishFlag e m a ha.1 ha.2 ti
  obtain ⟨f, hf, abi, stat, mem⟩ := finishStore e m a he ha.1 ha.2 u up um uc uf
  exact ⟨f, (hs.append ht) f _ (hu f _ hf), abi, stat, mem⟩

theorem eventsCongr {e₁ e₂ : Env} (hb : e₁.base = e₂.base)
    (hs : e₁.state.sp = e₂.state.sp) (a : Args) (n : Nat) :
    events e₁ a n = events e₂ a n := by
  have hrow : ∀ i ac, row e₁ i ac = row e₂ i ac := by
    intro i ac
    simp [row, hb, hs]
  have hscan : scanEvents e₁ a.bytes n = scanEvents e₂ a.bytes n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, ih, hrow]
  simp [events, startEvents, flagEvents, storeEvents, hscan, hrow]

theorem eventsLength (e : Env) (a : Args) (n : Nat) : (events e a n).length = 5*n+9 := by
  have hscan : (scanEvents e a.bytes n).length = 5*n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, ih, Nat.mul_succ]
  simp [events, hscan, startEvents, flagEvents, storeEvents]

theorem eventInvariants (e : Env) (a : Args) (n : Nat) (ev : Event) (h : ev ∈ events e a n) :
    ev.low = e.state.sp ∧ ev.target = none := by
  have hscan (ev : Event) (he : ev ∈ scanEvents e a.bytes n) :
      ev.low = e.state.sp ∧ ev.target = none := by
    clear h
    induction n with
    | zero => cases he
    | succ k ih =>
      rcases List.mem_append.mp he with he | he
      · exact ih he
      · simp [oneEvents] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp [startEvents] at h
      rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact hscan ev h
  · rcases List.mem_append.mp h with h | h
    · simp [flagEvents] at h
      rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp [storeEvents] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem eventsAccess (e : Env) (a : Args) (n : Nat) :
    (events e a n).flatMap Event.accesses =
      ([⟨false, addr a.length, 8⟩] ++ (List.range n).map (fun k => ⟨false, addr (a.bytes+k), 1⟩))
      ++ [⟨true, addr a.out, 8⟩] := by
  have hscan : (scanEvents e a.bytes n).flatMap Event.accesses =
      (List.range n).map (fun k => ⟨false, addr (a.bytes+k), 1⟩) := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, row, ih, List.range_succ]
  simp [events, List.flatMap_append, hscan, startEvents, flagEvents, storeEvents, row]

end Lantern.Proofs.ARM64.lantern_all_zero
