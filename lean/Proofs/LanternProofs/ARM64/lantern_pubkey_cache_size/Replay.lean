import LanternProofs.ARM64.lantern_pubkey_cache_size.Arithmetic

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false

def fits (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  u64At m a.validators ≤ maxValidators a.preset

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (fits m a) :=
  inferInstanceAs (Decidable (_ ≤ _))

def evAt (e : Env) (i : Nat) (sp : Addr) (acc : List DataAccess := []) : Event :=
  ⟨e.base + addr (4 * i), sp, acc, none⟩

def prefixEvents (e : Env) (a : Args) : List Event :=
  let sp := spFrame e.state
  [evAt e 0 e.state.sp [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩],
    evAt e 1 sp, evAt e 2 sp [⟨false, addr a.validators, 8⟩],
    evAt e 3 sp, evAt e 4 sp, evAt e 5 sp, evAt e 6 sp, evAt e 7 sp]

def suffixEvents (e : Env) (a : Args) (fit : Bool) : List Event :=
  let sp := spFrame e.state
  let restore := [⟨false, sp, 8⟩, ⟨false, sp + 8#64, 8⟩]
  [evAt e 8 sp] ++ if fit then
    [evAt e 9 sp, evAt e 10 sp, evAt e 11 sp, evAt e 12 sp, evAt e 13 sp,
      evAt e 14 sp, evAt e 15 sp [⟨true, addr a.size, 8⟩], evAt e 16 sp,
      evAt e 17 sp restore, evAt e 18 e.state.sp]
  else [evAt e 19 sp, evAt e 20 sp restore, evAt e 21 e.state.sp]

theorem stepAt {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s t final : State}
    {es : List Event} {ev : Event} (i : Fin 22) (hpc : s.pc = e.base + addr (4 * i.val))
    (hload : e.prog.CodeLoaded s.mem) (hlive : s.status = .Running)
    (hnr : isReturn ((instrs p)[i.val]!) = false) (hnc : isCall ((instrs p)[i.val]!) = false)
    (ht : run ((instrs p)[i.val]!) s = t)
    (hev : event ((instrs p)[i.val]!) s = ev)
    (hrest : DWalk e.prog e.mkEvent 0 t final es) :
    DWalk e.prog e.mkEvent 0 s final (ev :: es) := by
  rw [← hev]
  exact stepHere hm i hpc hload hlive hnr hnc ht hrest

theorem addPC {a b : Addr} {i : Nat} (h : a = b + addr (4 * i)) :
    a + 4#64 = b + addr (4 * (i + 1)) := by
  rw [h, BitVec.add_assoc, ← show addr 4 = 4#64 from rfl, ← BitVec.ofNat_add]
  congr 2

private theorem addrInWord {b : Addr} {j : Nat} (hf : Fits b.toNat 8) (hj : j < 8) :
    Within b.toNat 8 (b + addr j) := by
  have h := wordAddr hf hj
  rwa [show addr b.toNat = b by simp [addr]] at h

private theorem alignedSP (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change (s.sp.toNat &&& 15) = 0
  rwa [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem eventPlain (e : Env) (i : Nat) (s : State) (inst : Instr) (sp : Addr)
    (pc : s.pc = e.base + addr (4 * i)) (hsp : s.sp = sp)
    (ha : dataAccesses inst s = []) (hn : (event inst s).target = none) :
    event inst s = evAt e i sp := by
  cases he : event inst s with
  | mk pc' low' accesses' target' =>
    have hpc : pc' = e.base + addr (4 * i) := (congrArg Event.pc he).symm.trans pc
    have hl : low' = sp := (congrArg Event.low he).symm.trans hsp
    have haz : accesses' = [] := (congrArg Event.accesses he).symm.trans ha
    have ht : target' = none := (congrArg Event.target he).symm.trans hn
    rw [hpc, hl, haz, ht]
    rfl

private theorem regIndexNe {k g : Nat} (hk : k < 31) (hg : g < 31) (h : k ≠ g) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 g := by
  intro eq
  have ht := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  exact h ht

private theorem putPreserves (s : State) (k g : Nat) (v : Addr) (hk : k < 31) (hg : g < 31) (h : k ≠ g) :
    (put s g v).readReg64 (r k) = s.readReg64 (r k) := by
  change (s.writeReg64 (.gpr (BitVec.ofNat 5 g)) v).readReg64 (.gpr (BitVec.ofNat 5 k)) =
    s.readReg64 (.gpr (BitVec.ofNat 5 k))
  exact writeReg64_readReg64_diff _ _ _ _ (regIndexNe hk hg h)

private theorem putSame (s : State) (k : Nat) (v : Addr)
    (h : BitVec.ofNat 5 k ≠ 31#5) : (put s k v).readReg64 (r k) = v :=
  writeReg64_readReg64_same _ _ h _

structure Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  state : State
  path : ∀ {last es}, DWalk e.prog e.mkEvent 0 state last es →
    DWalk e.prog e.mkEvent 0 e.state last (prefixEvents e a ++ es)
  running : state.status = .Running
  pc : state.pc = e.base + addr (4 * 8)
  sp : state.sp = spFrame e.state
  mem : state.mem = frameMem e.state
  loaded : e.prog.CodeLoaded state.mem
  input : state.readReg64 (r 9) = addr (u64At m a.validators)
  output : state.readReg64 (r 1) = addr a.size
  compare : ConditionHolds .HI state.pstate = decide (¬fits m a)
  floating : floatingState state = floatingState e.state
  saved : ∀ k, (19 ≤ k ∧ k < 29 ∨ k = 18) → state.readReg64 (r k) = e.state.readReg64 (r k)

theorem replayPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Prefix e m a) := by
  obtain ⟨hm, hv⟩ := ha
  let b := e.state
  let sp := spFrame b
  let frame := frameMem b
  let n := u64At m a.validators
  have harg0 : b.readReg64 (r 0) = addr a.validators := hv.argRegs 0 (by change 0 < 2; decide)
  have harg1 : b.readReg64 (r 1) = addr a.size := hv.argRegs 1 (by change 1 < 2; decide)
  have hinputLT : a.validators < 2 ^ 64 := by have := he.2.1; unfold Fits at this; omega
  have hsp : b.spAligned = true := alignedSP b hv.spAligned
  obtain ⟨hf0, hf1, hs0, hs1⟩ := frameSlots hv.stackBytes hv.stackRoom
  have hperm : ∀ q, stack e q → b.mem.canWrite q 1 = true := fun q hq => (hv.stackPerm q hq).2
  have hw₀ : b.mem.canWrite sp 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => hperm _ (hs0 _ (addrInWord hf0 hj))
  have hw₁ : b.mem.canWrite (sp + 8#64) 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => hperm _ (hs1 _ (addrInWord hf1 hj))
  have hmFrame := frameWrite hv.stackBytes hv.stackRoom
  have hloaded := hmFrame.load hm hv.placed (fun q hq => (hv.stackApart q hq).1) hv.loaded
  have hcan : frame.canRead (addr a.validators) 8 = true := by
    apply canRead_of_perm_mono hmFrame.perm hmFrame.lazy
    exact canRead8_of_canRead1 _ _ fun j hj => hv.readPerm _ (wordAddr he.2.1 hj)
  have hfit' : Fits (addr a.validators).toNat 8 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinputLT]; exact he.2.1
  have hcount : frame.read64 (addr a.validators) = addr n := by
    rw [hmFrame.read64 hfit' (fun q hq hs => (hv.stackApart q hs).2.1 (by
      change Within a.validators 8 q
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinputLT] using hq))]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hv.memory, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]
  let l0 : Addr := (limitLow a.preset).zeroExtend 64
  let l1 := movPatch l0 0xca17 16
  let l2 := movPatch l1 0x286b 32
  let limit := addr (maxValidators a.preset)
  have pc0 : b.pc = e.base + addr (4 * 0) := by rw [hv.pc, hm.entryOffset]
  obtain ⟨s1, e1⟩ : ∃ t : State, t = ((b.setMem frame).writeReg64 .sp sp).advancePC := ⟨_, rfl⟩
  have h01 : run (saveFrame) b = s1 := by rw [e1]; exact (execSave b hsp hw₀ hw₁)
  have pc1 : s1.pc = e.base + addr (4 * 1) := by rw [e1]; exact addPC pc0
  have sp1 : s1.sp = sp := by rw [e1] <;> rfl
  have m1 : s1.mem = frame := by rw [e1] <;> rfl
  have a1 : s1.status = .Running := by rw [e1]; exact hv.running
  have src1 : s1.readReg64 (r 0) = addr a.validators := by rw [e1]; exact harg0
  have out1 : s1.readReg64 (r 1) = addr a.size := by rw [e1]; exact harg1
  obtain ⟨s2, e2⟩ : ∃ t : State, t = put s1 29 sp := ⟨_, rfl⟩
  have h12 : run (setFrame) s1 = s2 := by rw [e2, execSetFrame, sp1]
  have pc2 : s2.pc = e.base + addr (4 * 2) := by rw [e2]; exact addPC pc1
  have sp2 : s2.sp = sp := by rw [e2]; exact sp1
  have m2 : s2.mem = frame := by rw [e2]; exact m1
  have a2 : s2.status = .Running := by rw [e2]; exact a1
  have src2 : s2.readReg64 (r 0) = addr a.validators := by rw [e2]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans src1
  have out2 : s2.readReg64 (r 1) = addr a.size := by rw [e2]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out1
  obtain ⟨s3, e3⟩ : ∃ t : State, t = put s2 9 (addr n) := ⟨_, rfl⟩
  have h23 : run (loadCount) s2 = s3 := by rw [e3]; exact (by
    rw [execCount s2 (by rw [m2, src2]; exact hcan), m2, src2, hcount])
  have pc3 : s3.pc = e.base + addr (4 * 3) := by rw [e3]; exact addPC pc2
  have sp3 : s3.sp = sp := by rw [e3]; exact sp2
  have m3 : s3.mem = frame := by rw [e3]; exact m2
  have a3 : s3.status = .Running := by rw [e3]; exact a2
  have out3 : s3.readReg64 (r 1) = addr a.size := by rw [e3]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out2
  have count3 : s3.readReg64 (r 9) = addr n := by rw [e3]; exact putSame _ 9 _ (by decide)
  obtain ⟨s4, e4⟩ : ∃ t : State, t = put s3 10 l0 := ⟨_, rfl⟩
  have h34 : run (movZ 10 (limitLow a.preset)) s3 = s4 := by rw [e4]; exact (execMovZ ..)
  have pc4 : s4.pc = e.base + addr (4 * 4) := by rw [e4]; exact addPC pc3
  have sp4 : s4.sp = sp := by rw [e4]; exact sp3
  have m4 : s4.mem = frame := by rw [e4]; exact m3
  have a4 : s4.status = .Running := by rw [e4]; exact a3
  have out4 : s4.readReg64 (r 1) = addr a.size := by rw [e4]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out3
  have val4 : s4.readReg64 (r 10) = l0 := by rw [e4]; exact putSame _ 10 _ (by decide)
  have count4 : s4.readReg64 (r 9) = addr n := by rw [e4]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans count3
  obtain ⟨s5, e5⟩ : ∃ t : State, t = put s4 10 l1 := ⟨_, rfl⟩
  have h45 : run (movK 10 0xca17 16) s4 = s5 := by rw [e5]; exact (by rw [execMovK, val4])
  have pc5 : s5.pc = e.base + addr (4 * 5) := by rw [e5]; exact addPC pc4
  have sp5 : s5.sp = sp := by rw [e5]; exact sp4
  have m5 : s5.mem = frame := by rw [e5]; exact m4
  have a5 : s5.status = .Running := by rw [e5]; exact a4
  have out5 : s5.readReg64 (r 1) = addr a.size := by rw [e5]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out4
  have val5 : s5.readReg64 (r 10) = l1 := by rw [e5]; exact putSame _ 10 _ (by decide)
  have count5 : s5.readReg64 (r 9) = addr n := by rw [e5]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans count4
  obtain ⟨s6, e6⟩ : ∃ t : State, t = put s5 10 l2 := ⟨_, rfl⟩
  have h56 : run (movK 10 0x286b 32) s5 = s6 := by rw [e6]; exact (by rw [execMovK, val5])
  have pc6 : s6.pc = e.base + addr (4 * 6) := by rw [e6]; exact addPC pc5
  have sp6 : s6.sp = sp := by rw [e6]; exact sp5
  have m6 : s6.mem = frame := by rw [e6]; exact m5
  have a6 : s6.status = .Running := by rw [e6]; exact a5
  have out6 : s6.readReg64 (r 1) = addr a.size := by rw [e6]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out5
  have val6 : s6.readReg64 (r 10) = l2 := by rw [e6]; exact putSame _ 10 _ (by decide)
  have count6 : s6.readReg64 (r 9) = addr n := by rw [e6]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans count5
  obtain ⟨s7, e7⟩ : ∃ t : State, t = put s6 10 limit := ⟨_, rfl⟩
  have h67 : run (movK 10 0x01af 48) s6 = s7 := by rw [e7]; exact (by rw [execMovK, val6]; exact congrArg (put s6 10) (limitValue a.preset))
  have pc7 : s7.pc = e.base + addr (4 * 7) := by rw [e7]; exact addPC pc6
  have sp7 : s7.sp = sp := by rw [e7]; exact sp6
  have m7 : s7.mem = frame := by rw [e7]; exact m6
  have a7 : s7.status = .Running := by rw [e7]; exact a6
  have out7 : s7.readReg64 (r 1) = addr a.size := by rw [e7]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans out6
  have val7 : s7.readReg64 (r 10) = limit := by rw [e7]; exact putSame _ 10 _ (by decide)
  have count7 : s7.readReg64 (r 9) = addr n := by rw [e7]; exact (putPreserves _ _ _ _ (by decide) (by decide) (by decide)).trans count6
  obtain ⟨s8, e8⟩ : ∃ t : State, t = (s7.setPState (AddWithCarry64 (addr n) (~~~limit) true).2).advancePC := ⟨_, rfl⟩
  have h78 : run (compare) s7 = s8 := by rw [e8]; exact (by rw [execCompare, count7, val7])
  have pc8 : s8.pc = e.base + addr (4 * 8) := by rw [e8]; exact addPC pc7
  have sp8 : s8.sp = sp := by rw [e8]; exact sp7
  have m8 : s8.mem = frame := by rw [e8]; exact m7
  have a8 : s8.status = .Running := by rw [e8]; exact a7
  have out8 : s8.readReg64 (r 1) = addr a.size := by rw [e8]; exact out7
  have hcond : ConditionHolds .HI s8.pstate = decide (¬fits m a) := by
    rw [e8]
    change ConditionHolds .HI (AddWithCarry64 (addr n) (~~~limit) true).2 = _
    rw [greater, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases a.preset <;> decide : maxValidators a.preset < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]
    exact decide_eq_decide.mpr ⟨Nat.not_le.mpr, Nat.lt_of_not_ge⟩
  have loaded (s : State) (hs : s.mem = frame) : e.prog.CodeLoaded s.mem := hs.symm ▸ hloaded
  have count8 : s8.readReg64 (r 9) = addr n := by rw [e8]; exact count7
  have floating : floatingState s8 = floatingState e.state := by
    calc
      _ = floatingState s7 := by rw [e8] <;> rfl
      _ = floatingState s6 := by rw [e7] <;> rfl
      _ = floatingState s5 := by rw [e6] <;> rfl
      _ = floatingState s4 := by rw [e5] <;> rfl
      _ = floatingState s3 := by rw [e4] <;> rfl
      _ = floatingState s2 := by rw [e3] <;> rfl
      _ = floatingState s1 := by rw [e2] <;> rfl
      _ = floatingState b := by rw [e1] <;> rfl
  refine ⟨⟨s8, ?_, a8, pc8, sp8, m8, loaded s8 m8, count8, out8, hcond, floating, ?_⟩⟩
  · intro last es walk
    have hsaveEvent : event saveFrame b = evAt e 0 b.sp [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩] := by
      have hf : (evalAddrMode b (.PreIndex .sp 0xffffffffffffffe0)).1 = sp := by
        change b.sp + 0xffffffffffffffe0#64 = b.sp - 32
        bv_omega
      change (⟨b.pc, b.sp, [⟨true, (evalAddrMode b (.PreIndex .sp 0xffffffffffffffe0)).1, 8⟩,
        ⟨true, (evalAddrMode b (.PreIndex .sp 0xffffffffffffffe0)).1 + 8#64, 8⟩], none⟩ : Event) = _
      unfold evAt
      rw [pc0, hf]
    have hloadEvent : event loadCount s2 = evAt e 2 sp [⟨false, addr a.validators, 8⟩] := by
      have hf : (evalAddrMode s2 (.Offset (r 0) 0)).1 = addr a.validators := by
        change s2.readReg64 (r 0) + 0#64 = _
        rw [BitVec.add_zero, src2]
      change (⟨s2.pc, s2.sp, [⟨false, (evalAddrMode s2 (.Offset (r 0) 0)).1, 8⟩], none⟩ : Event) = _
      unfold evAt
      rw [pc2, sp2, hf]
    simp only [prefixEvents, List.cons_append, List.nil_append]
    refine stepAt hm (s := b) (t := s1) ⟨0, by decide⟩ pc0 hv.loaded hv.running rfl rfl h01 hsaveEvent ?_
    refine stepAt hm (s := s1) (t := s2) ⟨1, by decide⟩ pc1 (loaded s1 m1) a1 rfl rfl h12 (eventPlain e 1 s1 (setFrame) sp pc1 sp1 rfl rfl) ?_
    refine stepAt hm (s := s2) (t := s3) ⟨2, by decide⟩ pc2 (loaded s2 m2) a2 rfl rfl h23 hloadEvent ?_
    refine stepAt hm (s := s3) (t := s4) ⟨3, by decide⟩ pc3 (loaded s3 m3) a3 rfl rfl h34 (eventPlain e 3 s3 (movZ 10 (limitLow a.preset)) sp pc3 sp3 rfl rfl) ?_
    refine stepAt hm (s := s4) (t := s5) ⟨4, by decide⟩ pc4 (loaded s4 m4) a4 rfl rfl h45 (eventPlain e 4 s4 (movK 10 0xca17 16) sp pc4 sp4 rfl rfl) ?_
    refine stepAt hm (s := s5) (t := s6) ⟨5, by decide⟩ pc5 (loaded s5 m5) a5 rfl rfl h56 (eventPlain e 5 s5 (movK 10 0x286b 32) sp pc5 sp5 rfl rfl) ?_
    refine stepAt hm (s := s6) (t := s7) ⟨6, by decide⟩ pc6 (loaded s6 m6) a6 rfl rfl h67 (eventPlain e 6 s6 (movK 10 0x01af 48) sp pc6 sp6 rfl rfl) ?_
    exact stepAt hm (s := s7) (t := s8) ⟨7, by decide⟩ pc7 (loaded s7 m7) a7 rfl rfl h78 (eventPlain e 7 s7 (compare) sp pc7 sp7 rfl rfl) walk
  · intro k hk
    calc
      _ = s7.readReg64 (r k) := by rw [e8] <;> rfl
      _ = s6.readReg64 (r k) := by rw [e7]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = s5.readReg64 (r k) := by rw [e6]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = s4.readReg64 (r k) := by rw [e5]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = s3.readReg64 (r k) := by rw [e4]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = s2.readReg64 (r k) := by rw [e3]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = s1.readReg64 (r k) := by rw [e2]; exact putPreserves _ _ _ _ (by omega) (by decide) (by omega)
      _ = _ := by rw [e1] <;> rfl

structure Tail (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Prefix e m a) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 p.state final (suffixEvents e a (decide (fits m a)))
  ret : Returned e final ∧ floatingState final = floatingState e.state
  status : final.readReg64 (r 0) = if fits m a then 0 else 4
  memory : final.mem = if fits m a then
    (frameMem e.state).write64 (addr a.size) (addr (exactSize a.preset (u64At m a.validators)))
    else frameMem e.state

private theorem finish (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (s : State) (i : Fin 22) (j : Fin 22) (hj : j.val = i.val + 1)
    (hi : (instrs a.preset)[i.val]! = restoreFrame) (hir : (instrs a.preset)[j.val]! = returnInst)
    (hpc : s.pc = e.base + addr (4 * i.val)) (hsp : s.sp = spFrame e.state)
    (hlive : s.status = .Running) (hl : e.prog.CodeLoaded s.mem)
    (hm : BytesRelation (frameMem e.state) s.mem (writable m a))
    (hsave : ∀ k, (19 ≤ k ∧ k < 29 ∨ k = 18) → s.readReg64 (r k) = e.state.readReg64 (r k)) :
    ∃ t, DWalk e.prog e.mkEvent 0 s t
      [evAt e i.val (spFrame e.state) [⟨false, spFrame e.state, 8⟩, ⟨false, spFrame e.state + 8#64, 8⟩],
        evAt e j.val e.state.sp] ∧ Returned e t ∧ t.mem = s.mem ∧
      t.readReg64 (r 0) = s.readReg64 (r 0) ∧ floatingState t = floatingState s := by
  obtain ⟨hx, hv⟩ := ha
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots hv.stackBytes hv.stackRoom
  have hf := frameWrite hv.stackBytes hv.stackRoom
  have hperm (b : Addr) (hb : Fits b.toNat 8) (hsub : ∀ q, Within b.toNat 8 q → stack e q) :
      s.mem.canRead b 8 = true := by
    apply canRead_of_perm_mono (fun q => (hm.perm q).trans (hf.perm q))
      (fun q hq => hm.lazy q (hf.lazy q hq))
    apply canRead8_of_canRead1
    intro k hk
    exact (hv.stackPerm _ (hsub _ (addrInWord hb hk))).1
  have hread := readFrame hv.stackBytes hv.stackRoom
  have hr0 : s.mem.read64 (spFrame e.state) = e.state.readReg64 (r 29) :=
    (hm.read64 h0 (fun q hq => (hv.stackApart q (hs0 q hq)).2.2)).trans hread.1
  have hr1 : s.mem.read64 (spFrame e.state + 8#64) = e.state.readReg64 (r 30) :=
    (hm.read64 h1 (fun q hq => (hv.stackApart q (hs1 q hq)).2.2)).trans hread.2
  have horig : spFrame e.state + 32 = e.state.sp := by unfold spFrame; bv_omega
  let z := (((s.writeReg64 .sp e.state.sp).writeReg64 (r 29) (e.state.readReg64 (r 29))).writeReg64
    (r 30) (e.state.readReg64 (r 30))).advancePC
  let t := z.setPC (e.state.readReg64 (r 30))
  have hrestore : run restoreFrame s = z := by
    rw [execRestore s (alignedSP s (by rw [hsp]; exact frameAligned _ hv.spAligned hv.stackRoom))
      (by rw [hsp]; exact hperm _ h0 hs0) (by rw [hsp]; exact hperm _ h1 hs1), hsp, horig, hr0, hr1]
  have hzpc : z.pc = e.base + addr (4 * j.val) := by rw [hj]; exact addPC hpc
  have hzlr : z.readReg64 (r 30) = e.state.readReg64 (r 30) :=
    writeReg64_readReg64_same _ 30 (by decide) _
  have hret : e.prog.evalInst returnInst z = t := (programEval hx _ _).trans (by
    change z.setPC (z.readReg64 (r 30)) = _
    rw [hzlr])
  have hevr : event returnInst z = evAt e j.val e.state.sp :=
    eventPlain e _ z returnInst _ hzpc rfl rfl rfl
  refine ⟨t, ?_, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
  · refine stepAt hx i hpc hl hlive (hi.symm ▸ rfl) (hi.symm ▸ rfl) (hi.symm ▸ hrestore) ?_ ?_
    · rw [hi]
      have hrsp : s.readReg64 .sp = spFrame e.state := hsp
      simp only [event, dataAccesses, evalAddrMode, MemWidth.bytes, evAt, hpc, hsp, hrsp]
      rfl
    · rw [← hevr, ← hx.event, ← hret]
      exact .last (show z.status = .Running from hlive) ((fetch hx (s := z) hl j hzpc).trans (congrArg some hir)) rfl (by rw [hret]; exact hlive)
  · intro k h19 h29
    by_cases hk : k = 29
    · subst k; rfl
    · have hlt : k < 29 := by omega
      have hdiff29 := regIndexNe (by omega : k < 31) (by decide : 29 < 31) hk
      have hdiff30 := regIndexNe (by omega : k < 31) (by decide : 30 < 31) (by omega : k ≠ 30)
      change (((s.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29) (e.state.readReg64 (r 29))).writeReg64
        (.gpr 30) (e.state.readReg64 (r 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      calc
        _ = ((s.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29) (e.state.readReg64 (r 29))).readReg64 (.gpr (BitVec.ofNat 5 k)) :=
          writeReg64_readReg64_diff _ _ _ _ hdiff30
        _ = (s.writeReg64 .sp e.state.sp).readReg64 (.gpr (BitVec.ofNat 5 k)) :=
          writeReg64_readReg64_diff _ _ _ _ hdiff29
        _ = _ := hsave k (Or.inl ⟨h19, hlt⟩)
  · exact hsave 18 (Or.inr rfl)

theorem tail (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (p : Prefix e m a) : Nonempty (Tail e m a p) := by
  let b := p.state
  let sp := spFrame e.state
  let n := u64At m a.validators
  let frame := frameMem e.state
  obtain ⟨hx, hv⟩ := ha
  by_cases hf : fits m a
  · let fields := addr n * 152 + 32
    let low : Addr := (prefixLow a.preset).zeroExtend 64
    let fixedPrefix := addr (fixedBytes a.preset - 32)
    let v := addr (exactSize a.preset n)
    let mem := frame.write64 (addr a.size) v
    have hbaseFit : a.size < 2 ^ 64 := by have := he.2.2.2.1; unfold Fits at this; omega
    have hwordFit : Fits (addr a.size).toNat 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseFit]
      exact he.2.2.2.1
    have hm : BytesRelation frame mem (writable m a) :=
      (wordWrite _ _ hwordFit v).mono (by
        intro q hq
        change Within a.size 8 q
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseFit] at hq)
    have hl : e.prog.CodeLoaded mem :=
      hm.load hx hv.placed hv.dataApart (by change e.prog.CodeLoaded (frameMem e.state); rw [← p.mem]; exact p.loaded)
    have loaded (t : State) (eq : t.mem = frame) : e.prog.CodeLoaded t.mem := by
      rw [eq]
      change e.prog.CodeLoaded (frameMem e.state)
      rw [← p.mem]
      exact p.loaded
    obtain ⟨s9, e9⟩ : ∃ t : State, t = b.advancePC := ⟨_, rfl⟩
    have h9 : run (branch) b = s9 := by
      rw [e9]
      change (if ConditionHolds .HI p.state.pstate = true then _ else _) = _
      rw [p.compare]
      simp [hf]
    have pc9 : s9.pc = e.base + addr (4 * 9) := by rw [e9] <;> exact addPC p.pc
    have sp9 : s9.sp = sp := by rw [e9] <;> exact p.sp
    have m9 : s9.mem = frame := by rw [e9] <;> exact p.mem
    have a9 : s9.status = .Running := by rw [e9] <;> exact p.running
    have o9 : s9.readReg64 (r 1) = addr a.size := by rw [e9] <;> exact p.output
    have n9 : s9.readReg64 (r 9) = addr n := by rw [e9] <;> exact p.input
    obtain ⟨s10, e10⟩ : ∃ t : State, t = put s9 10 152 := ⟨_, rfl⟩
    have h10 : run (movZ 10 152) s9 = s10 := by
      rw [e10]
      exact execMovZ s9 10 152
    have pc10 : s10.pc = e.base + addr (4 * 10) := by rw [e10] <;> exact addPC pc9
    have sp10 : s10.sp = sp := by rw [e10] <;> exact sp9
    have m10 : s10.mem = frame := by rw [e10] <;> exact m9
    have a10 : s10.status = .Running := by rw [e10] <;> exact a9
    have o10 : s10.readReg64 (r 1) = addr a.size := by rw [e10] <;> exact (putPreserves _ 1 10 _ (by decide) (by decide) (by decide)).trans o9
    have n10 : s10.readReg64 (r 9) = addr n := by rw [e10] <;> exact (putPreserves _ 9 10 _ (by decide) (by decide) (by decide)).trans n9
    have v10 : s10.readReg64 (r 10) = 152 := by rw [e10] <;> exact putSame _ 10 _ (by decide)
    obtain ⟨s11, e11⟩ : ∃ t : State, t = put s10 9 (addr n * 152) := ⟨_, rfl⟩
    have h11 : run (multiply) s10 = s11 := by
      rw [e11, execMultiply, n10, v10]
    have pc11 : s11.pc = e.base + addr (4 * 11) := by rw [e11] <;> exact addPC pc10
    have sp11 : s11.sp = sp := by rw [e11] <;> exact sp10
    have m11 : s11.mem = frame := by rw [e11] <;> exact m10
    have a11 : s11.status = .Running := by rw [e11] <;> exact a10
    have o11 : s11.readReg64 (r 1) = addr a.size := by rw [e11] <;> exact (putPreserves _ 1 9 _ (by decide) (by decide) (by decide)).trans o10
    have n11 : s11.readReg64 (r 9) = (addr n * 152) := by rw [e11] <;> exact putSame _ 9 _ (by decide)
    obtain ⟨s12, e12⟩ : ∃ t : State, t = put s11 9 fields := ⟨_, rfl⟩
    have h12 : run (addFields) s11 = s12 := by
      rw [e12, execFields, n11]
    have pc12 : s12.pc = e.base + addr (4 * 12) := by rw [e12] <;> exact addPC pc11
    have sp12 : s12.sp = sp := by rw [e12] <;> exact sp11
    have m12 : s12.mem = frame := by rw [e12] <;> exact m11
    have a12 : s12.status = .Running := by rw [e12] <;> exact a11
    have o12 : s12.readReg64 (r 1) = addr a.size := by rw [e12] <;> exact (putPreserves _ 1 9 _ (by decide) (by decide) (by decide)).trans o11
    have n12 : s12.readReg64 (r 9) = fields := by rw [e12] <;> exact putSame _ 9 _ (by decide)
    obtain ⟨s13, e13⟩ : ∃ t : State, t = put s12 10 low := ⟨_, rfl⟩
    have h13 : run (movZ 10 (prefixLow a.preset)) s12 = s13 := by
      rw [e13]
      exact execMovZ s12 10 (prefixLow a.preset)
    have pc13 : s13.pc = e.base + addr (4 * 13) := by rw [e13] <;> exact addPC pc12
    have sp13 : s13.sp = sp := by rw [e13] <;> exact sp12
    have m13 : s13.mem = frame := by rw [e13] <;> exact m12
    have a13 : s13.status = .Running := by rw [e13] <;> exact a12
    have o13 : s13.readReg64 (r 1) = addr a.size := by rw [e13] <;> exact (putPreserves _ 1 10 _ (by decide) (by decide) (by decide)).trans o12
    have n13 : s13.readReg64 (r 9) = fields := by rw [e13] <;> exact (putPreserves _ 9 10 _ (by decide) (by decide) (by decide)).trans n12
    have v13 : s13.readReg64 (r 10) = low := by rw [e13] <;> exact putSame _ 10 _ (by decide)
    obtain ⟨s14, e14⟩ : ∃ t : State, t = put s13 10 fixedPrefix := ⟨_, rfl⟩
    have h14 : run (movK 10 0x0200 16) s13 = s14 := by
      rw [e14, execMovK, v13, prefixValue]
    have pc14 : s14.pc = e.base + addr (4 * 14) := by rw [e14] <;> exact addPC pc13
    have sp14 : s14.sp = sp := by rw [e14] <;> exact sp13
    have m14 : s14.mem = frame := by rw [e14] <;> exact m13
    have a14 : s14.status = .Running := by rw [e14] <;> exact a13
    have o14 : s14.readReg64 (r 1) = addr a.size := by rw [e14] <;> exact (putPreserves _ 1 10 _ (by decide) (by decide) (by decide)).trans o13
    have n14 : s14.readReg64 (r 9) = fields := by rw [e14] <;> exact (putPreserves _ 9 10 _ (by decide) (by decide) (by decide)).trans n13
    have v14 : s14.readReg64 (r 10) = fixedPrefix := by rw [e14] <;> exact putSame _ 10 _ (by decide)
    obtain ⟨s15, e15⟩ : ∃ t : State, t = put s14 9 v := ⟨_, rfl⟩
    have h15 : run (addPrefix) s14 = s15 := by
      rw [e15, execPrefix, n14, v14]
      exact congrArg (put s14 9) (sizeWord a.preset n)
    have pc15 : s15.pc = e.base + addr (4 * 15) := by rw [e15] <;> exact addPC pc14
    have sp15 : s15.sp = sp := by rw [e15] <;> exact sp14
    have m15 : s15.mem = frame := by rw [e15] <;> exact m14
    have a15 : s15.status = .Running := by rw [e15] <;> exact a14
    have o15 : s15.readReg64 (r 1) = addr a.size := by rw [e15] <;> exact (putPreserves _ 1 9 _ (by decide) (by decide) (by decide)).trans o14
    have n15 : s15.readReg64 (r 9) = v := by rw [e15] <;> exact putSame _ 9 _ (by decide)
    obtain ⟨s16, e16⟩ : ∃ t : State, t = (s15.setMem mem).advancePC := ⟨_, rfl⟩
    have h16 : run (storeSize) s15 = s16 := by
      have hw : s15.mem.canWrite (s15.readReg64 (r 1)) 8 = true := by
        rw [m15, o15, canWrite_of_perm_eq (frameWrite hv.stackBytes hv.stackRoom).perm]
        exact canWrite8_of_canWrite1 _ _ fun j hj => (hv.writePerm _ (wordAddr he.2.2.2.1 hj)).2
      rw [e16, execStore _ hw, m15, o15, n15]
    have pc16 : s16.pc = e.base + addr (4 * 16) := by rw [e16] <;> exact addPC pc15
    have sp16 : s16.sp = sp := by rw [e16] <;> exact sp15
    have m16 : s16.mem = mem := by rw [e16] <;> exact rfl
    have a16 : s16.status = .Running := by rw [e16] <;> exact a15
    obtain ⟨s17, e17⟩ : ∃ t : State, t = put s16 0 0 := ⟨_, rfl⟩
    have h17 : run (movZ 0 0) s16 = s17 := by
      rw [e17]
      exact execMovZ s16 0 0
    have pc17 : s17.pc = e.base + addr (4 * 17) := by rw [e17] <;> exact addPC pc16
    have sp17 : s17.sp = sp := by rw [e17] <;> exact sp16
    have m17 : s17.mem = mem := by rw [e17] <;> exact m16
    have a17 : s17.status = .Running := by rw [e17] <;> exact a16
    have x17 : s17.readReg64 (r 0) = 0 := by rw [e17] <;> exact putSame _ 0 _ (by decide)
    have saved (k : Nat) (hk : 19 ≤ k ∧ k < 29 ∨ k = 18) :
        s17.readReg64 (r k) = e.state.readReg64 (r k) := by
      calc
        _ = s16.readReg64 (r k) := by rw [e17] <;> exact putPreserves _ k 0 _ (by omega) (by decide) (by omega)
        _ = s15.readReg64 (r k) := by rw [e16] <;> exact rfl
        _ = s14.readReg64 (r k) := by rw [e15] <;> exact putPreserves _ k 9 _ (by omega) (by decide) (by omega)
        _ = s13.readReg64 (r k) := by rw [e14] <;> exact putPreserves _ k 10 _ (by omega) (by decide) (by omega)
        _ = s12.readReg64 (r k) := by rw [e13] <;> exact putPreserves _ k 10 _ (by omega) (by decide) (by omega)
        _ = s11.readReg64 (r k) := by rw [e12] <;> exact putPreserves _ k 9 _ (by omega) (by decide) (by omega)
        _ = s10.readReg64 (r k) := by rw [e11] <;> exact putPreserves _ k 9 _ (by omega) (by decide) (by omega)
        _ = s9.readReg64 (r k) := by rw [e10] <;> exact putPreserves _ k 10 _ (by omega) (by decide) (by omega)
        _ = b.readReg64 (r k) := by rw [e9] <;> exact rfl
        _ = _ := p.saved k hk
    obtain ⟨f, wf, rf, mf, xf, ff⟩ := finish e m a ⟨hx, hv⟩ s17 ⟨17, by decide⟩ ⟨18, by decide⟩
      rfl rfl rfl pc17 sp17 a17 (m17.symm ▸ hl) (m17.symm ▸ hm) saved
    have floating : floatingState s17 = floatingState e.state := by
      calc
        _ = floatingState s16 := by rw [e17] <;> rfl
        _ = floatingState s15 := by rw [e16] <;> rfl
        _ = floatingState s14 := by rw [e15] <;> rfl
        _ = floatingState s13 := by rw [e14] <;> rfl
        _ = floatingState s12 := by rw [e13] <;> rfl
        _ = floatingState s11 := by rw [e12] <;> rfl
        _ = floatingState s10 := by rw [e11] <;> rfl
        _ = floatingState s9 := by rw [e10] <;> rfl
        _ = floatingState b := by rw [e9] <;> rfl
        _ = _ := p.floating
    refine ⟨⟨f, ?_, ⟨rf, ff.trans floating⟩, ?_, ?_⟩⟩
    · simp only [suffixEvents, hf, decide_true, ite_true, List.cons_append, List.nil_append]
      refine stepAt hx (s := b) (t := s9) ⟨8, by decide⟩ p.pc p.loaded p.running rfl rfl h9
        (eventPlain e 8 b branch sp p.pc p.sp rfl rfl) ?_
      refine stepAt hx (s := s9) (t := s10) ⟨9, by decide⟩ pc9 (loaded s9 m9) a9 rfl rfl h10
        (eventPlain e 9 s9 (movZ 10 152) sp pc9 sp9 rfl rfl) ?_
      refine stepAt hx (s := s10) (t := s11) ⟨10, by decide⟩ pc10 (loaded s10 m10) a10 rfl rfl h11
        (eventPlain e 10 s10 (multiply) sp pc10 sp10 rfl rfl) ?_
      refine stepAt hx (s := s11) (t := s12) ⟨11, by decide⟩ pc11 (loaded s11 m11) a11 rfl rfl h12
        (eventPlain e 11 s11 (addFields) sp pc11 sp11 rfl rfl) ?_
      refine stepAt hx (s := s12) (t := s13) ⟨12, by decide⟩ pc12 (loaded s12 m12) a12 rfl rfl h13
        (eventPlain e 12 s12 (movZ 10 (prefixLow a.preset)) sp pc12 sp12 rfl rfl) ?_
      refine stepAt hx (s := s13) (t := s14) ⟨13, by decide⟩ pc13 (loaded s13 m13) a13 rfl rfl h14
        (eventPlain e 13 s13 (movK 10 0x0200 16) sp pc13 sp13 rfl rfl) ?_
      refine stepAt hx (s := s14) (t := s15) ⟨14, by decide⟩ pc14 (loaded s14 m14) a14 rfl rfl h15
        (eventPlain e 14 s14 (addPrefix) sp pc14 sp14 rfl rfl) ?_
      refine stepAt hx (s := s15) (t := s16) ⟨15, by decide⟩ pc15 (loaded s15 m15) a15 rfl rfl h16 ?_ ?_
      · have outputAddress : (evalAddrMode s15 (.Offset (r 1) 0)).1 = addr a.size := by
          change s15.readReg64 (r 1) + 0#64 = _
          rw [o15, BitVec.add_zero]
        change (⟨s15.pc, s15.sp,
          [⟨true, (evalAddrMode s15 (.Offset (r 1) 0)).1, 8⟩], none⟩ : Event) = _
        unfold evAt
        rw [pc15, sp15, outputAddress]
      exact stepAt hx (s := s16) (t := s17) ⟨16, by decide⟩ pc16 (m16.symm ▸ hl) a16 rfl rfl h17
        (eventPlain e 16 s16 (movZ 0 0) sp pc16 sp16 rfl rfl) wf
    · rw [xf, ite_eq_left hf]
      exact x17
    · rw [mf, ite_eq_left hf]
      exact m17
  · let s19 := b.setPC (e.base + addr (4 * 19))
    let s20 := put s19 0 4
    have h819 : run branch b = s19 := by
      change (if ConditionHolds .HI p.state.pstate = true then _ else _) = _
      rw [p.compare]
      simp only [hf, not_false_eq_true, decide_true, ite_true]
      change b.setPC (p.state.pc + 44) = s19
      rw [p.pc, BitVec.add_assoc]
      rfl
    have pc19 : s19.pc = e.base + addr (4 * 19) := rfl
    have pc20 : s20.pc = e.base + addr (4 * 20) := addPC pc19
    have hm : BytesRelation frame s20.mem (writable m a) := by
      change BytesRelation frame b.mem _
      rw [p.mem]
      exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
    obtain ⟨f, wf, rf, mf, xf, ff⟩ := finish e m a ⟨hx, hv⟩ s20 ⟨20, by decide⟩ ⟨21, by decide⟩
      rfl rfl rfl pc20 p.sp p.running p.loaded hm (by
        intro k hk
        exact (putPreserves s19 k 0 4 (by omega) (by decide) (by omega)).trans (p.saved k hk))
    refine ⟨⟨f, ?_, ⟨rf, ff.trans p.floating⟩, ?_, ?_⟩⟩
    · simp only [suffixEvents, hf, decide_false, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
      refine stepAt hx ⟨8, by decide⟩ p.pc p.loaded p.running rfl rfl h819
        (eventPlain e _ b branch sp p.pc p.sp rfl rfl) ?_
      exact stepAt hx ⟨19, by decide⟩ pc19 p.loaded p.running rfl rfl (execMovZ s19 0 4)
        (eventPlain e _ s19 (movZ 0 4) sp pc19 p.sp rfl rfl) wf
    · rw [xf, ite_eq_right hf]; rfl
    · rw [mf, ite_eq_right hf]; exact p.mem

end Lantern.Proofs.ARM64.lantern_pubkey_cache_size
