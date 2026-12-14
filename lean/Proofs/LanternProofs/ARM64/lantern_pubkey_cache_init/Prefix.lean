import LanternProofs.ARM64.lantern_pubkey_cache_init.Replay
import LanternProofs.ARM64.lantern_pubkey_cache_size.Arithmetic

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
open lantern_pubkey_cache_size (Addr put movPatch execMovZ execMovK greater limitValue limitLow wordAddr)

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure Segment (e : Env) (s t : State) (ev : List Event) : Prop where
  extend : ∀ {last tail}, DWalk e.prog e.mkEvent 0 t last tail →
    DWalk e.prog e.mkEvent 0 s last (ev ++ tail)

theorem Segment.append {e : Env} {s t u : State} {xs ys : List Event}
    (a : Segment e s t xs) (b : Segment e t u ys) : Segment e s u (xs ++ ys) := by
  constructor
  intro last tail h
  simpa only [List.append_assoc] using a.extend (b.extend h)

structure Local (e : Env) (s : State) (m : Arm64.Memory) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4 * i)
  frame : Frame e s
  mem : s.mem = m
  loaded : e.prog.CodeLoaded m

theorem putFrame {e : Env} {s : State} (h : Frame e s) (k : Nat) (hk : k < 18)
    (v : Addr) : Frame e (put s k v) := by
  refine ⟨h.running, h.sp, ?_, h.floating⟩
  intro g hg hg'
  exact (writeReg64_readReg64_diff s (BitVec.ofNat 5 k) g v (by
    intro he
    subst g
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hg
    omega)).trans (h.saved g hg hg')

theorem addPC {a b : Addr} {i : Nat} (h : a = b + addr (4 * i)) :
    a + 4#64 = b + addr (4 * (i + 1)) := by
  rw [h, BitVec.add_assoc, ← show addr 4 = 4#64 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem localPut {e : Env} {s : State} {m : Arm64.Memory} {i : Nat}
    (h : Local e s m i) (k : Nat) (hk : k < 18) (v : Addr) : Local e (put s k v) m (i + 1) := by
  refine ⟨?_, putFrame h.frame k hk v, h.mem, h.loaded⟩
  change s.pc + 4 = _
  exact addPC h.pc

theorem putRead {s : State} {k : Nat} (hk : k < 31) (v : Addr) :
    (put s k v).readReg64 (argReg k) = v := by
  apply writeReg64_readReg64_same
  intro h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
  exact Nat.ne_of_lt hk h'

theorem putOther {s : State} {k g : Nat} (hk : k < 31) (hg : g < 31) (hne : g ≠ k) (v : Addr) :
    (put s k v).readReg64 (argReg g) = s.readReg64 (argReg g) := by
  apply writeReg64_readReg64_diff
  intro h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h'
  exact hne h'

theorem eventAt {e : Env} {s : State} {m : Arm64.Memory} {i : Nat}
    (h : Local e s m i) {ins : Instr} {acc : List DataAccess}
    (hv : dataAccesses ins s = acc) (ht : (event ins s).target = none) :
    event ins s = plain e (4 * i) acc := by
  cases eq : event ins s with
  | mk pc low accesses target =>
    have hp := (congrArg Event.pc eq).symm.trans h.pc
    have hs := (congrArg Event.low eq).symm.trans h.frame.sp
    have ha := (congrArg Event.accesses eq).symm.trans hv
    have ht' := (congrArg Event.target eq).symm.trans ht
    change pc = e.base + addr (4 * i) at hp
    change low = e.state.sp at hs
    change accesses = acc at ha
    change target = none at ht'
    rw [hp, hs, ha, ht']
    rfl

theorem takeStep {e : Env} {p : Preset} {f : Fork} {s t : State} {m : Arm64.Memory} {i : Nat}
    (hm : Match e p f) (h : Local e s m i) (hi : i < 39) {ins : Instr}
    (he : (instrs p)[i]! = ins) (hr : isReturn ins = false) (hc : isCall ins = false)
    (hx : run ins s = t) {acc : List DataAccess} (hv : dataAccesses ins s = acc)
    (ht : (event ins s).target = none) : Segment e s t [plain e (4 * i) acc] := by
  constructor
  intro last tail hext
  simp only [List.singleton_append, ← eventAt h hv ht]
  have ht' := stepHere hm (i := ⟨i, hi⟩) h.pc (h.mem.symm ▸ h.loaded) h.frame.running
    (he.symm ▸ hr) (he.symm ▸ hc) (he.symm ▸ hx) hext
  simpa only [he] using ht'

theorem evalLoad (s : State) (rt rn : Nat)
    (h : s.mem.canRead (s.readReg64 (argReg rn)) 8 = true) :
    run (load64 rt rn) s = put s rt (s.mem.read64 (s.readReg64 (argReg rn))) := by
  have ha : evalAddrMode s (.Offset (argReg rn) 0) = (s.readReg64 (argReg rn), none) := by
    simp [evalAddrMode]
  have hs : checkAddrSPAligned s (.Offset (argReg rn) 0) = true := rfl
  simp only [load64, execInstWithSvc, execLdr, hs, Bool.not_true, Bool.false_eq_true,
    ite_false, ha, MemWidth.bytes, h, Arm64.Memory.readSized, State.writeReg, put]

theorem evalCmp (s : State) (rn rm : Nat) :
    run (cmp rn rm) s = (s.setPState (AddWithCarry64 (s.readReg64 (argReg rn))
        (~~~(s.readReg64 (argReg rm))) true).2).advancePC := by
  simp only [cmp, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, ite_true, Nat.zero_mod, BitVec.shiftLeft_zero]

theorem evalCond (s : State) (c : CondCode) (d : Addr) :
    run (.bCond c d) s = if ConditionHolds c s.pstate then s.setPC (s.pc + d) else s.advancePC := by
  simp only [execInstWithSvc]

theorem entryLocal {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) :
    Local e e.state e.state.mem 0 := by
  refine ⟨?_, ⟨ha.2.running, rfl, fun _ _ _ => rfl, rfl⟩, rfl, ha.2.loaded⟩
  rw [ha.2.pc, ha.1.entryOffset]

theorem entryRead {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    {base : Nat} (hf : Fits base 8) (hr : ∀ p, Within base 8 p → readable m a p) :
    e.state.mem.canRead (addr base) 8 = true ∧
      e.state.mem.read64 (addr base) = addr (u64At m base) := by
  refine ⟨canRead8_of_canRead1 _ _ fun j hj => ha.2.readPerm _ (hr _ (wordAddr hf hj)), ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]

def prefixEvents (e : Env) (a : Args) : List Event :=
  [plain e 0 [⟨false, addr a.validators, 8⟩], plain e 4, plain e 8, plain e 12,
    plain e 16, plain e 20, plain e 24]

structure Prefix (e : Env) (m : Reference.Memory) (a : Args) where
  state : State
  localState : Local e state e.state.mem
    (if maxValidators a.preset < u64At m a.validators then 35 else 7)
  count : state.readReg64 (argReg 9) = addr (u64At m a.validators)
  cache : state.readReg64 (argReg 1) = addr a.cache
  steps : Segment e e.state state (prefixEvents e a)

theorem replayPrefix {e : Env} {m : Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Prefix e m a) := by
  let n := u64At m a.validators
  let l0 := (limitLow a.preset).zeroExtend 64
  let l1 := movPatch l0 0xca17 16
  let l2 := movPatch l1 0x286b 32
  let l3 := addr (maxValidators a.preset)
  have carg : e.state.readReg64 (argReg 0) = addr a.validators := ha.2.argRegs 0 (by change 0 < 2; decide)
  have oarg : e.state.readReg64 (argReg 1) = addr a.cache := ha.2.argRegs 1 (by change 1 < 2; decide)
  obtain ⟨access, input⟩ := entryRead ha he.validatorsFit (fun _ h => .inl h)
  have lo := entryLocal ha
  obtain ⟨s1, e1⟩ : ∃ t : State, t = put e.state 9 (addr n) := ⟨_, rfl⟩
  obtain ⟨s2, e2⟩ : ∃ t : State, t = put s1 10 l0 := ⟨_, rfl⟩
  obtain ⟨s3, e3⟩ : ∃ t : State, t = put s2 10 l1 := ⟨_, rfl⟩
  obtain ⟨s4, e4⟩ : ∃ t : State, t = put s3 10 l2 := ⟨_, rfl⟩
  obtain ⟨s5, e5⟩ : ∃ t : State, t = put s4 10 l3 := ⟨_, rfl⟩
  obtain ⟨s6, e6⟩ : ∃ t : State, t = (s5.setPState (AddWithCarry64 (addr n) (~~~l3) true).2).advancePC := ⟨_, rfl⟩
  let s7 := if maxValidators a.preset < n then s6.setPC (e.base + addr (4 * 35)) else s6.advancePC
  have l₁ : Local e s1 e.state.mem 1 := e1.symm ▸ localPut lo 9 (by decide) _
  have l₂ : Local e s2 e.state.mem 2 := e2.symm ▸ localPut l₁ 10 (by decide) _
  have l₃ : Local e s3 e.state.mem 3 := e3.symm ▸ localPut l₂ 10 (by decide) _
  have l₄ : Local e s4 e.state.mem 4 := e4.symm ▸ localPut l₃ 10 (by decide) _
  have l₅ : Local e s5 e.state.mem 5 := e5.symm ▸ localPut l₄ 10 (by decide) _
  have l₆ : Local e s6 e.state.mem 6 := by
    rw [e6]
    exact ⟨addPC l₅.pc, ⟨l₅.frame.running, l₅.frame.sp, l₅.frame.saved, l₅.frame.floating⟩,
      l₅.mem, l₅.loaded⟩
  have hcond : ConditionHolds .HI s6.pstate = decide (maxValidators a.preset < n) := by
    rw [e6]
    change ConditionHolds .HI (AddWithCarry64 (addr n) (~~~l3) true).2 = _
    have hmax (p : Preset) : (addr (maxValidators p)).toNat = maxValidators p := by cases p <;> decide
    rw [greater, hmax a.preset]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]
  have l₇ : Local e s7 e.state.mem (if maxValidators a.preset < n then 35 else 7) := by
    unfold s7
    split
    · exact ⟨rfl, ⟨l₆.frame.running, l₆.frame.sp, l₆.frame.saved, l₆.frame.floating⟩, l₆.mem, l₆.loaded⟩
    · exact ⟨addPC l₆.pc, ⟨l₆.frame.running, l₆.frame.sp, l₆.frame.saved, l₆.frame.floating⟩,
        l₆.mem, l₆.loaded⟩
  have c₅ : s5.readReg64 (argReg 9) = addr n := by
    rw [e5, putOther (k := 10) (g := 9) (by decide) (by decide) (by decide), e4, putOther (k := 10) (g := 9) (by decide) (by decide) (by decide),
      e3, putOther (k := 10) (g := 9) (by decide) (by decide) (by decide), e2, putOther (k := 10) (g := 9) (by decide) (by decide) (by decide), e1]
    exact putRead (k := 9) (by decide) _
  have out₆ : s6.readReg64 (argReg 1) = addr a.cache := by
    rw [e6]
    change s5.readReg64 (argReg 1) = _
    rw [e5, putOther (k := 10) (g := 1) (by decide) (by decide) (by decide), e4, putOther (k := 10) (g := 1) (by decide) (by decide) (by decide),
      e3, putOther (k := 10) (g := 1) (by decide) (by decide) (by decide), e2, putOther (k := 10) (g := 1) (by decide) (by decide) (by decide),
      e1, putOther (k := 9) (g := 1) (by decide) (by decide) (by decide)]
    exact oarg
  have c₆ : s6.readReg64 (argReg 9) = addr n := by rw [e6]; exact c₅
  refine ⟨⟨s7, l₇, ?_, ?_, ?_⟩⟩
  · unfold s7; split <;> exact c₆
  · unfold s7; split <;> exact out₆
  · have t1 : Segment e e.state s1 [plain e 0 [⟨false, addr a.validators, 8⟩]] := by
      refine takeStep ha.1 lo (by decide) (ins := load64 9 0) ?_ rfl rfl ?_ ?_ rfl
      · cases a.preset <;> rfl
      · rw [e1, evalLoad _ _ _ (by rwa [carg]), carg, input]
      · change ([⟨false, e.state.readReg64 (argReg 0) + 0, 8⟩] : List DataAccess) = _
        rw [carg, show addr a.validators + 0 = addr a.validators from BitVec.add_zero _]
    have t2 : Segment e s1 s2 [plain e 4] := by
      refine takeStep ha.1 l₁ (by decide) (ins := movZ 10 (limitLow a.preset)) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [e2]; exact execMovZ _ _ _
    have t3 : Segment e s2 s3 [plain e 8] := by
      refine takeStep ha.1 l₂ (by decide) (ins := movK 10 0xca17 16) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · have hr : s2.readReg64 (argReg 10) = l0 := e2.symm ▸ putRead (k := 10) (by decide) l0
        rw [e3]
        change lantern_pubkey_cache_size.run (lantern_pubkey_cache_size.movK 10 0xca17 16) s2 = _
        rw [execMovK]
        exact congrArg (fun x => put s2 10 (movPatch x 0xca17 16)) hr
    have t4 : Segment e s3 s4 [plain e 12] := by
      refine takeStep ha.1 l₃ (by decide) (ins := movK 10 0x286b 32) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · have hr : s3.readReg64 (argReg 10) = l1 := e3.symm ▸ putRead (k := 10) (by decide) l1
        rw [e4]
        change lantern_pubkey_cache_size.run (lantern_pubkey_cache_size.movK 10 0x286b 32) s3 = _
        rw [execMovK]
        exact congrArg (fun x => put s3 10 (movPatch x 0x286b 32)) hr
    have t5 : Segment e s4 s5 [plain e 16] := by
      refine takeStep ha.1 l₄ (by decide) (ins := movK 10 0x01af 48) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · have hr : s4.readReg64 (argReg 10) = l2 := e4.symm ▸ putRead (k := 10) (by decide) l2
        rw [e5]
        change lantern_pubkey_cache_size.run (lantern_pubkey_cache_size.movK 10 0x01af 48) s4 = _
        rw [execMovK]
        exact congrArg (put s4 10) ((congrArg (fun x => movPatch x 0x01af 48) hr).trans (limitValue _))
    have t6 : Segment e s5 s6 [plain e 20] := by
      refine takeStep ha.1 l₅ (by decide) (ins := cmp 9 10) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · have hr : s5.readReg64 (argReg 10) = l3 := e5.symm ▸ putRead (k := 10) (by decide) l3
        rw [e6, evalCmp, c₅, hr]
    have t7 : Segment e s6 s7 [plain e 24] := by
      refine takeStep ha.1 l₆ (by decide) (ins := .bCond .HI 116) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [evalCond, hcond]; unfold s7
        by_cases h : maxValidators a.preset < n
        · simp only [h, decide_true, ite_true]
          rw [l₆.pc, BitVec.add_assoc]
          rfl
        · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact t1.append (t2.append (t3.append (t4.append (t5.append (t6.append t7)))))

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
