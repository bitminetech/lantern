import LanternProofs.ARM64.lantern_pubkey_cache_init.Prefix

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
open lantern_pubkey_cache_size (Addr put movPatch execMovZ)

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev multiplyAdd := Instr.dataProc3 .W64 .MADD (argReg 12) (argReg 9) (argReg 10) (argReg 11)

theorem evalMultiplyAdd (s : State) :
    run multiplyAdd s = put s 12
      (s.readReg64 (argReg 11) + s.readReg64 (argReg 9) * s.readReg64 (argReg 10)) := by
  simp [multiplyAdd, execInstWithSvc, execDataProc3, State.readReg64, State.writeReg, put]

theorem evalMovePatch (s : State) (k : Nat) (imm : BitVec 16) (shift : Nat) :
    run (movK k imm shift) s = put s k (movPatch (s.readReg64 (argReg k)) imm shift) :=
  lantern_pubkey_cache_size.execMovK s k imm shift

theorem lower (x y : Addr) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~y).setWidth 65 + x.setWidth 65)
  have hx := x.isLt
  have hy := y.isLt
  have hsum : sum.toNat = 2 ^ 64 + x.toNat - y.toNat := by
    dsimp [sum]
    simp only [BitVec.toNat_setWidth]
    simp [BitVec.toNat_not]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

theorem fixedWord (p : Preset) :
    movPatch ((BitVec.ofNat 16 (fixedBytes p)).zeroExtend 64) 0x0200 16 = addr (fixedBytes p) := by
  cases p <;> decide

theorem sizeWord (p : Preset) (n : Nat) :
    addr (fixedBytes p) + addr n * addr 152 = addr (exactSize p n) := by
  unfold addr
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  change fixedBytes p + n * 152 = fixedBytes p + 152 * n
  omega

def extentEvents (e : Env) (a : Args) : List Event :=
  [plain e 28, plain e 32, plain e 36, plain e 40, plain e 44 [⟨false, addr a.cache, 8⟩],
   plain e 48, plain e 52]

structure Extent (e : Env) (m : Reference.Memory) (a : Args) (p : Prefix e m a) where
  state : State
  localState : Local e state e.state.mem
    (if a.extent < exactSize a.preset (u64At m a.validators) then 37 else 14)
  count : state.readReg64 (argReg 9) = addr (u64At m a.validators)
  cache : state.readReg64 (argReg 1) = addr a.cache
  stride : state.readReg64 (argReg 10) = 152
  fixed : state.readReg64 (argReg 11) = addr (fixedBytes a.preset)
  steps : Segment e p.state state (extentEvents e a)

theorem replayExtent {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (p : Prefix e m a)
    (hcount : u64At m a.validators ≤ maxValidators a.preset) : Nonempty (Extent e m a p) := by
  let n := u64At m a.validators
  let f := fixedBytes a.preset
  let sz := exactSize a.preset n
  let short := a.extent < sz
  have l7 : Local e p.state e.state.mem 7 := by
    have hl := p.localState
    rw [ite_eq_right (Nat.not_lt_of_ge hcount)] at hl
    exact hl
  have hf : Fits a.cache 8 := by
    have hc := he.cacheFit
    have hsize := he.headerFit
    unfold Fits at *
    omega
  obtain ⟨access, header⟩ := entryRead ha hf (fun _ h => .inr h)
  rw [he.extentWord] at header
  have hsz := (PubkeyCacheSize.exactSize_lt_iff a.preset n).2 hcount
  have hcapacity : a.extent < 2 ^ 64 := he.extentWord ▸ PubkeyCacheSize.u64At_lt m a.cache
  obtain ⟨s8, e8⟩ : ∃ t : State, t = put p.state 10 152 := ⟨_, rfl⟩
  obtain ⟨s9, e9⟩ : ∃ t : State, t = put s8 11 ((BitVec.ofNat 16 f).zeroExtend 64) := ⟨_, rfl⟩
  obtain ⟨s10, e10⟩ : ∃ t : State, t = put s9 11 (addr f) := ⟨_, rfl⟩
  obtain ⟨s11, e11⟩ : ∃ t : State, t = put s10 12 (addr sz) := ⟨_, rfl⟩
  obtain ⟨s12, e12⟩ : ∃ t : State, t = put s11 13 (addr a.extent) := ⟨_, rfl⟩
  obtain ⟨s13, e13⟩ : ∃ t : State, t =
    (s12.setPState (AddWithCarry64 (addr a.extent) (~~~(addr sz)) true).2).advancePC := ⟨_, rfl⟩
  let s14 := if short then s13.setPC (e.base + addr (4 * 37)) else s13.advancePC
  have l8 : Local e s8 e.state.mem 8 := e8.symm ▸ localPut l7 10 (by decide) _
  have l9 : Local e s9 e.state.mem 9 := e9.symm ▸ localPut l8 11 (by decide) _
  have l10 : Local e s10 e.state.mem 10 := e10.symm ▸ localPut l9 11 (by decide) _
  have l11 : Local e s11 e.state.mem 11 := e11.symm ▸ localPut l10 12 (by decide) _
  have l12 : Local e s12 e.state.mem 12 := e12.symm ▸ localPut l11 13 (by decide) _
  have l13 : Local e s13 e.state.mem 13 := by
    rw [e13]
    exact ⟨addPC l12.pc, ⟨l12.frame.running, l12.frame.sp, l12.frame.saved, l12.frame.floating⟩,
      l12.mem, l12.loaded⟩
  have keep {s : State} {k g : Nat} (hk : k < 31) (hg : g < 31) (hne : g ≠ k) (v : Addr) :
      (put s k v).readReg64 (argReg g) = s.readReg64 (argReg g) := putOther hk hg hne v
  have r8 : s8.readReg64 (argReg 10) = 152 := e8.symm ▸ putRead (k := 10) (by decide) _
  have r9 : s9.readReg64 (argReg 11) = (BitVec.ofNat 16 f).zeroExtend 64 :=
    e9.symm ▸ putRead (k := 11) (by decide) _
  have r10 : s10.readReg64 (argReg 11) = addr f := e10.symm ▸ putRead (k := 11) (by decide) _
  have r11 : s11.readReg64 (argReg 12) = addr sz := e11.symm ▸ putRead (k := 12) (by decide) _
  have r12 : s12.readReg64 (argReg 13) = addr a.extent := e12.symm ▸ putRead (k := 13) (by decide) _
  have count10 : s10.readReg64 (argReg 9) = addr n := by
    rw [e10, keep (k := 11) (g := 9) (by decide) (by decide) (by decide),
      e9, keep (k := 11) (g := 9) (by decide) (by decide) (by decide),
      e8, keep (k := 10) (g := 9) (by decide) (by decide) (by decide)]
    exact p.count
  have stride10 : s10.readReg64 (argReg 10) = 152 := by
    rw [e10, keep (k := 11) (g := 10) (by decide) (by decide) (by decide),
      e9, keep (k := 11) (g := 10) (by decide) (by decide) (by decide)]
    exact r8
  have cache11 : s11.readReg64 (argReg 1) = addr a.cache := by
    rw [e11, keep (k := 12) (g := 1) (by decide) (by decide) (by decide),
      e10, keep (k := 11) (g := 1) (by decide) (by decide) (by decide),
      e9, keep (k := 11) (g := 1) (by decide) (by decide) (by decide),
      e8, keep (k := 10) (g := 1) (by decide) (by decide) (by decide)]
    exact p.cache
  have short13 : ConditionHolds .CC s13.pstate = decide short := by
    rw [e13]
    change ConditionHolds .CC (AddWithCarry64 (addr a.extent) (~~~(addr sz)) true).2 = _
    rw [lower, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapacity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  have l14 : Local e s14 e.state.mem (if short then 37 else 14) := by
    unfold s14
    split
    · exact ⟨rfl, ⟨l13.frame.running, l13.frame.sp, l13.frame.saved, l13.frame.floating⟩, l13.mem, l13.loaded⟩
    · exact ⟨addPC l13.pc, ⟨l13.frame.running, l13.frame.sp, l13.frame.saved, l13.frame.floating⟩,
        l13.mem, l13.loaded⟩
  have s14Read (g : Nat) : s14.readReg64 (argReg g) = s12.readReg64 (argReg g) := by
    unfold s14
    split <;> rw [e13] <;> rfl
  refine ⟨⟨s14, l14, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [s14Read, e12, keep (k := 13) (g := 9) (by decide) (by decide) (by decide),
      e11, keep (k := 12) (g := 9) (by decide) (by decide) (by decide)]
    exact count10
  · rw [s14Read, e12, keep (k := 13) (g := 1) (by decide) (by decide) (by decide)]
    exact cache11
  · rw [s14Read, e12, keep (k := 13) (g := 10) (by decide) (by decide) (by decide),
      e11, keep (k := 12) (g := 10) (by decide) (by decide) (by decide)]
    exact stride10
  · rw [s14Read, e12, keep (k := 13) (g := 11) (by decide) (by decide) (by decide),
      e11, keep (k := 12) (g := 11) (by decide) (by decide) (by decide)]
    exact r10
  · have t8 : Segment e p.state s8 [plain e 28] := by
      refine takeStep ha.1 l7 (by decide) (ins := movZ 10 152) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · exact (execMovZ _ _ _).trans e8.symm
    have t9 : Segment e s8 s9 [plain e 32] := by
      refine takeStep ha.1 l8 (by decide) (ins := movZ 11 (BitVec.ofNat 16 f)) ?_ rfl rfl ?_ rfl rfl
      · rfl
      · exact (execMovZ _ _ _).trans e9.symm
    have t10 : Segment e s9 s10 [plain e 36] := by
      refine takeStep ha.1 l9 (by decide) (ins := movK 11 0x0200 16) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [evalMovePatch, r9, fixedWord, e10]
    have t11 : Segment e s10 s11 [plain e 40] := by
      refine takeStep ha.1 l10 (by decide) (ins := multiplyAdd) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [evalMultiplyAdd, r10, count10, stride10, e11]
        exact congrArg (put s10 12) (sizeWord _ _)
    have t12 : Segment e s11 s12 [plain e 44 [⟨false, addr a.cache, 8⟩]] := by
      refine takeStep ha.1 l11 (by decide) (ins := load64 13 1) ?_ rfl rfl ?_ ?_ rfl
      · cases a.preset <;> rfl
      · rw [e12, evalLoad _ _ _ (by rwa [l11.mem, cache11]), l11.mem, cache11, header]
      · change ([⟨false, s11.readReg64 (argReg 1) + 0, 8⟩] : List DataAccess) = _
        rw [cache11, show addr a.cache + 0 = addr a.cache from BitVec.add_zero _]
    have t13 : Segment e s12 s13 [plain e 48] := by
      refine takeStep ha.1 l12 (by decide) (ins := cmp 13 12) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [e13, evalCmp, r12, e12, keep (k := 13) (g := 12) (by decide) (by decide) (by decide), r11]
    have t14 : Segment e s13 s14 [plain e 52] := by
      refine takeStep ha.1 l13 (by decide) (ins := .bCond .CC 96) ?_ rfl rfl ?_ rfl rfl
      · cases a.preset <;> rfl
      · rw [evalCond, short13]
        unfold s14
        by_cases h : short
        · simp only [h, decide_true, ite_true]
          rw [l13.pc, BitVec.add_assoc]
          rfl
        · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact t8.append (t9.append (t10.append (t11.append (t12.append (t13.append t14)))))

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
