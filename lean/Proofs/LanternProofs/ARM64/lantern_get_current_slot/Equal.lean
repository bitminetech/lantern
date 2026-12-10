import LanternReference.GetCurrentSlot
import LanternModels.ARM64.lantern_get_current_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_get_current_slot` on ARM64
(`Armv8.0-A`, AAPCS64 2026Q3) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_get_current_slot

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_current_slot
open Lantern.Reference
open Lantern.Reference.GetCurrentSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCurrentSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

private theorem words0_size : words0.size = 11 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 44 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 8#64)
private def i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 16#64)
private def i2  : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 2#5) (.gpr 2#5) (.gpr 16#5) .LSL 0
private def i3  : Arm64.Instr := .bCond .CC 24#64
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 416#64)
private def i5  : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 2#5) (.gpr 2#5) (.gpr 16#5)
private def i6  : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i7  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i8  : Arm64.Instr := .ret (.gpr 30#5)
private def i9  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i10 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide

/-! ## Arithmetic & Step Lemmas -/

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
  rw [sub_carry64_sum, BitVec.toNat_sub]

private theorem step_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off : BitVec 64) (ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 2#5)
    let y := s.readReg64 (.gpr 16#5)
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = x - y ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i2 s =
      ((s.writeReg64 (.gpr 2#5) (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 16#5))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 16#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i2 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 2#5)) = _
    rw [writeReg64_readReg64_same _ _ (by decide), sub_carry64_res]
  · exact sub_carry64_c _ _
  · intro k hk
    change ((s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr k)) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = (if !s.pstate.c then s.pc + 24#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i3 s =
      if ConditionHolds .CC s.pstate then s.setPC (s.pc + 24#64) else s.advancePC := rfl
  have hcond : ConditionHolds .CC s.pstate = !s.pstate.c := rfl
  rw [heval, hcond]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State)
    (hx16 : s.readReg64 (.gpr 16#5) ≠ 0#64) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) / s.readReg64 (.gpr 16#5) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 16#5) == 0#64) = false := beq_false_of_ne hx16
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hx1, hx2, BitVec.add_zero,
    Arm64.MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i9 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i9, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (i : Arm64.Instr)
    (hi : i = .ret (.gpr 30#5)) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hi
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem write64_CodeLoaded (base : BitVec 64)
    (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hload : (Arm64.Program.ofWords base words0.toList).CodeLoaded mem)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat 44 p) :
    (Arm64.Program.ofWords base words0.toList).CodeLoaded (mem.write64 (addr a) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨h1, h2, hcode⟩ := hload
  have hlen : (Arm64.Program.ofWords base words0.toList).code.length = 44 := by
    rw [ofWords_code_length, Array.length_toList, words0_size]
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hcode i hi
  have hi44 : i < 44 := by rw [← hlen]; exact hi
  have hbase_eq : (Arm64.Program.ofWords base words0.toList).base = base := rfl
  have hsub : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [hbase_eq, hlen] at h2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcode_in : Within base.toNat 44 (base + BitVec.ofNat 64 i) := by
    unfold Within; rw [hsub]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi44 _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hbase_eq, read8_write64_outside mem a hfit v _ (fun hw => hapart _ hw hcode_in)]
    exact hr
  · rw [perm_write64]; exact hp
  · exact isLazyFree_write64_false mem (addr a) _ v hl

/-! ## Execution Proof -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (okPath : Bool)
    (hpath : if okPath then genesisTimeMs m a ≤ timeMs m a else timeMs m a < genesisTimeMs m a)
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] ++
        (if okPath then
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩, ⟨true, addr a.out, 8⟩]
         else []) ∧
      project e f evs =
        { status := if okPath then Status.OK else Status.INVALID_OVERFLOW
          after := fun p => f.mem.read8 p
          reads := dataBytes e false evs
          writes := dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      evs.length = (if okPath then 9 else 6) ∧
      (okPath = true → ∀ q, f.mem.read8 q = (e.state.mem.write64 (addr a.out)
        (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a))).read8 q) ∧
      (okPath = false → ∀ q, f.mem.read8 q = m q) ∧
      (∀ q, ¬spec.writable m a q → f.mem.read8 q = m q) ∧
      (∀ q ∈ dataBytes e false evs, spec.readable m a q) ∧
      (∀ q ∈ dataBytes e true evs, spec.writable m a q) ∧
      Returned e f := by
  obtain ⟨_, hst_fit, _, hout_fit, _, hdur_nz⟩ := hentry
  obtain ⟨hprog, htb, hentryOff, hmk⟩ := hfix
  let s0 := e.state
  have hload : e.prog.CodeLoaded s0.mem := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [hentryOff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have htime_fit : Fits (a.store + STORE_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_TIME_MS; omega
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hadd_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS) := by
    simpa [STORE_TIME_MS] using addr_add_nat a.store 8 (by unfold Fits STORE_TIME_MS at htime_fit; omega)
  have hadd_gen : addr a.store + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_dur : addr a.store + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hcanR_time : s0.mem.canRead (addr (a.store + STORE_TIME_MS)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    refine hadm.readPerm _ ?_
    rw [addr_add_nat _ j (by unfold Fits at htime_fit; omega)]
    change Within a.store STORE_FIXED (addr (a.store + STORE_TIME_MS + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htime_fit; omega)]
    unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
  have hcanR_gen : s0.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    refine hadm.readPerm _ ?_
    rw [addr_add_nat _ j (by unfold Fits at hgen_fit; omega)]
    change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hgen_fit; omega)]
    unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
  have hcanR_dur : s0.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    refine hadm.readPerm _ ?_
    rw [addr_add_nat _ j (by unfold Fits at hdur_fit; omega)]
    change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdur_fit; omega)]
    unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
    change Within a.out 8 (addr (a.out + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
    omega
  have htime_nat : (BitVec.ofNat 64 (timeMs m a)).toNat = timeMs m a := by
    dsimp only [timeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hgen_nat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
    dsimp only [genesisTimeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    dsimp only [slotDurationMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  -- Step 0: ldr x2, [x0, #8]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog i0 s0 2#5 0#5 8#64 (addr (a.store + STORE_TIME_MS)) rfl (by decide)
    (by rw [hx0, hadd_time]) hcanR_time
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x2_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_x2_0]
    apply BitVec.eq_of_toNat_eq; dsimp only [timeMs]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.store + STORE_TIME_MS),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs 1#5 (by decide), hx1]
  -- Step 1: ldr x16, [x0, #16]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_ldr e.prog i1 s1 16#5 0#5 16#64 (addr (a.store + STORE_GENESIS_TIME_MS)) rfl (by decide)
    (by rw [hs1_x0, hadd_gen]) (by rw [hs1_mem]; exact hcanR_gen)
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x16_0, hs2_regs0⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs2_regs0 2#5 (by decide), hs1_x2]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_x16_0, hs1_mem]
    apply BitVec.eq_of_toNat_eq; dsimp only [genesisTimeMs]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.store + STORE_GENESIS_TIME_MS),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs0 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_regs0 1#5 (by decide), hs1_x1]
  -- Step 2: subs x2, x2, x16
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x2_0, hs3_c0, hs3_regs0⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_c : s3.pstate.c = decide (genesisTimeMs m a ≤ timeMs m a) := by
    rw [hs3_c0, hs2_x2, hs2_x16, htime_nat, hgen_nat]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs3_x2_0, hs2_x2, hs2_x16]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs0 0#5 (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs0 1#5 (by decide), hs2_x1]
  -- Step 3: b.lo #24
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by rw [words0_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs0⟩ := hst3
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr (a.store + STORE_TIME_MS), 8⟩] := by
    rw [hmk]; simp [mkEv, i0, dataAccesses, evalAddrMode, hx0, hadd_time]
  have hev1 : (e.mkEvent i1 s1).accesses = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
    rw [hmk]; simp [mkEv, i1, dataAccesses, evalAddrMode, hs1_x0, hadd_gen]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, i2, dataAccesses]
  have hev3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; simp [mkEv, i3, dataAccesses]
  cases okPath
  · -- Underflow path (`timeMs < genesisTimeMs`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpath
    have hc_false : s3.pstate.c = false := by rw [hs3_c]; exact decide_eq_false (by omega)
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      simp only [hs4_pc0, hc_false, Bool.not_false, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 4 (uf): mov x0, #4
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i9 := by
      rw [← dec9, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨9, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i9 s4 := ⟨_, rfl⟩
    have hst4 := step_i9 e.prog s4
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x0, hs5_regs0⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    -- Step 5 (uf): ret
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i10 := by
      rw [← dec10, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨10, by rw [words0_size]; decide⟩
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = ret e := by
      rw [hs5_regs0 30#5 (by decide), hs4_regs0 30#5, hs3_regs0 30#5 (by decide),
        hs2_regs0 30#5 (by decide), hs1_regs 30#5 (by decide)]; rfl
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i10 s5 := ⟨_, rfl⟩
    have hst5 := step_ret e.prog i10 rfl s5 (ret e) hs5_x30
    rw [← hf_eq] at hst5
    obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst5
    have hf_mem : f.mem = s0.mem := by rw [hf_mem0, hs5_mem]
    have hev4 : (e.mkEvent i9 s4).accesses = [] := by rw [hmk]; simp [mkEv, i9, dataAccesses]
    have hev5 : (e.mkEvent i10 s5).accesses = [] := by rw [hmk]; simp [mkEv, i10, dataAccesses]
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
       e.mkEvent i3 s3, e.mkEvent i9 s4, e.mkEvent i10 s5]
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      rw [hf_eq]; exact DWalk.last hs5_run hfetch5 rfl (by rw [← hf_eq, hf_run0, hs5_run])
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mkEv, isCall, i0, i1, i2, i3, i9, i10]
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_filter, List.mem_append] at hp
      rcases hp.1 with hp1 | hp2
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at htime_fit; omega)]
        change Within a.store STORE_FIXED (addr (a.store + STORE_TIME_MS + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htime_fit; omega)]
        unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hgen_fit; omega)]
        change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hgen_fit; omega)]
        unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp [dataBytes, hflat] at hp
    refine ⟨f, evs, hdwalk, ?_, ?_, by simp [evs], fun h => by simp at h,
      fun _ p => by rw [hf_mem, hadm.memory p],
      fun p _ => by rw [hf_mem, hadm.memory p], hreads_in, hwrites_in, ?_⟩
    · simpa using hflat
    · have hst0 : (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
        dsimp only [argReg]
        rw [hf_regs 0#5, hs5_x0]; decide
      dsimp only [project]
      rw [hst0, hcalls, hstk]; rfl
    · refine ⟨hf_pc, by rw [hf_sp0, hs5_sp], fun k hk1 hk2 => ?_, ?_⟩
      · dsimp only [argReg]
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 0 at this; omega
        rw [hf_regs _, hs5_regs0 _ hne0, hs4_regs0 _, hs3_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega),
          hs2_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 16 at this; omega),
          hs1_regs _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega)]
      · dsimp only [argReg]
        rw [hf_regs _, hs5_regs0 _ (by decide), hs4_regs0 _, hs3_regs0 _ (by decide),
          hs2_regs0 _ (by decide), hs1_regs _ (by decide)]
  · -- OK path (`genesisTimeMs ≤ timeMs`)
    simp only [↓reduceIte] at hpath
    have hc_true : s3.pstate.c = true := by rw [hs3_c]; exact decide_eq_true hpath
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      simp only [hs4_pc0, hc_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs0 0#5, hs3_x0]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [hs4_regs0 1#5, hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_regs0 2#5, hs3_x2]
    -- Step 4 (ok): ldr x16, [x0, #416]
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [← dec4, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨4, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_ldr e.prog i4 s4 16#5 0#5 416#64 (addr (a.store + STORE_SLOT_DURATION_MS)) rfl (by decide)
      (by rw [hs4_x0, hadd_dur]) (by rw [hs4_mem]; exact hcanR_dur)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16_0, hs5_regs0⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_x16_0, hs4_mem]
      apply BitVec.eq_of_toNat_eq; dsimp only [slotDurationMs]
      rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.store + STORE_SLOT_DURATION_MS),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
    have hs5_x16_nz : s5.readReg64 (.gpr 16#5) ≠ 0#64 := by
      rw [hs5_x16]
      intro h0
      apply hdur_nz
      have h0' := congrArg BitVec.toNat h0
      simpa [hdur_nat] using h0'
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_regs0 2#5 (by decide), hs4_x2]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by rw [hs5_regs0 1#5 (by decide), hs4_x1]
    -- Step 5 (ok): udiv x2, x2, x16
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [← dec5, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨5, by rw [words0_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s5 hs5_x16_nz
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x2_0, hs6_regs0⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hdiff_nat : (BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a)).toNat =
        timeMs m a - genesisTimeMs m a := by
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (timeMs m a) := by
        change (BitVec.ofNat 64 (genesisTimeMs m a)).toNat ≤ (BitVec.ofNat 64 (timeMs m a)).toNat
        rw [hgen_nat, htime_nat]; exact hpath
      rw [BitVec.toNat_sub_of_le hle_bv, htime_nat, hgen_nat]
    have hslot_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
      have ht_lt : timeMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m _
      have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
      omega
    have hs6_x2 : s6.readReg64 (.gpr 2#5) =
        BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs6_x2_0, hs5_x2, hs5_x16]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, hdiff_nat, hdur_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [hs6_regs0 1#5 (by decide), hs5_x1]
    -- Step 6 (ok): str x2, [x1]
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [← dec6, hs6_pc, hs6_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨6, by rw [words0_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s6 (addr a.out)
      (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a))
      hs6_x1 hs6_x2 (by rw [hs6_mem]; exact hcanW_o)
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs0⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s0.mem.write64 (addr a.out)
        (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) := by
      rw [hs7_mem0, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hload7 : e.prog.CodeLoaded s7.mem := by
      rw [hs7_mem, hprog]
      exact write64_CodeLoaded e.base s0.mem a.out _ hout_fit (by rw [← hprog]; exact hload)
        (fun p hw hc => hadm.dataApart p hw (by unfold image; rw [htb]; exact hc))
    -- Step 7 (ok): mov x0, #0
    have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      rw [← dec7, hs7_pc, hprog]
      exact fetch_word_at e.base words0 s7.mem (by rw [← hprog]; exact hload7) ⟨7, by rw [words0_size]; decide⟩
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s7
    rw [← hs8_eq] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x0, hs8_regs0⟩ := hst7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = s7.mem := hs8_mem0
    have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
    have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs7_sp]
    -- Step 8 (ok): ret
    have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
      rw [← dec8, hs8_pc, hs8_mem, hprog]
      exact fetch_word_at e.base words0 s7.mem (by rw [← hprog]; exact hload7) ⟨8, by rw [words0_size]; decide⟩
    have hs8_x30 : s8.readReg64 (.gpr 30#5) = ret e := by
      rw [hs8_regs0 30#5 (by decide), hs7_regs0 30#5, hs6_regs0 30#5 (by decide),
        hs5_regs0 30#5 (by decide), hs4_regs0 30#5, hs3_regs0 30#5 (by decide),
        hs2_regs0 30#5 (by decide), hs1_regs 30#5 (by decide)]; rfl
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
    have hst8 := step_ret e.prog i8 rfl s8 (ret e) hs8_x30
    rw [← hf_eq] at hst8
    obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst8
    have hf_mem : f.mem = s0.mem.write64 (addr a.out)
        (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) := by
      rw [hf_mem0, hs8_mem, hs7_mem]
    have hev4 : (e.mkEvent i4 s4).accesses = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
      rw [hmk]; simp [mkEv, i4, dataAccesses, evalAddrMode, hs4_x0, hadd_dur]
    have hev5 : (e.mkEvent i5 s5).accesses = [] := by rw [hmk]; simp [mkEv, i5, dataAccesses]
    have hev6 : (e.mkEvent i6 s6).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; simp [mkEv, i6, dataAccesses, evalAddrMode, hs6_x1]
    have hev7 : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
    have hev8 : (e.mkEvent i8 s8).accesses = [] := by rw [hmk]; simp [mkEv, i8, dataAccesses]
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8]
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
      rw [hf_eq]; exact DWalk.last hs8_run hfetch8 rfl (by rw [← hf_eq, hf_run0, hs8_run])
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
         ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mkEv, isCall, i0, i1, i2, i3, i4, i5, i6, i7, i8]
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
      · rw [hmk]; exact hs6_sp
      · rw [hmk]; exact hs7_sp
      · rw [hmk]; exact hs8_sp
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.mem_filter] at hp
      have hp' := hp.1
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
        show (true == false) = false from rfl, Bool.false_eq_true,
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hp'
      rcases hp' with hp1 | hp2 | hp3
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at htime_fit; omega)]
        change Within a.store STORE_FIXED (addr (a.store + STORE_TIME_MS + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htime_fit; omega)]
        unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hgen_fit; omega)]
        change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hgen_fit; omega)]
        unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp3
        rcases hp3 with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hdur_fit; omega)]
        change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS + j))
        unfold Within Lantern.Reference.addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdur_fit; omega)]
        unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp only [dataBytes, hflat, List.mem_filter] at hp
      have hp1 := hp.1
      simp only [List.filter_cons, show (false == true) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
      change Within a.out 8 (addr (a.out + j))
      unfold Within Lantern.Reference.addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
      omega
    have hunch : ∀ p, ¬spec.writable m a p → f.mem.read8 p = m p := by
      intro p hnw
      rw [hf_mem, read8_write64_outside s0.mem a.out hout_fit _ p hnw]
      exact hadm.memory p
    refine ⟨f, evs, hdwalk, ?_, ?_, by simp [evs], fun _ p => by rw [hf_mem],
      fun h => by simp at h, hunch, hreads_in, hwrites_in, ?_⟩
    · simpa using hflat
    · have hst0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
        dsimp only [argReg]
        rw [hf_regs 0#5, hs8_x0]; decide
      dsimp only [project]
      rw [hst0, hcalls, hstk]; rfl
    · refine ⟨hf_pc, by rw [hf_sp0, hs8_sp], fun k hk1 hk2 => ?_, ?_⟩
      · dsimp only [argReg]
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 0 at this; omega
        rw [hf_regs _, hs8_regs0 _ hne0, hs7_regs0 _, hs6_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega),
          hs5_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 16 at this; omega),
          hs4_regs0 _, hs3_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega),
          hs2_regs0 _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 16 at this; omega),
          hs1_regs _ (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change k = 2 at this; omega)]
      · dsimp only [argReg]
        rw [hf_regs _, hs8_regs0 _ (by decide), hs7_regs0 _, hs6_regs0 _ (by decide),
          hs5_regs0 _ (by decide), hs4_regs0 _, hs3_regs0 _ (by decide),
          hs2_regs0 _ (by decide), hs1_regs _ (by decide)]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  by_cases hlt : timeMs m a < genesisTimeMs m a
  · obtain ⟨f, evs, hdw, _, hproj, hsteps, _, hmem_ov, hunch, hr, hw, hret⟩ :=
      eval_fn e m a false hlt hentry hfix hadm
    refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hdw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      (fun _ p hs => by cases hs), fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, GetCurrentSlot.spec]; exact Nat.le_refl _,
      by simp [stepBound, hsteps], rfl⟩, hret⟩
    dsimp only [spec, GetCurrentSlot.spec]
    rw [result_underflow hlt]; rfl
  · have hle : genesisTimeMs m a ≤ timeMs m a := by omega
    obtain ⟨f, evs, hdw, _, hproj, hsteps, hmem_ok, _, hunch, hr, hw, hret⟩ :=
      eval_fn e m a true hle hentry hfix hadm
    refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hdw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      fun hne => by simp [Status.OK] at hne, fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, GetCurrentSlot.spec]; exact Nat.le_refl _,
      by simp [stepBound, hsteps], rfl⟩, hret⟩
    dsimp only [spec, GetCurrentSlot.spec]
    rw [result_ok hle hentry.2.2.2.2.2]
    have hslot_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
      have ht_lt : timeMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m _
      have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
      omega
    refine ⟨rfl, hslot_lt, ?_⟩
    have hm : (fun q => f.mem.read8 q) =
        (fun q => (e.state.mem.write64 (addr a.out)
          (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a))).read8 q) :=
      funext (hmem_ok rfl)
    rw [hm, readLE_write64 e.state.mem a.out _ hentry.2.2.2.1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]

private theorem u64At_eq_of_public {m₁ m₂ : Lantern.Reference.Memory} {a : Args} {off : Nat}
    (hwin : ∀ j < 8, spec.readable m₁ a (addr (a.store + off + j)))
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hb : ∀ j < 8, m₁ (addr (a.store + off + j)) = m₂ (addr (a.store + off + j)) :=
    fun j hj => hpub _ (hwin j hj) id
  simp only [u64At, readLE, byteAt]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0,
    show a.store + off + 1 = a.store + off + 1 from rfl, h1,
    show a.store + off + 1 + 1 = a.store + off + 2 from rfl, h2,
    show a.store + off + 2 + 1 = a.store + off + 3 from rfl, h3,
    show a.store + off + 3 + 1 = a.store + off + 4 from rfl, h4,
    show a.store + off + 4 + 1 = a.store + off + 5 from rfl, h5,
    show a.store + off + 5 + 1 = a.store + off + 6 from rfl, h6,
    show a.store + off + 6 + 1 = a.store + off + 7 from rfl, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hsame hpub ⟨evs₁, hdw₁, hr₁⟩ ⟨evs₂, hdw₂, hr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [hstk, himg]
  have hst_fit := hent₁.2.1
  have htime_eq : timeMs m₁ a = timeMs m₂ a := by
    apply u64At_eq_of_public (off := STORE_TIME_MS)
    · intro j hj
      dsimp only [spec, GetCurrentSlot.spec, readable, Within, Lantern.Reference.addr]
      have hlt : a.store + STORE_TIME_MS + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold STORE_TIME_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
    · exact hpub
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a := by
    apply u64At_eq_of_public (off := STORE_GENESIS_TIME_MS)
    · intro j hj
      dsimp only [spec, GetCurrentSlot.spec, readable, Within, Lantern.Reference.addr]
      have hlt : a.store + STORE_GENESIS_TIME_MS + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold STORE_GENESIS_TIME_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
    · exact hpub
  by_cases hlt : timeMs m₁ a < genesisTimeMs m₁ a
  · have hlt₂ : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hlt
    obtain ⟨f₁', evs₁', hdw₁', hflat₁, hproj₁, hlen₁, _⟩ := eval_fn e₁ m₁ a false hlt hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂', hdw₂', hflat₂, hproj₂, hlen₂, _⟩ := eval_fn e₂ m₂ a false hlt₂ hent₂ hfix₂ hadm₂
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
    rw [hr₁, hr₂, hproj₁, hproj₂]
    simp only [dataBytes, hflat₁, hflat₂, hfilt_eq, hlen₁, hlen₂, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.filter_cons, beq_self_eq_true, List.filter_nil, and_self]
  · have hle₁ : genesisTimeMs m₁ a ≤ timeMs m₁ a := by omega
    have hle₂ : genesisTimeMs m₂ a ≤ timeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hle₁
    obtain ⟨f₁', evs₁', hdw₁', hflat₁, hproj₁, hlen₁, _⟩ := eval_fn e₁ m₁ a true hle₁ hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂', hdw₂', hflat₂, hproj₂, hlen₂, _⟩ := eval_fn e₂ m₂ a true hle₂ hent₂ hfix₂ hadm₂
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
    rw [hr₁, hr₂, hproj₁, hproj₂]
    simp only [dataBytes, hflat₁, hflat₂, hfilt_eq, hlen₁, hlen₂, ↓reduceIte, and_self]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000⟩
  let base : BitVec 64 := 0x1000#64
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if p = addr (a.store + STORE_SLOT_DURATION_MS) then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let sp : BitVec 64 := 0x40000#64
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write
    1#5 (addr a.out)).write 30#5 0x50000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := sp
      pc := base
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { base := base
      prog := prog
      textBytes := 44
      calleeName := fun _ => ""
      state := s
      stackBytes := 0
      mkEvent := mkEv
      entryOffset := 0 }
  have hlen : prog.code.length = 44 := by decide
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi44 : i < 44 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi44 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hdur_nz : slotDurationMs (fun p => mem.read8 p) a ≠ 0 := by
    have hnot_code : ¬(base.toNat ≤ (addr (a.store + STORE_SLOT_DURATION_MS)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS)).toNat < base.toNat + prog.code.length) := by
      rw [hlen]
      change ¬(0x1000 ≤ (addr (a.store + STORE_SLOT_DURATION_MS)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS)).toNat < 0x1000 + 44)
      simp only [addr, BitVec.toNat_ofNat, a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS]
      omega
    have hcell : mem.cells (addr (a.store + STORE_SLOT_DURATION_MS)) = some (some Perm.ro, 1#8) := by
      dsimp only [mem]
      rw [ite_eq_right hnot_code, ite_eq_left rfl]
    have hread : mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 := by
      simp [Arm64.Memory.read8, hcell]
    have hbyte0 : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      simp [byteAt, hread]; decide
    have hu : slotDurationMs (fun p => mem.read8 p) a =
        (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat +
          256 * readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS + 1) 7 := rfl
    rw [hu, hbyte0]
    omega
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by unfold Fits; decide,
    by unfold Apart STORE_FIXED STORE_CONFIG CONFIG_SIZE; simp only [a]; omega,
    hdur_nz⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
        unfold image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 44 at hc
        omega
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 44); omega
        by_cases heq : p = addr (a.store + STORE_SLOT_DURATION_MS)
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]; rw [ite_eq_right hnot_code, ite_eq_left heq]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            rw [ite_eq_right hnot_code, ite_eq_right heq, ite_eq_left (by simpa [STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] using hp)]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 44); omega
        have hne_dur : p ≠ addr (a.store + STORE_SLOT_DURATION_MS) := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [addr, BitVec.toNat_ofNat, a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] at this
          omega
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED) := by
          unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hne_dur, hnot_ro, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_get_current_slot
