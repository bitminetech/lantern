import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternModels.X86_64.lantern_compute_epoch_at_slotImage
import LanternModels.X86_64.lantern_get_current_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_compute_epoch_at_slot.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_current_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.X86_64.lantern_compute_epoch_at_slot.equal` across the tail jump at `+0x4`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_current_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_current_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

def stepBound : Memory → Args → Nat := fun _ _ => 7

private def i0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
private def i4 (disp : Val) : Instr := ⟨.jmp (.rel disp), 5⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some (i4 disp)
  | _ => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xc7, 0x30,
    0xe9,
    UInt8.ofNat disp.toNat,
    UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16),
    UInt8.ofNat (disp.toNat >>> 24)
  ]

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 9 := rfl
private theorem bytes0_size : bytes0.size = 9 := rfl

def combinedFetch (disp callerBase calleeBase : Val) (p : Preset) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp) (instrAt disp) callerBase s with
  | some i => some i
  | none => Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage calleeBase
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p) s

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 9#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    canonical calleeBase = true ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase calleeBase
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size ∧
    (∀ q, (q - calleeBase).toNat <
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q →
      ¬((q - calleeBase).toNat <
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size)) ∧
    e.fetch = combinedFetch disp e.base calleeBase p ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p) mem)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    n < (linkedBytes disp).size := by
  by_cases hlt : n < 9
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem decodeAt_lt {bs : ByteArray} {off : Nat} {ins : Instr}
    (hsz : bs.size = 13)
    (h : Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt bs off = some ins) :
    off < 13 := by
  unfold Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt at h
  rw [hsz] at h
  simp only [↓reduceIte] at h
  by_cases h0 : off = 0 ∧ bs[0]! = 0x48 ∧ bs[1]! = 0x8b ∧ bs[2]! = 0x07; · omega
  by_cases h3 : off = 3 ∧ bs[3]! = 0x48 ∧ bs[4]! = 0xc1 ∧ bs[5]! = 0xe8; · omega
  by_cases h7 : off = 7 ∧ bs[7]! = 0x48 ∧ bs[8]! = 0x89 ∧ bs[9]! = 0x06; · omega
  by_cases h10 : off = 10 ∧ bs[10]! = 0x31 ∧ bs[11]! = 0xc0; · omega
  by_cases h12 : off = 12 ∧ bs[12]! = 0xc3; · omega
  simp [h0, h3, h7, h10, h12] at h

private theorem callee_fetch_off_lt {base : Val} {p : Preset} {s : Cpu} {i : Instr}
    (hf : Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage base
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p) s = some i) :
    (s.rip - base).toNat < (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size := by
  have hsize : (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size = 13 :=
    Lantern.X86_64.lantern_compute_epoch_at_slot.size_presetBytes p
  rw [hsize]
  unfold Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage at hf
  dsimp only at hf
  cases hd : Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p) (s.rip - base).toNat with
  | none =>
    rw [hd] at hf
    simp [Bind.bind, Option.bind] at hf
  | some ins => exact decodeAt_lt hsize hd

private theorem fetchAt_callee_lift
    (disp base calleeBase : Val) (p : Preset)
    (hdisj : ∀ q, (q - base).toNat < bytes0.size →
      ¬((q - calleeBase).toNat <
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p).size))
    (s : Cpu) (i : Instr)
    (hf : Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage calleeBase
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p) s = some i) :
    combinedFetch disp base calleeBase p s = some i := by
  have hmemC := callee_fetch_off_lt hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hnr, hnc]

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rdi + 48#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 48#64 = 48#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) 48#64 s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + 48#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]; exact trunc_q _
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jmp (.rel disp), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
    simp [X86.step, hstop, Cpu.setRipChecked, hcanon]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private def presetVariant : Preset → Lantern.Models.X86_64.lantern_compute_epoch_at_slot.Variant
  | .mainnet => ⟨none, .mainnet, some .phase0, 0⟩
  | .minimal => ⟨none, .minimal, some .phase0, 1⟩

private theorem presetVariant_mem (p : Preset) :
    presetVariant p ∈ Lantern.Models.X86_64.lantern_compute_epoch_at_slot.variants := by
  cases p <;> decide

private theorem presetVariant_preset (p : Preset) : (presetVariant p).preset = p := by
  cases p <;> rfl

private theorem presetVariant_bytes (p : Preset) :
    Lantern.X86_64.lantern_compute_epoch_at_slot.variantBytes (presetVariant p) =
      Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p := by
  cases p <;> rfl

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length = 7 ∧
      HoldsU64 f.mem.read a.out (ref a.preset m a.state) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
  rcases hCalleePreset with ⟨htext, heo, hval, calleeBase, hdisp, hCalleeCanon,
    hCalleeValid, hCalleeAuth, hCalleeDisj, hfetch, hload⟩
  let disp := calleeBase - (e.base + 9#64)
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hBaseAdm.pc, heo]
  have hrdi : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList])
  have hloadPair : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset) e.cpu.mem := by
    simpa [hload] using hBaseAdm.loaded
  obtain ⟨hloadCaller, hloadCallee⟩ := hloadPair
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base e.cpu 0 i0 hloadCaller hpc0 rfl
      (by rw [linkedBytes_size]; decide)]
  let s1 := X86.step i0 e.cpu
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrdi1, hother1⟩ := step_i0 e.cpu hBaseAdm.live
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
    change (X86.step i0 e.cpu).rip = _
    rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded (linkedBytes disp) e.base s1.mem := by
    change bytesLoaded (linkedBytes disp) e.base (X86.step i0 e.cpu).mem
    rw [hmem1]; exact hloadCaller
  have hf1 : e.fetch s1 = some (i4 disp) := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s1 4 (i4 disp) hload1 hpc1 rfl
      (by rw [linkedBytes_size]; dsimp only [i4]; omega)]
  have hrip_cb : s1.rip + 5#64 + disp = calleeBase := by
    rw [hpc1]; change e.base + BitVec.ofNat 64 4 + 5#64 + (calleeBase - (e.base + 9#64)) = calleeBase
    bv_omega
  have hcanon_cb : canonical (s1.rip + 5#64 + disp) = true := by
    rw [hrip_cb]; exact hCalleeCanon
  let s2 := X86.step (i4 disp) s1
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_jmp_rel s1 disp 5 hlive1 hcanon_cb
  have hmem2_eq : s2.mem = e.cpu.mem := hmem2.trans hmem1
  have hrip2_eq : s2.rip = calleeBase := hrip2.trans hrip_cb
  have hdf2_eq : s2.flags.df = e.cpu.flags.df := hdf2.trans hdf1
  have hs2_rdi : s2.regs.get .rdi = addr (a.state + 48) := by
    have h1 : s2.regs.get .rdi = s1.regs.get .rdi := by dsimp only [s2, i4]; rw [hregs2]
    rw [h1, hrdi1, hrdi]
    apply BitVec.eq_of_toNat_eq
    have hfitS : Fits a.state (beaconStateMinBytes a.preset) := hentry.2.1
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Fits at hfitS
    have h1 : a.state < 2 ^ 64 := by omega
    have h2 : a.state + 48 < 2 ^ 64 := by omega
    have h3 : (48#64 : Val).toNat = 48 := rfl
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h3,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    have h1 : s2.regs.get .rsi = s1.regs.get .rsi := by dsimp only [s2, i4]; rw [hregs2]
    rw [h1, hother1 .rsi (by decide), hrsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    have h1 : s2.regs.get .rsp = s1.regs.get .rsp := by dsimp only [s2, i4]; rw [hregs2]
    rw [h1, hother1 .rsp (by decide)]
  have hs2_saved : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rdi := by intro heq; subst heq; simp [sysvCalleeSaved] at hg
    have h1 : s2.regs.get g = s1.regs.get g := by dsimp only [s2, i4]; rw [hregs2]
    rw [h1, hother1 g hne]
  have hloadC : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded calleeBase
      (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset) s2.mem := by
    rw [hmem2_eq]; exact hloadCallee
  have hdisjCode : ∀ q, (q - e.base).toNat < bytes0.size →
      ¬((q - calleeBase).toNat <
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset).size) :=
    fun q hq => hCalleeDisj q (by simpa [code, htext] using hq)
  have hAgree : ∀ s i,
      Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset) s = some i →
      e.fetch s = some i := by
    intro s i hf
    rw [hfetch]
    exact fetchAt_callee_lift disp e.base calleeBase a.preset hdisjCode s i hf
  -- Callee invocation
  let cArgs : Lantern.Reference.ComputeEpochAtSlot.Args := ⟨a.preset, a.state + 48, a.out⟩
  have hcEnt : Lantern.Reference.ComputeEpochAtSlot.spec.entry s2.mem.read cArgs := by
    rcases hentry with ⟨hs8, hsFit, ho8, hoFit, hApart⟩
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Fits at hsFit hoFit
    unfold Apart at hApart
    dsimp only [Lantern.Reference.ComputeEpochAtSlot.spec, Fits, Apart, cArgs]
    refine ⟨by omega, ho8, by omega, hoFit, ?_⟩
    rcases hApart with h1 | h2
    · right; omega
    · left; omega
  let eC : Contract.Env :=
    { base := calleeBase
      textSize := (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset).size
      fetch := Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset)
      loaded := Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset)
      valid := Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase calleeBase
        (Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes a.preset).size
      calleeName := e.calleeName
      cpu := s2
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hcanon2 : canonical (s2.mem.readSize .q (s2.regs.get .rsp)) = true := by
    rw [hmem2_eq, hs2_rsp]; exact hBaseAdm.returnCanonical
  have hCImg : Lantern.X86_64.lantern_compute_epoch_at_slot.HasImage eC (presetVariant a.preset) := by
    dsimp only [Lantern.X86_64.lantern_compute_epoch_at_slot.HasImage]
    rw [presetVariant_bytes]
    exact ⟨rfl, rfl, Iff.rfl, fun _ => Iff.rfl, rfl⟩
  have hcAdm : Lantern.X86_64.lantern_compute_epoch_at_slot.machine.admissible
      eC s2.mem.read cArgs := by
    refine ⟨⟨⟨presetVariant a.preset, presetVariant_mem a.preset, hCImg⟩, ?_, rfl⟩,
      ⟨presetVariant a.preset, presetVariant_mem a.preset, presetVariant_preset a.preset, hCImg⟩⟩
    refine
      { valid := hCalleeValid
        loaded := hloadC
        live := hlive2
        pc := by simpa [eC] using hrip2_eq
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.ComputeEpochAtSlot.argList]
        argFit := by
          intro x hx
          dsimp only [cArgs, Lantern.Reference.ComputeEpochAtSlot.argList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
          rcases hx with rfl | rfl
          · have := hentry.2.1; unfold Fits at this; omega
          · have := hentry.2.2.2.1; unfold Fits at this; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.ComputeEpochAtSlot.argList, sysvArgRegs, addr] using hs2_rdi
          | 1 => simpa [eC, cArgs, Lantern.Reference.ComputeEpochAtSlot.argList, sysvArgRegs, addr] using hs2_rsi
          | _ + 2 => change _ < 2 at hi; omega
        direction := by rw [hdf2_eq]; exact hBaseAdm.direction
        aligned := by rw [hs2_rsp]; exact hBaseAdm.aligned
        stackFits := by
          rw [hs2_rsp]
          have hsf := hBaseAdm.stackFits
          rw [hbound] at hsf
          exact hsf
        returnCanonical := hcanon2
        stackApart := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            have hb8 : e.bound = 8 := by rw [hbound]; rfl
            rw [hb8]; simpa [eC, hs2_rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc
            exact (hCalleeAuth p hc).2.2 (hBaseAdm.stackPerm p hp').2
          · change ¬Within (a.state + 48) 8 p
            have hr := (hBaseAdm.stackApart p hp').2.1
            change ¬Within a.state (beaconStateMinBytes a.preset) p at hr
            have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
            unfold Within at hr ⊢; omega
          · exact (hBaseAdm.stackApart p hp').2.2
        dataApart := fun p hp hc => (hCalleeAuth p hc).2.2 (hBaseAdm.writePerm p hp).2
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            have hb8 : e.bound = 8 := by rw [hbound]; rfl
            rw [hb8]; simpa [eC, hs2_rsp] using hp
          exact hBaseAdm.stackPerm p hp'
        readPerm := fun p hp => by
          apply hBaseAdm.readPerm p
          change Within a.state (beaconStateMinBytes a.preset) p
          change Within (a.state + 48) 8 p at hp
          have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
          unfold Within at hp ⊢; omega
        writePerm := fun p hp => hBaseAdm.writePerm p hp }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_compute_epoch_at_slot.equal eC s2.mem.read cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  obtain ⟨sc1, sc2, sc3, sc4, sc5, _, hsc1, hsc2, hsc3, hsc4, _, hrunC0, hclC0,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sc2_rsi, sc1_rsp, sc2_rsp, sc3_rsp, sc4_rsp⟩ :=
    Lantern.X86_64.lantern_compute_epoch_at_slot.exec_run hcEnt hcAdm
  obtain ⟨htrC_eq, hfc_eq⟩ := closes_unique hrunC hclC hrunC0 hclC0
  -- Lift Run to caller fetch & prepend (e.cpu.rip, i0), (s1.rip, i4 disp)
  have hrunC_lifted : Run e.fetch s2 trC fc := run_mono hAgree hrunC
  let trace : List (Val × Instr) := (e.cpu.rip, i0) :: (s1.rip, i4 disp) :: trC
  have hrun2 : Run e.fetch s2 trC fc := hrunC_lifted
  have hrun1 : Run e.fetch s1 ((s1.rip, i4 disp) :: trC) fc :=
    .step hlive1 hf1 hrun2
  have hrun : Run e.fetch e.cpu trace fc :=
    .step hBaseAdm.live hf0 hrun1
  have hcl : closes 0 trace = true := by
    dsimp only [trace]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl), hclC]
  have hlen : trace.length = 7 := by
    simp [trace, htrC_eq]
  have hs2_read : s2.mem.read = m := by
    rw [hmem2_eq]; exact funext hBaseAdm.memory
  have href_eq : ref a.preset m a.state =
      Lantern.Reference.ComputeEpochAtSlot.ref a.preset (u64At s2.mem.read (a.state + 48)) := by
    rw [ref_eq_computeEpochAtSlot, hs2_read]; rfl
  have hOut : HoldsU64 fc.mem.read a.out (ref a.preset m a.state) := by
    rw [href_eq]; exact hGC.result.2
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fc.mem.read p = m p := by
    intro p hnw hnst
    have h1 := hGC.unchanged p hnw (fun h => h) (fun hst => by
      change Contract.stack eC p at hst
      have hp' : stack e p := by
        unfold stack stackLow at hst ⊢
        have hb8 : e.bound = 8 := by rw [hbound]; rfl
        rw [hb8]; simpa [eC, hs2_rsp] using hst
      exact hnst hp')
    dsimp only [project] at h1
    rw [h1, hmem2_eq, hBaseAdm.memory]
  have hOk : (fc.regs.get .rax).toNat = Status.OK := by
    simpa [project] using hGC.result.1
  have hret : Returned e fc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hRetC.1
      change fc.rip = s2.mem.readSize .q (s2.regs.get .rsp) at h1
      simpa [hmem2_eq, hs2_rsp] using h1
    · have h1 := hRetC.2.1
      change fc.regs.get .rsp = s2.regs.get .rsp + 8 at h1
      simpa [hs2_rsp] using h1
    · intro g hg
      have h1 := hRetC.2.2.1 g hg
      change fc.regs.get g = s2.regs.get g at h1
      rw [h1, hs2_saved g hg]
    · have h1 := hRetC.2.2.2
      change fc.flags.df = false at h1
      exact h1
  -- Trace observations
  have htr_map : trace.map Prod.snd =
      [i0, i4 disp,
       Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
       Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset,
       Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
       Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
       Lantern.X86_64.lantern_compute_epoch_at_slot.inst4] := by
    dsimp only [trace]
    rw [htrC_eq]
    rfl
  have hobs : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i4 disp),
       (s2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0),
       (sc1, Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset),
       (sc2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst2),
       (sc3, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3),
       (sc4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4)] := by
    rw [htr_map]
    simp only [observe, s1, s2]
    change [(e.cpu, i0), (X86.step i0 e.cpu, i4 disp),
      (s2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0),
      (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst0 s2,
        Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset),
      (X86.step (Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset)
        (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst0 s2),
        Lantern.X86_64.lantern_compute_epoch_at_slot.inst2),
      (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst2
        (X86.step (Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset)
          (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst0 s2)),
        Lantern.X86_64.lantern_compute_epoch_at_slot.inst3),
      (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst3
        (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst2
          (X86.step (Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset)
            (X86.step Lantern.X86_64.lantern_compute_epoch_at_slot.inst0 s2))),
        Lantern.X86_64.lantern_compute_epoch_at_slot.inst4)] = _
    rw [hsc1, hsc2, hsc3, hsc4]
  have hs2_rdi' : s2.regs.get .rdi = e.cpu.regs.get .rdi + 48#64 := by
    rw [hs2_rdi, hrdi]
    apply BitVec.eq_of_toNat_eq
    have hfitS : Fits a.state (beaconStateMinBytes a.preset) := hentry.2.1
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Fits at hfitS
    have h1 : a.state < 2 ^ 64 := by omega
    have h2 : a.state + 48 < 2 ^ 64 := by omega
    have h3 : (48#64 : Val).toNat = 48 := rfl
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h3,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hretFilt := ret_accesses_filtered e sc4
    Lantern.X86_64.lantern_compute_epoch_at_slot.inst4 rfl
    (by rw [hb8]; omega) (by rw [hb8]; omega) (sc4_rsp.trans hs2_rsp)
  have ha_i0 : accessOf i0 e.cpu = [] := rfl
  have ha_i4 : accessOf (i4 disp) s1 = [] := rfl
  have ha_ci0 : accessOf Lantern.X86_64.lantern_compute_epoch_at_slot.inst0 s2 =
      [⟨false, s2.regs.get .rdi, 8⟩] := by
    simp [accessOf, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
      Lantern.Models.X86_64.dataAccesses, Lantern.Models.X86_64.operandAccess, Ea.offset]
  have ha_ci1 : accessOf (Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset) sc1 = [] := by
    simp [accessOf, Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
      Lantern.Models.X86_64.dataAccesses, Lantern.Models.X86_64.operandAccess]
  have ha_ci2 : accessOf Lantern.X86_64.lantern_compute_epoch_at_slot.inst2 sc2 =
      [⟨true, sc2.regs.get .rsi, 8⟩] := by
    simp [accessOf, Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
      Lantern.Models.X86_64.dataAccesses, Lantern.Models.X86_64.operandAccess, Ea.offset]
  have ha_ci3 : accessOf Lantern.X86_64.lantern_compute_epoch_at_slot.inst3 sc3 = [] := by
    simp [accessOf, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
      Lantern.Models.X86_64.dataAccesses, Lantern.Models.X86_64.operandAccess]
  have hobs_split : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i4 disp),
       (s2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0),
       (sc1, Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 a.preset),
       (sc2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst2),
       (sc3, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3)] ++
      [(sc4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4)] := by
    rw [hobs]; rfl
  have hret0 : dataBytes e false [(sc4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4)] = [] := by
    simpa [dataBytes, accessList] using hretFilt.1
  have hret1 : dataBytes e true [(sc4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4)] = [] := by
    simpa [dataBytes, accessList] using hretFilt.2
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_split, dataBytes_append, hret0, List.append_nil]
    simp [dataBytes, accessList, ha_i0, ha_i4, ha_ci0, ha_ci1, ha_ci2, ha_ci3,
      Lantern.Models.X86_64.DataAccess.addresses, hs2_rdi']
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_split, dataBytes_append, hret1, List.append_nil]
    have hsc2_rsi' : sc2.regs.get .rsi = e.cpu.regs.get .rsi := by
      change sc2.regs.get .rsi = addr a.out at sc2_rsi
      rw [sc2_rsi, hrsi]
    simp [dataBytes, accessList, ha_i0, ha_i4, ha_ci0, ha_ci1, ha_ci2, ha_ci3,
      Lantern.Models.X86_64.DataAccess.addresses, hsc2_rsi']
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · cases a.preset <;> rfl
    · rfl
    · rfl
    · rfl
  have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
    rw [hobs]
    apply stackUse_eq_of_const
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8
        rw [hother1 .rsp (by decide)]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8
        rw [hs2_rsp]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - sc1.regs.get .rsp).toNat = 8
        rw [sc1_rsp, hs2_rsp]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - sc2.regs.get .rsp).toNat = 8
        rw [sc2_rsp, hs2_rsp]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - sc3.regs.get .rsp).toNat = 8
        rw [sc3_rsp, hs2_rsp]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - sc4.regs.get .rsp).toNat = 8
        rw [sc4_rsp, hs2_rsp]; bv_omega
    · simp
  exact ⟨fc, trace, hrun, hcl, hlen, hOut, hUnch, hOk, hret, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨⟨_, hadm_base, hbound⟩, hCalleePreset⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hOut, hUnch, hOk, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hadm_base hbound hCalleePreset hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ⟨by simp [project, hOk], by simp only [project]; exact hOut⟩
      writes := ?_
      reads := ?_
      unchanged := fun p hnw _ hnst => by simp only [project]; exact hUnch p hnw hnst
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp only [project, hcalls] at hc; cases hc
      stack := by simp only [project, hstack]; exact Nat.le_refl _
      steps := by simp only [project, hlen, stepBound]; exact Nat.le_refl _
      effects := by simp only [project]; trivial }
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hrsi : e.cpu.regs.get .rsi = addr a.out := by
      simpa [argsList, sysvArgRegs] using hadm_base.argValues 1 (by simp [argsList])
    rw [hrsi]
    left
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    unfold Within
    have hfit : Fits a.out 8 := hentry.2.2.2.1
    have hout64 : a.out < 2 ^ 64 := by unfold Fits at hfit; omega
    have hk64 : k < 2 ^ 64 := by omega
    have hsum64 : a.out + k < 2 ^ 64 := by unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hout64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum64]
    omega
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hrdi : e.cpu.regs.get .rdi = addr a.state := by
      simpa [argsList, sysvArgRegs] using hadm_base.argValues 0 (by simp [argsList])
    rw [hrdi]
    left
    show Within a.state (beaconStateMinBytes a.preset) (addr a.state + 48#64 + BitVec.ofNat 64 k)
    unfold Within
    have hfit : Fits a.state (beaconStateMinBytes a.preset) := hentry.2.1
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hst64 : a.state < 2 ^ 64 := by unfold Fits at hfit; omega
    have hk64 : k < 2 ^ 64 := by omega
    have h48_64 : a.state + 48 < 2 ^ 64 := by unfold Fits at hfit; omega
    have hsum64 : a.state + 48 + k < 2 ^ 64 := by unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt h48_64,
      Nat.mod_eq_of_lt hsum64, show (48#64 : Val).toNat = 48 from rfl]
    omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ent1 ent2 adm1 adm2 hpub _ hexec1 hexec2
  change Lantern.Proofs.X86_64.Contract.Env at e1 e2
  rcases adm1 with ⟨⟨_, hadm1_base, hbound1⟩, hCP1⟩
  rcases adm2 with ⟨⟨_, hadm2_base, hbound2⟩, hCP2⟩
  obtain ⟨f1', trace1, hrun1, hcl1, hlen1, _, _, _, _, hreads1, hwrites1, hcalls1, hstack1⟩ :=
    eval_fn e1 m1 a hadm1_base hbound1 hCP1 ent1
  obtain ⟨f2', trace2, hrun2, hcl2, hlen2, _, _, _, _, hreads2, hwrites2, hcalls2, hstack2⟩ :=
    eval_fn e2 m2 a hadm2_base hbound2 hCP2 ent2
  rcases hexec1 with ⟨tr1, htr1, htrc1, rfl⟩
  rcases hexec2 with ⟨tr2, htr2, htrc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htr1 htrc1 hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique htr2 htrc2 hrun2 hcl2
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, hargs⟩
  have hsame_rdi : e1.cpu.regs.get .rdi = e2.cpu.regs.get .rdi :=
    hargs .rdi (by simp [sysvArgRegs])
  have hsame_rsi : e1.cpu.regs.get .rsi = e2.cpu.regs.get .rsi :=
    hargs .rsi (by simp [sysvArgRegs])
  have hfilt_eq : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e1 p) = decide (code e2 p) := by
      rw [decide_eq_decide]; simp [code, hbase, hts]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hsame_rdi]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hsame_rsi]; exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2]
  · simp only [project, hlen1, hlen2]

/-! ## Non-vacuity witness -/

section Witness

private def wBase : Val := 0x10000#64
private def wCalleeBase : Val := 0x10100#64
private def wDisp : Val := wCalleeBase - (wBase + 9#64)
private def wCallerBytes : ByteArray := linkedBytes wDisp
private def wCalleeBytes : ByteArray :=
  Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes .minimal
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000⟩
private def wRsp : Val := 0x400008#64

private def wMem : Mem :=
  { bytes :=
      ((List.range wCallerBytes.size).map fun i => (wBase + BitVec.ofNat 64 i, wCallerBytes[i]!.toBitVec)) ++
      ((List.range wCalleeBytes.size).map fun i => (wCalleeBase + BitVec.ofNat 64 i, wCalleeBytes[i]!.toBitVec)) }

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.state, rsi := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp wBase wCalleeBase .minimal
    loaded := fun mem => bytesLoaded wCallerBytes wBase mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wCalleeBase wCalleeBytes mem
    valid := True
    calleeName := fun _ => ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
        executable := fun p =>
          (p - wBase).toNat < bytes0.size ∨ (p - wCalleeBase).toNat < wCalleeBytes.size }
    bound := 8
    entryOffset := 0 }

private theorem wLoaded : bytesLoaded wCallerBytes wBase wMem ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wCalleeBase wCalleeBytes wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, fun j hj => ?_⟩
  · have hDec : ∀ j : Fin wCallerBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCallerBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wCallerBytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCalleeBytes.size,
        wMem.read (wCalleeBase + BitVec.ofNat 64 j.val) = wCalleeBytes[j.val]!.toBitVec := by decide
    exact hDec ⟨j, hj⟩

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, by decide, by decide,
    by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase wCalleeBase; decide,
    ?_, ?_, rfl, rfl⟩
  · intro q hq
    refine ⟨trivial, Or.inr hq, ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8)
    have hq' : (q - 0x10100#64).toNat < 13 := hq
    unfold Within wArgs wRsp; dsimp only
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hcode
    unfold code wEnv wBase at hcode; dsimp only at hcode
    rw [bytes0_size] at hcode
    change ¬(q - 0x10100#64).toNat < 13
    bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · show entry wM wArgs
    unfold entry Fits Apart beaconStateMinBytes wArgs
    decide
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (by change (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hs; exact hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬Within wArgs.state (beaconStateMinBytes wArgs.preset) p
        unfold Within wArgs beaconStateMinBytes; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_current_epoch

namespace Lantern.X86_64.lantern_get_current_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCurrentEpoch.Args :=
  Lantern.Proofs.X86_64.lantern_get_current_epoch.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetCurrentEpoch.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_current_epoch.stepBound

abbrev equal :
    Lantern.Reference.GetCurrentEpoch.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_current_epoch.equal

abbrev publicTrace :
    Lantern.Reference.GetCurrentEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_current_epoch.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetCurrentEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_current_epoch.nonVacuity

end Lantern.X86_64.lantern_get_current_epoch
