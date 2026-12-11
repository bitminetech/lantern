import LanternReference.ComputeStartSlotAtEpoch
import LanternReference.GetBlockRootAtSlot
import LanternReference.GetBlockRoot
import LanternModels.X86_64.lantern_compute_start_slot_at_epochImage
import LanternModels.X86_64.lantern_get_block_root_at_slotImage
import LanternModels.X86_64.lantern_get_block_rootImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_compute_start_slot_at_epoch.Equal
import LanternProofs.X86_64.lantern_get_block_root_at_slot.Equal
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_block_root` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.X86_64.lantern_compute_start_slot_at_epoch.equal` at `+0x15` and
`Lantern.X86_64.lantern_get_block_root_at_slot.equal` at `+0x2d`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_block_root

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_block_root
open Lantern.Reference
open Lantern.Reference.GetBlockRoot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBlockRoot.spec
abbrev argsList := Lantern.Reference.GetBlockRoot.argsList

def stepBound (m : Memory) (a : Args) : Nat :=
  match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
  | none => 16
  | some slotVal =>
    if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) then
      if u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
          GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then 39
      else 32
    else 28

private abbrev c1Bytes (p : Preset) : ByteArray :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.presetBytes p
private abbrev c1InstrAt (p : Preset) :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.instrAt p
private abbrev c2Bytes (p : Preset) : ByteArray :=
  Lantern.X86_64.lantern_get_block_root_at_slot.presetBytes p
private def c2OffJA : Preset → Nat
  | .mainnet => 0x19
  | .minimal => 0x16

private def c2OffAnd : Preset → Nat
  | .mainnet => 0x1b
  | .minimal => 0x18

private def c2TailOff : Preset → Nat
  | .mainnet => 0x22
  | .minimal => 0x1c

private def c2ErrOff : Preset → Nat
  | .mainnet => 0x43
  | .minimal => 0x3d

private abbrev c2InstrAt (p : Preset) :=
  Lantern.X86_64.lantern_get_block_root_at_slot.instrAt p

private abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i04 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi false), 4⟩
private abbrev i08 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rdx false), 5⟩
private abbrev i0d : Instr := ⟨.mov .q (.reg .rdi false) (.reg .rsi false), 3⟩
private abbrev i10 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i15 (d1 : Val) : Instr := ⟨.call (.rel d1), 5⟩
private abbrev i1a : Instr := ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩
private abbrev i1d : Instr := ⟨.jcc .ne 0x13#64, 2⟩
private abbrev i1f : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp }), 4⟩
private abbrev i23 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i28 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i2d (d2 : Val) : Instr := ⟨.call (.rel d2), 5⟩
private abbrev i32 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i36 : Instr := ⟨.ret, 1⟩

def instrAt (d1 d2 : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x08 => some i08
  | 0x0d => some i0d
  | 0x10 => some i10
  | 0x15 => some (i15 d1)
  | 0x1a => some i1a
  | 0x1d => some i1d
  | 0x1f => some i1f
  | 0x23 => some i23
  | 0x28 => some i28
  | 0x2d => some (i2d d2)
  | 0x32 => some i32
  | 0x36 => some i36
  | _    => none

def linkedBytes (d1 d2 : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xec, 0x28,
    0x48, 0x89, 0x3c, 0x24,
    0x48, 0x89, 0x54, 0x24, 0x08,
    0x48, 0x89, 0xf7,
    0x48, 0x8d, 0x74, 0x24, 0x10,
    0xe8, UInt8.ofNat d1.toNat, UInt8.ofNat (d1.toNat >>> 8),
      UInt8.ofNat (d1.toNat >>> 16), UInt8.ofNat (d1.toNat >>> 24),
    0x48, 0x85, 0xc0,
    0x75, 0x13,
    0x48, 0x8b, 0x3c, 0x24,
    0x48, 0x8d, 0x74, 0x24, 0x10,
    0x48, 0x8b, 0x54, 0x24, 0x08,
    0xe8, UInt8.ofNat d2.toNat, UInt8.ofNat (d2.toNat >>> 8),
      UInt8.ofNat (d2.toNat >>> 16), UInt8.ofNat (d2.toNat >>> 24),
    0x48, 0x83, 0xc4, 0x28,
    0xc3
  ]

private theorem bytes0_size : bytes0.size = 55 := rfl
private theorem linkedBytes_size (d1 d2 : Val) : (linkedBytes d1 d2).size = 55 := rfl
private theorem c1Bytes_size (p : Preset) : (c1Bytes p).size = 28 := by cases p <;> decide
private theorem c2Bytes_size (p : Preset) :
    (c2Bytes p).size = match p with | .mainnet => 73 | .minimal => 67 := by cases p <;> decide
private theorem c2Bytes_size_m : (c2Bytes .mainnet).size = 73 := by decide
private theorem c2Bytes_size_n : (c2Bytes .minimal).size = 67 := by decide

def combinedFetch (d1 d2 base c1Base c2Base : Val) (p : Preset) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s with
  | some i => some i
  | none =>
    match fetchAt (c1Bytes p) (c1InstrAt p) c1Base s with
    | some i => some i
    | none => fetchAt (c2Bytes p) (c2InstrAt p) c2Base s

def fnDataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | _ => dataAccesses i s

def fnAccessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (fnDataAccesses i s).getD []

def fnAccessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => fnAccessOf x.2 x.1

def fnDataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Lantern.Reference.Address :=
  (((fnAccessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (code e p))

def fnProject (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := fnDataBytes e false obs
    writes := fnDataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

def fnExec (e : Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ run = fnProject e f trace

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ c1Base c2Base : Val,
    let d1 := c1Base - (e.base + 26#64)
    let d2 := c2Base - (e.base + 50#64)
    d1 = (d1.setWidth 32).signExtend 64 ∧
    d2 = (d2.setWidth 32).signExtend 64 ∧
    canonical c1Base = true ∧
    canonical c2Base = true ∧
    e.calleeName c1Base = "lantern_compute_start_slot_at_epoch" ∧
    e.calleeName c2Base = "lantern_get_block_root_at_slot" ∧
    (∀ q, (q - c1Base).toNat < (c1Bytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c2Base).toNat < (c2Bytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - c1Base).toNat < (c1Bytes p).size)) ∧
    (∀ q, code e q → ¬((q - c2Base).toNat < (c2Bytes p).size)) ∧
    (∀ q, (q - c1Base).toNat < (c1Bytes p).size → ¬((q - c2Base).toNat < (c2Bytes p).size)) ∧
    e.fetch = combinedFetch d1 d2 e.base c1Base c2Base p ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes d1 d2) e.base mem ∧
      bytesLoaded (c1Bytes p) c1Base mem ∧
      bytesLoaded (c2Bytes p) c2Base mem)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset
    exec := fnExec }

/-! ## Image Fetch, Trace Closing & Step Helpers -/

private theorem run_append {fetch : Cpu → Option Instr} {a b c : Cpu}
    {tr1 tr2 : List (Val × Instr)}
    (h1 : Run fetch a tr1 b) (h2 : Run fetch b tr2 c) :
    Run fetch a (tr1 ++ tr2) c :=
  match h1 with
  | .nil _ => h2
  | .step hlive hf hrest => .step hlive hf (run_append hrest h2)

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {d1 d2 : Val} {n : Nat} {i : Instr} (h : instrAt d1 d2 n = some i) :
    n < (linkedBytes d1 d2).size := by
  by_cases hlt : n < 55
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem c1InstrAt_lt {p : Preset} {n : Nat} {i : Instr} (h : c1InstrAt p n = some i) :
    n < (c1Bytes p).size := by
  rw [c1Bytes_size]
  by_cases hlt : n < 28
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c1InstrAt, Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.instrAt] at h

private theorem fetchAt_c1_agree (d1 d2 base c1Base c2Base : Val) (p : Preset)
    (hdisj : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c1Base).toNat < (c1Bytes p).size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt (c1Bytes p) (c1InstrAt p) c1Base s = some i) :
    combinedFetch d1 d2 base c1Base c2Base p s = some i := by
  have hmemC : (s.rip - c1Base).toNat < (c1Bytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : c1InstrAt p (s.rip - c1Base).toNat with
    | none => rw [hi] at hf; cases hf
    | some _ => exact c1InstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size, ← bytes0_size]; exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some _ => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_c2_agree (d1 d2 base c1Base c2Base : Val) (p : Preset)
    (hdisj02 : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c2Base).toNat < (c2Bytes p).size))
    (hdisj12 : ∀ q, (q - c1Base).toNat < (c1Bytes p).size → ¬((q - c2Base).toNat < (c2Bytes p).size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt (c2Bytes p) (c2InstrAt p) c2Base s = some i) :
    combinedFetch d1 d2 base c1Base c2Base p s = some i := by
  have hmemC : (s.rip - c2Base).toNat < (c2Bytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : c2InstrAt p (s.rip - c2Base).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins =>
      rw [hi] at hf; dsimp only at hf
      split at hf
      · rename_i hcond
        have hle : (s.rip - c2Base).toNat ≤ (c2Bytes p).size := by
          have := hcond.1; omega
        cases p <;> rw [c2Bytes_size] at hle ⊢ <;> dsimp only at hle
        · by_cases hlt : (s.rip - c2Base).toNat < 73
          · exact hlt
          · have heq73 : (s.rip - c2Base).toNat = 73 := by omega
            rw [heq73] at hi
            have hnone : c2InstrAt .mainnet 73 = none := by decide
            exact absurd hi (by rw [hnone]; simp)
        · by_cases hlt : (s.rip - c2Base).toNat < 67
          · exact hlt
          · have heq67 : (s.rip - c2Base).toNat = 67 := by omega
            rw [heq67] at hi
            have hnone : c2InstrAt .minimal 67 = none := by decide
            exact absurd hi (by rw [hnone]; simp)
      · cases hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size, ← bytes0_size]; exact fun hc => hdisj02 s.rip hc hmemC
  have hnc1 : ¬((s.rip - c1Base).toNat < (c1Bytes p).size) :=
    fun hc => hdisj12 s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some _ => exact absurd (instrAt_lt hi) hncode
  have hc1None : fetchAt (c1Bytes p) (c1InstrAt p) c1Base s = none := by
    unfold fetchAt; dsimp only
    cases hi : c1InstrAt p (s.rip - c1Base).toNat with
    | none => rfl
    | some _ => exact absurd (c1InstrAt_lt hi) hnc1
  simp [combinedFetch, hcallerNone, hc1None, hf]

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil => intro d1 d2 h1 _; simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1; simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hret : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hret, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

private theorem fnDataBytes_eq_nil_of_no_access (e : Env) (b : Bool) (l : List (Cpu × Instr))
    (h : ∀ x ∈ l, (fnAccessOf x.2 x.1).all (fun da => da.write != b) = true) :
    fnDataBytes e b l = [] := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hfilt : (fnAccessOf x.2 x.1).filter (·.write == b) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      have ha' := List.all_eq_true.mp hx a ha
      cases hw : a.write <;> cases b <;> simp_all
    rw [show x :: rest = [x] ++ rest from rfl, fnDataBytes_append, hr, List.append_nil]
    simp [fnDataBytes, fnAccessList, hfilt]

private theorem fnRet_filtered_ok (e : Env) (s : Cpu) (ins : Instr) (hret : ins = ⟨.ret, 1⟩)
    (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, ins)] = [] := by
  subst hret
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, accessOf] using
    (ret_accesses_filtered e s ⟨.ret, 1⟩ rfl hbound hbound_lt hrsp).1

private theorem fnRet_filtered_sub (e : Env) (s : Cpu) (ins : Instr) (hret : ins = ⟨.ret, 1⟩)
    (hsub : ∀ j < 8, stack e (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    fnDataBytes e false [(s, ins)] = [] ∧ fnDataBytes e true [(s, ins)] = [] := by
  subst hret
  have hacc : fnAccessOf ⟨.ret, 1⟩ s = [⟨false, s.regs.get .rsp, 8⟩] := rfl
  refine ⟨?_, ?_⟩
  · unfold fnDataBytes fnAccessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc, List.filter_cons,
      List.filter_nil, beq_self_eq_true, ↓reduceIte, DataAccess.addresses, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp [hsub j hj]
  · simp [fnDataBytes, fnAccessList, hacc]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i00 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i00 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i32 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i32 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rsp (s : Cpu) (disp : Val) (src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_load_rsp (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_rdi_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0d s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rsi ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0d s =
      (s.setReg .q .rdi (s.getReg .q .rsi)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_lea_rsi_rsp16 (s : Cpu) (i : Instr) (hi : i = i10 ∨ i = i23) (hlive : s.ms = none) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 16#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      (s.setReg .q .rsi (s.regs.get .rsp + 16#64)).setRip (s.rip + 5#64) := by
    rcases hi with rfl | rfl <;>
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_test_rax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i1a s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.regs.get .rax == 0#64) ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i1a s =
      let res := Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hand : Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax) = s.regs.get .rax := by
    rw [getReg_q, BitVec.and_self, trunc_q]
  rw [hand]
  simp [Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult, Value.isZero]

private theorem step_jcc_ne (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + 0x13#64) = true) :
    let s' := X86.step i1d s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 else s.rip + 2#64 + 0x13#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step i1d s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzf]
    rw [heq]; exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step i1d s = s.setRip (s.rip + 2#64 + 0x13#64) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRipChecked, hcanon]; rfl
    rw [heq]; exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem readN_eq_of_bytes_eq (m1 m2 : Mem) (p : Val) (hfit : Fits p.toNat 8)
    (hbytes : ∀ j < 8, m1.read (p + BitVec.ofNat 64 j) = m2.read (p + BitVec.ofNat 64 j)) :
    m1.readN p 8 = m2.readN p 8 := by
  have ha : addr p.toNat = p := by
    apply BitVec.eq_of_toNat_eq; simp [addr, Lantern.Reference.addr]
  apply BitVec.eq_of_toNat_eq
  have h1 := readN_toNat_eq_readLE m1 m1.read p.toNat 8 (fun _ => rfl) (by unfold Fits at hfit; omega) (by decide)
  have h2 := readN_toNat_eq_readLE m2 m2.read p.toNat 8 (fun _ => rfl) (by unfold Fits at hfit; omega) (by decide)
  rw [ha] at h1 h2
  rw [h1, h2]
  suffices ∀ w off, w ≤ 8 → off + w ≤ 8 →
      readLE m1.read (p.toNat + off) w = readLE m2.read (p.toNat + off) w by
    simpa using this 8 0 (by omega) (by omega)
  intro w
  induction w with
  | zero => intro _ _ _; rfl
  | succ w ih =>
    intro off hw hoff
    have iht := ih (off + 1) (by omega) (by omega)
    unfold readLE
    have hb : byteAt m1.read (p.toNat + off) = byteAt m2.read (p.toNat + off) := by
      unfold byteAt
      have ha' : addr (p.toNat + off) = p + BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq; simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
      rw [ha', hbytes off (by omega)]
    rw [hb, Nat.add_assoc, iht]

private theorem readN_of_write_bytes (m0 mem : Mem) (p v : Val) (hfit : Fits p.toNat 8)
    (hbytes : ∀ j < 8, m0.read (p + BitVec.ofNat 64 j) = ((v >>> (8 * j)).setWidth 8)) :
    m0.readN p 8 = v := by
  have hm1 : ∀ j < 8, m0.read (p + BitVec.ofNat 64 j) =
      (mem.writeN (addr p.toNat) v 8).read (p + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hbytes j hj]
    have heqAddr : p + BitVec.ofNat 64 j = addr (p.toNat + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    rw [heqAddr]
    exact (writeN_read_inside mem v 8 p.toNat hfit j hj).symm
  have hread_eq : m0.readN p 8 = (mem.writeN (addr p.toNat) v 8).readN p 8 :=
    readN_eq_of_bytes_eq m0 (mem.writeN (addr p.toNat) v 8) p hfit hm1
  rw [hread_eq]
  have ha : addr p.toNat = p := by
    apply BitVec.eq_of_toNat_eq; simp [addr, Lantern.Reference.addr]
  apply BitVec.eq_of_toNat_eq
  have h3 := readN_toNat_eq_readLE (mem.writeN (addr p.toNat) v 8) (mem.writeN (addr p.toNat) v 8).read p.toNat 8
    (fun _ => rfl) (by unfold Fits at hfit; omega) (by decide)
  have h4 := readLE_writeN mem p.toNat 8 v hfit (by decide)
  rw [ha] at h3 h4
  rw [ha, h3, h4,
    show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
    Nat.mod_eq_of_lt v.isLt]

private theorem stack_b8 (eC : Contract.Env) (hB8 : eC.bound = 8)
    (_hsf : eC.bound ≤ (eC.cpu.regs.get .rsp).toNat + 8 ∧ (eC.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 8) :
    stack eC (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  unfold stack stackLow; rw [hB8]; bv_omega

/-! ## Callee 1 Concrete Trace Characterization (`lantern_compute_start_slot_at_epoch`) -/

private def c1_i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def c1_i3 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def c1_i6 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.shiftLimit p))), 4⟩
private def c1_i10 : Instr := ⟨.jcc .ne 10#64, 2⟩
private def c1_i12 (p : Preset) : Instr :=
  ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.log2SlotsPerEpoch p))), 4⟩
private def c1_i16 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def c1_i19 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def c1_i21 : Instr := ⟨.ret, 1⟩
private def c1_i22 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def c1_i27 : Instr := ⟨.ret, 1⟩

private theorem c1_trace_info (eC : Contract.Env) (mC : Memory) (aC : ComputeStartSlotAtEpoch.Args)
    (hImg : Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.HasImage eC
      ⟨none, aC.preset, some .phase0, if aC.preset = .mainnet then 0 else 1⟩)
    (hAdm : Admissible (ComputeStartSlotAtEpoch.argList aC)
      (ComputeStartSlotAtEpoch.spec.readable mC aC)
      (ComputeStartSlotAtEpoch.spec.writable mC aC) eC mC)
    (hEnt : ComputeStartSlotAtEpoch.spec.entry mC aC)
    (hB8 : eC.bound = 8)
    {fc : Cpu} {tr : List (Val × Instr)}
    (hrun : Run eC.fetch eC.cpu tr fc) (hcl : closes 0 tr = true) :
    let epVal := u64At mC aC.epoch
    let isOv := epVal >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset ≠ 0
    tr.length = (if isOv then 6 else 8) ∧
    fc.ms = none ∧
    (∀ obs, obs = observe eC.cpu (tr.map Prod.snd) →
      (∀ x ∈ obs, (∀ q ∈ (fnAccessOf x.2 x.1).flatMap DataAccess.addresses,
        Within aC.epoch 8 q ∨ Within aC.out 8 q ∨
        (∃ j < 8, q = eC.cpu.regs.get .rsp + BitVec.ofNat 64 j)) ∧
        (eC.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
      ((obs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun q => !(decide ((q - eC.cpu.regs.get .rsp).toNat < 8))) =
        (List.range 8).map (fun k => eC.cpu.regs.get .rdi + BitVec.ofNat 64 k) ∧
      ((obs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == true)).flatMap
          DataAccess.addresses) =
        (if isOv then [] else (List.range 8).map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k)) ∧
      calls eC obs = []) := by
  -- Step through c1's 6 or 8 instructions directly using `closes_unique`
  rcases hImg with ⟨hts, heo, hfetch, hloaded, hvalid⟩
  have hload0 : bytesLoaded (c1Bytes aC.preset) eC.base eC.cpu.mem := by
    have heq : Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.presetBytes aC.preset = c1Bytes aC.preset := rfl
    rw [heq] at hloaded
    exact hloaded ▸ hAdm.loaded
  have hpc0 : eC.cpu.rip = eC.base + BitVec.ofNat 64 0 := by simpa [heo] using hAdm.pc
  have hrdi : eC.cpu.regs.get .rdi = addr aC.epoch := by
    have h := hAdm.argValues 0 (by simp [ComputeStartSlotAtEpoch.argList])
    simpa [ComputeStartSlotAtEpoch.argList, sysvArgRegs, addr] using h
  have hrsi : eC.cpu.regs.get .rsi = addr aC.out := by
    have h := hAdm.argValues 1 (by simp [ComputeStartSlotAtEpoch.argList])
    simpa [ComputeStartSlotAtEpoch.argList, sysvArgRegs, addr] using h
  have hrsp_eq : ∀ s : Cpu, s.regs.get .rsp = eC.cpu.regs.get .rsp →
      (eC.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat = 8 := by
    intro s hs; rw [hs, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hfetch_at : ∀ s off ins, s.mem = eC.cpu.mem → s.rip = eC.base + BitVec.ofNat 64 off →
      c1InstrAt aC.preset off = some ins → off + ins.len ≤ 28 → eC.fetch s = some ins := by
    intro s off ins hmem hrip hins hfit
    rw [hfetch]
    exact fetchAt_of_loaded (c1Bytes aC.preset) (c1InstrAt aC.preset) eC.base s off ins
      (hmem ▸ hload0) hrip hins (by rw [c1Bytes_size]; exact hfit) (by omega)
  have hf0 : eC.fetch eC.cpu = some c1_i0 :=
    hfetch_at eC.cpu 0 c1_i0 rfl hpc0 rfl (by decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step c1_i0 eC.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { eC.cpu with
      regs := eC.cpu.regs.set .rax (BitVec.ofNat 64 (u64At mC aC.epoch))
      rip := eC.base + BitVec.ofNat 64 3 } := by
    rw [hs1_raw]; dsimp only [c1_i0]
    rw [X86.step_mov_reg_mem (len := 3) .q .rax _ hAdm.live rfl]
    have hEa : Ea.addr { base := some .rdi } eC.cpu (eC.cpu.rip + BitVec.ofNat 64 3) = addr aC.epoch := by
      simp [Ea.addr, Ea.offset, hrdi]
    have hread := readSize_q_eq_ofNat_u64At eC.cpu.mem mC aC.epoch hAdm.memory hEnt.2.2.1
    rw [hEa, hread, hpc0, BitVec.add_assoc]
    simp [Value.writeView]
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hAdm.live
  have hs1_mem : s1.mem = eC.cpu.mem := by rw [hs1_eq]
  have hs1_rip : s1.rip = eC.base + BitVec.ofNat 64 3 := by rw [hs1_eq]
  have hs1_rsp : s1.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs1_eq, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs1_rsi : s1.regs.get .rsi = addr aC.out := by
    rw [hs1_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsi
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs1_eq, Regs.get_set_same]
  have hf1 : eC.fetch s1 = some c1_i3 :=
    hfetch_at s1 3 c1_i3 hs1_mem hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step c1_i3 s1 := ⟨_, rfl⟩
  have hstep1 : X86.step c1_i3 s1 = (s1.setReg .q .rcx (s1.getReg .q .rax)).setRip (s1.rip + 3#64) := by
    simp [X86.step, Cpu.stopped, hs1_live, c1_i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have hs2_live : s2.ms = none := by rw [hs2_raw, hstep1]; exact hs1_live
  have hs2_mem : s2.mem = eC.cpu.mem := by rw [hs2_raw, hstep1]; exact hs1_mem
  have hs2_rip : s2.rip = eC.base + BitVec.ofNat 64 6 := by
    rw [hs2_raw, hstep1, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_rsp : s2.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs2_raw, hstep1, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs1_rsp
  have hs2_rsi : s2.regs.get .rsi = addr aC.out := by
    rw [hs2_raw, hstep1, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs1_rsi
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs2_raw, hstep1, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs1_rax
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs2_raw, hstep1, Cpu.setRip_regs, setReg_q_same, getReg_q, hs1_rax]
  have hf2 : eC.fetch s2 = some (c1_i6 aC.preset) :=
    hfetch_at s2 6 (c1_i6 aC.preset) hs2_mem hs2_rip rfl (by cases aC.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (c1_i6 aC.preset) s2 := ⟨_, rfl⟩
  have hcnt6 : Flags.shiftCount .q (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.shiftLimit aC.preset)) =
      ComputeStartSlotAtEpoch.shiftLimit aC.preset := by
    cases aC.preset <;> decide
  have hsh6 : (BitVec.ofNat 64 (u64At mC aC.epoch) >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset) =
      BitVec.ofNat 64 (u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : u64At mC aC.epoch < 2 ^ 64 := ComputeStartSlotAtEpoch.u64At_lt mC aC.epoch
    have hlt2 : u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2]
  have hstep2 := X86.step_shift_reg_nonzero (len := 4) .shr .q .rcx
    (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.shiftLimit aC.preset)) hs2_live
    (by rw [hcnt6]; cases aC.preset <;> decide)
  have hs3_eq : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset))
      flags := Flags.shiftFlags .shr .q (s2.getReg .q .rcx)
        (BitVec.ofNat 64 (u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset))
        (ComputeStartSlotAtEpoch.shiftLimit aC.preset)
        (s2.oracle.bits s2.oracle.cursor) (s2.oracle.bits (s2.oracle.cursor + 1))
        (s2.oracle.bits (s2.oracle.cursor + 2)) s2.flags
      oracle := { s2.oracle with cursor := s2.oracle.cursor + 3 }
      rip := eC.base + BitVec.ofNat 64 10 } := by
    rw [hs3_raw]; dsimp only [c1_i6]; rw [hstep2]
    have hgc : s2.getReg .q .rcx = BitVec.ofNat 64 (u64At mC aC.epoch) := (getReg_q s2 .rcx).trans hs2_rcx
    have hrip3 : s2.rip + BitVec.ofNat 64 4 = eC.base + BitVec.ofNat 64 10 := by
      rw [hs2_rip, BitVec.add_assoc]; rfl
    simp only [hcnt6, hgc, trunc_q, hsh6, hrip3]
    rfl
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = eC.cpu.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_rip : s3.rip = eC.base + BitVec.ofNat 64 10 := by rw [hs3_eq]
  have hs3_rsp : s3.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs3_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs2_rsp
  have hs3_rsi : s3.regs.get .rsi = addr aC.out := by
    rw [hs3_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs2_rsi
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs3_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs2_rax
  have hs3_zf : s3.flags.zf = decide (u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset = 0) := by
    rw [hs3_eq]; dsimp only [Flags.shiftFlags, Flags.fromResult, Value.isZero]
    have hlt2 : u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (ComputeStartSlotAtEpoch.u64At_lt mC aC.epoch)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h0 := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hlt2] using h0
    · intro h; simp [h]
  have hf3 : eC.fetch s3 = some c1_i10 :=
    hfetch_at s3 10 c1_i10 hs3_mem hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step c1_i10 s3 := ⟨_, rfl⟩
  have hcan22 : canonical (s3.rip + 2#64 + 10#64) = true := by
    rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofNat 64 10 + (2#64 + 10#64) = BitVec.ofNat 64 22 from rfl]
    exact bytesLoaded_canonical_at hload0 22 (by rw [c1Bytes_size]; decide)
  have hstep3 : X86.step c1_i10 s3 =
      if s3.flags.zf then s3.setRip (s3.rip + 2#64) else s3.setRip (s3.rip + 2#64 + 10#64) := by
    have hstop : s3.stopped = false := by simp [Cpu.stopped, hs3_live]
    by_cases hzf : s3.flags.zf = true
    · simp [X86.step, hstop, c1_i10, Cc.eval, hzf]
    · have hzff : s3.flags.zf = false := Bool.eq_false_iff.mpr hzf
      simp [X86.step, hstop, c1_i10, Cc.eval, hzff, Cpu.setRipChecked, hcan22]; rfl
  have hs4_live : s4.ms = none := by rw [hs4_raw, hstep3]; split <;> exact hs3_live
  have hs4_mem : s4.mem = eC.cpu.mem := by rw [hs4_raw, hstep3]; split <;> exact hs3_mem
  have hs4_rsp : s4.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rsp
  have hs4_rsi : s4.regs.get .rsi = addr aC.out := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rsi
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (u64At mC aC.epoch) := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rax
  by_cases hov : u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset ≠ 0
  · -- Overflow path (6 instructions)
    have hzf_f : s3.flags.zf = false := by rw [hs3_zf]; exact decide_eq_false hov
    have hs4_rip : s4.rip = eC.base + BitVec.ofNat 64 22 := by
      rw [hs4_raw, hstep3, hzf_f, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hf4 : eC.fetch s4 = some c1_i22 :=
      hfetch_at s4 22 c1_i22 hs4_mem hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step c1_i22 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = { s4 with
        regs := s4.regs.set .rax 4#64
        rip := eC.base + BitVec.ofNat 64 27 } := by
      rw [hs5_raw]; dsimp only [c1_i22]
      rw [X86.step_mov_reg_imm (len := 5) .d .rax 4#64 hs4_live]
      simp [Value.writeView, Value.trunc, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_live
    have hs5_mem : s5.mem = eC.cpu.mem := by rw [hs5_eq]; exact hs4_mem
    have hs5_rip : s5.rip = eC.base + BitVec.ofNat 64 27 := by rw [hs5_eq]
    have hs5_rsp : s5.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs5_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs4_rsp
    have hf5 : eC.fetch s5 = some c1_i27 :=
      hfetch_at s5 27 c1_i27 hs5_mem hs5_rip rfl (by decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step c1_i27 s5 := ⟨_, rfl⟩
    have hcanonRet : canonical (s5.readMem .q (s5.regs.get .rsp)) = true := by
      change canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true
      rw [hs5_mem, hs5_rsp]; exact hAdm.returnCanonical
    have hrun' : Run eC.fetch eC.cpu
        [(eC.cpu.rip, c1_i0), (s1.rip, c1_i3), (s2.rip, c1_i6 aC.preset),
         (s3.rip, c1_i10), (s4.rip, c1_i22), (s5.rip, c1_i27)] s6 :=
      .step hAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸
        .step hs2_live hf2 (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸
          .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸ .nil s6))))))
    have hcl' : closes 0 [(eC.cpu.rip, c1_i0), (s1.rip, c1_i3), (s2.rip, c1_i6 aC.preset),
        (s3.rip, c1_i10), (s4.rip, c1_i22), (s5.rip, c1_i27)] = true := by
      simp [closes, isReturn, isCall, c1_i0, c1_i3, c1_i6, c1_i10, c1_i22, c1_i27]
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    have hfc_live : fc.ms = none := by rw [hs6_raw]; exact (step_ret s5 hs5_live hcanonRet).1
    simp only [eq_true hov, ↓reduceIte]
    refine ⟨rfl, hfc_live, fun obs hobs => ?_⟩
    have hobs_eq : obs = [(eC.cpu, c1_i0), (s1, c1_i3), (s2, c1_i6 aC.preset),
        (s3, c1_i10), (s4, c1_i22), (s5, c1_i27)] := by
      rw [hobs]; simp only [observe, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    rw [hobs_eq]
    have ha0 : fnAccessOf c1_i0 eC.cpu = [⟨false, eC.cpu.regs.get .rdi, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c1_i0, Ea.offset]
    have ha1 : fnAccessOf c1_i3 s1 = [] := rfl
    have ha2 : fnAccessOf (c1_i6 aC.preset) s2 = [] := rfl
    have ha3 : fnAccessOf c1_i10 s3 = [] := rfl
    have ha4 : fnAccessOf c1_i22 s4 = [] := rfl
    have ha5 : fnAccessOf c1_i27 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun q hq => ?_, Nat.le_of_eq (hrsp_eq _ rfl)⟩
        rw [ha0] at hq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact Or.inl (by rw [hrdi]; exact within_of_add hEnt.2.2.1 hj)
      · exact ⟨fun _ h => by simp [ha1] at h, Nat.le_of_eq (hrsp_eq _ hs1_rsp)⟩
      · exact ⟨fun _ h => by simp [ha2] at h, Nat.le_of_eq (hrsp_eq _ hs2_rsp)⟩
      · exact ⟨fun _ h => by simp [ha3] at h, Nat.le_of_eq (hrsp_eq _ hs3_rsp)⟩
      · exact ⟨fun _ h => by simp [ha4] at h, Nat.le_of_eq (hrsp_eq _ hs4_rsp)⟩
      · refine ⟨fun q hq => ?_, Nat.le_of_eq (hrsp_eq _ hs5_rsp)⟩
        rw [ha5] at hq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr ⟨j, hj, by rw [hs5_rsp]⟩)
    · have hnotin : ∀ j < 8, ¬(∃ k < 8, eC.cpu.regs.get .rdi + BitVec.ofNat 64 j =
          eC.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
        intro j hj ⟨k, hk, heq⟩
        have hst : stack eC (eC.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
          unfold stack stackLow; rw [hB8]
          have : (eC.cpu.regs.get .rsp + BitVec.ofNat 64 k - (eC.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat = k := by
            bv_omega
          rw [this]; omega
        exact (hAdm.stackApart _ hst).2.1 (by
          rw [← heq, hrdi]; exact within_of_add hEnt.2.2.1 hj)
      have hfiltx : ((List.range 8).map (fun k => eC.cpu.regs.get .rdi + BitVec.ofNat 64 k)).filter
          (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) =
          (List.range 8).map (fun k => eC.cpu.regs.get .rdi + BitVec.ofNat 64 k) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hlt
        exact hnotin j hj ⟨(eC.cpu.regs.get .rdi + BitVec.ofNat 64 j - eC.cpu.regs.get .rsp).toNat, hlt, by bv_omega⟩
      have hfiltRsp : ((List.range 8).map (fun k => s5.regs.get .rsp + BitVec.ofNat 64 k)).filter
          (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not]
        rw [hs5_rsp]; bv_omega
      simp only [ha0, ha1, ha2, ha3, ha4, ha5,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        List.nil_append, List.cons_append, List.append_nil,
        show (false == false) = true from rfl, ↓reduceIte]
      rw [List.filter_append, DataAccess.addresses, DataAccess.addresses, hfiltx, hfiltRsp, List.append_nil]
    · simp only [ha0, ha1, ha2, ha3, ha4, ha5,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        List.append_nil,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · -- Success path (8 instructions)
    have hnoOv : u64At mC aC.epoch >>> ComputeStartSlotAtEpoch.shiftLimit aC.preset = 0 :=
      Classical.not_not.mp hov
    have hzf_t : s3.flags.zf = true := by rw [hs3_zf]; exact decide_eq_true hnoOv
    have hs4_rip : s4.rip = eC.base + BitVec.ofNat 64 12 := by
      rw [hs4_raw, hstep3, hzf_t, hs3_rip, BitVec.add_assoc]; rfl
    have hf4 : eC.fetch s4 = some (c1_i12 aC.preset) :=
      hfetch_at s4 12 (c1_i12 aC.preset) hs4_mem hs4_rip rfl (by cases aC.preset <;> decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (c1_i12 aC.preset) s4 := ⟨_, rfl⟩
    have hcnt12 : Flags.shiftCount .q (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.log2SlotsPerEpoch aC.preset)) =
        ComputeStartSlotAtEpoch.log2SlotsPerEpoch aC.preset := by
      cases aC.preset <;> decide
    have hstep4 := X86.step_shift_reg_nonzero (len := 4) .shl .q .rax
      (BitVec.ofNat 8 (ComputeStartSlotAtEpoch.log2SlotsPerEpoch aC.preset)) hs4_live
      (by rw [hcnt12]; cases aC.preset <;> decide)
    have hs5_live : s5.ms = none := by
      rw [hs5_raw]; dsimp only [c1_i12]; rw [hstep4]; exact hs4_live
    have hs5_mem : s5.mem = eC.cpu.mem := by
      rw [hs5_raw]; dsimp only [c1_i12]; rw [hstep4]; exact hs4_mem
    have hs5_rip : s5.rip = eC.base + BitVec.ofNat 64 16 := by
      rw [hs5_raw]; dsimp only [c1_i12]; rw [hstep4]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
    have hs5_rsp : s5.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs5_raw]; dsimp only [c1_i12]; rw [hstep4]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs4_rsp
    have hs5_rsi : s5.regs.get .rsi = addr aC.out := by
      rw [hs5_raw]; dsimp only [c1_i12]; rw [hstep4]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs4_rsi
    have hf5 : eC.fetch s5 = some c1_i16 :=
      hfetch_at s5 16 c1_i16 hs5_mem hs5_rip rfl (by decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step c1_i16 s5 := ⟨_, rfl⟩
    have hs6_eq : s6 = { s5 with
        mem := s5.mem.writeN (addr aC.out) (s5.getReg .q .rax) 8
        rip := eC.base + BitVec.ofNat 64 19 } := by
      rw [hs6_raw]; dsimp only [c1_i16]
      rw [X86.step_mov_mem_reg (len := 3) .q _ .rax hs5_live rfl]
      simp [Ea.addr, Ea.offset, hs5_rsi, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_live : s6.ms = none := by rw [hs6_eq]; exact hs5_live
    have hs6_rip : s6.rip = eC.base + BitVec.ofNat 64 19 := by rw [hs6_eq]
    have hs6_rsp : s6.regs.get .rsp = eC.cpu.regs.get .rsp := by rw [hs6_eq]; exact hs5_rsp
    have hs6_mem_code : bytesLoaded (c1Bytes aC.preset) eC.base s6.mem := by
      rw [hs6_eq]; dsimp only; rw [hs5_mem]
      have hdisjW : ∀ k < (c1Bytes aC.preset).size,
          ¬Within aC.out 8 (eC.base + BitVec.ofNat 64 k) := by
        intro k hk hw
        have hk28 : k < 28 := by rw [← c1Bytes_size aC.preset]; exact hk
        have hc : code eC (eC.base + BitVec.ofNat 64 k) := by
          unfold code; rw [hts, c1Bytes_size]; bv_omega
        exact hAdm.dataApart _ hw hc
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      have hnw := hdisjW k.val k.isLt
      have hfitO : Fits aC.out 8 := hEnt.2.2.2.1
      rw [writeN_read_outside_within _ _ 8 aC.out hfitO _ hnw]
      exact (hload0.2 k).2
    have hf6 : eC.fetch s6 = some c1_i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded (c1Bytes aC.preset) (c1InstrAt aC.preset) eC.base s6 19 c1_i19
        hs6_mem_code hs6_rip rfl (by rw [c1Bytes_size]; decide) (by omega)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step c1_i19 s6 := ⟨_, rfl⟩
    have hstep6 : X86.step c1_i19 s6 =
        let res := Value.trunc .d (s6.getReg .d .rax ^^^ s6.getReg .d .rax)
        ((s6.undefBit.2.setFlags (Flags.logic .d res s6.undefBit.1 s6.flags)).setReg .d .rax res).setRip
          (s6.rip + 2#64) := by
      simp [X86.step, Cpu.stopped, hs6_live, c1_i19, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand]
    have hs7_live : s7.ms = none := by rw [hs7_raw, hstep6]; exact hs6_live
    have hs7_rip : s7.rip = eC.base + BitVec.ofNat 64 21 := by
      rw [hs7_raw, hstep6, hs6_rip, BitVec.add_assoc]; rfl
    have hs7_rsp : s7.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs7_raw, hstep6, Cpu.setRip_regs]; simp [Cpu.setReg, Regs.get_set_ne, hs6_rsp]
    have hs7_mem_code : bytesLoaded (c1Bytes aC.preset) eC.base s7.mem := by
      rw [hs7_raw, hstep6]; exact hs6_mem_code
    have hf7 : eC.fetch s7 = some c1_i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded (c1Bytes aC.preset) (c1InstrAt aC.preset) eC.base s7 21 c1_i21
        hs7_mem_code hs7_rip rfl (by rw [c1Bytes_size]; decide) (by omega)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step c1_i21 s7 := ⟨_, rfl⟩
    have hrun' : Run eC.fetch eC.cpu
        [(eC.cpu.rip, c1_i0), (s1.rip, c1_i3), (s2.rip, c1_i6 aC.preset),
         (s3.rip, c1_i10), (s4.rip, c1_i12 aC.preset), (s5.rip, c1_i16),
         (s6.rip, c1_i19), (s7.rip, c1_i21)] s8 :=
      .step hAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸
        .step hs2_live hf2 (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸
          .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸
            .step hs6_live hf6 (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸ .nil s8))))))))
    have hcl' : closes 0 [(eC.cpu.rip, c1_i0), (s1.rip, c1_i3), (s2.rip, c1_i6 aC.preset),
        (s3.rip, c1_i10), (s4.rip, c1_i12 aC.preset), (s5.rip, c1_i16),
        (s6.rip, c1_i19), (s7.rip, c1_i21)] = true := by
      simp [closes, isReturn, isCall, c1_i0, c1_i3, c1_i6, c1_i10, c1_i12, c1_i16, c1_i19, c1_i21]
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    have hcanonRet7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
      have hfitRsp : Fits (eC.cpu.regs.get .rsp).toNat 8 := by
        have := hAdm.stackFits; rw [hB8] at this; unfold Fits; exact this.2
      have hmem8 : ∀ j < 8, s7.mem.read (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          eC.cpu.mem.read (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj
        have hst : stack eC (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
          stack_b8 eC hB8 hAdm.stackFits j hj
        have hnw : ¬Within aC.out 8 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
          (hAdm.stackApart _ hst).2.2
        have hm7 : s7.mem = s6.mem := by
          rw [hs7_raw, hstep6]; simp [Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.undefBit]
        rw [hm7, hs6_eq]; dsimp only
        rw [writeN_read_outside_within _ _ 8 aC.out hEnt.2.2.2.1 _ hnw, hs5_mem]
      have hread_eq : s7.mem.readSize .q (s7.regs.get .rsp) =
          eC.cpu.mem.readSize .q (eC.cpu.regs.get .rsp) := by
        rw [hs7_rsp]; exact readN_eq_of_bytes_eq s7.mem eC.cpu.mem (eC.cpu.regs.get .rsp) hfitRsp hmem8
      rw [hread_eq]; exact hAdm.returnCanonical
    have hfc_live : fc.ms = none := by rw [hs8_raw]; exact (step_ret s7 hs7_live hcanonRet7).1
    simp only [hov, ↓reduceIte]
    refine ⟨rfl, hfc_live, fun obs hobs => ?_⟩
    have hobs_eq : obs = [(eC.cpu, c1_i0), (s1, c1_i3), (s2, c1_i6 aC.preset),
        (s3, c1_i10), (s4, c1_i12 aC.preset), (s5, c1_i16), (s6, c1_i19), (s7, c1_i21)] := by
      rw [hobs]
      simp only [observe, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
        ← hs5_raw, ← hs6_raw, ← hs7_raw]
    rw [hobs_eq]
    have ha0 : fnAccessOf c1_i0 eC.cpu = [⟨false, eC.cpu.regs.get .rdi, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c1_i0, Ea.offset]
    have ha1 : fnAccessOf c1_i3 s1 = [] := rfl
    have ha2 : fnAccessOf (c1_i6 aC.preset) s2 = [] := rfl
    have ha3 : fnAccessOf c1_i10 s3 = [] := rfl
    have ha4 : fnAccessOf (c1_i12 aC.preset) s4 = [] := rfl
    have ha5 : fnAccessOf c1_i16 s5 = [⟨true, s5.regs.get .rsi, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c1_i16, Ea.offset]
    have ha6 : fnAccessOf c1_i19 s6 = [] := rfl
    have ha7 : fnAccessOf c1_i21 s7 = [⟨false, s7.regs.get .rsp, 8⟩] := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun q hq => ?_, Nat.le_of_eq (hrsp_eq _ rfl)⟩
        rw [ha0] at hq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact Or.inl (by rw [hrdi]; exact within_of_add hEnt.2.2.1 hj)
      · exact ⟨fun _ h => by simp [ha1] at h, Nat.le_of_eq (hrsp_eq _ hs1_rsp)⟩
      · exact ⟨fun _ h => by simp [ha2] at h, Nat.le_of_eq (hrsp_eq _ hs2_rsp)⟩
      · exact ⟨fun _ h => by simp [ha3] at h, Nat.le_of_eq (hrsp_eq _ hs3_rsp)⟩
      · exact ⟨fun _ h => by simp [ha4] at h, Nat.le_of_eq (hrsp_eq _ hs4_rsp)⟩
      · refine ⟨fun q hq => ?_, Nat.le_of_eq (hrsp_eq _ hs5_rsp)⟩
        rw [ha5] at hq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inl (by rw [hs5_rsi]; exact within_of_add hEnt.2.2.2.1 hj))
      · exact ⟨fun _ h => by simp [ha6] at h, Nat.le_of_eq (hrsp_eq _ hs6_rsp)⟩
      · refine ⟨fun q hq => ?_, Nat.le_of_eq (hrsp_eq _ hs7_rsp)⟩
        rw [ha7] at hq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr ⟨j, hj, by rw [hs7_rsp]⟩)
    · have hnotin : ∀ j < 8, ¬(∃ k < 8, eC.cpu.regs.get .rdi + BitVec.ofNat 64 j =
          eC.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
        intro j hj ⟨k, hk, heq⟩
        have hst : stack eC (eC.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
          unfold stack stackLow; rw [hB8]
          have : (eC.cpu.regs.get .rsp + BitVec.ofNat 64 k - (eC.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat = k := by
            bv_omega
          rw [this]; omega
        exact (hAdm.stackApart _ hst).2.1 (by
          rw [← heq, hrdi]; exact within_of_add hEnt.2.2.1 hj)
      have hfiltx : ((List.range 8).map (fun k => eC.cpu.regs.get .rdi + BitVec.ofNat 64 k)).filter
          (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) =
          (List.range 8).map (fun k => eC.cpu.regs.get .rdi + BitVec.ofNat 64 k) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hlt
        exact hnotin j hj ⟨(eC.cpu.regs.get .rdi + BitVec.ofNat 64 j - eC.cpu.regs.get .rsp).toNat, hlt, by bv_omega⟩
      have hfiltRsp : ((List.range 8).map (fun k => s7.regs.get .rsp + BitVec.ofNat 64 k)).filter
          (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not]
        rw [hs7_rsp]; bv_omega
      simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        List.nil_append, List.cons_append, List.append_nil,
        show (false == false) = true from rfl, show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_append, DataAccess.addresses, DataAccess.addresses, hfiltx, hfiltRsp, List.append_nil]
    · have hW_obs : List.flatMap DataAccess.addresses
          (List.flatMap (fun x => (fnAccessOf x.snd x.fst).filter (fun x => x.write == true))
            [(eC.cpu, c1_i0), (s1, c1_i3), (s2, c1_i6 aC.preset), (s3, c1_i10),
             (s4, c1_i12 aC.preset), (s5, c1_i16), (s6, c1_i19), (s7, c1_i21)]) =
          List.map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k) (List.range 8) := by
        simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          show (false == true) = false from rfl, show (true == true) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
          DataAccess.addresses, hs5_rsi, hrsi]
      exact hW_obs
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> cases aC.preset <;> rfl

/-! ## Callee 2 Concrete Trace Characterization (`lantern_get_block_root_at_slot`) -/

private def c2_i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def c2_i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 0x30#64 }), 4⟩
private def c2_i2 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
private def c2_i3 (p : Preset) : Instr :=
  ⟨.jcc .ae (match p with | .mainnet => 0x37#64 | .minimal => 0x31#64), 2⟩
private def c2_i4 : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
private def c2_i5 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rcx), 3⟩
private def c2_i6 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .r9) (.imm (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot p))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private def c2_i7 (p : Preset) : Instr :=
  ⟨.jcc .a (match p with | .mainnet => 0x28#64 | .minimal => 0x25#64), 2⟩
private def c2_i8 (p : Preset) : Instr :=
  ⟨.bin .and .q (.reg .rcx) (.imm (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot p - 1))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private def c2_i9 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩
private def c2_i10 : Instr :=
  ⟨.lea .q .rax { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 GetBlockRootAtSlot.beaconStateBlockRootsOffset }, 8⟩
private def c2_i11 : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private def c2_i12 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private def c2_i13 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private def c2_i14 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 0x10#64 } .x1, 5⟩
private def c2_i15 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def c2_i16 : Instr := ⟨.ret, 1⟩
private def c2_iErr0 : Instr := ⟨.mov .d (.reg .rax) (.imm 2#64), 5⟩
private def c2_iErr1 : Instr := ⟨.ret, 1⟩

private theorem observe_cons (s : Cpu) (i : Instr) (is : List Instr) :
    observe s (i :: is) = (s, i) :: observe (X86.step i s) is := rfl

private theorem c2_trace_info (eC : Contract.Env) (mC : Memory) (aC : GetBlockRootAtSlot.Args)
    (hImg : Lantern.X86_64.lantern_get_block_root_at_slot.HasImage eC aC.preset)
    (hAdm : Admissible (GetBlockRootAtSlot.argsList aC)
      (GetBlockRootAtSlot.spec.readable mC aC)
      (GetBlockRootAtSlot.spec.writable mC aC) eC mC)
    (hEnt : GetBlockRootAtSlot.spec.entry mC aC)
    (hB8 : eC.bound = 8)
    {fc : Cpu} {tr : List (Val × Instr)}
    (hrun : Run eC.fetch eC.cpu tr fc) (hcl : closes 0 tr = true) :
    let slotVal := u64At mC aC.slot
    let stSlot := u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    let src := aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
    tr.length = (if slotVal < stSlot then
      if stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset then 17 else 10
      else 6) ∧
    fc.ms = none ∧
    (∀ obs, obs = observe eC.cpu (tr.map Prod.snd) →
      (∀ x ∈ obs, (eC.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
      ((obs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun q => !(decide ((q - eC.cpu.regs.get .rsp).toNat < 8))) =
        (List.range 8).map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k) ++
        (List.range 8).map (fun k => eC.cpu.regs.get .rdi + 0x30#64 + BitVec.ofNat 64 k) ++
        (if slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset then
          (List.range 16).map (fun k => addr src + BitVec.ofNat 64 k) ++
          (List.range 16).map (fun k => addr (src + 16) + BitVec.ofNat 64 k)
         else []) ∧
      ((obs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == true)).flatMap
          DataAccess.addresses) =
        (if slotVal < stSlot ∧ stSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset then
          (List.range 16).map (fun k => eC.cpu.regs.get .rdx + BitVec.ofNat 64 k) ++
          (List.range 16).map (fun k => eC.cpu.regs.get .rdx + 0x10#64 + BitVec.ofNat 64 k)
         else []) ∧
      calls eC obs = []) := by
  rcases hImg with ⟨hts, hfetch, hloaded, heo, hvalid⟩
  have hload0 : bytesLoaded (c2Bytes aC.preset) eC.base eC.cpu.mem := hloaded ▸ hAdm.loaded
  have hpc0 : eC.cpu.rip = eC.base + BitVec.ofNat 64 0 := by simpa [heo] using hAdm.pc
  have hrdi : eC.cpu.regs.get .rdi = addr aC.state := by
    have h := hAdm.argValues 0 (by simp [GetBlockRootAtSlot.argsList])
    simpa [GetBlockRootAtSlot.argsList, sysvArgRegs, addr] using h
  have hrsi : eC.cpu.regs.get .rsi = addr aC.slot := by
    have h := hAdm.argValues 1 (by simp [GetBlockRootAtSlot.argsList])
    simpa [GetBlockRootAtSlot.argsList, sysvArgRegs, addr] using h
  have hrdx : eC.cpu.regs.get .rdx = addr aC.out := by
    have h := hAdm.argValues 2 (by simp [GetBlockRootAtSlot.argsList])
    simpa [GetBlockRootAtSlot.argsList, sysvArgRegs, addr] using h
  have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤
      GetBlockRootAtSlot.beaconStateMinBytes aC.preset ∧
      GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤
      GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
    cases aC.preset <;> decide
  have hStateFit : Fits aC.state (GetBlockRootAtSlot.beaconStateMinBytes aC.preset) := hEnt.2.1
  have hSlotFit : Fits aC.slot 8 := hEnt.2.2.2.1
  have hOutFit : Fits aC.out 32 := hEnt.2.2.2.2.2.1
  have hrsp_eq : ∀ s : Cpu, s.regs.get .rsp = eC.cpu.regs.get .rsp →
      (eC.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat = 8 := by
    intro s hs; rw [hs, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hfetch_at : ∀ s off ins, s.mem = eC.cpu.mem → s.rip = eC.base + BitVec.ofNat 64 off →
      c2InstrAt aC.preset off = some ins → off + ins.len ≤ (c2Bytes aC.preset).size →
      eC.fetch s = some ins := by
    intro s off ins hmem hrip hins hfit
    rw [hfetch]
    have hsz : (c2Bytes aC.preset).size ≤ 73 := by cases aC.preset <;> decide
    exact fetchAt_of_loaded (c2Bytes aC.preset) (c2InstrAt aC.preset) eC.base s off ins
      (hmem ▸ hload0) hrip hins hfit (by omega)
  have hsz_ok : ∀ p : Preset, (c2Bytes p).size = match p with | .mainnet => 73 | .minimal => 67 :=
    c2Bytes_size
  -- Step 0: mov (%rsi), %rcx
  have hf0 : eC.fetch eC.cpu = some c2_i0 :=
    hfetch_at eC.cpu 0 c2_i0 rfl hpc0
      (by cases aC.preset <;> decide)
      (by cases aC.preset <;> rw [hsz_ok] <;> decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step c2_i0 eC.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { eC.cpu with
      regs := eC.cpu.regs.set .rcx (BitVec.ofNat 64 (u64At mC aC.slot))
      rip := eC.base + BitVec.ofNat 64 3 } := by
    rw [hs1_raw]; dsimp only [c2_i0]
    rw [X86.step_mov_reg_mem (len := 3) .q .rcx _ hAdm.live rfl]
    have hEa : Ea.addr { base := some .rsi } eC.cpu (eC.cpu.rip + BitVec.ofNat 64 3) = addr aC.slot := by
      simp [Ea.addr, Ea.offset, hrsi]
    have hread := readSize_q_eq_ofNat_u64At eC.cpu.mem mC aC.slot hAdm.memory hSlotFit
    rw [hEa, hread, hpc0, BitVec.add_assoc]
    simp [Value.writeView]
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hAdm.live
  have hs1_mem : s1.mem = eC.cpu.mem := by rw [hs1_eq]
  have hs1_rip : s1.rip = eC.base + BitVec.ofNat 64 3 := by rw [hs1_eq]
  have hs1_rsp : s1.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs1_eq, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs1_rdi : s1.regs.get .rdi = addr aC.state := by
    rw [hs1_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrdi
  have hs1_rdx : s1.regs.get .rdx = addr aC.out := by
    rw [hs1_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrdx
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs1_eq, Regs.get_set_same]
  -- Step 1: mov 0x30(%rdi), %r8
  have hf1 : eC.fetch s1 = some c2_i1 :=
    hfetch_at s1 3 c2_i1 hs1_mem hs1_rip
      (by cases aC.preset <;> decide)
      (by cases aC.preset <;> rw [hsz_ok] <;> decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step c2_i1 s1 := ⟨_, rfl⟩
  have hSlotOffBound : 0x30 + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
    simpa [GetBlockRootAtSlot.beaconStateSlotOffset] using hbounds.2
  have hs1_rdi30 : s1.regs.get .rdi + 0x30#64 = addr (aC.state + 0x30) := by
    rw [hs1_rdi]; exact addr_add_nat aC.state 0x30 (by unfold Fits at hStateFit; omega)
  have hs2_eq : s2 = { s1 with
      regs := s1.regs.set .r8 (BitVec.ofNat 64 (u64At mC (aC.state + 0x30)))
      rip := eC.base + BitVec.ofNat 64 7 } := by
    rw [hs2_raw]; dsimp only [c2_i1]
    rw [X86.step_mov_reg_mem (len := 4) .q .r8 _ hs1_live rfl]
    have hEa : Ea.addr { base := some .rdi, disp := 0x30#64 } s1 (s1.rip + BitVec.ofNat 64 4) =
        addr (aC.state + 0x30) := by
      simp [Ea.addr, Ea.offset, hs1_rdi30]
    have hread : s1.mem.readSize .q (addr (aC.state + 0x30)) = BitVec.ofNat 64 (u64At mC (aC.state + 0x30)) := by
      rw [hs1_mem]
      exact readSize_q_eq_ofNat_u64At eC.cpu.mem mC (aC.state + 0x30) hAdm.memory (by unfold Fits at hStateFit ⊢; omega)
    rw [hEa, hread, hs1_rip, BitVec.add_assoc]
    simp [Value.writeView]
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = eC.cpu.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_rip : s2.rip = eC.base + BitVec.ofNat 64 7 := by rw [hs2_eq]
  have hs2_rsp : s2.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs2_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs1_rsp
  have hs2_rdi : s2.regs.get .rdi = addr aC.state := by
    rw [hs2_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs1_rdi
  have hs2_rdx : s2.regs.get .rdx = addr aC.out := by
    rw [hs2_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs1_rdx
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs2_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs1_rcx
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (u64At mC (aC.state + 0x30)) := by
    rw [hs2_eq, Regs.get_set_same]
  -- Step 2: cmp %r8, %rcx
  have hf2 : eC.fetch s2 = some c2_i2 :=
    hfetch_at s2 7 c2_i2 hs2_mem hs2_rip
      (by cases aC.preset <;> decide)
      (by cases aC.preset <;> rw [hsz_ok] <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step c2_i2 s2 := ⟨_, rfl⟩
  have hst2 := X86.step_cmp_reg_reg (len := 3) .q .rcx .r8 hs2_live
  have hs3_live : s3.ms = none := by rw [hs3_raw]; simp [c2_i2, hst2, hs2_live]
  have hs3_mem : s3.mem = eC.cpu.mem := by rw [hs3_raw]; simp [c2_i2, hst2, hs2_mem]
  have hs3_rip : s3.rip = eC.base + BitVec.ofNat 64 10 := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_rip, BitVec.add_assoc]
  have hs3_rsp : s3.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_rsp]
  have hs3_rdi : s3.regs.get .rdi = addr aC.state := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_rdi]
  have hs3_rdx : s3.regs.get .rdx = addr aC.out := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_rdx]
  have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_rcx]
  have hs3_r8 : s3.regs.get .r8 = BitVec.ofNat 64 (u64At mC (aC.state + 0x30)) := by
    rw [hs3_raw]; simp [c2_i2, hst2, hs2_r8]
  have hs3_cf : s3.flags.cf = decide (u64At mC aC.slot < u64At mC (aC.state + 0x30)) := by
    rw [hs3_raw]; simp only [c2_i2, hst2, Flags.sub, Flags.subCF, uval_q, getReg_q, hs2_rcx, hs2_r8]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC aC.slot),
      Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC (aC.state + 0x30))]
  -- Step 3: jae errOff
  have hf3 : eC.fetch s3 = some (c2_i3 aC.preset) :=
    hfetch_at s3 10 (c2_i3 aC.preset) hs3_mem hs3_rip
      (by cases aC.preset <;> decide)
      (by cases aC.preset <;> rw [hsz_ok] <;> decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (c2_i3 aC.preset) s3 := ⟨_, rfl⟩
  have hcanErr : canonical (s3.rip + 2#64 +
      (match aC.preset with | .mainnet => 0x37#64 | .minimal => 0x31#64)) = true := by
    rw [hs3_rip]
    cases hp : aC.preset
    · rw [show eC.base + BitVec.ofNat 64 10 + 2#64 + 0x37#64 = eC.base + BitVec.ofNat 64 67 from by bv_omega]
      exact bytesLoaded_canonical_at hload0 67 (by rw [hp, c2Bytes_size_m]; omega)
    · rw [show eC.base + BitVec.ofNat 64 10 + 2#64 + 0x31#64 = eC.base + BitVec.ofNat 64 61 from by bv_omega]
      exact bytesLoaded_canonical_at hload0 61 (by rw [hp, c2Bytes_size_n]; omega)
  have hstep3 : X86.step (c2_i3 aC.preset) s3 =
      if !s3.flags.cf then
        s3.setRip (s3.rip + 2#64 + (match aC.preset with | .mainnet => 0x37#64 | .minimal => 0x31#64))
      else s3.setRip (s3.rip + 2#64) := by
    have hstop : s3.stopped = false := by simp [Cpu.stopped, hs3_live]
    by_cases hcf : s3.flags.cf = true
    · cases aC.preset <;> simp [X86.step, hstop, c2_i3, Cc.eval, hcf]
    · have hcff : s3.flags.cf = false := Bool.eq_false_iff.mpr hcf
      cases hp : aC.preset
      · have hc : canonical (s3.rip + 2#64 + 0x37#64) = true := by simpa [hp] using hcanErr
        simp [X86.step, hstop, c2_i3, Cc.eval, hcff, Cpu.setRipChecked, hc]; rfl
      · have hc : canonical (s3.rip + 2#64 + 0x31#64) = true := by simpa [hp] using hcanErr
        simp [X86.step, hstop, c2_i3, Cc.eval, hcff, Cpu.setRipChecked, hc]; rfl
  have hs4_live : s4.ms = none := by rw [hs4_raw, hstep3]; split <;> exact hs3_live
  have hs4_mem : s4.mem = eC.cpu.mem := by rw [hs4_raw, hstep3]; split <;> exact hs3_mem
  have hs4_rsp : s4.regs.get .rsp = eC.cpu.regs.get .rsp := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rsp
  have hs4_rdi : s4.regs.get .rdi = addr aC.state := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rdi
  have hs4_rdx : s4.regs.get .rdx = addr aC.out := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rdx
  have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_rcx
  have hs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 (u64At mC (aC.state + 0x30)) := by
    rw [hs4_raw, hstep3]; split <;> exact hs3_r8
  -- Helper for the 2-instruction error tail (`mov $2, %eax; ret`)
  have run_err_tail : ∀ sE, sE.ms = none → sE.mem = eC.cpu.mem →
      sE.rip = eC.base + BitVec.ofNat 64 (c2ErrOff aC.preset) →
      sE.regs.get .rsp = eC.cpu.regs.get .rsp →
      ∃ fE sE1, sE1 = X86.step c2_iErr0 sE ∧
        Run eC.fetch sE [(sE.rip, c2_iErr0), (sE1.rip, c2_iErr1)] fE ∧
        closes 0 [(sE.rip, c2_iErr0), (sE1.rip, c2_iErr1)] = true ∧
        sE1.regs.get .rsp = eC.cpu.regs.get .rsp ∧ fE.ms = none := by
    intro sE hE_live hE_mem hE_rip hE_rsp
    have hfE0 : eC.fetch sE = some c2_iErr0 :=
      hfetch_at sE (c2ErrOff aC.preset) c2_iErr0
        hE_mem hE_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> decide)
    obtain ⟨sE1, hsE1_raw⟩ : ∃ sE1, sE1 = X86.step c2_iErr0 sE := ⟨_, rfl⟩
    have hsE1_eq : sE1 = { sE with
        regs := sE.regs.set .rax 2#64
        rip := eC.base + BitVec.ofNat 64 (c2ErrOff aC.preset + 5) } := by
      rw [hsE1_raw]; dsimp only [c2_iErr0]
      rw [X86.step_mov_reg_imm (len := 5) .d .rax 2#64 hE_live]
      simp [Value.writeView, Value.trunc, hE_rip, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hsE1_live : sE1.ms = none := by rw [hsE1_eq]; exact hE_live
    have hsE1_mem : sE1.mem = eC.cpu.mem := by rw [hsE1_eq]; exact hE_mem
    have hsE1_rip : sE1.rip = eC.base + BitVec.ofNat 64 (c2ErrOff aC.preset + 5) := by rw [hsE1_eq]
    have hsE1_rsp : sE1.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hsE1_eq, Regs.get_set_ne _ _ _ _ (by decide)]; exact hE_rsp
    have hfE1 : eC.fetch sE1 = some c2_iErr1 :=
      hfetch_at sE1 (c2ErrOff aC.preset + 5) c2_iErr1
        hsE1_mem hsE1_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> decide)
    obtain ⟨fE, hfE_raw⟩ : ∃ fE, fE = X86.step c2_iErr1 sE1 := ⟨_, rfl⟩
    have hcanonE : canonical (sE1.mem.readSize .q (sE1.regs.get .rsp)) = true := by
      rw [hsE1_mem, hsE1_rsp]; exact hAdm.returnCanonical
    have hfE_live : fE.ms = none := by rw [hfE_raw]; exact (step_ret sE1 hsE1_live hcanonE).1
    refine ⟨fE, sE1, hsE1_raw,
      .step hE_live hfE0 (hsE1_raw ▸ .step hsE1_live hfE1 (hfE_raw ▸ .nil fE)),
      by simp [closes, isReturn, isCall, c2_iErr0, c2_iErr1], hsE1_rsp, hfE_live⟩
  have hnotin_rsp : ∀ (xs : List Lantern.Reference.Address),
      (∀ q ∈ xs, Within aC.state (GetBlockRootAtSlot.beaconStateMinBytes aC.preset) q ∨ Within aC.slot 8 q) →
      xs.filter (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) = xs := by
    intro xs hxs
    rw [List.filter_eq_self]
    intro q hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hlt
    have hst : stack eC q := by
      unfold stack stackLow; rw [hB8]; bv_omega
    rcases hxs q hq with hs | hsl
    · exact (hAdm.stackApart _ hst).2.1 (Or.inl hs)
    · exact (hAdm.stackApart _ hst).2.1 (Or.inr hsl)
  have hfilt_rsp_only : ∀ sR : Cpu, sR.regs.get .rsp = eC.cpu.regs.get .rsp →
      ((List.range 8).map (fun k => sR.regs.get .rsp + BitVec.ofNat 64 k)).filter
        (fun q => !decide ((q - eC.cpu.regs.get .rsp).toNat < 8)) = [] := by
    intro sR hsR
    rw [List.filter_eq_nil_iff]
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not]
    rw [hsR]; bv_omega
  by_cases hlt : u64At mC aC.slot < u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset)
  · have hcf_t : s3.flags.cf = true := by
      rw [hs3_cf]; exact decide_eq_true hlt
    have hs4_rip : s4.rip = eC.base + BitVec.ofNat 64 12 := by
      simp [hs4_raw, hstep3, hcf_t, hs3_rip, BitVec.add_assoc]
    -- Step 4: mov %r8, %r9
    have hf4 : eC.fetch s4 = some c2_i4 :=
      hfetch_at s4 12 c2_i4 hs4_mem hs4_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step c2_i4 s4 := ⟨_, rfl⟩
    have hst4 : X86.step c2_i4 s4 = (s4.setReg .q .r9 (s4.getReg .q .r8)).setRip (s4.rip + 3#64) := by
      simp [X86.step, Cpu.stopped, hs4_live, c2_i4, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand]
    have hs5_live : s5.ms = none := by rw [hs5_raw, hst4]; exact hs4_live
    have hs5_mem : s5.mem = eC.cpu.mem := by rw [hs5_raw, hst4]; exact hs4_mem
    have hs5_rip : s5.rip = eC.base + BitVec.ofNat 64 15 := by
      rw [hs5_raw, hst4, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_rsp : s5.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs5_raw, hst4, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs4_rsp
    have hs5_rdi : s5.regs.get .rdi = addr aC.state := by
      rw [hs5_raw, hst4, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs4_rdi
    have hs5_rdx : s5.regs.get .rdx = addr aC.out := by
      rw [hs5_raw, hst4, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs4_rdx
    have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
      rw [hs5_raw, hst4, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs4_rcx
    have hs5_r9 : s5.regs.get .r9 = BitVec.ofNat 64 (u64At mC (aC.state + 0x30)) := by
      rw [hs5_raw, hst4, Cpu.setRip_regs, setReg_q_same, getReg_q]; exact hs4_r8
    -- Step 5: sub %rcx, %r9
    have hf5 : eC.fetch s5 = some c2_i5 :=
      hfetch_at s5 15 c2_i5 hs5_mem hs5_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step c2_i5 s5 := ⟨_, rfl⟩
    have hst5 : X86.step c2_i5 s5 =
        ((s5.setFlags (Flags.sub .q (s5.getReg .q .r9) (s5.getReg .q .rcx) s5.flags)).setReg .q .r9
          (Value.trunc .q (s5.getReg .q .r9 - s5.getReg .q .rcx))).setRip (s5.rip + 3#64) := by
      simp [X86.step, Cpu.stopped, hs5_live, c2_i5, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Flags.subResult]
    have hs6_live : s6.ms = none := by rw [hs6_raw, hst5]; exact hs5_live
    have hs6_mem : s6.mem = eC.cpu.mem := by rw [hs6_raw, hst5]; exact hs5_mem
    have hs6_rip : s6.rip = eC.base + BitVec.ofNat 64 18 := by
      rw [hs6_raw, hst5, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_rsp : s6.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs6_raw, hst5, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs5_rsp
    have hs6_rdi : s6.regs.get .rdi = addr aC.state := by
      rw [hs6_raw, hst5, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs5_rdi
    have hs6_rdx : s6.regs.get .rdx = addr aC.out := by
      rw [hs6_raw, hst5, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs5_rdx
    have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
      rw [hs6_raw, hst5, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hs5_rcx
    have hdiff_lt : u64At mC (aC.state + 0x30) - u64At mC aC.slot < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (GetBlockRootAtSlot.u64At_lt mC (aC.state + 0x30))
    have hs6_r9 : s6.regs.get .r9 = BitVec.ofNat 64 (u64At mC (aC.state + 0x30) - u64At mC aC.slot) := by
      rw [hs6_raw, hst5, Cpu.setRip_regs, setReg_q_same, getReg_q, getReg_q, hs5_r9, hs5_rcx, trunc_q]
      apply BitVec.eq_of_toNat_eq
      have hle : u64At mC aC.slot ≤ u64At mC (aC.state + 0x30) := Nat.le_of_lt hlt
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC aC.slot),
          Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC (aC.state + 0x30))]; exact hle)),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC (aC.state + 0x30)),
        Nat.mod_eq_of_lt (GetBlockRootAtSlot.u64At_lt mC aC.slot),
        Nat.mod_eq_of_lt hdiff_lt]
    -- Step 6: cmp $N, %r9
    have hf6 : eC.fetch s6 = some (c2_i6 aC.preset) :=
      hfetch_at s6 18 (c2_i6 aC.preset) hs6_mem hs6_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> decide)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step (c2_i6 aC.preset) s6 := ⟨_, rfl⟩
    have hst6 : X86.step (c2_i6 aC.preset) s6 =
        (s6.setFlags (Flags.sub .q (s6.getReg .q .r9)
          (Value.trunc .q (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset))) s6.flags)).setRip
          (s6.rip + BitVec.ofNat 64 (match aC.preset with | .mainnet => 7 | .minimal => 4)) := by
      have hstop : s6.stopped = false := by simp [Cpu.stopped, hs6_live]
      cases aC.preset <;>
      simp [X86.step, hstop, c2_i6, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand]
    have hs7_live : s7.ms = none := by rw [hs7_raw, hst6]; exact hs6_live
    have hs7_mem : s7.mem = eC.cpu.mem := by rw [hs7_raw, hst6]; exact hs6_mem
    have hs7_rip : s7.rip = eC.base + BitVec.ofNat 64 (c2OffJA aC.preset) := by
      rw [hs7_raw, hst6, hs6_rip]
      cases aC.preset <;>
        simp [c2OffJA, BitVec.add_assoc] <;> rfl
    have hs7_rsp : s7.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs7_raw, hst6]; exact hs6_rsp
    have hs7_rdi : s7.regs.get .rdi = addr aC.state := by
      rw [hs7_raw, hst6]; exact hs6_rdi
    have hs7_rdx : s7.regs.get .rdx = addr aC.out := by
      rw [hs7_raw, hst6]; exact hs6_rdx
    have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
      rw [hs7_raw, hst6]; exact hs6_rcx
    have hs7_ja : (!s7.flags.cf && !s7.flags.zf) =
        decide (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset < u64At mC (aC.state + 0x30) - u64At mC aC.slot) := by
      rw [hs7_raw, hst6]; dsimp only [Cpu.setRip, Cpu.setFlags]
      rw [getReg_q, hs6_r9, trunc_q]
      have hsub_cf : (Flags.sub .q (BitVec.ofNat 64 (u64At mC (aC.state + 0x30) - u64At mC aC.slot))
          (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)) s6.flags).cf =
          decide (u64At mC (aC.state + 0x30) - u64At mC aC.slot < GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
        simp [Flags.sub, Flags.subCF, uval_q,
          Nat.mod_eq_of_lt hdiff_lt,
          Nat.mod_eq_of_lt (show GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset < 2 ^ 64 by
            cases aC.preset <;> decide)]
      have hsub_zf : (Flags.sub .q (BitVec.ofNat 64 (u64At mC (aC.state + 0x30) - u64At mC aC.slot))
          (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)) s6.flags).zf =
          decide (u64At mC (aC.state + 0x30) - u64At mC aC.slot = GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
        simp only [Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, Value.isZero]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        have hroot_lt : GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset < 2 ^ 64 := by
          cases aC.preset <;> decide
        constructor
        · intro hbv
          have h0 : (BitVec.ofNat 64 (u64At mC (aC.state + 0x30) - u64At mC aC.slot)).toNat =
              (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)).toNat := by
            have heq : BitVec.ofNat 64 (u64At mC (aC.state + 0x30) - u64At mC aC.slot) =
                BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by bv_omega
            exact congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt,
            Nat.mod_eq_of_lt hroot_lt] at h0
          exact h0
        · intro h; rw [h, BitVec.sub_self]; rfl
      rw [hsub_cf, hsub_zf]
      cases Nat.lt_trichotomy (u64At mC (aC.state + 0x30) - u64At mC aC.slot)
          (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) with
      | inl h1 =>
        simp [h1, show ¬(GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
          u64At mC (aC.state + 0x30) - u64At mC aC.slot) by omega]
      | inr h2 =>
        rcases h2 with h2 | h2
        · simp [h2]
        · simp [h2, show ¬(u64At mC (aC.state + 0x30) - u64At mC aC.slot <
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) by omega,
            show u64At mC (aC.state + 0x30) - u64At mC aC.slot ≠
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset by omega]
    -- Step 7: ja errOff
    have hf7 : eC.fetch s7 = some (c2_i7 aC.preset) :=
      hfetch_at s7 (c2OffJA aC.preset) (c2_i7 aC.preset)
        hs7_mem hs7_rip
        (by cases aC.preset <;> decide)
        (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2OffJA] <;> decide)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (c2_i7 aC.preset) s7 := ⟨_, rfl⟩
    have hcanErr2 : canonical (s7.rip + 2#64 +
        (match aC.preset with | .mainnet => 0x28#64 | .minimal => 0x25#64)) = true := by
      rw [hs7_rip]
      cases hp : aC.preset
      · rw [show eC.base + BitVec.ofNat 64 (c2OffJA .mainnet) +
            2#64 + 0x28#64 = eC.base + BitVec.ofNat 64 67 from by
            simp [c2OffJA]; bv_omega]
        exact bytesLoaded_canonical_at hload0 67 (by rw [hp, c2Bytes_size_m]; omega)
      · rw [show eC.base + BitVec.ofNat 64 (c2OffJA .minimal) +
            2#64 + 0x25#64 = eC.base + BitVec.ofNat 64 61 from by
            simp [c2OffJA]; bv_omega]
        exact bytesLoaded_canonical_at hload0 61 (by rw [hp, c2Bytes_size_n]; omega)
    have hstep7 : X86.step (c2_i7 aC.preset) s7 =
        if !s7.flags.cf && !s7.flags.zf then
          s7.setRip (s7.rip + 2#64 + (match aC.preset with | .mainnet => 0x28#64 | .minimal => 0x25#64))
        else s7.setRip (s7.rip + 2#64) := by
      have hstop : s7.stopped = false := by simp [Cpu.stopped, hs7_live]
      by_cases hcond : (!s7.flags.cf && !s7.flags.zf) = true
      · have hcc : Cc.eval .a s7.flags = true := by simpa [Cc.eval] using hcond
        cases hp : aC.preset
        · have hc : canonical (s7.rip + 2#64 + 0x28#64) = true := by simpa [hp] using hcanErr2
          simp [X86.step, Cpu.stopped, hs7_live, c2_i7, Op.lockIllegal, Op.anyLocked, Op.lockable,
            hcc, Cpu.setRipChecked, Cpu.setRip, hc, hcond]
        · have hc : canonical (s7.rip + 2#64 + 0x25#64) = true := by simpa [hp] using hcanErr2
          simp [X86.step, Cpu.stopped, hs7_live, c2_i7, Op.lockIllegal, Op.anyLocked, Op.lockable,
            hcc, Cpu.setRipChecked, Cpu.setRip, hc, hcond]
      · have hcond_f : (!s7.flags.cf && !s7.flags.zf) = false := by
          revert hcond; cases s7.flags.cf <;> cases s7.flags.zf <;> decide
        have hcc : Cc.eval .a s7.flags = false := by simpa [Cc.eval] using hcond_f
        cases aC.preset <;>
          simp [X86.step, Cpu.stopped, hs7_live, c2_i7, Op.lockIllegal, Op.anyLocked, Op.lockable,
            hcc, hcond_f]
    have hs8_live : s8.ms = none := by rw [hs8_raw, hstep7]; split <;> exact hs7_live
    have hs8_mem : s8.mem = eC.cpu.mem := by rw [hs8_raw, hstep7]; split <;> exact hs7_mem
    have hs8_rsp : s8.regs.get .rsp = eC.cpu.regs.get .rsp := by
      rw [hs8_raw, hstep7]; split <;> exact hs7_rsp
    have hs8_rdi : s8.regs.get .rdi = addr aC.state := by
      rw [hs8_raw, hstep7]; split <;> exact hs7_rdi
    have hs8_rdx : s8.regs.get .rdx = addr aC.out := by
      rw [hs8_raw, hstep7]; split <;> exact hs7_rdx
    have hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 (u64At mC aC.slot) := by
      rw [hs8_raw, hstep7]; split <;> exact hs7_rcx
    by_cases hle : u64At mC (aC.state + GetBlockRootAtSlot.beaconStateSlotOffset) - u64At mC aC.slot ≤
        GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset
    · -- Success path (17 instructions)
      have hja_f : (!s7.flags.cf && !s7.flags.zf) = false := by
        rw [hs7_ja]; unfold GetBlockRootAtSlot.beaconStateSlotOffset at hle; exact decide_eq_false (by omega)
      have hs8_rip : s8.rip = eC.base + BitVec.ofNat 64 (c2OffAnd aC.preset) := by
        rw [hs8_raw, hstep7, hja_f, hs7_rip]
        cases aC.preset <;>
          simp [c2OffJA,
            c2OffAnd, BitVec.add_assoc] <;> rfl
      -- Step 8: and $(N - 1), %rcx
      have hf8 : eC.fetch s8 = some (c2_i8 aC.preset) :=
        hfetch_at s8 (c2OffAnd aC.preset) (c2_i8 aC.preset)
          hs8_mem hs8_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2OffAnd] <;> decide)
      obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step (c2_i8 aC.preset) s8 := ⟨_, rfl⟩
      have hst8 : X86.step (c2_i8 aC.preset) s8 =
          { s8 with
            regs := s8.regs.set .rcx (Value.writeView .q (s8.regs.get .rcx)
              (Value.trunc .q (s8.getReg .q .rcx &&&
                Value.trunc .q (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset - 1)))))
            flags := Flags.logic .q (Value.trunc .q (s8.getReg .q .rcx &&&
              Value.trunc .q (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset - 1))))
              (s8.oracle.bits s8.oracle.cursor) s8.flags
            oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
            rip := s8.rip + BitVec.ofNat 64 (match aC.preset with | .mainnet => 7 | .minimal => 4) } := by
        cases aC.preset <;> simpa [c2_i8, Cpu.readOperand] using
          X86.step_and_reg_op .q .rcx false
            (.imm (BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot _ - 1))) hs8_live rfl
      have hmask : (BitVec.ofNat 64 (u64At mC aC.slot) &&&
          BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset - 1)) =
          BitVec.ofNat 64 (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
        apply BitVec.eq_of_toNat_eq
        have hltS := GetBlockRootAtSlot.u64At_lt mC aC.slot
        cases aC.preset
        · have hm : u64At mC aC.slot % 8192 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          simp only [GetBlockRootAtSlot.slotsPerHistoricalRoot, BitVec.toNat_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt hm, show (8192 - 1) % 2 ^ 64 = 2 ^ 13 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
        · have hm : u64At mC aC.slot % 64 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          simp only [GetBlockRootAtSlot.slotsPerHistoricalRoot, BitVec.toNat_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt hm, show (64 - 1) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
      have hs9_live : s9.ms = none := by rw [hs9_raw, hst8]; exact hs8_live
      have hs9_mem : s9.mem = eC.cpu.mem := by rw [hs9_raw, hst8]; exact hs8_mem
      have hs9_rip : s9.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset) := by
        rw [hs9_raw, hst8, hs8_rip]
        cases aC.preset <;>
          simp [c2OffAnd,
            c2TailOff, BitVec.add_assoc] <;> rfl
      have hs9_rsp : s9.regs.get .rsp = eC.cpu.regs.get .rsp := by
        rw [hs9_raw, hst8]; simp [Regs.get_set_ne, hs8_rsp]
      have hs9_rdi : s9.regs.get .rdi = addr aC.state := by
        rw [hs9_raw, hst8]; simp [Regs.get_set_ne, hs8_rdi]
      have hs9_rdx : s9.regs.get .rdx = addr aC.out := by
        rw [hs9_raw, hst8]; simp [Regs.get_set_ne, hs8_rdx]
      have hs9_rcx : s9.regs.get .rcx =
          BitVec.ofNat 64 (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) := by
        rw [hs9_raw, hst8]; simp [Value.writeView, Regs.get_set_same, getReg_q, hs8_rcx, hmask]
      -- Step 9: shl $5, %rcx
      have hf9 : eC.fetch s9 = some c2_i9 :=
        hfetch_at s9 (c2TailOff aC.preset) c2_i9
          hs9_mem hs9_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
      obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step c2_i9 s9 := ⟨_, rfl⟩
      have hst9 := X86.step_shift_reg_nonzero (len := 4) .shl .q .rcx 5#8 hs9_live (by decide)
      have hs10_live : s10.ms = none := by rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; exact hs9_live
      have hs10_mem : s10.mem = eC.cpu.mem := by rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; exact hs9_mem
      have hs10_rip : s10.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 4) := by
        rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; dsimp only; rw [hs9_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs10_rsp : s10.regs.get .rsp = eC.cpu.regs.get .rsp := by
        rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs9_rsp
      have hs10_rdi : s10.regs.get .rdi = addr aC.state := by
        rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs9_rdi
      have hs10_rdx : s10.regs.get .rdx = addr aC.out := by
        rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs9_rdx
      have hs10_rcx : s10.regs.get .rcx =
          BitVec.ofNat 64 (32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)) := by
        rw [hs10_raw]; dsimp only [c2_i9]; rw [hst9]
        have hsc : Flags.shiftCount .q 5#8 = 5 := by decide
        have hidx_lt : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := by
          apply Nat.mod_lt; cases aC.preset <;> decide
        have hidx_lt64 : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset < 2 ^ 64 :=
          Nat.lt_trans hidx_lt (by cases aC.preset <;> decide)
        have hmul_lt64 : 32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) < 2 ^ 64 := by
          have : GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤ 8192 := by cases aC.preset <;> decide
          omega
        simp only [hsc, getReg_q, hs9_rcx, trunc_q, Value.writeView, Regs.get_set_same]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hidx_lt64, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by rw [show (2 ^ 5 : Nat) = 32 by decide]; omega),
          Nat.mod_eq_of_lt hmul_lt64, Nat.mul_comm]
      -- Step 10: lea 0xb8(%rdi,%rcx,1), %rax
      have hf10 : eC.fetch s10 = some c2_i10 :=
        hfetch_at s10 (c2TailOff aC.preset + 4) c2_i10
          hs10_mem hs10_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
      obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step c2_i10 s10 := ⟨_, rfl⟩
      have hst10 := X86.step_lea (len := 8) .q .rax
        ({ base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 GetBlockRootAtSlot.beaconStateBlockRootsOffset } : Ea)
        hs10_live rfl
      have hs11_live : s11.ms = none := by rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; exact hs10_live
      have hs11_mem : s11.mem = eC.cpu.mem := by rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; exact hs10_mem
      have hs11_rip : s11.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 12) := by
        rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; dsimp only; rw [hs10_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs11_rsp : s11.regs.get .rsp = eC.cpu.regs.get .rsp := by
        rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs10_rsp
      have hs11_rdx : s11.regs.get .rdx = addr aC.out := by
        rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hs10_rdx
      have hs11_rax : s11.regs.get .rax = addr (aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
          32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset)) := by
        rw [hs11_raw]; dsimp only [c2_i10]; rw [hst10]; dsimp only
        simp [Regs.get_set_same, Ea.offset, Scale.toVal, hs10_rdi, hs10_rcx]
        have hidx_lt : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
            GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := by
          apply Nat.mod_lt; cases aC.preset <;> decide
        have hbb1 : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
            32 * GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset ≤ GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
          cases aC.preset <;> decide
        have hfitSrc : aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
            32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + 32 ≤ 2 ^ 64 := by
          unfold Fits at hStateFit; omega
        apply BitVec.eq_of_toNat_eq
        unfold GetBlockRootAtSlot.beaconStateBlockRootsOffset at hfitSrc ⊢
        simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by unfold Fits at hStateFit; omega : aC.state < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : (184 : Nat) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : aC.state + 184 +
            32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) < 2 ^ 64)]
        omega
      -- Step 11 & 12: vload (%rax), %xmm0; vload 0x10(%rax), %xmm1
      have hf11 : eC.fetch s11 = some c2_i11 :=
        hfetch_at s11 (c2TailOff aC.preset + 12) c2_i11
          hs11_mem hs11_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
      obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step c2_i11 s11 := ⟨_, rfl⟩
      have hst11 : X86.step c2_i11 s11 =
          { s11 with xmm := s11.xmm.set .x0 (s11.readMem128 (({ base := some .rax } : Ea).addr s11 (s11.rip + 4#64))),
                     rip := s11.rip + 4#64 } := by
        simp [X86.step, Cpu.stopped, hs11_live, c2_i11, Cpu.setXmm, Cpu.setRip,
          Op.lockIllegal, Op.anyLocked, Op.lockable, VMovKind.aligned]
      have hs12_live : s12.ms = none := by rw [hs12_raw, hst11]; exact hs11_live
      have hs12_mem : s12.mem = eC.cpu.mem := by rw [hs12_raw, hst11]; exact hs11_mem
      have hs12_rip : s12.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 16) := by
        rw [hs12_raw, hst11]; simp [hs11_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs12_rsp : s12.regs.get .rsp = eC.cpu.regs.get .rsp := by rw [hs12_raw, hst11]; exact hs11_rsp
      have hs12_rdx : s12.regs.get .rdx = addr aC.out := by rw [hs12_raw, hst11]; exact hs11_rdx
      have hs12_rax : s12.regs.get .rax = s11.regs.get .rax := by rw [hs12_raw, hst11]
      have hf12 : eC.fetch s12 = some c2_i12 :=
        hfetch_at s12 (c2TailOff aC.preset + 16) c2_i12
          hs12_mem hs12_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
      obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step c2_i12 s12 := ⟨_, rfl⟩
      have hst12 : X86.step c2_i12 s12 =
          { s12 with xmm := s12.xmm.set .x1 (s12.readMem128 (({ base := some .rax, disp := 0x10#64 } : Ea).addr s12 (s12.rip + 5#64))),
                     rip := s12.rip + 5#64 } := by
        simp [X86.step, Cpu.stopped, hs12_live, c2_i12, Cpu.setXmm, Cpu.setRip,
          Op.lockIllegal, Op.anyLocked, Op.lockable, VMovKind.aligned]
      have hs13_live : s13.ms = none := by rw [hs13_raw, hst12]; exact hs12_live
      have hs13_mem : s13.mem = eC.cpu.mem := by rw [hs13_raw, hst12]; exact hs12_mem
      have hs13_rip : s13.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 21) := by
        rw [hs13_raw, hst12]; simp [hs12_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs13_rsp : s13.regs.get .rsp = eC.cpu.regs.get .rsp := by rw [hs13_raw, hst12]; exact hs12_rsp
      have hs13_rdx : s13.regs.get .rdx = addr aC.out := by rw [hs13_raw, hst12]; exact hs12_rdx
      -- Step 13 & 14: vstore %xmm0, (%rdx); vstore %xmm1, 0x10(%rdx)
      have hf13 : eC.fetch s13 = some c2_i13 :=
        hfetch_at s13 (c2TailOff aC.preset + 21) c2_i13
          hs13_mem hs13_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
      obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step c2_i13 s13 := ⟨_, rfl⟩
      have hst13 : X86.step c2_i13 s13 =
          { (s13.writeMem128 (({ base := some .rdx } : Ea).addr s13 (s13.rip + 4#64)) (s13.getXmm .x0)) with
            rip := s13.rip + 4#64 } := by
        simp [X86.step, Cpu.stopped, hs13_live, c2_i13, Cpu.setRip,
          Op.lockIllegal, Op.anyLocked, Op.lockable, VMovKind.aligned]
      have hs14_live : s14.ms = none := by rw [hs14_raw, hst13]; exact hs13_live
      have hs14_rip : s14.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 25) := by
        rw [hs14_raw, hst13]; simp [hs13_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs14_rsp : s14.regs.get .rsp = eC.cpu.regs.get .rsp := by rw [hs14_raw, hst13]; exact hs13_rsp
      have hs14_rdx : s14.regs.get .rdx = addr aC.out := by rw [hs14_raw, hst13]; exact hs13_rdx
      have hdisjCodeOut : ∀ k < (c2Bytes aC.preset).size, ¬Within aC.out 32 (eC.base + BitVec.ofNat 64 k) := by
        intro k hk hw
        have hsz := hsz_ok aC.preset
        have hk64 : k < 2 ^ 64 := by
          cases hp : aC.preset <;> rw [hp] at hk hsz <;> dsimp only at hsz <;> omega
        have hc : code eC (eC.base + BitVec.ofNat 64 k) := by
          unfold code
          rw [hts, ← show c2Bytes aC.preset = X86_64.lantern_get_block_root_at_slot.presetBytes aC.preset from rfl,
            BitVec.add_comm eC.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
          cases hp : aC.preset <;> rw [hp] at hk hsz <;> dsimp only at hsz <;> omega
        exact hAdm.dataApart _ hw hc
      have hwrite128_code : ∀ (mem0 : Mem) (aOff : Nat) (hfit : Fits aOff 16)
          (hsub0 : ∀ p, Within aOff 8 p → Within aC.out 32 p)
          (hsub1 : ∀ p, Within (aOff + 8) 8 p → Within aC.out 32 p) (v : BitVec 128),
          bytesLoaded (c2Bytes aC.preset) eC.base mem0 →
          bytesLoaded (c2Bytes aC.preset) eC.base
            ((Cpu.writeMem128 { eC.cpu with mem := mem0 } (addr aOff) v).mem) := by
        intro mem0 aOff hfit hsub0 hsub1 v hbm
        refine ⟨hbm.1, fun k => ⟨(hbm.2 k).1, ?_⟩⟩
        have hnw : ¬Within aC.out 32 (eC.base + BitVec.ofNat 64 k.val) := hdisjCodeOut k.val k.isLt
        have hfit0 : Fits aOff 8 := by unfold Fits at hfit ⊢; omega
        have hfit1 : Fits (aOff + 8) 8 := by unfold Fits at hfit ⊢; omega
        have hnot0 : ¬Within aOff 8 (eC.base + BitVec.ofNat 64 k.val) := fun h => hnw (hsub0 _ h)
        have hnot1 : ¬Within (aOff + 8) 8 (eC.base + BitVec.ofNat 64 k.val) := fun h => hnw (hsub1 _ h)
        have hadd8 : addr aOff + 8 = addr (aOff + 8) := addr_add_nat aOff 8 (by unfold Fits at hfit; omega)
        simp only [Cpu.writeMem128, Cpu.writeMem, hadd8]
        rw [writeSize_q_unchanged _ _ _ hfit1 _ hnot1, writeSize_q_unchanged _ _ _ hfit0 _ hnot0]
        exact (hbm.2 k).2
      have hs14_mem_eq : s14.mem = (Cpu.writeMem128 { eC.cpu with mem := s13.mem } (addr aC.out) (s13.getXmm .x0)).mem := by
        rw [hs14_raw, hst13]
        have hea : (({ base := some .rdx } : Ea).addr s13 (s13.rip + 4#64)) = addr aC.out := by
          simp [Ea.addr, Ea.offset, hs13_rdx]
        rw [hea]; rfl
      have hs14_mem_code : bytesLoaded (c2Bytes aC.preset) eC.base s14.mem := by
        rw [hs14_mem_eq]
        exact hwrite128_code s13.mem aC.out (by unfold Fits at hOutFit ⊢; omega)
          (fun p hp => by unfold Within at hp ⊢; omega)
          (fun p hp => by unfold Within at hp ⊢; omega)
          (s13.getXmm .x0) (hs13_mem ▸ hload0)
      have hf14 : eC.fetch s14 = some c2_i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (c2Bytes aC.preset) (c2InstrAt aC.preset) eC.base s14
          (c2TailOff aC.preset + 25) c2_i14
          hs14_mem_code hs14_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
          (by cases aC.preset <;> simp [c2TailOff])
      obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step c2_i14 s14 := ⟨_, rfl⟩
      have hst14 : X86.step c2_i14 s14 =
          { (s14.writeMem128 (({ base := some .rdx, disp := 0x10#64 } : Ea).addr s14 (s14.rip + 5#64)) (s14.getXmm .x1)) with
            rip := s14.rip + 5#64 } := by
        simp [X86.step, Cpu.stopped, hs14_live, c2_i14, Cpu.setRip,
          Op.lockIllegal, Op.anyLocked, Op.lockable, VMovKind.aligned]
      have hs15_live : s15.ms = none := by rw [hs15_raw, hst14]; exact hs14_live
      have hs15_rip : s15.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 30) := by
        rw [hs15_raw, hst14, hs14_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs15_rsp : s15.regs.get .rsp = eC.cpu.regs.get .rsp := by rw [hs15_raw, hst14]; exact hs14_rsp
      have hs15_mem_eq : s15.mem = (Cpu.writeMem128 { eC.cpu with mem := s14.mem } (addr (aC.out + 16)) (s14.getXmm .x1)).mem := by
        rw [hs15_raw, hst14]
        have hea : (({ base := some .rdx, disp := 0x10#64 } : Ea).addr s14 (s14.rip + 5#64)) = addr (aC.out + 16) := by
          simp [Ea.addr, Ea.offset, hs14_rdx]
          exact addr_add_nat aC.out 16 (by unfold Fits at hOutFit; omega)
        rw [hea]; rfl
      have hs15_mem_code : bytesLoaded (c2Bytes aC.preset) eC.base s15.mem := by
        rw [hs15_mem_eq]
        exact hwrite128_code s14.mem (aC.out + 16) (by unfold Fits at hOutFit ⊢; omega)
          (fun p hp => by unfold Within at hp ⊢; omega)
          (fun p hp => by unfold Within at hp ⊢; omega)
          (s14.getXmm .x1) hs14_mem_code
      -- Step 15 & 16: xor %eax, %eax; ret
      have hf15 : eC.fetch s15 = some c2_i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (c2Bytes aC.preset) (c2InstrAt aC.preset) eC.base s15
          (c2TailOff aC.preset + 30) c2_i15
          hs15_mem_code hs15_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
          (by cases aC.preset <;> simp [c2TailOff])
      obtain ⟨s16, hs16_raw⟩ : ∃ s16, s16 = X86.step c2_i15 s15 := ⟨_, rfl⟩
      have hst15 : X86.step c2_i15 s15 =
          let res := Value.trunc .d (s15.getReg .d .rax ^^^ s15.getReg .d .rax)
          ((s15.undefBit.2.setFlags (Flags.logic .d res s15.undefBit.1 s15.flags)).setReg .d .rax res).setRip
            (s15.rip + 2#64) := by
        simp [X86.step, Cpu.stopped, hs15_live, c2_i15, Op.lockIllegal, wellFormed2, Operand.isMem,
          Cpu.readOperand, Cpu.writeOperand]
      have hs16_live : s16.ms = none := by rw [hs16_raw, hst15]; exact hs15_live
      have hs16_rip : s16.rip = eC.base + BitVec.ofNat 64 (c2TailOff aC.preset + 32) := by
        rw [hs16_raw, hst15]; dsimp only [Cpu.setRip, Cpu.setFlags, Cpu.setReg]
        rw [hs15_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs16_rsp : s16.regs.get .rsp = eC.cpu.regs.get .rsp := by
        rw [hs16_raw, hst15, Cpu.setRip_regs]; simp [Cpu.setReg, Regs.get_set_ne, hs15_rsp]
      have hs16_mem_code : bytesLoaded (c2Bytes aC.preset) eC.base s16.mem := by
        rw [hs16_raw, hst15]; exact hs15_mem_code
      have hf16 : eC.fetch s16 = some c2_i16 := by
        rw [hfetch]
        exact fetchAt_of_loaded (c2Bytes aC.preset) (c2InstrAt aC.preset) eC.base s16
          (c2TailOff aC.preset + 32) c2_i16
          hs16_mem_code hs16_rip
          (by cases aC.preset <;> decide)
          (by cases aC.preset <;> rw [hsz_ok] <;> simp [c2TailOff] <;> decide)
          (by cases aC.preset <;> simp [c2TailOff])
      obtain ⟨s17, hs17_raw⟩ : ∃ s17, s17 = X86.step c2_i16 s16 := ⟨_, rfl⟩
      let trOk : List (Val × Instr) :=
        [(eC.cpu.rip, c2_i0), (s1.rip, c2_i1), (s2.rip, c2_i2), (s3.rip, c2_i3 aC.preset),
         (s4.rip, c2_i4), (s5.rip, c2_i5), (s6.rip, c2_i6 aC.preset), (s7.rip, c2_i7 aC.preset),
         (s8.rip, c2_i8 aC.preset), (s9.rip, c2_i9), (s10.rip, c2_i10), (s11.rip, c2_i11),
         (s12.rip, c2_i12), (s13.rip, c2_i13), (s14.rip, c2_i14), (s15.rip, c2_i15), (s16.rip, c2_i16)]
      have hrun' : Run eC.fetch eC.cpu trOk s17 :=
        .step hAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸
          .step hs2_live hf2 (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸
            .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸
              .step hs6_live hf6 (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸
                .step hs8_live hf8 (hs9_raw ▸ .step hs9_live hf9 (hs10_raw ▸
                  .step hs10_live hf10 (hs11_raw ▸ .step hs11_live hf11 (hs12_raw ▸
                    .step hs12_live hf12 (hs13_raw ▸ .step hs13_live hf13 (hs14_raw ▸
                      .step hs14_live hf14 (hs15_raw ▸ .step hs15_live hf15 (hs16_raw ▸
                        .step hs16_live hf16 (hs17_raw ▸ .nil s17)))))))))))))))))
      have hcl' : closes 0 trOk = true := by
        cases aC.preset <;>
          simp [trOk, closes, isReturn, isCall, c2_i0, c2_i1, c2_i2, c2_i3, c2_i4, c2_i5, c2_i6,
            c2_i7, c2_i8, c2_i9, c2_i10, c2_i11, c2_i12, c2_i13, c2_i14, c2_i15, c2_i16]
      obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
      have hcanon16 : canonical (s16.mem.readSize .q (s16.regs.get .rsp)) = true := by
        have hfitRsp : Fits (eC.cpu.regs.get .rsp).toNat 8 := by
          have := hAdm.stackFits; rw [hB8] at this; unfold Fits; exact this.2
        have hmem8 : ∀ j < 8, s16.mem.read (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
            eC.cpu.mem.read (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj
          have hst : stack eC (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
            stack_b8 eC hB8 hAdm.stackFits j hj
          have hnw : ¬Within aC.out 32 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
            (hAdm.stackApart _ hst).2.2
          have hm16 : s16.mem = s15.mem := by
            rw [hs16_raw, hst15]; simp [Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.undefBit]
          have hadd8a : addr aC.out + 8 = addr (aC.out + 8) := addr_add_nat aC.out 8 (by unfold Fits at hOutFit; omega)
          have hadd8b : addr (aC.out + 16) + 8 = addr (aC.out + 24) := addr_add_nat (aC.out + 16) 8 (by unfold Fits at hOutFit; omega)
          have hfit0 : Fits aC.out 8 := by unfold Fits at hOutFit ⊢; omega
          have hfit0' : Fits (aC.out + 8) 8 := by unfold Fits at hOutFit ⊢; omega
          have hfit1 : Fits (aC.out + 16) 8 := by unfold Fits at hOutFit ⊢; omega
          have hfit1' : Fits (aC.out + 24) 8 := by unfold Fits at hOutFit ⊢; omega
          have hnot0a : ¬Within aC.out 8 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun h => hnw (by unfold Within at h ⊢; omega)
          have hnot0b : ¬Within (aC.out + 8) 8 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun h => hnw (by unfold Within at h ⊢; omega)
          have hnot1a : ¬Within (aC.out + 16) 8 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun h => hnw (by unfold Within at h ⊢; omega)
          have hnot1b : ¬Within (aC.out + 24) 8 (eC.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun h => hnw (by unfold Within at h ⊢; omega)
          rw [hm16, hs15_mem_eq, hs14_mem_eq, hs13_mem]
          simp only [Cpu.writeMem128, Cpu.writeMem, hadd8a, hadd8b]
          rw [writeSize_q_unchanged _ _ _ hfit1' _ hnot1b,
            writeSize_q_unchanged _ _ _ hfit1 _ hnot1a,
            writeSize_q_unchanged _ _ _ hfit0' _ hnot0b,
            writeSize_q_unchanged _ _ _ hfit0 _ hnot0a]
        have hread_eq : s16.mem.readSize .q (s16.regs.get .rsp) =
            eC.cpu.mem.readSize .q (eC.cpu.regs.get .rsp) := by
          rw [hs16_rsp]; exact readN_eq_of_bytes_eq s16.mem eC.cpu.mem (eC.cpu.regs.get .rsp) hfitRsp hmem8
        rw [hread_eq]; exact hAdm.returnCanonical
      have hfc_live : fc.ms = none := by rw [hs17_raw]; exact (step_ret s16 hs16_live hcanon16).1
      simp only [hlt, hle, and_self, ↓reduceIte]
      refine ⟨rfl, hfc_live, fun obs hobs => ?_⟩
      have hobs_eq : obs = [(eC.cpu, c2_i0), (s1, c2_i1), (s2, c2_i2), (s3, c2_i3 aC.preset),
          (s4, c2_i4), (s5, c2_i5), (s6, c2_i6 aC.preset), (s7, c2_i7 aC.preset),
          (s8, c2_i8 aC.preset), (s9, c2_i9), (s10, c2_i10), (s11, c2_i11),
          (s12, c2_i12), (s13, c2_i13), (s14, c2_i14), (s15, c2_i15), (s16, c2_i16)] := by
        rw [hobs]
        dsimp only [trOk, List.map]
        rw [observe_cons, ← hs1_raw, observe_cons, ← hs2_raw, observe_cons, ← hs3_raw,
          observe_cons, ← hs4_raw, observe_cons, ← hs5_raw, observe_cons, ← hs6_raw,
          observe_cons, ← hs7_raw, observe_cons, ← hs8_raw, observe_cons, ← hs9_raw,
          observe_cons, ← hs10_raw, observe_cons, ← hs11_raw, observe_cons, ← hs12_raw,
          observe_cons, ← hs13_raw, observe_cons, ← hs14_raw, observe_cons, ← hs15_raw,
          observe_cons, ← hs16_raw]
        rfl
      rw [hobs_eq]
      have ha0 : fnAccessOf c2_i0 eC.cpu = [⟨false, eC.cpu.regs.get .rsi, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i0, Ea.offset]
      have ha1 : fnAccessOf c2_i1 s1 = [⟨false, s1.regs.get .rdi + 0x30#64, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i1, Ea.offset]
      have ha11 : fnAccessOf c2_i11 s11 = [⟨false, s11.regs.get .rax, 16⟩] := by
        simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, c2_i11]
      have ha12 : fnAccessOf c2_i12 s12 = [⟨false, s12.regs.get .rax + 0x10#64, 16⟩] := by
        simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, c2_i12]
      have ha13 : fnAccessOf c2_i13 s13 = [⟨true, s13.regs.get .rdx, 16⟩] := by
        simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, c2_i13]
      have ha14 : fnAccessOf c2_i14 s14 = [⟨true, s14.regs.get .rdx + 0x10#64, 16⟩] := by
        simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, c2_i14]
      have ha16 : fnAccessOf c2_i16 s16 = [⟨false, s16.regs.get .rsp, 8⟩] := rfl
      have hno2 : fnAccessOf c2_i2 s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i2]
      have hno3 : fnAccessOf (c2_i3 aC.preset) s3 = [] := by cases aC.preset <;> rfl
      have hno4 : fnAccessOf c2_i4 s4 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i4]
      have hno5 : fnAccessOf c2_i5 s5 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i5]
      have hno6 : fnAccessOf (c2_i6 aC.preset) s6 = [] := by cases aC.preset <;> rfl
      have hno7 : fnAccessOf (c2_i7 aC.preset) s7 = [] := by cases aC.preset <;> rfl
      have hno8 : fnAccessOf (c2_i8 aC.preset) s8 = [] := by cases aC.preset <;> rfl
      have hno9 : fnAccessOf c2_i9 s9 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i9]
      have hno10 : fnAccessOf c2_i10 s10 = [] := rfl
      have hno15 : fnAccessOf c2_i15 s15 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i15]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_eq (hrsp_eq _ rfl)
        · exact Nat.le_of_eq (hrsp_eq _ hs1_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs2_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs3_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs4_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs5_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs6_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs7_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs8_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs9_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs10_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs11_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs12_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs13_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs14_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs15_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs16_rsp)
      · have hs12_rax10 : s12.regs.get .rax + 0x10#64 = addr (aC.state +
            GetBlockRootAtSlot.beaconStateBlockRootsOffset +
            32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + 16) := by
          rw [hs12_rax, hs11_rax]
          have hidx_lt : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
              GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := by
            apply Nat.mod_lt; cases aC.preset <;> decide
          exact addr_add_nat _ 16 (by unfold Fits at hStateFit; omega)
        have hkeep0 := hnotin_rsp ((List.range 8).map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k)) (by
          intro q hq; simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨k, hk, rfl⟩; right; rw [hrsi]; exact within_of_add hSlotFit hk)
        have hkeep1 := hnotin_rsp ((List.range 8).map (fun k => addr aC.state + 0x30#64 + BitVec.ofNat 64 k)) (by
          intro q hq; simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨k, hk, rfl⟩; left
          rw [addr_add_nat aC.state 0x30 (by unfold Fits at hStateFit; omega),
            addr_add_nat (aC.state + 0x30) k (by unfold Fits at hStateFit; omega),
            show aC.state + 0x30 + k = aC.state + (0x30 + k) by omega,
            ← addr_add_nat aC.state (0x30 + k) (by unfold Fits at hStateFit; omega)]
          exact within_of_add hStateFit (by
            cases hp : aC.preset <;> dsimp only [GetBlockRootAtSlot.beaconStateMinBytes] <;> omega))
        have hkeep11 := hnotin_rsp ((List.range 16).map (fun k => s11.regs.get .rax + BitVec.ofNat 64 k)) (by
          intro q hq; simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨k, hk, rfl⟩; left
          have hidx_lt : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
              GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := by
            apply Nat.mod_lt; cases aC.preset <;> decide
          have hkBound : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + k <
              GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
            unfold GetBlockRootAtSlot.beaconStateBlockRootsOffset
            cases aC.preset <;>
              dsimp only [GetBlockRootAtSlot.beaconStateMinBytes, GetBlockRootAtSlot.slotsPerHistoricalRoot] at hidx_lt ⊢ <;>
              omega
          have hadd : aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + k =
              aC.state + (GetBlockRootAtSlot.beaconStateBlockRootsOffset +
                32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + k) := by omega
          rw [hs11_rax, addr_add_nat _ k (by unfold Fits at hStateFit; omega), hadd,
            ← addr_add_nat aC.state _ (by unfold Fits at hStateFit; omega)]
          exact within_of_add hStateFit hkBound)
        have hkeep12 := hnotin_rsp ((List.range 16).map (fun k => (s12.regs.get .rax + 0x10#64) + BitVec.ofNat 64 k)) (by
          intro q hq; simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨k, hk, rfl⟩; left
          have hidx_lt : u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset <
              GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset := by
            apply Nat.mod_lt; cases aC.preset <;> decide
          have hkBound : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + (16 + k) <
              GetBlockRootAtSlot.beaconStateMinBytes aC.preset := by
            unfold GetBlockRootAtSlot.beaconStateBlockRootsOffset
            cases aC.preset <;>
              dsimp only [GetBlockRootAtSlot.beaconStateMinBytes, GetBlockRootAtSlot.slotsPerHistoricalRoot] at hidx_lt ⊢ <;>
              omega
          have hadd : aC.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + 16 + k =
              aC.state + (GetBlockRootAtSlot.beaconStateBlockRootsOffset +
                32 * (u64At mC aC.slot % GetBlockRootAtSlot.slotsPerHistoricalRoot aC.preset) + (16 + k)) := by omega
          rw [hs12_rax10, addr_add_nat _ k (by unfold Fits at hStateFit; omega), hadd,
            ← addr_add_nat aC.state _ (by unfold Fits at hStateFit; omega)]
          exact within_of_add hStateFit hkBound)
        simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.nil_append, List.cons_append, List.append_nil,
          ha0, ha1, hno2, hno3, hno4, hno5, hno6, hno7, hno8, hno9, hno10, ha11, ha12, ha13, ha14, hno15, ha16,
          show (false == false) = true from rfl, show (true == false) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, DataAccess.addresses, hs1_rdi, hrdi]
        rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          hkeep0, hkeep1, hkeep11, hkeep12, hfilt_rsp_only s16 hs16_rsp, List.append_nil]
        simp only [List.append_assoc, hs11_rax, hs12_rax10]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.nil_append, List.cons_append, List.append_nil,
          ha0, ha1, hno2, hno3, hno4, hno5, hno6, hno7, hno8, hno9, hno10, ha11, ha12, ha13, ha14, hno15, ha16,
          show (false == true) = false from rfl, show (true == true) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, DataAccess.addresses, hs13_rdx, hs14_rdx, hrdx]
      · apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (cases aC.preset <;> rfl)
    · -- Error path 2 (10 instructions: slot < state.slot, but > SLOTS_PER_HISTORICAL_ROOT)
      have hja_t : (!s7.flags.cf && !s7.flags.zf) = true := by
        rw [hs7_ja]; unfold GetBlockRootAtSlot.beaconStateSlotOffset at hle; exact decide_eq_true (by omega)
      have hs8_rip : s8.rip = eC.base + BitVec.ofNat 64 (c2ErrOff aC.preset) := by
        rw [hs8_raw, hstep7, hja_t, hs7_rip]
        cases aC.preset <;>
          simp [c2OffJA, c2ErrOff, BitVec.add_assoc] <;> rfl
      obtain ⟨fE, sE1, hsE1_raw, hrunE, hclE, hsE1_rsp, hfE_live⟩ := run_err_tail s8 hs8_live hs8_mem hs8_rip hs8_rsp
      let trErr2 : List (Val × Instr) :=
        [(eC.cpu.rip, c2_i0), (s1.rip, c2_i1), (s2.rip, c2_i2), (s3.rip, c2_i3 aC.preset),
         (s4.rip, c2_i4), (s5.rip, c2_i5), (s6.rip, c2_i6 aC.preset), (s7.rip, c2_i7 aC.preset),
         (s8.rip, c2_iErr0), (sE1.rip, c2_iErr1)]
      have hrun' : Run eC.fetch eC.cpu trErr2 fE :=
        .step hAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸
          .step hs2_live hf2 (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸
            .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸
              .step hs6_live hf6 (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸ hrunE))))))))
      have hcl' : closes 0 trErr2 = true := by
        dsimp only [trErr2]
        simp only [closes, isReturn, isCall, c2_i0, c2_i1, c2_i2, c2_i3, c2_i4, c2_i5, c2_i6, c2_i7,
          c2_iErr0, c2_iErr1]
        cases aC.preset <;> rfl
      obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
      simp only [hlt, hle, ↓reduceIte, and_false]
      refine ⟨rfl, hfE_live, fun obs hobs => ?_⟩
      have hobs_eq : obs = [(eC.cpu, c2_i0), (s1, c2_i1), (s2, c2_i2), (s3, c2_i3 aC.preset),
          (s4, c2_i4), (s5, c2_i5), (s6, c2_i6 aC.preset), (s7, c2_i7 aC.preset),
          (s8, c2_iErr0), (sE1, c2_iErr1)] := by
        rw [hobs]
        dsimp only [trErr2, List.map]
        rw [observe_cons, ← hs1_raw, observe_cons, ← hs2_raw, observe_cons, ← hs3_raw,
          observe_cons, ← hs4_raw, observe_cons, ← hs5_raw, observe_cons, ← hs6_raw,
          observe_cons, ← hs7_raw, observe_cons, ← hs8_raw, observe_cons, ← hsE1_raw]
        rfl
      rw [hobs_eq]
      have ha0 : fnAccessOf c2_i0 eC.cpu = [⟨false, eC.cpu.regs.get .rsi, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i0, Ea.offset]
      have ha1 : fnAccessOf c2_i1 s1 = [⟨false, s1.regs.get .rdi + 0x30#64, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i1, Ea.offset]
      have haE0 : fnAccessOf c2_iErr0 s8 = [] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_iErr0]
      have haE1 : fnAccessOf c2_iErr1 sE1 = [⟨false, sE1.regs.get .rsp, 8⟩] := rfl
      have hno2 : fnAccessOf c2_i2 s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i2]
      have hno3 : fnAccessOf (c2_i3 aC.preset) s3 = [] := by cases aC.preset <;> rfl
      have hno4 : fnAccessOf c2_i4 s4 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i4]
      have hno5 : fnAccessOf c2_i5 s5 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i5]
      have hno6 : fnAccessOf (c2_i6 aC.preset) s6 = [] := by cases aC.preset <;> rfl
      have hno7 : fnAccessOf (c2_i7 aC.preset) s7 = [] := by cases aC.preset <;> rfl
      have hkeep0 := hnotin_rsp ((List.range 8).map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k)) (by
        intro q hq; simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨k, hk, rfl⟩; right; rw [hrsi]; exact within_of_add hSlotFit hk)
      have hkeep1 := hnotin_rsp ((List.range 8).map (fun k => addr aC.state + 0x30#64 + BitVec.ofNat 64 k)) (by
        intro q hq; simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨k, hk, rfl⟩; left
        rw [addr_add_nat aC.state 0x30 (by unfold Fits at hStateFit; omega),
          addr_add_nat (aC.state + 0x30) k (by unfold Fits at hStateFit; omega),
          show aC.state + 0x30 + k = aC.state + (0x30 + k) by omega,
          ← addr_add_nat aC.state (0x30 + k) (by unfold Fits at hStateFit; omega)]
        exact within_of_add hStateFit (show 0x30 + k < GetBlockRootAtSlot.beaconStateMinBytes aC.preset by omega))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_eq (hrsp_eq _ rfl)
        · exact Nat.le_of_eq (hrsp_eq _ hs1_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs2_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs3_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs4_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs5_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs6_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs7_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hs8_rsp)
        · exact Nat.le_of_eq (hrsp_eq _ hsE1_rsp)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.nil_append, List.cons_append, List.append_nil,
          ha0, ha1, hno2, hno3, hno4, hno5, hno6, hno7, haE0, haE1,
          show (false == false) = true from rfl, ↓reduceIte, DataAccess.addresses, hs1_rdi, hrdi]
        rw [List.filter_append, List.filter_append, hkeep0, hkeep1, hfilt_rsp_only sE1 hsE1_rsp, List.append_nil]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.append_nil,
          ha0, ha1, hno2, hno3, hno4, hno5, hno6, hno7, haE0, haE1,
          show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      · apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (cases aC.preset <;> rfl)
  · -- Error path 1 (6 instructions: !(slot < state.slot))
    have hcf_f : s3.flags.cf = false := by
      rw [hs3_cf]; exact decide_eq_false hlt
    have hs4_rip : s4.rip = eC.base + BitVec.ofNat 64 (c2ErrOff aC.preset) := by
      rw [hs4_raw, hstep3, hcf_f, hs3_rip]
      cases aC.preset <;>
        simp [c2ErrOff, BitVec.add_assoc] <;> rfl
    obtain ⟨fE, sE1, hsE1_raw, hrunE, hclE, hsE1_rsp, hfE_live⟩ := run_err_tail s4 hs4_live hs4_mem hs4_rip hs4_rsp
    let trErr1 : List (Val × Instr) :=
      [(eC.cpu.rip, c2_i0), (s1.rip, c2_i1), (s2.rip, c2_i2), (s3.rip, c2_i3 aC.preset),
       (s4.rip, c2_iErr0), (sE1.rip, c2_iErr1)]
    have hrun' : Run eC.fetch eC.cpu trErr1 fE :=
      .step hAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸
        .step hs2_live hf2 (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸ hrunE))))
    have hcl' : closes 0 trErr1 = true := by
      dsimp only [trErr1]
      simp only [closes, isReturn, isCall, c2_i0, c2_i1, c2_i2, c2_i3, c2_iErr0, c2_iErr1]
      cases aC.preset <;> rfl
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    simp only [hlt, ↓reduceIte, false_and]
    refine ⟨rfl, hfE_live, fun obs hobs => ?_⟩
    have hobs_eq : obs = [(eC.cpu, c2_i0), (s1, c2_i1), (s2, c2_i2), (s3, c2_i3 aC.preset),
        (s4, c2_iErr0), (sE1, c2_iErr1)] := by
      rw [hobs]
      dsimp only [trErr1, List.map]
      rw [observe_cons, ← hs1_raw, observe_cons, ← hs2_raw, observe_cons, ← hs3_raw,
        observe_cons, ← hs4_raw, observe_cons, ← hsE1_raw]
      rfl
    rw [hobs_eq]
    have ha0 : fnAccessOf c2_i0 eC.cpu = [⟨false, eC.cpu.regs.get .rsi, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i0, Ea.offset]
    have ha1 : fnAccessOf c2_i1 s1 = [⟨false, s1.regs.get .rdi + 0x30#64, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i1, Ea.offset]
    have haE0 : fnAccessOf c2_iErr0 s4 = [] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_iErr0]
    have haE1 : fnAccessOf c2_iErr1 sE1 = [⟨false, sE1.regs.get .rsp, 8⟩] := rfl
    have hno2 : fnAccessOf c2_i2 s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, c2_i2]
    have hno3 : fnAccessOf (c2_i3 aC.preset) s3 = [] := by cases aC.preset <;> rfl
    have hkeep0 := hnotin_rsp ((List.range 8).map (fun k => eC.cpu.regs.get .rsi + BitVec.ofNat 64 k)) (by
      intro q hq; simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨k, hk, rfl⟩; right; rw [hrsi]; exact within_of_add hSlotFit hk)
    have hkeep1 := hnotin_rsp ((List.range 8).map (fun k => addr aC.state + 0x30#64 + BitVec.ofNat 64 k)) (by
      intro q hq; simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨k, hk, rfl⟩; left
      rw [addr_add_nat aC.state 0x30 (by unfold Fits at hStateFit; omega),
        addr_add_nat (aC.state + 0x30) k (by unfold Fits at hStateFit; omega),
        show aC.state + 0x30 + k = aC.state + (0x30 + k) by omega,
        ← addr_add_nat aC.state (0x30 + k) (by unfold Fits at hStateFit; omega)]
      exact within_of_add hStateFit (show 0x30 + k < GetBlockRootAtSlot.beaconStateMinBytes aC.preset by omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.le_of_eq (hrsp_eq _ rfl)
      · exact Nat.le_of_eq (hrsp_eq _ hs1_rsp)
      · exact Nat.le_of_eq (hrsp_eq _ hs2_rsp)
      · exact Nat.le_of_eq (hrsp_eq _ hs3_rsp)
      · exact Nat.le_of_eq (hrsp_eq _ hs4_rsp)
      · exact Nat.le_of_eq (hrsp_eq _ hsE1_rsp)
    · simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        List.nil_append, List.cons_append, List.append_nil,
        ha0, ha1, hno2, hno3, haE0, haE1,
        show (false == false) = true from rfl, ↓reduceIte, DataAccess.addresses, hs1_rdi, hrdi]
      rw [List.filter_append, List.filter_append, hkeep0, hkeep1, hfilt_rsp_only sE1 hsE1_rsp, List.append_nil]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        List.append_nil,
        ha0, ha1, hno2, hno3, haE0, haE1,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (cases aC.preset <;> rfl)

/-! ## Caller Composition (`eval_fn`, `equal`, `publicTrace`) -/

private theorem rsp_add8_sub56 (r : Val) : r + 8 - BitVec.ofNat 64 56 = r - 48#64 := by
  bv_omega

private theorem sub48_add24_eq_sub24 (r : Val) (hge : 48 ≤ r.toNat) :
    (r - 48#64).toNat + 24 = (r - 24#64).toNat := by
  bv_omega

private theorem sub_add_of_le (r : Val) (a : Nat) (hle : (r - 48#64).toNat ≤ a) (ha : a < 2 ^ 64) :
    (addr a - (r - 48#64)).toNat = a - (r - 48#64).toNat := by
  have ha' : (addr a).toNat = a := by simp [addr, Lantern.Reference.addr, Nat.mod_eq_of_lt ha]
  rw [BitVec.toNat_sub, ha']
  have hlt : (r - 48#64).toNat < 2 ^ 64 := (r - 48#64).isLt
  omega

private theorem bv_sub48_add_off (r : Val) (off : Nat) (hoff : off < 56) :
    (r - 48#64 + BitVec.ofNat 64 off - (r - 48#64)).toNat = off := by bv_omega

private theorem bv_sub40_add_j (r : Val) (j : Nat) :
    r - 40#64 + BitVec.ofNat 64 j = r - 48#64 + BitVec.ofNat 64 (8 + j) := by bv_omega

private theorem bv_sub32_add_j (r : Val) (j : Nat) :
    r - 32#64 + BitVec.ofNat 64 j = r - 48#64 + BitVec.ofNat 64 (16 + j) := by bv_omega

private theorem bv_sub24_add_j (r : Val) (j : Nat) :
    r - 24#64 + BitVec.ofNat 64 j = r - 48#64 + BitVec.ofNat 64 (24 + j) := by bv_omega

private theorem bv_add_j_sub48 (r : Val) (j : Nat) :
    r + BitVec.ofNat 64 j = r - 48#64 + BitVec.ofNat 64 (48 + j) := by bv_omega

private theorem bv_eq_addr (r : Val) :
    r = addr r.toNat := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_addr_sub24 (r : Val) :
    addr (r - 24#64).toNat = r - 24#64 := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_fits_sub24 (r : Val) (h : 48 ≤ r.toNat) :
    (r - 24#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_mod8_sub24 (r : Val) (hal : r.toNat % 16 = 8) :
    (r - 24#64).toNat % 8 = 0 := by bv_omega

private theorem bv_sub24_add_off_toNat (r : Val) (a : Nat) (h48 : 48 ≤ r.toNat)
    (hge : (r - 24#64).toNat ≤ a) (hlt : a < (r - 24#64).toNat + 8) :
    (r - 24#64 + BitVec.ofNat 64 (a - (r - 24#64).toNat)).toNat =
      (r - 24#64).toNat + (a - (r - 24#64).toNat) := by bv_omega

private theorem bv_code_idx_lt (base : Val) (k : Nat) (hk : k < 55) :
    (base + BitVec.ofNat 64 k - base).toNat < 55 := by bv_omega

private theorem bv_base_add_sub_toNat (base : Val) (k n : Nat) (hk : k < n) (hn : n ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 k - base).toNat = k := by bv_omega

private theorem bv_sub40_add8 (r : Val) : r - 40#64 + 8#64 = r - 32#64 := by bv_omega

private theorem bv_sub40_sub8 (r : Val) : r - 40#64 - 8#64 = r - 48#64 := by bv_omega

private theorem bv_sub40_add16 (r : Val) : r - 40#64 + 16#64 = r - 24#64 := by bv_omega

private theorem bv_call1_target (base t : Val) :
    base + BitVec.ofNat 64 21 + 5#64 + (t - (base + 26#64)) = t := by bv_omega

private theorem bv_call2_target (base t : Val) :
    base + 45#64 + 5#64 + (t - (base + 50#64)) = t := by bv_omega

private theorem bv_fits_sub48 (r : Val) (h : 48 ≤ r.toNat) :
    (r - 48#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_fits_sub40 (r : Val) (h : 48 ≤ r.toNat) :
    (r - 40#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_fits_sub32 (r : Val) (h : 48 ≤ r.toNat) :
    (r - 32#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_addr_sub24_ne_sub48 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    addr ((r - 24#64).toNat + j) ≠ r - 48#64 + BitVec.ofNat 64 k := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_sub40_ne_sub48 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r - 40#64 + BitVec.ofNat 64 j ≠ r - 48#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_sub32_ne_sub48 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r - 32#64 + BitVec.ofNat 64 j ≠ r - 48#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_sub40_ne_sub32 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r - 40#64 + BitVec.ofNat 64 j ≠ r - 32#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_not_within_sub32_sub40 (r : Val) :
    ¬((r - 32#64).toNat ≤ (r - 40#64).toNat ∧ (r - 40#64).toNat < (r - 32#64).toNat + 8) := by
  bv_omega

private theorem bv_sub40_add_j_eq_addr (r : Val) (j : Nat) (_hj : j < 8) :
    r - 40#64 + BitVec.ofNat 64 j = addr ((r - 40#64).toNat + j) := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_sub40_eq_addr (r : Val) :
    r - 40#64 = addr (r - 40#64).toNat := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_sub32_eq_addr (r : Val) :
    r - 32#64 = addr (r - 32#64).toNat := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_sub32_add_j_eq_addr (r : Val) (j : Nat) (_hj : j < 8) :
    r - 32#64 + BitVec.ofNat 64 j = addr ((r - 32#64).toNat + j) := by
  dsimp only [addr, Lantern.Reference.addr]; bv_omega

private theorem bv_sub48_mod8 (r : Val) (hal : r.toNat % 16 = 8) :
    (r - 48#64).toNat % 16 = 8 := by bv_omega

private theorem bv_sub48_stackFits (r : Val) (hge : 48 ≤ r.toNat) :
    8 ≤ (r - 48#64).toNat + 8 ∧ (r - 48#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_sub48_add8_sub8 (r : Val) :
    r - 48#64 + 8 - BitVec.ofNat 64 8 = r - 48#64 := by bv_omega

private theorem bv_sub48_of_sub_lt8 (r p : Val) (_hp : (p - (r - 48#64)).toNat < 8) :
    p = r - 48#64 + BitVec.ofNat 64 (p - (r - 48#64)).toNat := by bv_omega

private theorem bv_not_within_sub24_sub48 (r : Val) (j : Nat) (hj : j < 8) :
    ¬((r - 24#64).toNat ≤ (r - 48#64 + BitVec.ofNat 64 j).toNat ∧
      (r - 48#64 + BitVec.ofNat 64 j).toNat < (r - 24#64).toNat + 8) := by bv_omega

private theorem bv_within_sub24_eq (r p : Val) (h1 : (r - 24#64).toNat ≤ p.toNat)
    (h2 : p.toNat < (r - 24#64).toNat + 8) :
    p = r - 24#64 + BitVec.ofNat 64 (p.toNat - (r - 24#64).toNat) := by bv_omega

private theorem bv_stack8_sub48_to_stack56 (r p : Val)
    (hp : (p - (r - 48#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) :
    (p - (r + 8 - BitVec.ofNat 64 56)).toNat < 56 := by bv_omega

private theorem bv_sub48_add8_eq_sub40 (r : Val) : r - 48#64 + 8 = r - 40#64 := by bv_omega

private theorem bv_stack56_rsp (r : Val) : (r + 8 - r).toNat ≤ 56 := by bv_omega
private theorem bv_stack56_sub40 (r : Val) : (r + 8 - (r - 40#64)).toNat ≤ 56 := by bv_omega
private theorem bv_stack56_c1 (r xrsp : Val) (h : (r - 48#64 + 8 - xrsp).toNat ≤ 8) :
    (r + 8 - xrsp).toNat ≤ 56 := by bv_omega

private theorem bv_not_within_sub24_add (r : Val) (j : Nat) (hj : j < 8) :
    ¬((r - 24#64).toNat ≤ (r + BitVec.ofNat 64 j).toNat ∧
      (r + BitVec.ofNat 64 j).toNat < (r - 24#64).toNat + 8) := by bv_omega

private theorem bv_add_ne_sub48 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r + BitVec.ofNat 64 j ≠ r - 48#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_add_ne_sub32 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r + BitVec.ofNat 64 j ≠ r - 32#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_add_ne_sub40 (r : Val) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    r + BitVec.ofNat 64 j ≠ r - 40#64 + BitVec.ofNat 64 k := by bv_omega

private theorem bv_sub40_add40 (r : Val) : r - 40#64 + 40#64 = r := by bv_omega
private theorem bv_sub40_add0 (r : Val) : r - 40#64 + 0#64 = r - 40#64 := by bv_omega

private theorem bv_not_within_sub24_suboff (r off : Val) (j : Nat) (hj : j < 8)
    (hoff : off = 40#64 ∨ off = 32#64) :
    ¬((r - 24#64).toNat ≤ (r - off + BitVec.ofNat 64 j).toNat ∧
      (r - off + BitVec.ofNat 64 j).toNat < (r - 24#64).toNat + 8) := by
  rcases hoff with rfl | rfl <;> bv_omega

private theorem bv_suboff_ne_sub48 (r off : Val) (j k : Nat) (hj : j < 8) (hk : k < 8)
    (hoff : off = 40#64 ∨ off = 32#64) :
    r - off + BitVec.ofNat 64 j ≠ r - 48#64 + BitVec.ofNat 64 k := by
  rcases hoff with rfl | rfl <;> bv_omega

private theorem bv_not_stack8_add (r : Val) (j : Nat) (hj : j < 8) :
    ¬(r + BitVec.ofNat 64 j - (r - 48#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by bv_omega

private theorem epoch_slot_apart_contradiction (a : Args) (e : Contract.Env) (slotAddr : Nat)
    (hslotAddr_val : slotAddr = (e.cpu.regs.get .rsp - 24#64).toNat)
    (hEntEpoch : Fits a.epoch 8) (hslotFit : Fits slotAddr 8)
    (hslotAddr_eq : addr slotAddr = e.cpu.regs.get .rsp - 24#64)
    (hstack_sub24 : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j))
    (hb56 : e.bound = 56) (hrsp_ge48 : 48 ≤ (e.cpu.regs.get .rsp).toNat)
    (hstackApart : ∀ p, stack e p → ¬Within a.epoch 8 p)
    (hnot : ¬Apart a.epoch 8 slotAddr 8) : False := by
  unfold Apart at hnot
  unfold Fits at hEntEpoch hslotFit
  by_cases hc : a.epoch ≤ slotAddr
  · have haddr : addr slotAddr = addr a.epoch + BitVec.ofNat 64 (slotAddr - a.epoch) := by
      rw [addr_add_nat a.epoch (slotAddr - a.epoch) (by omega), Nat.add_sub_of_le hc]
    have hW : Within a.epoch 8 (addr slotAddr) := by
      rw [haddr]; exact within_of_add hEntEpoch (by omega)
    have hS : stack e (addr slotAddr) := by
      rw [hslotAddr_eq]; simpa using hstack_sub24 0 (by omega)
    exact hstackApart (addr slotAddr) hS hW
  · have hW : Within a.epoch 8 (addr a.epoch) := by
      have haddr : addr a.epoch = addr a.epoch + BitVec.ofNat 64 0 := by simp [BitVec.add_zero]
      rw [haddr]; exact within_of_add hEntEpoch (by decide)
    have hS : stack e (addr a.epoch) := by
      unfold stack stackLow; rw [hb56, rsp_add8_sub56]
      have hle : (e.cpu.regs.get .rsp - 48#64).toNat + 24 = slotAddr := by
        rw [hslotAddr_val]; exact sub48_add24_eq_sub24 (e.cpu.regs.get .rsp) hrsp_ge48
      have hsub : (addr a.epoch - (e.cpu.regs.get .rsp - 48#64)).toNat =
          a.epoch - (e.cpu.regs.get .rsp - 48#64).toNat :=
        sub_add_of_le (e.cpu.regs.get .rsp) a.epoch (by omega) (by omega)
      rw [hsub]; omega
    exact hstackApart (addr a.epoch) hS hW

set_option maxHeartbeats 600000 in
private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCP : HasCalleePreset e a.preset)
    (hEnt : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      fnDataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (let epReads := (List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)
         let stReads := (List.range 8).map (fun k => e.cpu.regs.get .rdi + 0x30#64 + BitVec.ofNat 64 k)
         match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => epReads
         | some slotVal =>
           if inSlotWindow m a.preset a.state slotVal then
             let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
             let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
             epReads ++ stReads ++
               (List.range 16).map (fun k => addr src + BitVec.ofNat 64 k) ++
               (List.range 16).map (fun k => addr (src + 16) + BitVec.ofNat 64 k)
           else epReads ++ stReads).filter (pubFilter e) ∧
      fnDataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        (match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => []
         | some slotVal =>
           if inSlotWindow m a.preset a.state slotVal then
             (List.range 16).map (fun k => e.cpu.regs.get .rdx + BitVec.ofNat 64 k) ++
             (List.range 16).map (fun k => e.cpu.regs.get .rdx + 0x10#64 + BitVec.ofNat 64 k)
           else []).filter (pubFilter e) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) =
        (match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => ["lantern_compute_start_slot_at_epoch"]
         | some _ => ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]) ∧
      trace.length = stepBound m a := by
  rcases hCP with ⟨hts, heo, hvalid, c1Base, c2Base, hd1, hd2, hC1Canon, hC2Canon,
    hC1Name, hC2Name, hC1Auth, hC2Auth, hC1Disj, hC2Disj, hC12Disj, hfetch, hloaded⟩
  let d1 := c1Base - (e.base + 26#64)
  let d2 := c2Base - (e.base + 50#64)
  have hload0 := hloaded ▸ hBaseAdm.loaded
  rcases hload0 with ⟨hloadCaller, hloadC1, hloadC2⟩
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [heo] using hBaseAdm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.state := by
    have h := hBaseAdm.argValues 0 (by exact Nat.zero_lt_succ 2)
    simpa [GetBlockRoot.argsList, sysvArgRegs, addr] using h
  have hrsi : e.cpu.regs.get .rsi = addr a.epoch := by
    have h := hBaseAdm.argValues 1 (by exact Nat.succ_lt_succ (Nat.zero_lt_succ 1))
    simpa [GetBlockRoot.argsList, sysvArgRegs, addr] using h
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    have h := hBaseAdm.argValues 2 (by exact Nat.lt_succ_self 2)
    simpa [GetBlockRoot.argsList, sysvArgRegs, addr] using h
  have hb56 : e.bound = 56 := by rw [hbound]; rfl
  have hsf := hBaseAdm.stackFits
  rw [hb56] at hsf
  have hrsp_ge48 : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by omega
  have hstackIn : ∀ off < 56, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    unfold stack stackLow; rw [hb56]
    have h1 := rsp_add8_sub56 (e.cpu.regs.get .rsp)
    have h2 := bv_sub48_add_off (e.cpu.regs.get .rsp) off hoff
    rw [h1, h2]
    exact hoff
  have hstackIn_off : ∀ disp off, off < 8 →
      48 - disp ≤ 56 → disp ≤ 48 → 8 ≤ 48 - disp + off →
      True := fun _ _ _ _ _ _ => trivial
  have hstack_sub40 : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have heq : e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 + j) := bv_sub40_add_j _ j
    rw [heq]; exact hstackIn (8 + j) (by omega)
  have hstack_sub32 : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have heq : e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (16 + j) := bv_sub32_add_j _ j
    rw [heq]; exact hstackIn (16 + j) (by omega)
  have hstack_sub24 : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have heq : e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (24 + j) := bv_sub24_add_j _ j
    rw [heq]; exact hstackIn (24 + j) (by omega)
  have hstack_sub48 : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) :=
    fun j hj => hstackIn j (by omega)
  let slotAddr : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have hslotAddr_eq : addr slotAddr = e.cpu.regs.get .rsp - 24#64 :=
    bv_addr_sub24 (e.cpu.regs.get .rsp)
  have hslotFit : Fits slotAddr 8 := bv_fits_sub24 (e.cpu.regs.get .rsp) hrsp_ge48
  have hslotAlign : slotAddr % 8 = 0 := bv_mod8_sub24 _ hBaseAdm.aligned
  have hslotApartOut : Apart a.out 32 slotAddr 8 := by
    apply Classical.byContradiction
    intro hnot
    unfold Apart at hnot
    have hlt : ¬(a.out + 32 ≤ slotAddr ∨ slotAddr + 8 ≤ a.out) := hnot
    have hex : ∃ q, Within a.out 32 q ∧ stack e q := by
      have haO : Fits a.out 32 := hEnt.2.2.2.2.2.1
      unfold Fits at haO
      by_cases hc : a.out ≤ slotAddr
      · refine ⟨addr slotAddr, ?_, ?_⟩
        · have hsf2 : slotAddr + 8 ≤ 2 ^ 64 := hslotFit
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : slotAddr < 2 ^ 64)]
          omega
        · rw [hslotAddr_eq]; simpa using hstack_sub24 0 (by omega)
      · refine ⟨addr a.out, ?_, ?_⟩
        · have hlt_a : a.out < 2 ^ 64 := by omega
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt_a]
          omega
        · have hdiff : a.out - slotAddr < 8 := by omega
          have heq : addr a.out = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (a.out - slotAddr) := by
            apply BitVec.eq_of_toNat_eq
            have hlt_a : a.out < 2 ^ 64 := by omega
            have hle_s : slotAddr ≤ a.out := by omega
            have ha : (addr a.out).toNat = a.out := by
              simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]
            rw [ha]
            have hb : (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (a.out - slotAddr)).toNat = slotAddr + (a.out - slotAddr) :=
              bv_sub24_add_off_toNat _ a.out hrsp_ge48 (by dsimp only [slotAddr] at *; omega) (by dsimp only [slotAddr] at *; omega)
            rw [hb]; omega
          rw [heq]; exact hstack_sub24 (a.out - slotAddr) hdiff
    rcases hex with ⟨q, hqO, hqS⟩
    exact (hBaseAdm.stackApart q hqS).2.2 hqO
  have hfetch_caller : ∀ s off ins, bytesLoaded (linkedBytes d1 d2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off → instrAt d1 d2 off = some ins →
      off + ins.len ≤ 55 → e.fetch s = some ins := by
    intro s off ins hl hrip hins hfit
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes d1 d2) (instrAt d1 d2) e.base s off ins hl hrip hins
      (by rw [linkedBytes_size]; exact hfit) (by omega)]
  have hcode_preserved : ∀ (mem : Mem),
      (∀ p, ¬spec.writable m a p → ¬stack e p → mem.read p = m p) →
      bytesLoaded (linkedBytes d1 d2) e.base mem ∧
      bytesLoaded (c1Bytes a.preset) c1Base mem ∧
      bytesLoaded (c2Bytes a.preset) c2Base mem := by
    intro mem hmem
    refine ⟨⟨hloadCaller.1, fun k => ⟨(hloadCaller.2 k).1, ?_⟩⟩,
            ⟨hloadC1.1, fun k => ⟨(hloadC1.2 k).1, ?_⟩⟩,
            ⟨hloadC2.1, fun k => ⟨(hloadC2.2 k).1, ?_⟩⟩⟩
    · have hk_lt : k.val < 55 := by rw [← linkedBytes_size d1 d2]; exact k.isLt
      have hc : code e (e.base + BitVec.ofNat 64 k.val) := by
        unfold code; rw [hts, bytes0_size]; exact bv_code_idx_lt e.base k.val hk_lt
      have hnw : ¬spec.writable m a (e.base + BitVec.ofNat 64 k.val) := fun hw => hBaseAdm.dataApart _ hw hc
      have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hs => (hBaseAdm.stackApart _ hs).1 hc
      rw [hmem _ hnw hns, ← hBaseAdm.memory]; exact (hloadCaller.2 k).2
    · have hlt1 : (c1Base + BitVec.ofNat 64 k.val - c1Base).toNat < (c1Bytes a.preset).size := by
        have hk1 : k.val < 28 := by rw [← c1Bytes_size a.preset]; exact k.isLt
        have hsub : (c1Base + BitVec.ofNat 64 k.val - c1Base).toNat = k.val := bv_base_add_sub_toNat c1Base k.val 28 hk1 (by omega)
        rw [hsub]; exact k.isLt
      have hnw : ¬spec.writable m a (c1Base + BitVec.ofNat 64 k.val) :=
        fun hw => (hC1Auth _ hlt1).2.2 (hBaseAdm.writePerm _ hw).2
      have hns : ¬stack e (c1Base + BitVec.ofNat 64 k.val) :=
        fun hs => (hC1Auth _ hlt1).2.2 (hBaseAdm.stackPerm _ hs).2
      rw [hmem _ hnw hns, ← hBaseAdm.memory]; exact (hloadC1.2 k).2
    · have hlt2 : (c2Base + BitVec.ofNat 64 k.val - c2Base).toNat < (c2Bytes a.preset).size := by
        have hsz : (c2Bytes a.preset).size ≤ 73 := by cases a.preset <;> decide
        have hk2_lt : k.val < 73 := Nat.lt_of_lt_of_le k.isLt hsz
        have hsub : (c2Base + BitVec.ofNat 64 k.val - c2Base).toNat = k.val := bv_base_add_sub_toNat c2Base k.val 73 hk2_lt (by omega)
        rw [hsub]; exact k.isLt
      have hnw : ¬spec.writable m a (c2Base + BitVec.ofNat 64 k.val) :=
        fun hw => (hC2Auth _ hlt2).2.2 (hBaseAdm.writePerm _ hw).2
      have hns : ¬stack e (c2Base + BitVec.ofNat 64 k.val) :=
        fun hs => (hC2Auth _ hlt2).2.2 (hBaseAdm.stackPerm _ hs).2
      rw [hmem _ hnw hns, ← hBaseAdm.memory]; exact (hloadC2.2 k).2
  -- Caller prefix: i00, i04, i08, i0d, i10, i15
  have hf00 : e.fetch e.cpu = some i00 := hfetch_caller e.cpu 0 i00 hloadCaller hpc0 rfl (by decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip_d, hs1_df, hs1_rsp, hs1_other⟩ := step_sub_rsp e.cpu hBaseAdm.live
  rw [← hs1_raw] at hs1_live hs1_mem hs1_rip_d hs1_df hs1_rsp hs1_other
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hs1_rip_d, hpc0, BitVec.add_assoc]; rfl
  have hf04 : e.fetch s1 = some i04 := hfetch_caller s1 4 i04 (hs1_mem ▸ hloadCaller) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i04 s1 := ⟨_, rfl⟩
  have hs2_raw' : s2 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩ s1 :=
    hs2_raw
  obtain ⟨hs2_live, hs2_mem, hs2_rip_d, hs2_df, hs2_regs⟩ := step_mov_store_rsp s1 0#64 .rdi 4 hs1_live
  rw [← hs2_raw'] at hs2_live hs2_mem hs2_rip_d hs2_df hs2_regs
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hs2_rip_d, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_mem_out : ∀ p, ¬stack e p → s2.mem.read p = m p := by
    intro p hp
    have hnw : ∀ j < 8, p ≠ s1.regs.get .rsp + 0#64 + BitVec.ofNat 64 j := by
      intro j hj heq; apply hp; rw [heq, hs1_rsp, BitVec.add_zero]
      exact hstack_sub40 j hj
    rw [hs2_mem, hs1_mem, writeN_read_outside _ _ _ _ 8 hnw]
    exact hBaseAdm.memory p
  have hs2_code := (hcode_preserved s2.mem (fun p _ hns => hs2_mem_out p hns)).1
  have hf08 : e.fetch s2 = some i08 := hfetch_caller s2 8 i08 hs2_code hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i08 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_live, hs3_mem, hs3_rip_d, hs3_df, hs3_regs⟩ := step_mov_store_rsp s2 8#64 .rdx 5 hs2_live
  rw [← hs3_raw] at hs3_live hs3_mem hs3_rip_d hs3_df hs3_regs
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 13 := by rw [hs3_rip_d, hs2_rip, BitVec.add_assoc]; rfl
  have hs3_mem_out : ∀ p, ¬stack e p → s3.mem.read p = m p := by
    intro p hp
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hs2_regs, hs1_rsp]
    have hs2_rsp8 : s2.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64 := by rw [hs2_rsp]; exact bv_sub40_add8 _
    have hnw : ∀ j < 8, p ≠ s2.regs.get .rsp + 8#64 + BitVec.ofNat 64 j := by
      intro j hj heq; apply hp; rw [heq, hs2_rsp8]
      exact hstack_sub32 j hj
    rw [hs3_mem, writeN_read_outside _ _ _ _ 8 hnw]
    exact hs2_mem_out p hp
  have hs3_code := (hcode_preserved s3.mem (fun p _ hns => hs3_mem_out p hns)).1
  have hf0d : e.fetch s3 = some i0d := hfetch_caller s3 13 i0d hs3_code hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i0d s3 := ⟨_, rfl⟩
  obtain ⟨hs4_live, hs4_mem, hs4_rip_d, hs4_df, hs4_rdi, hs4_other⟩ := step_mov_rdi_rsi s3 hs3_live
  rw [← hs4_raw] at hs4_live hs4_mem hs4_rip_d hs4_df hs4_rdi hs4_other
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 16 := by rw [hs4_rip_d, hs3_rip, BitVec.add_assoc]; rfl
  have hf10 : e.fetch s4 = some i10 := hfetch_caller s4 16 i10 (hs4_mem ▸ hs3_code) hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_live, hs5_mem, hs5_rip_d, hs5_df, hs5_rsi, hs5_other⟩ :=
    step_lea_rsi_rsp16 s4 i10 (Or.inl rfl) hs4_live
  rw [← hs5_raw] at hs5_live hs5_mem hs5_rip_d hs5_df hs5_rsi hs5_other
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 21 := by rw [hs5_rip_d, hs4_rip, BitVec.add_assoc]; rfl
  have hf15 : e.fetch s5 = some (i15 d1) :=
    hfetch_caller s5 21 (i15 d1) (hs5_mem ▸ hs4_mem ▸ hs3_code) hs5_rip rfl (by dsimp only [i15]; decide)
  have hs5_target : s5.rip + 5#64 + d1 = c1Base := by
    rw [hs5_rip]; exact bv_call1_target e.base c1Base
  have hs5_canon : canonical (s5.rip + 5#64 + d1) = true := by rw [hs5_target]; exact hC1Canon
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step (i15 d1) s5 := ⟨_, rfl⟩
  obtain ⟨hs6_live, hs6_mem, hs6_rip_d, hs6_df, hs6_rsp, hs6_other⟩ :=
    step_call_rel s5 d1 hs5_live hs5_canon
  rw [← hs6_raw] at hs6_live hs6_mem hs6_rip_d hs6_df hs6_rsp hs6_other
  have hs6_rip : s6.rip = c1Base := hs6_rip_d.trans hs5_target
  have hs5_rsp_eq : s5.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hs5_other .rsp (by decide), hs4_other .rsp (by decide), hs3_regs, hs2_regs, hs1_rsp]
  have hs6_rsp_eq : s6.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs6_rsp, hs5_rsp_eq]; exact bv_sub40_sub8 _
  have hs6_rdi_eq : s6.regs.get .rdi = addr a.epoch := by
    rw [hs6_other .rdi (by decide), hs5_other .rdi (by decide), hs4_rdi,
      hs3_regs, hs2_regs, hs1_other .rsi (by decide), hrsi]
  have hs6_rsi_eq : s6.regs.get .rsi = addr slotAddr := by
    rw [hs6_other .rsi (by decide), hs5_rsi, hs4_other .rsp (by decide),
      hs3_regs, hs2_regs, hs1_rsp, hslotAddr_eq]; exact bv_sub40_add16 _
  have hs6_df_eq : s6.flags.df = false := by
    rw [hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df]; exact hBaseAdm.direction
  have hs6_saved : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hneRsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hneRsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hneRdi : g ≠ .rdi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6_other g hneRsp, hs5_other g hneRsi, hs4_other g hneRdi, hs3_regs, hs2_regs, hs1_other g hneRsp]
  have hs6_mem_out : ∀ p, ¬stack e p → s6.mem.read p = m p := by
    intro p hp
    have hnw : ∀ j < 8, p ≠ s5.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
      intro j hj heq; apply hp
      have h48 : s5.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by rw [hs5_rsp_eq]; exact bv_sub40_sub8 _
      rw [heq, h48]; exact hstack_sub48 j hj
    rw [hs6_mem, writeN_read_outside _ _ _ _ 8 hnw]
    exact hs5_mem ▸ hs4_mem ▸ hs3_mem_out p hp
  have hs6_ret_slot : s6.mem.readSize .q (s6.regs.get .rsp) = e.base + 26#64 := by
    rw [hs6_mem, hs6_rsp, hs5_rip]
    have hfit48 : Fits (s5.regs.get .rsp - 8#64).toNat 8 := by rw [hs5_rsp_eq, bv_sub40_sub8]; exact bv_fits_sub48 _ hrsp_ge48
    have hadd : s5.regs.get .rsp - 8#64 = addr (s5.regs.get .rsp - 8#64).toNat :=
      bv_eq_addr _
    have hval : (e.base + BitVec.ofNat 64 21) + 5#64 = e.base + 26#64 := by rw [BitVec.add_assoc]; rfl
    rw [hval, hadd]
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_eq_ofNat_u64At (s5.mem.writeN (addr (s5.regs.get .rsp - 8#64).toNat) (e.base + 26#64) 8)
      (s5.mem.writeN (addr (s5.regs.get .rsp - 8#64).toNat) (e.base + 26#64) 8).read
      (s5.regs.get .rsp - 8#64).toNat (fun _ => rfl) hfit48]
    unfold u64At
    rw [readLE_writeN s5.mem (s5.regs.get .rsp - 8#64).toNat 8 (e.base + 26#64) hfit48 (by omega),
      show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
      Nat.mod_eq_of_lt (e.base + 26#64).isLt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (e.base + 26#64).isLt]
  have hs6_saved_state : s6.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.state := by
    have hnw1 : ∀ j < 8, (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) ≠ s5.regs.get .rsp - 8#64 := by
      intro j hj; rw [hs5_rsp_eq, bv_sub40_sub8]; simpa using bv_sub40_ne_sub48 _ j 0 hj (by omega)
    have hnw3 : ¬Within (s2.regs.get .rsp + 8#64).toNat 8 (e.cpu.regs.get .rsp - 40#64) := by
      have hs2_rsp8 : s2.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64 := by rw [hs2_regs, hs1_rsp]; exact bv_sub40_add8 _
      rw [hs2_rsp8]; exact bv_not_within_sub32_sub40 _
    -- Direct bytewise read from `s2.mem`
    have hbytes : ∀ j < 8, s6.mem.read (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) =
        ((addr a.state) >>> (8 * j)).setWidth 8 := by
      intro j hj
      have hnot6 : ∀ k < 8, e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j ≠ s5.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs5_rsp_eq, bv_sub40_sub8]; exact bv_sub40_ne_sub48 _ j k hj hk
      have hnot3 : ∀ k < 8, e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j ≠ s2.regs.get .rsp + 8#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs2_regs, hs1_rsp, bv_sub40_add8]; exact bv_sub40_ne_sub32 _ j k hj hk
      rw [hs6_mem, writeN_read_outside _ _ _ _ 8 hnot6,
        hs5_mem, hs4_mem, hs3_mem,
        writeN_read_outside _ _ _ _ 8 hnot3,
        hs2_mem]
      have hs1_rdi_eq : s1.regs.get .rdi = addr a.state := by
        rw [hs1_other .rdi (by decide), hrdi]
      have heqAddr : e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j =
          addr ((e.cpu.regs.get .rsp - 40#64).toNat + j) := by
        exact bv_sub40_add_j_eq_addr _ j hj
      have hbaseAddr : s1.regs.get .rsp + 0#64 = addr (e.cpu.regs.get .rsp - 40#64).toNat := by
        rw [hs1_rsp, BitVec.add_zero]; exact bv_sub40_eq_addr _
      rw [hbaseAddr, hs1_rdi_eq, heqAddr]
      exact writeN_read_inside s1.mem (addr a.state) 8 (e.cpu.regs.get .rsp - 40#64).toNat
        (bv_fits_sub40 _ hrsp_ge48) j hj
    have hfit40 : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := bv_fits_sub40 _ hrsp_ge48
    exact readN_of_write_bytes s6.mem e.cpu.mem (e.cpu.regs.get .rsp - 40#64) (addr a.state) hfit40 hbytes
  have hs6_saved_out : s6.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = addr a.out := by
    have hfit32 : Fits (e.cpu.regs.get .rsp - 32#64).toNat 8 := bv_fits_sub32 _ hrsp_ge48
    have hbytes : ∀ j < 8, s6.mem.read (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) =
        ((addr a.out) >>> (8 * j)).setWidth 8 := by
      intro j hj
      have hnot6 : ∀ k < 8, e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j ≠ s5.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs5_rsp_eq, bv_sub40_sub8]; exact bv_sub32_ne_sub48 _ j k hj hk
      rw [hs6_mem, writeN_read_outside _ _ _ _ 8 hnot6, hs5_mem, hs4_mem, hs3_mem]
      have hs2_rsp8 : s2.regs.get .rsp + 8#64 = addr (e.cpu.regs.get .rsp - 32#64).toNat := by
        rw [hs2_regs, hs1_rsp, bv_sub40_add8]; exact bv_sub32_eq_addr _
      have hs2_rdx_eq : s2.regs.get .rdx = addr a.out := by
        rw [hs2_regs, hs1_other .rdx (by decide), hrdx]
      have heqAddr : e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j =
          addr ((e.cpu.regs.get .rsp - 32#64).toNat + j) := by
        exact bv_sub32_add_j_eq_addr _ j hj
      rw [hs2_rsp8, hs2_rdx_eq, heqAddr]
      exact writeN_read_inside s2.mem (addr a.out) 8 (e.cpu.regs.get .rsp - 32#64).toNat hfit32 j hj
    exact readN_of_write_bytes s6.mem s2.mem (e.cpu.regs.get .rsp - 32#64) (addr a.out) hfit32 hbytes
  -- Build Callee 1 environment and invoke `lantern_compute_start_slot_at_epoch.equal`
  let c1Args : ComputeStartSlotAtEpoch.Args := ⟨a.preset, a.epoch, slotAddr⟩
  have hc1Ent : ComputeStartSlotAtEpoch.spec.entry s6.mem.read c1Args := by
    refine ⟨hEnt.2.2.1, hslotAlign, hEnt.2.2.2.1, hslotFit, ?_⟩
    apply Classical.byContradiction
    intro hnot
    dsimp only [c1Args] at hnot
    exact epoch_slot_apart_contradiction a e slotAddr rfl hEnt.2.2.2.1 hslotFit hslotAddr_eq
      hstack_sub24 hb56 hrsp_ge48 (fun p hp hw => (hBaseAdm.stackApart p hp).2.1 (Or.inr hw)) hnot
  let pv1 : Lantern.Models.X86_64.lantern_compute_start_slot_at_epoch.Variant :=
    ⟨none, a.preset, some .phase0, if a.preset = .mainnet then 0 else 1⟩
  have hpv1_mem : pv1 ∈ Lantern.Models.X86_64.lantern_compute_start_slot_at_epoch.variants := by
    cases hp : a.preset <;> simp only [pv1, hp] <;> decide
  have hpv1_preset : pv1.preset = a.preset := rfl
  let eC1 : Contract.Env :=
    { base := c1Base
      textSize := (c1Bytes a.preset).size
      fetch := fetchAt (c1Bytes a.preset) (c1InstrAt a.preset) c1Base
      loaded := bytesLoaded (c1Bytes a.preset) c1Base
      valid := True
      calleeName := e.calleeName
      cpu := s6
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hC1Img : Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.HasImage eC1 pv1 := by
    dsimp only [Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.HasImage]
    rw [hpv1_preset]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hc1Load : bytesLoaded (c1Bytes a.preset) c1Base s6.mem :=
    (hcode_preserved s6.mem (fun p _ hns => hs6_mem_out p hns)).2.1
  have hc1CanonRet : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
    rw [hs6_ret_slot]
    have hc : canonical (e.base + BitVec.ofNat 64 26) = true :=
      bytesLoaded_canonical_at hloadCaller 26 (by rw [linkedBytes_size]; decide)
    exact hc
  have hc1Adm_base : Admissible (ComputeStartSlotAtEpoch.argList c1Args)
      (ComputeStartSlotAtEpoch.spec.readable s6.mem.read c1Args)
      (ComputeStartSlotAtEpoch.spec.writable s6.mem.read c1Args) eC1 s6.mem.read :=
    { valid := trivial
      loaded := hc1Load
      live := hs6_live
      pc := by simpa [eC1] using hs6_rip
      memory := fun _ => rfl
      argCount := by simp [ComputeStartSlotAtEpoch.argList]
      argFit := by
        intro x hx; simp only [ComputeStartSlotAtEpoch.argList, c1Args, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have := hEnt.2.2.2.1; unfold Fits at this; omega
        · unfold Fits at hslotFit; omega
      argValues := by
        intro i hi; match i with
        | 0 => simpa [eC1, ComputeStartSlotAtEpoch.argList, c1Args, sysvArgRegs] using hs6_rdi_eq
        | 1 => simpa [eC1, ComputeStartSlotAtEpoch.argList, c1Args, sysvArgRegs] using hs6_rsi_eq
        | _ + 2 => change _ < 2 at hi; omega
      direction := hs6_df_eq
      aligned := by dsimp only [eC1]; rw [hs6_rsp_eq]; exact bv_sub48_mod8 _ hBaseAdm.aligned
      stackFits := by dsimp only [eC1]; rw [hs6_rsp_eq]; exact bv_sub48_stackFits _ hrsp_ge48
      returnCanonical := hc1CanonRet
      stackApart := fun p hp => by
        have hp' : ∃ j < 8, p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j := by
          unfold stack stackLow at hp; dsimp only [eC1] at hp; rw [hs6_rsp_eq] at hp
          rw [bv_sub48_add8_sub8] at hp
          exact ⟨(p - (e.cpu.regs.get .rsp - 48#64)).toNat, hp, bv_sub48_of_sub_lt8 _ p hp⟩
        rcases hp' with ⟨j, hj, rfl⟩
        have hst : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := hstack_sub48 j hj
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          have hlt1 : (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j - c1Base).toNat < (c1Bytes a.preset).size := by
            simpa [code, eC1] using hc
          exact (hC1Auth _ hlt1).2.2 (hBaseAdm.stackPerm _ hst).2
        · change ¬Within a.epoch 8 _
          exact fun h => (hBaseAdm.stackApart _ hst).2.1 (Or.inr h)
        · change ¬Within slotAddr 8 _
          intro hw; exact bv_not_within_sub24_sub48 _ j hj hw
      dataApart := fun p hw hc => by
        have hlt1 : (p - c1Base).toNat < (c1Bytes a.preset).size := by simpa [code, eC1] using hc
        change Within slotAddr 8 p at hw
        have hp_st : stack e p := by
          unfold Within at hw
          have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
            exact bv_within_sub24_eq _ _ hw.1 hw.2
          rw [hp_eq]; exact hstack_sub24 _ (by omega)
        exact (hC1Auth _ hlt1).2.2 (hBaseAdm.stackPerm _ hp_st).2
      codePerm := fun p hc => by
        have hlt1 : (p - c1Base).toNat < (c1Bytes a.preset).size := by simpa [code, eC1] using hc
        exact ⟨(hC1Auth _ hlt1).1, (hC1Auth _ hlt1).2.1⟩
      stackPerm := fun p hp => by
        have hst : stack e p := by
          unfold stack stackLow at hp ⊢; dsimp only [eC1] at hp; rw [hs6_rsp_eq] at hp; rw [hb56]
          exact bv_stack8_sub48_to_stack56 _ p hp
        exact hBaseAdm.stackPerm _ hst
      readPerm := fun p hp => hBaseAdm.readPerm p (Or.inr hp)
      writePerm := fun p hw => by
        change Within slotAddr 8 p at hw
        have hp_st : stack e p := by
          unfold Within at hw
          have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
            exact bv_within_sub24_eq _ _ hw.1 hw.2
          rw [hp_eq]; exact hstack_sub24 _ (by omega)
        exact hBaseAdm.stackPerm p hp_st }
  have hc1Adm : Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.machine.admissible
      eC1 s6.mem.read c1Args :=
    ⟨⟨⟨pv1, hpv1_mem, hC1Img⟩, hc1Adm_base, rfl⟩,
     ⟨pv1, hpv1_mem, hpv1_preset, hC1Img⟩⟩
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.equal eC1 s6.mem.read c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  obtain ⟨htrC1_len, hfc1_live, hobsC1_info⟩ := c1_trace_info eC1 s6.mem.read c1Args hC1Img hc1Adm_base hc1Ent rfl hrunC1 hclC1
  have hAgreeC1 : ∀ s i, eC1.fetch s = some i → e.fetch s = some i := by
    intro s i hf; rw [hfetch]
    exact fetchAt_c1_agree d1 d2 e.base c1Base c2Base a.preset
      (fun q hq => hC1Disj q (by simpa [code, hts] using hq)) s i hf
  have hrunC1_lifted : Run e.fetch s6 trC1 fc1 := run_mono hAgreeC1 hrunC1
  have hep_eq : u64At s6.mem.read a.epoch = u64At m a.epoch := by
    unfold u64At
    suffices ∀ w off, a.epoch + off + w ≤ a.epoch + 8 →
        readLE s6.mem.read (a.epoch + off) w = readLE m (a.epoch + off) w by
      simpa using this 8 0 (by omega)
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw
      unfold readLE
      have hb : byteAt s6.mem.read (a.epoch + off) = byteAt m (a.epoch + off) := by
        unfold byteAt
        have hns : ¬stack e (addr (a.epoch + off)) := fun hs => by
          rw [← addr_add_nat a.epoch off (by have := hEnt.2.2.2.1; unfold Fits at this; omega)] at hs
          exact (hBaseAdm.stackApart _ hs).2.1 (Or.inr (within_of_add hEnt.2.2.2.1 (by omega)))
        rw [hs6_mem_out _ hns]
      rw [hb, show a.epoch + off + 1 = a.epoch + (off + 1) from by omega, ih (off + 1) (by omega)]
  have hfc1_rip : fc1.rip = e.base + 26#64 := by
    simpa [Returned, eC1, hs6_ret_slot] using hRetC1.1
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have hr := hRetC1.2.1
    rw [hs6_rsp_eq] at hr
    simpa [eC1] using hr ▸ bv_sub48_add8_eq_sub40 (e.cpu.regs.get .rsp)
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_saved : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = e.cpu.regs.get g := by
    intro g hg; exact (hRetC1.2.2.1 g hg).trans (hs6_saved g hg)
  have hfc1_mem_outside : ∀ p, ¬Within slotAddr 8 p → ¬stack e p → fc1.mem.read p = m p := by
    intro p hnw hns
    have hns1 : ¬stack eC1 p := by
      intro hsc; apply hns
      unfold stack stackLow at hsc ⊢; dsimp only [eC1] at hsc; rw [hs6_rsp_eq] at hsc; rw [hb56]
      exact bv_stack8_sub48_to_stack56 _ p hsc
    have hu := hGC1.unchanged p hnw (fun h => h) hns1
    dsimp only [project] at hu
    rw [hu]
    exact hs6_mem_out p hns
  have hfc1_mem_saved : ∀ p, ¬Within slotAddr 8 p →
      ¬(∃ j < 8, p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) →
      fc1.mem.read p = s6.mem.read p := by
    intro p hnw hns1
    apply hGC1.unchanged p hnw (fun h => h)
    intro hsc; apply hns1
    dsimp only [Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.machine, Contract.machine] at hsc
    unfold stack stackLow at hsc; dsimp only [eC1] at hsc; rw [hs6_rsp_eq] at hsc
    rw [bv_sub48_add8_sub8] at hsc
    exact ⟨(p - (e.cpu.regs.get .rsp - 48#64)).toNat, hsc, bv_sub48_of_sub_lt8 _ p hsc⟩
  have hfc1_code := hcode_preserved fc1.mem (fun p _ hns =>
    hfc1_mem_outside p (fun hw => by
      have hst : stack e p := by
        unfold Within at hw
        have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
          exact bv_within_sub24_eq _ _ hw.1 hw.2
        rw [hp_eq]; exact hstack_sub24 _ (by omega)
      exact hns hst) hns)
  -- Caller mid: i1a (`test %rax, %rax`), i1d (`jne +0x13`)
  have hf1a : e.fetch fc1 = some i1a :=
    hfetch_caller fc1 26 i1a hfc1_code.1 hfc1_rip rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i1a fc1 := ⟨_, rfl⟩
  obtain ⟨hs7_live, hs7_mem, hs7_rip_d, hs7_df, hs7_zf, hs7_regs⟩ := step_test_rax fc1 hfc1_live
  rw [← hs7_raw] at hs7_live hs7_mem hs7_rip_d hs7_df hs7_zf hs7_regs
  have hs7_rip : s7.rip = e.base + 29#64 := by rw [hs7_rip_d, hfc1_rip, BitVec.add_assoc]; rfl
  have hs7_code := hs7_mem ▸ hfc1_code
  have hf1d : e.fetch s7 = some i1d :=
    hfetch_caller s7 29 i1d hs7_code.1 hs7_rip rfl (by decide)
  have hcan_1d : canonical (s7.rip + 2#64 + 0x13#64) = true := by
    rw [hs7_rip, BitVec.add_assoc, BitVec.add_assoc,
      show (29#64 : Val) + (2#64 + 0x13#64) = BitVec.ofNat 64 50 from rfl]
    exact bytesLoaded_canonical_at hloadCaller 50 (by rw [linkedBytes_size]; decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i1d s7 := ⟨_, rfl⟩
  obtain ⟨hs8_live, hs8_mem, hs8_rip_d, hs8_df, hs8_regs⟩ := step_jcc_ne s7 hs7_live hcan_1d
  rw [← hs8_raw] at hs8_live hs8_mem hs8_rip_d hs8_df hs8_regs
  have hPrefixObs : observe e.cpu [i00, i04, i08, i0d, i10, i15 d1] =
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] := by
    rw [observe_cons, ← hs1_raw, observe_cons, ← hs2_raw, observe_cons, ← hs3_raw, observe_cons, ← hs4_raw, observe_cons, ← hs5_raw]; rfl
  have hPrefixCalls : calls e [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] =
      ["lantern_compute_start_slot_at_epoch"] := by
    simp only [calls, List.filterMap, callName, hs5_target, hC1Name]
  have hPrefixReads : fnDataBytes e false [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] = [] := by
    apply fnDataBytes_eq_nil_of_no_access
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hPrefixWrites : fnDataBytes e true [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] = [] := by
    -- All writes in prefix are to stack e (`[rsp0-40, -32, -48]`), so filtered out!
    have ha0 : fnAccessOf i00 e.cpu = [] := rfl
    have ha1 : fnAccessOf i04 s1 = [⟨true, s1.regs.get .rsp, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
    have ha2 : fnAccessOf i08 s2 = [⟨true, s2.regs.get .rsp + 8#64, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
    have ha3 : fnAccessOf i0d s3 = [] := rfl
    have ha4 : fnAccessOf i10 s4 = [] := rfl
    have ha5 : fnAccessOf (i15 d1) s5 = [⟨true, s5.regs.get .rsp - 8#64, 8⟩] := rfl
    have h40 : s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := hs1_rsp
    have h32 : s2.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64 := by rw [hs2_regs, hs1_rsp]; exact bv_sub40_add8 _
    have h48 : s5.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by rw [hs5_rsp_eq]; exact bv_sub40_sub8 _
    simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.cons_append, List.append_nil,
      ha0, ha1, ha2, ha3, ha4, ha5, List.filter_cons, List.filter_nil,
      show (true == true) = true from rfl, ↓reduceIte, DataAccess.addresses, List.filter_eq_nil_iff]
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [h40]; simp [hstack_sub40 j hj]
    · rw [h32]; simp [hstack_sub32 j hj]
    · rw [h48]; simp [hstack_sub48 j hj]
  have hPrefixStack : ∀ x ∈ [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)],
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bv_stack56_rsp _
    · rw [hs1_rsp]; exact bv_stack56_sub40 _
    · rw [hs2_regs, hs1_rsp]; exact bv_stack56_sub40 _
    · rw [hs3_regs, hs2_regs, hs1_rsp]; exact bv_stack56_sub40 _
    · rw [hs4_other .rsp (by decide), hs3_regs, hs2_regs, hs1_rsp]; exact bv_stack56_sub40 _
    · rw [hs5_rsp_eq]; exact bv_stack56_sub40 _
  have hc1Stack : ∀ x ∈ observe s6 (trC1.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    intro x hx
    have hx' := (hobsC1_info _ rfl).1 x hx
    have hsp6 := hx'.2
    change (s6.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 at hsp6
    rw [hs6_rsp_eq] at hsp6
    exact bv_stack56_c1 _ _ hsp6
  -- `[rsp0, rsp0 + 8)` is unchanged across caller prefix and `c1`
  have hfc1_ret_slot : fc1.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hmem8 : ∀ j < 8, fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hnw : ¬Within slotAddr 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        exact bv_not_within_sub24_add _ j hj
      have hns1 : ¬(∃ k < 8, e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
          e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 k) := by
        intro ⟨k, hk, heq⟩; exact bv_add_ne_sub48 _ j k hj hk heq
      rw [hfc1_mem_saved _ hnw hns1]
      have hnot6 : ∀ k < 8, e.cpu.regs.get .rsp + BitVec.ofNat 64 j ≠ s5.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs5_rsp_eq, bv_sub40_sub8]; exact bv_add_ne_sub48 _ j k hj hk
      have hnot3 : ∀ k < 8, e.cpu.regs.get .rsp + BitVec.ofNat 64 j ≠ s2.regs.get .rsp + 8#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs2_regs, hs1_rsp, bv_sub40_add8]; exact bv_add_ne_sub32 _ j k hj hk
      have hnot2 : ∀ k < 8, e.cpu.regs.get .rsp + BitVec.ofNat 64 j ≠ s1.regs.get .rsp + 0#64 + BitVec.ofNat 64 k := by
        intro k hk; rw [hs1_rsp, BitVec.add_zero]; exact bv_add_ne_sub40 _ j k hj hk
      rw [hs6_mem, writeN_read_outside _ _ _ _ 8 hnot6,
        hs5_mem, hs4_mem, hs3_mem,
        writeN_read_outside _ _ _ _ 8 hnot3,
        hs2_mem, writeN_read_outside _ _ _ _ 8 hnot2,
        hs1_mem]
    have hfitRsp : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
    exact readN_eq_of_bytes_eq fc1.mem e.cpu.mem (e.cpu.regs.get .rsp) hfitRsp hmem8
  -- Case split on `ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch)`
  cases href : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
  | none =>
    have hresC1 := hGC1.result
    dsimp only [ComputeStartSlotAtEpoch.spec, c1Args] at hresC1
    rw [hep_eq, href] at hresC1
    have hst4 : (fc1.regs.get .rax).toNat = Status.INVALID_OVERFLOW := by
      simpa [project] using hresC1
    have hrax4 : fc1.regs.get .rax = 4#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hst4]; decide
    have hzf_f : s7.flags.zf = false := by
      rw [hs7_zf, hrax4]; decide
    have hs8_rip : s8.rip = e.base + 50#64 := by
      rw [hs8_rip_d, hzf_f]; simp only [Bool.false_eq_true, ↓reduceIte, hs7_rip, BitVec.add_assoc]; rfl
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs8_regs, hs7_regs, hfc1_rsp]
    have hs8_rax : s8.regs.get .rax = 4#64 := by rw [hs8_regs, hs7_regs, hrax4]
    have hs8_df : s8.flags.df = false := by rw [hs8_df, hs7_df, hfc1_df]
    have hs8_saved : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hs8_regs, hs7_regs, hfc1_saved g hg]
    have hs8_mem : s8.mem = fc1.mem := hs8_mem.trans hs7_mem
    have hs8_code := hs8_mem ▸ hfc1_code.1
    -- Epilogue: i32 (`add $0x28, %rsp`), i36 (`ret`)
    have hf32 : e.fetch s8 = some i32 := hfetch_caller s8 50 i32 hs8_code hs8_rip rfl (by decide)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i32 s8 := ⟨_, rfl⟩
    obtain ⟨hs9_live, hs9_mem, hs9_rip_d, hs9_df, hs9_rsp, hs9_other⟩ := step_add_rsp s8 hs8_live
    rw [← hs9_raw] at hs9_live hs9_mem hs9_rip_d hs9_df hs9_rsp hs9_other
    have hs9_rip : s9.rip = e.base + 54#64 := by rw [hs9_rip_d, hs8_rip, BitVec.add_assoc]; rfl
    have hs9_rsp_eq : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_rsp, hs8_rsp]; exact bv_sub40_add40 _
    have hcanRet : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
      rw [hs9_mem, hs8_mem, hs9_rsp_eq, hfc1_ret_slot]; exact hBaseAdm.returnCanonical
    have hf36 : e.fetch s9 = some i36 := hfetch_caller s9 54 i36 (hs9_mem ▸ hs8_code) hs9_rip rfl (by decide)
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i36 s9 := ⟨_, rfl⟩
    obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_other, hf_df⟩ := step_ret s9 hs9_live hcanRet
    rw [← hf_raw] at hf_live hf_mem hf_rip hf_rsp hf_other hf_df
    let trTail : List (Val × Instr) := [(fc1.rip, i1a), (s7.rip, i1d), (s8.rip, i32), (s9.rip, i36)]
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0d), (s4.rip, i10), (s5.rip, i15 d1)] ++
      (trC1 ++ trTail)
    have hrunTail : Run e.fetch fc1 trTail f :=
      .step hfc1_live hf1a (hs7_raw ▸ .step hs7_live hf1d (hs8_raw ▸
        .step hs8_live hf32 (hs9_raw ▸ .step hs9_live hf36 (hf_raw ▸ .nil f))))
    have hrunC1Tail : Run e.fetch s6 (trC1 ++ trTail) f :=
      run_append hrunC1_lifted hrunTail
    have hrun : Run e.fetch e.cpu trace f :=
      .step hBaseAdm.live hf00 (hs1_raw ▸ .step hs1_live hf04 (hs2_raw ▸
        .step hs2_live hf08 (hs3_raw ▸ .step hs3_live hf0d (hs4_raw ▸
          .step hs4_live hf10 (hs5_raw ▸ .step hs5_live hf15 (hs6_raw ▸ hrunC1Tail))))))
    have hclTail : closes 0 trTail = true := by
      simp [trTail, closes, isReturn, isCall]
    have hcl : closes 0 trace = true := by
      dsimp only [trace]
      rw [List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, List.nil_append]
      exact closes_call_append rfl rfl hclC1 hclTail
    have hobs_pre : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] ++
        (observe s6 (trC1.map Prod.snd) ++ [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32), (s9, i36)]) := by
      have hmap : trace.map Prod.snd =
          [i00, i04, i08, i0d, i10, i15 d1] ++ (trC1.map Prod.snd ++ [i1a, i1d, i32, i36]) := by
        simp [trace, trTail]
      rw [hmap, observe_append, hPrefixObs]
      have hs6_fold : List.foldl (fun st ins => X86.step ins st) e.cpu [i00, i04, i08, i0d, i10, i15 d1] = s6 := by
        dsimp only [List.foldl]; rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      rw [hs6_fold, observe_append]
      have hfc1_fold : List.foldl (fun st ins => X86.step ins st) s6 (trC1.map Prod.snd) = id (α := Cpu) fc1 :=
        run_foldl_eq hrunC1
      rw [hfc1_fold]
      rw [observe_cons, show X86.step i1a (id (α := Cpu) fc1) = s7 from hs7_raw.symm, observe_cons, ← hs8_raw, observe_cons, ← hs9_raw]; rfl
    have hOv : u64At m a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0 := by
      rw [ComputeStartSlotAtEpoch.ref_eq_if a.preset _ (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)] at href
      split at href
      · cases href
      · assumption
    have hc1Ov : u64At s6.mem.read a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0 := by
      rwa [hep_eq]
    have htrC1_len : trC1.length = 6 := by
      dsimp only [c1Args] at htrC1_len
      rw [htrC1_len]; split <;> first | rfl | exact absurd hc1Ov ‹_›
    have hc1Obs := hobsC1_info (observe s6 (trC1.map Prod.snd)) rfl
    simp only [c1Args, hep_eq] at hc1Obs
    rw [show (if u64At m a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0 then []
        else List.map (fun k => eC1.cpu.regs.get .rsi + BitVec.ofNat 64 k) (List.range 8)) = []
        from by split <;> first | rfl | exact absurd hOv ‹_›] at hc1Obs
    have hTailReads : fnDataBytes e false [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32), (s9, i36)] = [] := by
      rw [show [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32), (s9, i36)] =
          [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32)] ++ [(s9, i36)] from rfl, fnDataBytes_append]
      have h1 : fnDataBytes e false [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32)] = [] := by
        apply fnDataBytes_eq_nil_of_no_access
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      have h2 := (fnRet_filtered_sub e s9 i36 rfl (fun j hj => by
        rw [hs9_rsp_eq]
        have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := bv_add_j_sub48 _ j
        rw [heq]; exact hstackIn (48 + j) (by omega))).1
      rw [h1, h2, List.nil_append]
    have hTailWrites : fnDataBytes e true [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32), (s9, i36)] = [] := by
      apply fnDataBytes_eq_nil_of_no_access
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have hTailCalls : calls e [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i32), (s9, i36)] = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have hReadsEq : fnDataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter (pubFilter e) := by
      rw [hobs_pre, fnDataBytes_append, fnDataBytes_append, hPrefixReads, hTailReads, List.nil_append, List.append_nil]
      unfold fnDataBytes fnAccessList
      have hc1_sub_eq : ∀ (xs : List (Cpu × Instr)),
          (xs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == false)).flatMap DataAccess.addresses =
          ((xs.flatMap fun x => fnAccessOf x.2 x.1).filter (·.write == false)).flatMap DataAccess.addresses := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.filter_append, List.flatMap_append, ih]
      rw [← hc1_sub_eq]
      have hsplit_filt : ∀ (l : List Lantern.Reference.Address),
          (∀ q ∈ l, (q - s6.regs.get .rsp).toNat < 8 → stack e q) →
          l.filter (fun p => !decide (stack e p) && !decide (code e p)) =
          (l.filter (fun q => !decide ((q - s6.regs.get .rsp).toNat < 8))).filter (pubFilter e) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons q qs ih =>
          have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          by_cases hq : (q - s6.regs.get .rsp).toNat < 8
          · have hst : stack e q := hl q (List.mem_cons_self ..) hq
            simp only [List.filter_cons, hst, decide_true, Bool.not_true, Bool.false_and,
              hq, Bool.false_eq_true, ↓reduceIte, ih']
          · simp only [List.filter_cons, decide_eq_false hq, Bool.not_false, ↓reduceIte, pubFilter, ih']; rfl
      rw [hsplit_filt _ (fun q _ hq => by rw [hs6_rsp_eq] at hq; rw [bv_sub48_of_sub_lt8 (e.cpu.regs.get .rsp) q hq]; exact hstack_sub48 _ hq)]
      rw [hc1Obs.2.1, hs6_rdi_eq, ← hrsi]
    have hWritesEq : fnDataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ([].filter (pubFilter e)) := by
      rw [hobs_pre, fnDataBytes_append, fnDataBytes_append, hPrefixWrites, hTailWrites, List.nil_append, List.append_nil]
      unfold fnDataBytes fnAccessList
      have hc1_sub_eq : ∀ (xs : List (Cpu × Instr)),
          (xs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == true)).flatMap DataAccess.addresses =
          ((xs.flatMap fun x => fnAccessOf x.2 x.1).filter (·.write == true)).flatMap DataAccess.addresses := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.filter_append, List.flatMap_append, ih]
      rw [← hc1_sub_eq, hc1Obs.2.2.1]
      rfl
    have hCallsEq : calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_compute_start_slot_at_epoch"] := by
      have hcalls_c1 : calls e (observe s6 (trC1.map Prod.snd)) = [] := by
        simpa [calls, callName, eC1] using hc1Obs.2.2.2
      rw [hobs_pre, calls_append, calls_append, hPrefixCalls, hcalls_c1, hTailCalls]
      rfl
    have hf_rax : (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW := by
      rw [hf_other .rax (by decide), hs9_other .rax (by decide), hs8_rax]; decide
    have hf_mem_out : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
      intro p hnw hns
      rw [hf_mem, hs9_mem, hs8_mem]
      have hnw1 : ¬Within slotAddr 8 p := by
        intro hw; apply hns
        unfold Within at hw
        have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
          exact bv_within_sub24_eq _ _ hw.1 hw.2
        rw [hp_eq]; exact hstack_sub24 _ (by omega)
      exact hfc1_mem_outside p hnw1 hns
    have hf_res : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
      dsimp only [spec, GetBlockRoot.spec]
      rw [result_overflow_iff m a _ _ href]
      refine ⟨hf_rax, fun j hj => ?_⟩
      have hns : ¬stack e (addr (a.out + j)) := fun hs =>
        (hBaseAdm.stackApart _ hs).2.2 (by dsimp only [spec, GetBlockRoot.spec, writable]; rw [← addr_add_nat a.out j (by have := hEnt.2.2.2.2.2.1; unfold Fits at this; omega)]; exact within_of_add hEnt.2.2.2.2.2.1 hj)
      have hnw : ¬Within slotAddr 8 (addr (a.out + j)) := by
        intro hw; exact hns (by
          unfold Within at hw
          have hp_eq : addr (a.out + j) = e.cpu.regs.get .rsp - 24#64 +
              BitVec.ofNat 64 ((addr (a.out + j)).toNat - slotAddr) := by
            exact bv_within_sub24_eq _ _ hw.1 hw.2
          rw [hp_eq]; exact hstack_sub24 _ (by omega))
      have heq := hfc1_mem_outside (addr (a.out + j)) hnw hns
      rw [hf_mem, hs9_mem, hs8_mem]
      exact heq
    have hf_ret : Returned e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs9_mem, hs8_mem, hs9_rsp_eq, hfc1_ret_slot]
      · rw [hf_rsp, hs9_rsp_eq]; rfl
      · intro g hg
        have hneRsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_other g hneRsp, hs9_other g hneRsp, hs8_saved g hg]
      · rw [hf_df, hs9_df, hs8_df]
    have hLenEq : trace.length = stepBound m a := by
      simp [trace, trTail, stepBound, href, htrC1_len]
    refine ⟨f, trace, hrun, hcl, ?_, hf_ret, ?_, ?_, hCallsEq, hLenEq⟩
    · refine
        { result := hf_res
          writes := fun p hp => by
            simp only [fnProject, hWritesEq, List.filter_nil, List.not_mem_nil] at hp
          reads := fun p hp => by
            simp only [fnProject, hReadsEq, List.mem_filter, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
            rw [hrsi]; exact Or.inl (Or.inr (within_of_add hEnt.2.2.2.1 hk))
          unchanged := fun p hnw _ hns => hf_mem_out p hnw hns
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            simp only [fnProject, hCallsEq, List.mem_singleton] at hc
            subst hc; simp [spec, GetBlockRoot.spec]
          stack := by
            dsimp only [fnProject, spec, GetBlockRoot.spec, stackBytes]
            apply stackUse_le_of_all
            intro x hx
            rw [hobs_pre] at hx
            simp only [List.mem_append] at hx
            rcases hx with hxPre | hxC1 | hxTail
            · exact hPrefixStack x hxPre
            · exact hc1Stack x hxC1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxTail
              rcases hxTail with rfl | rfl | rfl | rfl
              · dsimp only [id]; rw [hfc1_rsp]; exact bv_stack56_sub40 _
              · rw [hs7_regs, hfc1_rsp]; exact bv_stack56_sub40 _
              · rw [hs8_rsp]; exact bv_stack56_sub40 _
              · rw [hs9_rsp_eq]; exact bv_stack56_rsp _
          steps := by simp [fnProject, hLenEq]
          effects := rfl }
    · dsimp only; exact hReadsEq
    · dsimp only; exact hWritesEq
  | some slotVal =>
    have hresC1 := hGC1.result
    dsimp only [ComputeStartSlotAtEpoch.spec, c1Args] at hresC1
    rw [hep_eq, href] at hresC1
    have hst0 : (fc1.regs.get .rax).toNat = Status.OK := by
      simpa [project] using hresC1.1
    have hrax0 : fc1.regs.get .rax = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hst0]; decide
    have hzf_t : s7.flags.zf = true := by
      rw [hs7_zf, hrax0]; decide
    have hs8_rip : s8.rip = e.base + 31#64 := by
      rw [hs8_rip_d, hzf_t]; simp only [↓reduceIte, hs7_rip, BitVec.add_assoc]; rfl
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs8_regs, hs7_regs, hfc1_rsp]
    have hs8_df : s8.flags.df = false := by rw [hs8_df, hs7_df, hfc1_df]
    have hs8_saved : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hs8_regs, hs7_regs, hfc1_saved g hg]
    have hs8_mem : s8.mem = fc1.mem := hs8_mem.trans hs7_mem
    have hs8_code := hs8_mem ▸ hfc1_code
    -- Caller mid2: i1f (`mov (%rsp), %rdi`), i23 (`lea 0x10(%rsp), %rsi`), i28 (`mov 8(%rsp), %rdx`), i2d (`call d2`)
    have hf1f : e.fetch s8 = some i1f := hfetch_caller s8 31 i1f hs8_code.1 hs8_rip rfl (by decide)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i1f s8 := ⟨_, rfl⟩
    have hs9_raw' : s9 = X86.step ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩ s8 :=
      hs9_raw
    obtain ⟨hs9_live, hs9_mem, hs9_rip_d, hs9_df, hs9_rdi, hs9_other⟩ :=
      step_mov_load_rsp s8 .rdi 0#64 4 hs8_live
    rw [← hs9_raw'] at hs9_live hs9_mem hs9_rip_d hs9_df hs9_rdi hs9_other
    have hs9_rip : s9.rip = e.base + 35#64 := by rw [hs9_rip_d, hs8_rip, BitVec.add_assoc]; rfl
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs9_other .rsp (by decide), hs8_rsp]
    have hf23 : e.fetch s9 = some i23 := hfetch_caller s9 35 i23 (hs9_mem ▸ hs8_code.1) hs9_rip rfl (by decide)
    obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i23 s9 := ⟨_, rfl⟩
    obtain ⟨hs10_live, hs10_mem, hs10_rip_d, hs10_df, hs10_rsi, hs10_other⟩ :=
      step_lea_rsi_rsp16 s9 i23 (Or.inr rfl) hs9_live
    rw [← hs10_raw] at hs10_live hs10_mem hs10_rip_d hs10_df hs10_rsi hs10_other
    have hs10_rip : s10.rip = e.base + 40#64 := by rw [hs10_rip_d, hs9_rip, BitVec.add_assoc]; rfl
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs10_other .rsp (by decide), hs9_rsp]
    have hf28 : e.fetch s10 = some i28 := hfetch_caller s10 40 i28 (hs10_mem ▸ hs9_mem ▸ hs8_code.1) hs10_rip rfl (by decide)
    obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i28 s10 := ⟨_, rfl⟩
    obtain ⟨hs11_live, hs11_mem, hs11_rip_d, hs11_df, hs11_rdx, hs11_other⟩ :=
      step_mov_load_rsp s10 .rdx 8#64 5 hs10_live
    rw [← hs11_raw] at hs11_live hs11_mem hs11_rip_d hs11_df hs11_rdx hs11_other
    have hs11_rip : s11.rip = e.base + 45#64 := by rw [hs11_rip_d, hs10_rip, BitVec.add_assoc]; rfl
    have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs11_other .rsp (by decide), hs10_rsp]
    have hs11_code : bytesLoaded (linkedBytes d1 d2) e.base s11.mem := by
      rw [hs11_mem, hs10_mem, hs9_mem]; exact hs8_code.1
    have hf2d : e.fetch s11 = some (i2d d2) :=
      hfetch_caller s11 45 (i2d d2) hs11_code hs11_rip rfl (by dsimp only [i2d]; decide)
    have hs11_target : s11.rip + 5#64 + d2 = c2Base := by
      rw [hs11_rip]; exact bv_call2_target e.base c2Base
    have hs11_canon : canonical (s11.rip + 5#64 + d2) = true := by rw [hs11_target]; exact hC2Canon
    obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step (i2d d2) s11 := ⟨_, rfl⟩
    obtain ⟨hs12_live, hs12_mem, hs12_rip_d, hs12_df, hs12_rsp, hs12_other⟩ :=
      step_call_rel s11 d2 hs11_live hs11_canon
    rw [← hs12_raw] at hs12_live hs12_mem hs12_rip_d hs12_df hs12_rsp hs12_other
    have hs12_rip : s12.rip = c2Base := hs12_rip_d.trans hs11_target
    have hs12_rsp_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
      rw [hs12_rsp, hs11_rsp]; exact bv_sub40_sub8 _
    -- Check `s8.mem` on saved `state` (`rsp0 - 40`) and `out` (`rsp0 - 32`)
    have hread_saved_slot : ∀ off : Val,
        (off = 40#64 ∨ off = 32#64) →
        fc1.mem.readSize .q (e.cpu.regs.get .rsp - off) = s6.mem.readSize .q (e.cpu.regs.get .rsp - off) := by
      intro off hoff
      have hmem8 : ∀ j < 8, fc1.mem.read (e.cpu.regs.get .rsp - off + BitVec.ofNat 64 j) =
          s6.mem.read (e.cpu.regs.get .rsp - off + BitVec.ofNat 64 j) := by
        intro j hj
        have hnw : ¬Within slotAddr 8 (e.cpu.regs.get .rsp - off + BitVec.ofNat 64 j) := by
          exact bv_not_within_sub24_suboff _ off j hj hoff
        have hns1 : ¬(∃ k < 8, e.cpu.regs.get .rsp - off + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 k) := by
          intro ⟨k, hk, heq⟩; exact bv_suboff_ne_sub48 _ off j k hj hk hoff heq
        exact hfc1_mem_saved _ hnw hns1
      have hfitOff : Fits (e.cpu.regs.get .rsp - off).toNat 8 := by
        rcases hoff with rfl | rfl
        · exact bv_fits_sub40 _ hrsp_ge48
        · exact bv_fits_sub32 _ hrsp_ge48
      exact readN_eq_of_bytes_eq fc1.mem s6.mem (e.cpu.regs.get .rsp - off) hfitOff hmem8
    have hs12_rdi_eq : s12.regs.get .rdi = addr a.state := by
      rw [hs12_other .rdi (by decide), hs11_other .rdi (by decide), hs10_other .rdi (by decide),
        hs9_rdi, hs8_mem, hs8_rsp, bv_sub40_add0 (e.cpu.regs.get .rsp),
        hread_saved_slot 40#64 (Or.inl rfl), hs6_saved_state]
    have hs12_rsi_eq : s12.regs.get .rsi = addr slotAddr := by
      rw [hs12_other .rsi (by decide), hs11_other .rsi (by decide), hs10_rsi, hs9_rsp, hslotAddr_eq]
      exact bv_sub40_add16 _
    have hs12_rdx_eq : s12.regs.get .rdx = addr a.out := by
      rw [hs12_other .rdx (by decide), hs11_rdx, hs10_rsp,
        bv_sub40_add8 (e.cpu.regs.get .rsp),
        hs10_mem, hs9_mem, hs8_mem, hread_saved_slot 32#64 (Or.inr rfl), hs6_saved_out]
    have hs12_df_eq : s12.flags.df = false := by
      rw [hs12_df, hs11_df, hs10_df, hs9_df, hs8_df]
    have hs12_saved : ∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hneRsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneRdx : g ≠ .rdx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneRsi : g ≠ .rsi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneRdi : g ≠ .rdi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs12_other g hneRsp, hs11_other g hneRdx, hs10_other g hneRsi, hs9_other g hneRdi, hs8_saved g hg]
    have hs12_mem_out : ∀ p, ¬stack e p → s12.mem.read p = m p := by
      intro p hp
      have hnw : ∀ k < 8, p ≠ s11.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
        intro k hk heq; apply hp
        have h48 : s11.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by rw [hs11_rsp]; exact bv_sub40_sub8 _
        rw [heq, h48]; exact hstack_sub48 k hk
      have hnw1 : ¬Within slotAddr 8 p := by
        intro hw; apply hp; unfold Within at hw
        have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
          exact bv_within_sub24_eq _ _ hw.1 hw.2
        rw [hp_eq]; exact hstack_sub24 _ (by omega)
      rw [hs12_mem, writeN_read_outside _ _ _ _ 8 hnw,
        hs11_mem, hs10_mem, hs9_mem, hs8_mem]
      exact hfc1_mem_outside p hnw1 hp
    have hs12_mem_state : ∀ p, Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) p →
        s12.mem.read p = m p := by
      intro p hp
      exact hs12_mem_out p (fun hs => (hBaseAdm.stackApart _ hs).2.1 (Or.inl hp))
    have hs12_mem_out_arg : ∀ p, Within a.out 32 p → s12.mem.read p = m p := by
      intro p hp
      exact hs12_mem_out p (fun hs => (hBaseAdm.stackApart _ hs).2.2 hp)
    have hs12_slot : u64At s12.mem.read slotAddr = slotVal := by
      have hmem8 : ∀ j < 8, s12.mem.read (addr (slotAddr + j)) = fc1.mem.read (addr (slotAddr + j)) := by
        intro j hj
        have hnot12 : ∀ k < 8, addr (slotAddr + j) ≠ s11.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
          intro k hk; rw [hs11_rsp, bv_sub40_sub8]; exact bv_addr_sub24_ne_sub48 _ j k hj hk
        rw [hs12_mem, writeN_read_outside _ _ _ _ 8 hnot12,
          hs11_mem, hs10_mem, hs9_mem, hs8_mem]
      have hslot_fc1 : u64At fc1.mem.read slotAddr = slotVal := by
        have h := hresC1.2
        dsimp only [project, c1Args, HoldsU64] at h
        exact h.2
      rw [← hslot_fc1]; unfold u64At
      suffices ∀ w k, k + w ≤ 8 →
          readLE s12.mem.read (slotAddr + k) w = readLE fc1.mem.read (slotAddr + k) w by
        simpa using this 8 0 (by omega)
      intro w; induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro k hk; unfold readLE
        have hb : byteAt s12.mem.read (slotAddr + k) = byteAt fc1.mem.read (slotAddr + k) := by
          unfold byteAt; exact congrArg UInt8.ofBitVec (hmem8 k (by omega))
        rw [hb, Nat.add_assoc, ih (k + 1) (by omega)]
    have hs12_ret_slot : s12.mem.readSize .q (s12.regs.get .rsp) = e.base + 50#64 := by
      rw [hs12_mem, hs12_rsp, hs11_rip]
      have hfit48 : Fits (s11.regs.get .rsp - 8#64).toNat 8 := by rw [hs11_rsp, bv_sub40_sub8]; exact bv_fits_sub48 _ hrsp_ge48
      have hadd : s11.regs.get .rsp - 8#64 = addr (s11.regs.get .rsp - 8#64).toNat :=
        bv_eq_addr _
      have hval : (e.base + 45#64) + 5#64 = e.base + 50#64 := by rw [BitVec.add_assoc]; rfl
      rw [hval, hadd]
      apply BitVec.eq_of_toNat_eq
      rw [readSize_q_eq_ofNat_u64At (s11.mem.writeN (addr (s11.regs.get .rsp - 8#64).toNat) (e.base + 50#64) 8)
        (s11.mem.writeN (addr (s11.regs.get .rsp - 8#64).toNat) (e.base + 50#64) 8).read
        (s11.regs.get .rsp - 8#64).toNat (fun _ => rfl) hfit48]
      unfold u64At
      rw [readLE_writeN s11.mem (s11.regs.get .rsp - 8#64).toNat 8 (e.base + 50#64) hfit48 (by omega),
        show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
        Nat.mod_eq_of_lt (e.base + 50#64).isLt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (e.base + 50#64).isLt]
    have hs12_caller_ret : s12.mem.readSize .q (e.cpu.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [← hfc1_ret_slot]
      have hmem8 : ∀ j < 8, s12.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj
        have hnot12 : ∀ k < 8, e.cpu.regs.get .rsp + BitVec.ofNat 64 j ≠ s11.regs.get .rsp - 8#64 + BitVec.ofNat 64 k := by
          intro k hk; rw [hs11_rsp, bv_sub40_sub8]; exact bv_add_ne_sub48 _ j k hj hk
        rw [hs12_mem, writeN_read_outside _ _ _ _ 8 hnot12,
          hs11_mem, hs10_mem, hs9_mem, hs8_mem]
      have hfitRsp : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
      exact readN_eq_of_bytes_eq s12.mem fc1.mem (e.cpu.regs.get .rsp) hfitRsp hmem8
    -- Build Callee 2 environment and invoke `lantern_get_block_root_at_slot.equal`
    let c2Args : GetBlockRootAtSlot.Args := ⟨a.preset, a.state, slotAddr, a.out⟩
    have hc2Ent : GetBlockRootAtSlot.spec.entry s12.mem.read c2Args :=
      ⟨hEnt.1, hEnt.2.1, hslotAlign, hslotFit, hEnt.2.2.2.2.1, hEnt.2.2.2.2.2.1,
       hEnt.2.2.2.2.2.2.1, hslotApartOut⟩
    let eC2 : Contract.Env :=
      { base := c2Base
        textSize := (c2Bytes a.preset).size
        fetch := fetchAt (c2Bytes a.preset) (c2InstrAt a.preset) c2Base
        loaded := bytesLoaded (c2Bytes a.preset) c2Base
        valid := True
        calleeName := e.calleeName
        cpu := s12
        authority := e.authority
        bound := 8
        entryOffset := 0 }
    have hc2Img : Lantern.X86_64.lantern_get_block_root_at_slot.HasImage eC2 a.preset :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hc2Load : bytesLoaded (c2Bytes a.preset) c2Base s12.mem :=
      (hcode_preserved s12.mem (fun p _ hns => hs12_mem_out p hns)).2.2
    have hc2CanonRet : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
      rw [hs12_ret_slot]
      exact bytesLoaded_canonical_at hloadCaller 50 (by rw [linkedBytes_size]; decide)
    have hc2Adm_base : Admissible (GetBlockRootAtSlot.argsList c2Args)
        (GetBlockRootAtSlot.spec.readable s12.mem.read c2Args)
        (GetBlockRootAtSlot.spec.writable s12.mem.read c2Args) eC2 s12.mem.read :=
      { valid := trivial
        loaded := hc2Load
        live := hs12_live
        pc := by simpa [eC2] using hs12_rip
        memory := fun _ => rfl
        argCount := by simp [GetBlockRootAtSlot.argsList]
        argFit := by
          intro x hx
          simp only [GetBlockRootAtSlot.argsList, c2Args, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · have := hEnt.2.1; unfold Fits at this
            have hmb : 1 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
            omega
          · unfold Fits at hslotFit; omega
          · have := hEnt.2.2.2.2.2.1; unfold Fits at this; omega
        argValues := by
          intro i hi; match i with
          | 0 => simpa [eC2, GetBlockRootAtSlot.argsList, c2Args, sysvArgRegs] using hs12_rdi_eq
          | 1 => simpa [eC2, GetBlockRootAtSlot.argsList, c2Args, sysvArgRegs] using hs12_rsi_eq
          | 2 => simpa [eC2, GetBlockRootAtSlot.argsList, c2Args, sysvArgRegs] using hs12_rdx_eq
          | _ + 3 => change _ < 3 at hi; omega
        direction := hs12_df_eq
        aligned := by dsimp only [eC2]; rw [hs12_rsp_eq]; exact bv_sub48_mod8 _ hBaseAdm.aligned
        stackFits := by dsimp only [eC2]; rw [hs12_rsp_eq]; exact bv_sub48_stackFits _ hrsp_ge48
        returnCanonical := hc2CanonRet
        stackApart := fun p hp => by
          have hp' : ∃ j < 8, p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j := by
            unfold stack stackLow at hp; dsimp only [eC2] at hp; rw [hs12_rsp_eq] at hp
            rw [bv_sub48_add8_sub8] at hp
            exact ⟨(p - (e.cpu.regs.get .rsp - 48#64)).toNat, hp, bv_sub48_of_sub_lt8 _ p hp⟩
          rcases hp' with ⟨j, hj, rfl⟩
          have hst : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := hstack_sub48 j hj
          refine ⟨?_, ?_, ?_⟩
          · intro hc
            have hlt2 : (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j - c2Base).toNat < (c2Bytes a.preset).size := by
              simpa [code, eC2] using hc
            exact (hC2Auth _ hlt2).2.2 (hBaseAdm.stackPerm _ hst).2
          · intro hr; rcases hr with hrS | hrSl
            · exact (hBaseAdm.stackApart _ hst).2.1 (Or.inl hrS)
            · exact bv_not_within_sub24_sub48 _ j hj hrSl
          · exact (hBaseAdm.stackApart _ hst).2.2
        dataApart := fun p hw hc => by
          have hlt2 : (p - c2Base).toNat < (c2Bytes a.preset).size := by simpa [code, eC2] using hc
          exact (hC2Auth _ hlt2).2.2 (hBaseAdm.writePerm _ hw).2
        codePerm := fun p hc => by
          have hlt2 : (p - c2Base).toNat < (c2Bytes a.preset).size := by simpa [code, eC2] using hc
          exact ⟨(hC2Auth _ hlt2).1, (hC2Auth _ hlt2).2.1⟩
        stackPerm := fun p hp => by
          have hst : stack e p := by
            unfold stack stackLow at hp ⊢; dsimp only [eC2] at hp; rw [hs12_rsp_eq] at hp; rw [hb56]; exact bv_stack8_sub48_to_stack56 _ p hp
          exact hBaseAdm.stackPerm _ hst
        readPerm := fun p hr => by
          rcases hr with hrS | hrSl
          · exact hBaseAdm.readPerm p (Or.inl hrS)
          · change Within slotAddr 8 p at hrSl
            have hst : stack e p := by
              unfold Within at hrSl
              have hp_eq : p = e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 (p.toNat - slotAddr) := by
                exact bv_within_sub24_eq _ _ hrSl.1 hrSl.2
              rw [hp_eq]; exact hstack_sub24 _ (by omega)
            exact (hBaseAdm.stackPerm p hst).1
        writePerm := fun p hw => hBaseAdm.writePerm p hw }
    have hc2Adm : Lantern.X86_64.lantern_get_block_root_at_slot.machine.admissible
        eC2 s12.mem.read c2Args :=
      ⟨hc2Img, hc2Adm_base, rfl⟩
    obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
      Lantern.X86_64.lantern_get_block_root_at_slot.equal eC2 s12.mem.read c2Args hc2Ent hc2Adm
    obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2
      (Lantern.X86_64.lantern_get_block_root_at_slot.fnProject eC2 fc2 trC2)
      ⟨trC2, hrunC2, hclC2, rfl⟩
    obtain ⟨htrC2_len, hfc2_live, hobsC2_info⟩ :=
      c2_trace_info eC2 s12.mem.read c2Args hc2Img hc2Adm_base hc2Ent rfl hrunC2 hclC2
    have hAgreeC2 : ∀ s i, eC2.fetch s = some i → e.fetch s = some i := by
      intro s i hf; rw [hfetch]
      exact fetchAt_c2_agree d1 d2 e.base c1Base c2Base a.preset
        (fun q hq => hC2Disj q (by simpa [code, hts] using hq)) hC12Disj s i hf
    have hrunC2_lifted : Run e.fetch s12 trC2 fc2 := run_mono hAgreeC2 hrunC2
    have hfc2_rip : fc2.rip = e.base + 50#64 := by
      simpa [Returned, eC2, hs12_ret_slot] using hRetC2.1
    have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      have hr := hRetC2.2.1
      rw [hs12_rsp_eq] at hr
      simpa [eC2] using hr ▸ bv_sub48_add8_eq_sub40 (e.cpu.regs.get .rsp)
    have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
    have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
      intro g hg; exact (hRetC2.2.2.1 g hg).trans (hs12_saved g hg)
    have hfc2_mem_outside : ∀ p, ¬spec.writable m a p → ¬stack e p → fc2.mem.read p = m p := by
      intro p hnw hns
      have hns2 : ¬stack eC2 p := by
        intro hsc; apply hns
        unfold stack stackLow at hsc ⊢; dsimp only [eC2] at hsc; rw [hs12_rsp_eq] at hsc; rw [hb56]; exact bv_stack8_sub48_to_stack56 _ p hsc
      have hu := hGC2.unchanged p hnw (fun h => h) hns2
      dsimp only [Lantern.X86_64.lantern_get_block_root_at_slot.fnProject] at hu
      rw [hu]
      exact hs12_mem_out p hns
    have hfc2_code := hcode_preserved fc2.mem hfc2_mem_outside
    -- Epilogue: i32 (`add $0x28, %rsp`), i36 (`ret`)
    have hf32 : e.fetch fc2 = some i32 := hfetch_caller fc2 50 i32 hfc2_code.1 hfc2_rip rfl (by decide)
    obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i32 fc2 := ⟨_, rfl⟩
    obtain ⟨hs13_live, hs13_mem, hs13_rip_d, hs13_df, hs13_rsp, hs13_other⟩ := step_add_rsp fc2 hfc2_live
    rw [← hs13_raw] at hs13_live hs13_mem hs13_rip_d hs13_df hs13_rsp hs13_other
    have hs13_rip : s13.rip = e.base + 54#64 := by rw [hs13_rip_d, hfc2_rip, BitVec.add_assoc]; rfl
    have hs13_rsp_eq : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13_rsp, hfc2_rsp]; exact bv_sub40_add40 _
    have hfc2_caller_ret : fc2.mem.readSize .q (e.cpu.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [← hs12_caller_ret]
      have hmem8 : ∀ j < 8, fc2.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          s12.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj
        have hnw : ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
          (hBaseAdm.stackApart _ (by
            have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
                e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := bv_add_j_sub48 _ j
            rw [heq]; exact hstackIn (48 + j) (by omega))).2.2 hw
        have hns2 : ¬stack eC2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold stack stackLow; dsimp only [eC2]; rw [hs12_rsp_eq]; exact bv_not_stack8_add _ j hj
        have hu := hGC2.unchanged _ hnw (fun h => h) hns2
        dsimp only [Lantern.X86_64.lantern_get_block_root_at_slot.fnProject] at hu
        exact hu
      have hfitRsp : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
      exact readN_eq_of_bytes_eq fc2.mem s12.mem (e.cpu.regs.get .rsp) hfitRsp hmem8
    have hcanRet : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
      rw [hs13_mem, hs13_rsp_eq, hfc2_caller_ret]; exact hBaseAdm.returnCanonical
    have hf36 : e.fetch s13 = some i36 := hfetch_caller s13 54 i36 (hs13_mem ▸ hfc2_code.1) hs13_rip rfl (by decide)
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i36 s13 := ⟨_, rfl⟩
    obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_other, hf_df⟩ := step_ret s13 hs13_live hcanRet
    rw [← hf_raw] at hf_live hf_mem hf_rip hf_rsp hf_other hf_df
    let trMid : List (Val × Instr) :=
      [(fc1.rip, i1a), (s7.rip, i1d), (s8.rip, i1f), (s9.rip, i23), (s10.rip, i28), (s11.rip, i2d d2)]
    let trEnd : List (Val × Instr) := [(fc2.rip, i32), (s13.rip, i36)]
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0d), (s4.rip, i10), (s5.rip, i15 d1)] ++
      (trC1 ++ (trMid ++ (trC2 ++ trEnd)))
    have hrunEnd : Run e.fetch fc2 trEnd f :=
      .step hfc2_live hf32 (hs13_raw ▸ .step hs13_live hf36 (hf_raw ▸ .nil f))
    have hrunC2End : Run e.fetch s12 (trC2 ++ trEnd) f := run_append hrunC2_lifted hrunEnd
    have hrunMid : Run e.fetch fc1 (trMid ++ (trC2 ++ trEnd)) f :=
      .step hfc1_live hf1a (hs7_raw ▸ .step hs7_live hf1d (hs8_raw ▸
        .step hs8_live hf1f (hs9_raw ▸ .step hs9_live hf23 (hs10_raw ▸
          .step hs10_live hf28 (hs11_raw ▸ .step hs11_live hf2d (hs12_raw ▸ hrunC2End))))))
    have hrunC1Mid : Run e.fetch s6 (trC1 ++ (trMid ++ (trC2 ++ trEnd))) f :=
      run_append hrunC1_lifted hrunMid
    have hrun : Run e.fetch e.cpu trace f :=
      .step hBaseAdm.live hf00 (hs1_raw ▸ .step hs1_live hf04 (hs2_raw ▸
        .step hs2_live hf08 (hs3_raw ▸ .step hs3_live hf0d (hs4_raw ▸
          .step hs4_live hf10 (hs5_raw ▸ .step hs5_live hf15 (hs6_raw ▸ hrunC1Mid))))))
    have hclEnd : closes 0 trEnd = true := by simp [trEnd, closes, isReturn, isCall]
    have hclC2End : closes 0 ((s11.rip, i2d d2) :: (trC2 ++ trEnd)) = true :=
      closes_call_append rfl rfl hclC2 hclEnd
    have hclMid : closes 0 (trMid ++ (trC2 ++ trEnd)) = true := by
      dsimp only [trMid]
      rw [List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl]
      exact hclC2End
    have hcl : closes 0 trace = true := by
      dsimp only [trace]
      rw [List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, closes_prefix_noncall_nonret rfl rfl,
        List.cons_append, List.nil_append]
      exact closes_call_append rfl rfl hclC1 hclMid
    have hobs_pre : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i10), (s5, i15 d1)] ++
        (observe s6 (trC1.map Prod.snd) ++
         ([(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i1f), (s9, i23), (s10, i28), (s11, i2d d2)] ++
          (observe s12 (trC2.map Prod.snd) ++ [(id (α := Cpu) fc2, i32), (s13, i36)]))) := by
      have hmap : trace.map Prod.snd =
          [i00, i04, i08, i0d, i10, i15 d1] ++
          (trC1.map Prod.snd ++
           ([i1a, i1d, i1f, i23, i28, i2d d2] ++ (trC2.map Prod.snd ++ [i32, i36]))) := by
        simp [trace, trMid, trEnd]
      rw [hmap, observe_append, hPrefixObs]
      have hs6_fold : List.foldl (fun st ins => X86.step ins st) e.cpu [i00, i04, i08, i0d, i10, i15 d1] = s6 := by
        dsimp only [List.foldl]; rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      rw [hs6_fold, observe_append]
      have hfc1_fold : List.foldl (fun st ins => X86.step ins st) s6 (trC1.map Prod.snd) = id (α := Cpu) fc1 :=
        run_foldl_eq hrunC1
      rw [hfc1_fold, observe_append]
      have hs12_fold : List.foldl (fun st ins => X86.step ins st) (id (α := Cpu) fc1) [i1a, i1d, i1f, i23, i28, i2d d2] = s12 := by
        dsimp only [List.foldl]
        rw [show X86.step i1a (id (α := Cpu) fc1) = s7 from hs7_raw.symm, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw]
      have hmid_obs : observe (id (α := Cpu) fc1) [i1a, i1d, i1f, i23, i28, i2d d2] =
          [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i1f), (s9, i23), (s10, i28), (s11, i2d d2)] := by
        rw [observe_cons, show X86.step i1a (id (α := Cpu) fc1) = s7 from hs7_raw.symm,
          observe_cons, ← hs8_raw, observe_cons, ← hs9_raw, observe_cons, ← hs10_raw, observe_cons, ← hs11_raw]; rfl
      rw [hs12_fold, hmid_obs, observe_append]
      have hfc2_fold : List.foldl (fun st ins => X86.step ins st) s12 (trC2.map Prod.snd) = id (α := Cpu) fc2 :=
        run_foldl_eq hrunC2
      rw [hfc2_fold]
      rw [observe_cons, show X86.step i32 (id (α := Cpu) fc2) = s13 from hs13_raw.symm]; rfl
    have hNoOv : u64At m a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := by
      rw [ComputeStartSlotAtEpoch.ref_eq_if a.preset _ (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)] at href
      split at href
      · assumption
      · cases href
    have hc1NoOv : ¬(u64At s6.mem.read a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0) := by
      rw [hep_eq]; exact Classical.not_not.mpr hNoOv
    have htrC1_len : trC1.length = 8 := by
      dsimp only [c1Args] at htrC1_len
      rw [htrC1_len]; split <;> first | exact absurd ‹_› hc1NoOv | rfl
    have hc1Obs := hobsC1_info (observe s6 (trC1.map Prod.snd)) rfl
    simp only [c1Args, hep_eq] at hc1Obs
    rw [show (if u64At m a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset ≠ 0 then []
        else List.map (fun k => eC1.cpu.regs.get .rsi + BitVec.ofNat 64 k) (List.range 8)) =
        List.map (fun k => eC1.cpu.regs.get .rsi + BitVec.ofNat 64 k) (List.range 8)
        from by split <;> first | exact absurd ‹_› (Classical.not_not.mpr hNoOv) | rfl] at hc1Obs
    have hstSlot_eq : u64At s12.mem.read (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
        u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
      unfold u64At
      suffices ∀ w k, k + w ≤ 8 →
          readLE s12.mem.read (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k) w =
          readLE m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k) w by
        simpa using this 8 0 (by omega)
      intro w; induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro k hk; unfold readLE
        have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤
            GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        have hb : byteAt s12.mem.read (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k) =
            byteAt m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k) := by
          unfold byteAt
          have hwithin : Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset)
              (addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k)) := by
            have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this; omega
            dsimp only [Within, addr, Lantern.Reference.addr]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
          exact congrArg UInt8.ofBitVec (hs12_mem_state _ hwithin)
        rw [hb, show a.state + GetBlockRootAtSlot.beaconStateSlotOffset + k + 1 =
          a.state + GetBlockRootAtSlot.beaconStateSlotOffset + (k + 1) from by omega, ih (k + 1) (by omega)]
    have hc2Obs := hobsC2_info (observe s12 (trC2.map Prod.snd)) rfl
    simp only [c2Args, hs12_slot, hstSlot_eq] at hc2Obs htrC2_len
    have hMidReads : fnDataBytes e false
        [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i1f), (s9, i23), (s10, i28), (s11, i2d d2)] = [] := by
      have ha_a : fnAccessOf i1a (id (α := Cpu) fc1) = [] := rfl
      have ha_d : fnAccessOf i1d s7 = [] := rfl
      have ha_f : fnAccessOf i1f s8 = [⟨false, s8.regs.get .rsp, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
      have ha_23 : fnAccessOf i23 s9 = [] := rfl
      have ha_28 : fnAccessOf i28 s10 = [⟨false, s10.regs.get .rsp + 8#64, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
      have ha_2d : fnAccessOf (i2d d2) s11 = [⟨true, s11.regs.get .rsp - 8#64, 8⟩] := rfl
      have h40 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := hs8_rsp
      have h32 : s10.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64 := by rw [hs10_rsp]; exact bv_sub40_add8 _
      simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.nil_append,
        List.cons_append, List.append_nil,
        ha_a, ha_d, ha_f, ha_23, ha_28, ha_2d, List.filter_cons, List.filter_nil,
        show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, DataAccess.addresses, List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [h40]; simp [hstack_sub40 j hj]
      · rw [h32]; simp [hstack_sub32 j hj]
    have hMidWrites : fnDataBytes e true
        [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i1f), (s9, i23), (s10, i28), (s11, i2d d2)] = [] := by
      have ha_a : fnAccessOf i1a (id (α := Cpu) fc1) = [] := rfl
      have ha_d : fnAccessOf i1d s7 = [] := rfl
      have ha_f : fnAccessOf i1f s8 = [⟨false, s8.regs.get .rsp, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
      have ha_23 : fnAccessOf i23 s9 = [] := rfl
      have ha_28 : fnAccessOf i28 s10 = [⟨false, s10.regs.get .rsp + 8#64, 8⟩] := by
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.offset]
      have ha_2d : fnAccessOf (i2d d2) s11 = [⟨true, s11.regs.get .rsp - 8#64, 8⟩] := rfl
      have h48 : s11.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by rw [hs11_rsp]; exact bv_sub40_sub8 _
      simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.nil_append,
        List.cons_append, List.append_nil,
        ha_a, ha_d, ha_f, ha_23, ha_28, ha_2d, List.filter_cons, List.filter_nil,
        show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, DataAccess.addresses, List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [h48]; simp [hstack_sub48 j hj]
    have hMidCalls : calls e [(id (α := Cpu) fc1, i1a), (s7, i1d), (s8, i1f), (s9, i23), (s10, i28), (s11, i2d d2)] =
        ["lantern_get_block_root_at_slot"] := by
      simp only [calls, List.filterMap, callName, hs11_target, hC2Name]
    have hEndReads : fnDataBytes e false [(id (α := Cpu) fc2, i32), (s13, i36)] = [] := by
      rw [show [(id (α := Cpu) fc2, i32), (s13, i36)] = [(id (α := Cpu) fc2, i32)] ++ [(s13, i36)] from rfl, fnDataBytes_append]
      have h1 : fnDataBytes e false [(id (α := Cpu) fc2, i32)] = [] := by
        apply fnDataBytes_eq_nil_of_no_access; intro x hx
        simp only [List.mem_singleton] at hx; subst hx; rfl
      have h2 := (fnRet_filtered_sub e s13 i36 rfl (fun j hj => by
        rw [hs13_rsp_eq]
        have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := bv_add_j_sub48 _ j
        rw [heq]; exact hstackIn (48 + j) (by omega))).1
      rw [h1, h2, List.nil_append]
    have hEndWrites : fnDataBytes e true [(id (α := Cpu) fc2, i32), (s13, i36)] = [] := by
      apply fnDataBytes_eq_nil_of_no_access
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hEndCalls : calls e [(id (α := Cpu) fc2, i32), (s13, i36)] = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hc1_sub_eq : ∀ b (xs : List (Cpu × Instr)),
        (xs.flatMap fun x => (fnAccessOf x.2 x.1).filter (·.write == b)).flatMap DataAccess.addresses =
        ((xs.flatMap fun x => fnAccessOf x.2 x.1).filter (·.write == b)).flatMap DataAccess.addresses := by
      intro b xs; induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.filter_append, List.flatMap_append, ih]
    have hsplit_filt_s6 : ∀ (l : List Lantern.Reference.Address),
        (∀ q ∈ l, (q - s6.regs.get .rsp).toNat < 8 → stack e q) →
        l.filter (fun p => !decide (stack e p) && !decide (code e p)) =
        (l.filter (fun q => !decide ((q - s6.regs.get .rsp).toNat < 8))).filter (pubFilter e) := by
      intro l hl; induction l with
      | nil => rfl
      | cons q qs ih =>
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        by_cases hq : (q - s6.regs.get .rsp).toNat < 8
        · have hst : stack e q := hl q (List.mem_cons_self ..) hq
          simp only [List.filter_cons, hst, decide_true, Bool.not_true, Bool.false_and,
            hq, Bool.false_eq_true, ↓reduceIte, ih']
        · simp only [List.filter_cons, decide_eq_false hq, Bool.not_false, ↓reduceIte, pubFilter, ih']; rfl
    have hsplit_filt_s12 : ∀ (l : List Lantern.Reference.Address),
        (∀ q ∈ l, (q - s12.regs.get .rsp).toNat < 8 → stack e q) →
        l.filter (fun p => !decide (stack e p) && !decide (code e p)) =
        (l.filter (fun q => !decide ((q - s12.regs.get .rsp).toNat < 8))).filter (pubFilter e) := by
      intro l hl; induction l with
      | nil => rfl
      | cons q qs ih =>
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        by_cases hq : (q - s12.regs.get .rsp).toNat < 8
        · have hst : stack e q := hl q (List.mem_cons_self ..) hq
          simp only [List.filter_cons, hst, decide_true, Bool.not_true, Bool.false_and,
            hq, Bool.false_eq_true, ↓reduceIte, ih']
        · simp only [List.filter_cons, decide_eq_false hq, Bool.not_false, ↓reduceIte, pubFilter, ih']; rfl
    have hc1Reads_e : fnDataBytes e false (observe s6 (trC1.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter (pubFilter e) := by
      unfold fnDataBytes fnAccessList
      rw [← hc1_sub_eq, hsplit_filt_s6 _ (fun q _ hq => by rw [hs6_rsp_eq] at hq; rw [bv_sub48_of_sub_lt8 (e.cpu.regs.get .rsp) q hq]; exact hstack_sub48 _ hq)]
      rw [hc1Obs.2.1, hs6_rdi_eq, hrsi]
    have hc1Writes_e : fnDataBytes e true (observe s6 (trC1.map Prod.snd)) = [] := by
      unfold fnDataBytes fnAccessList
      rw [← hc1_sub_eq, hc1Obs.2.2.1, hs6_rsi_eq]
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hst : stack e (addr slotAddr + BitVec.ofNat 64 j) := by
        rw [hslotAddr_eq]; exact hstack_sub24 j hj
      simp [hst]
    have hc2_slot_reads_nil :
        ((List.range 8).map (fun k => s12.regs.get .rsi + BitVec.ofNat 64 k)).filter (pubFilter e) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hst : stack e (s12.regs.get .rsi + BitVec.ofNat 64 j) := by
        rw [hs12_rsi_eq, hslotAddr_eq]; exact hstack_sub24 j hj
      simp [pubFilter, hst]
    have hc2Reads_e : fnDataBytes e false (observe s12 (trC2.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 0x30#64 + BitVec.ofNat 64 k) ++
         (if inSlotWindow m a.preset a.state slotVal then
           let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
           let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
           (List.range 16).map (fun k => addr src + BitVec.ofNat 64 k) ++
           (List.range 16).map (fun k => addr (src + 16) + BitVec.ofNat 64 k)
          else [])).filter (pubFilter e) := by
      unfold fnDataBytes fnAccessList
      rw [← hc1_sub_eq, hsplit_filt_s12 _ (fun q _ hq => by rw [hs12_rsp_eq] at hq; rw [bv_sub48_of_sub_lt8 (e.cpu.regs.get .rsp) q hq]; exact hstack_sub48 _ hq)]
      rw [hc2Obs.2.1]
      dsimp only [eC2]
      rw [hs12_rdi_eq, ← hrdi]
      simp only [inSlotWindow, List.filter_append, hc2_slot_reads_nil, List.nil_append]
    have hc2Writes_e : fnDataBytes e true (observe s12 (trC2.map Prod.snd)) =
        (if inSlotWindow m a.preset a.state slotVal then
           (List.range 16).map (fun k => e.cpu.regs.get .rdx + BitVec.ofNat 64 k) ++
           (List.range 16).map (fun k => e.cpu.regs.get .rdx + 0x10#64 + BitVec.ofNat 64 k)
         else []).filter (pubFilter e) := by
      unfold fnDataBytes fnAccessList
      rw [← hc1_sub_eq, hc2Obs.2.2.1]
      dsimp only [eC2]
      rw [hs12_rdx_eq, ← hrdx]
      simp only [inSlotWindow]
      split <;> rfl
    have hReadsEq : fnDataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k) ++
         (List.range 8).map (fun k => e.cpu.regs.get .rdi + 0x30#64 + BitVec.ofNat 64 k) ++
         (if inSlotWindow m a.preset a.state slotVal then
           let idx := slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
           let src := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx
           (List.range 16).map (fun k => addr src + BitVec.ofNat 64 k) ++
           (List.range 16).map (fun k => addr (src + 16) + BitVec.ofNat 64 k)
          else [])).filter (pubFilter e) := by
      rw [hobs_pre, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
        hPrefixReads, hc1Reads_e, hMidReads, hc2Reads_e, hEndReads,
        List.nil_append, List.nil_append, List.append_nil]
      simp [List.filter_append, List.append_assoc]
    have hWritesEq : fnDataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        (if inSlotWindow m a.preset a.state slotVal then
           (List.range 16).map (fun k => e.cpu.regs.get .rdx + BitVec.ofNat 64 k) ++
           (List.range 16).map (fun k => e.cpu.regs.get .rdx + 0x10#64 + BitVec.ofNat 64 k)
         else []).filter (pubFilter e) := by
      rw [hobs_pre, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
        hPrefixWrites, hc1Writes_e, hMidWrites, hc2Writes_e, hEndWrites]
      simp
    have hCallsEq : calls e (observe e.cpu (trace.map Prod.snd)) =
        ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"] := by
      have hcalls_c1 : calls e (observe s6 (trC1.map Prod.snd)) = [] := by
        simpa [calls, callName, eC1] using hc1Obs.2.2.2
      have hcalls_c2 : calls e (observe s12 (trC2.map Prod.snd)) = [] := by
        simpa [calls, callName, eC2] using hc2Obs.2.2.2
      rw [hobs_pre, calls_append, calls_append, calls_append, calls_append,
        hPrefixCalls, hcalls_c1, hMidCalls, hcalls_c2, hEndCalls]
      rfl
    have hf_rax : (f.regs.get .rax).toNat = (fc2.regs.get .rax).toNat := by
      rw [hf_other .rax (by decide), hs13_other .rax (by decide)]
    have hf_mem_out : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
      intro p hnw hns
      rw [hf_mem, hs13_mem]
      exact hfc2_mem_outside p hnw hns
    have hf_res : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
      have hres2 : GetBlockRootAtSlot.result s12.mem.read c2Args (fc2.regs.get .rax).toNat fc2.mem.read := by
        have hres2' := hGC2.result
        dsimp only [Lantern.X86_64.lantern_get_block_root_at_slot.spec, GetBlockRootAtSlot.spec,
          Lantern.X86_64.lantern_get_block_root_at_slot.fnProject] at hres2'
        with_reducible exact hres2'
      have hf_eq_fc2 : f.mem.read = fc2.mem.read := by rw [hf_mem, hs13_mem]
      have hFitState : Fits a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) := hEnt.2.1
      have hFitOut : Fits a.out 32 := hEnt.2.2.2.2.2.1
      let fc2Status : Nat := (fc2.regs.get .rax).toNat
      let fc2Mem : Lantern.Reference.Memory := fc2.mem.read
      let s12Mem : Lantern.Reference.Memory := s12.mem.read
      dsimp only [spec, GetBlockRoot.spec]
      rw [hf_rax, hf_eq_fc2]
      with_reducible exact (result_of_getBlockRootAtSlot m s12Mem fc2Mem a slotAddr slotVal
        fc2Status href hs12_slot hs12_mem_state hs12_mem_out_arg hFitState hFitOut hres2)
    have hf_ret : Returned e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs13_mem, hs13_rsp_eq, hfc2_caller_ret]
      · rw [hf_rsp, hs13_rsp_eq]; rfl
      · intro g hg
        have hneRsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_other g hneRsp, hs13_other g hneRsp, hfc2_saved g hg]
      · rw [hf_df, hs13_df, hfc2_df]
    have hLenEq : trace.length = stepBound m a := by
      dsimp only [trace, trMid, trEnd, stepBound]
      rw [href]
      simp only [List.length_append, List.length_cons, List.length_nil, htrC1_len, htrC2_len]
      by_cases hlt : slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) <;>
        by_cases hle : u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
          GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <;>
        simp [hlt, hle]
    have hc2Stack : ∀ x ∈ observe s12 (trC2.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
      intro x hx
      have hx' := hc2Obs.1 x hx
      rw [hs12_rsp_eq] at hx'
      exact bv_stack56_c1 _ _ hx'
    refine ⟨f, trace, hrun, hcl, ?_, hf_ret, ?_, ?_, hCallsEq, hLenEq⟩
    · refine
        { result := hf_res
          writes := fun p hp => by
            simp only [fnProject, hWritesEq] at hp
            split at hp
            · simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, _⟩
              · rw [hrdx]; exact Or.inl (within_of_add hEnt.2.2.2.2.2.1 (by omega))
              · rw [hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]
                exact Or.inl (within_of_add hEnt.2.2.2.2.2.1 (by omega))
            · simp at hp
          reads := fun p hp => by
            simp only [fnProject, hReadsEq, List.mem_filter] at hp
            rcases hp with ⟨hp_mem, _⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hp_mem
            rcases hp_mem with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | htail
            · rw [hrsi]; exact Or.inl (Or.inr (within_of_add hEnt.2.2.2.1 hk))
            · rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
              have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤
                  GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
              exact Or.inl (Or.inl (within_of_add hEnt.2.1 (by unfold GetBlockRootAtSlot.beaconStateSlotOffset at hbounds; omega)))
            · split at htail
              · simp only [List.mem_append, List.mem_map, List.mem_range] at htail
                have hidx_lt : slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <
                    GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset := by
                  apply Nat.mod_lt; cases a.preset <;> decide
                have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
                    32 * GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset ≤
                    GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
                rcases htail with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
                · rw [Nat.add_assoc a.state, ← addr_add_nat a.state (GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)) (by have := hEnt.2.1; unfold Fits at this; omega)]
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                  exact Or.inl (Or.inl (within_of_add hEnt.2.1 (by omega)))
                · rw [show a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 16 = a.state + (GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 16) from by omega]
                  rw [← addr_add_nat a.state (GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset) + 16) (by have := hEnt.2.1; unfold Fits at this; omega)]
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                  exact Or.inl (Or.inl (within_of_add hEnt.2.1 (by omega)))
              · simp at htail
          unchanged := fun p hnw _ hns => hf_mem_out p hnw hns
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            simp only [fnProject, hCallsEq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> simp [spec, GetBlockRoot.spec]
          stack := by
            dsimp only [fnProject, spec, GetBlockRoot.spec, stackBytes]
            apply stackUse_le_of_all
            intro x hx
            rw [hobs_pre] at hx
            simp only [List.mem_append] at hx
            rcases hx with hxPre | hxC1 | hxMid | hxC2 | hxEnd
            · exact hPrefixStack x hxPre
            · exact hc1Stack x hxC1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxMid
              rcases hxMid with rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only [id]; rw [hfc1_rsp]; exact bv_stack56_sub40 _
              · rw [hs7_regs, hfc1_rsp]; exact bv_stack56_sub40 _
              · rw [hs8_rsp]; exact bv_stack56_sub40 _
              · rw [hs9_rsp]; exact bv_stack56_sub40 _
              · rw [hs10_rsp]; exact bv_stack56_sub40 _
              · rw [hs11_rsp]; exact bv_stack56_sub40 _
            · exact hc2Stack x hxC2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxEnd
              rcases hxEnd with rfl | rfl
              · dsimp only [id]; rw [hfc2_rsp]; exact bv_stack56_sub40 _
              · rw [hs13_rsp_eq]; exact bv_stack56_rsp _
          steps := by simp [fnProject, hLenEq]
          effects := rfl }
    · rw [hReadsEq]
      by_cases hwin : inSlotWindow m a.preset a.state slotVal <;>
        simp [hwin, List.append_assoc]
    · dsimp only; exact hWritesEq

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hEnt ⟨⟨⟨p, hCP⟩, hBaseAdm, hbound⟩, hCPa⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _, _, _, _⟩ := eval_fn e m a hBaseAdm hbound hCPa hEnt
  refine ⟨⟨f, fnProject e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hcl', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨_, hBaseAdm1, hb1⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hBaseAdm2, hb2⟩, hCP2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, _, _, hR1, hW1, hC1, hL1⟩ := eval_fn e₁ m₁ a hBaseAdm1 hb1 hCP1 he1
  obtain ⟨f2', tr2, hrun2, hcl2, _, _, hR2, hW2, hC2, hL2⟩ := eval_fn e₂ m₂ a hBaseAdm2 hb2 hCP2 he2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  have hepoch_eq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    unfold u64At
    suffices ∀ w off, off + w ≤ 8 → readLE m₁ (a.epoch + off) w = readLE m₂ (a.epoch + off) w by
      simpa using this 8 0 (by omega)
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw; unfold readLE
      have hb : byteAt m₁ (a.epoch + off) = byteAt m₂ (a.epoch + off) := by
        have hwithin : Within a.epoch 8 (addr (a.epoch + off)) := by
          have hlt : a.epoch + off < 2 ^ 64 := by have := he1.2.2.2.1; unfold Fits at this; omega
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          omega
        have hmem := hmemPub (addr (a.epoch + off)) (Or.inr hwithin) (fun h => False.elim h)
        simp only [byteAt, hmem]
      rw [hb, show a.epoch + off + 1 = a.epoch + (off + 1) from by omega, ih (off + 1) (by omega)]
  have hslot_eq : u64At m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
      u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    unfold u64At
    suffices ∀ w off, off + w ≤ 8 →
        readLE m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) w =
        readLE m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) w by
      simpa using this 8 0 (by omega)
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw; unfold readLE
      have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤
          GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have hb : byteAt m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) =
          byteAt m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) := by
        have hwithin : Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset)
            (addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off)) := by
          have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off < 2 ^ 64 := by
            have := he1.2.1; unfold Fits at this; omega
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          omega
        have hmem := hmemPub _ (Or.inl hwithin) (fun h => False.elim h)
        simp only [byteAt, hmem]
      rw [hb, show a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off + 1 =
          a.state + GetBlockRootAtSlot.beaconStateSlotOffset + (off + 1) from by omega,
        ih (off + 1) (by omega)]
  have hpf : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rcases hpub with ⟨_, _, _, _, _, _, _, hargs⟩
  have hrdi : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi := hargs .rdi (by simp [sysvArgRegs])
  have hrsi : e₁.cpu.regs.get .rsi = e₂.cpu.regs.get .rsi := hargs .rsi (by simp [sysvArgRegs])
  have hrdx : e₁.cpu.regs.get .rdx = e₂.cpu.regs.get .rdx := hargs .rdx (by simp [sysvArgRegs])
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [fnProject, hR1, hR2, hepoch_eq, hrdi, hrsi, hpf]
    cases href : ComputeStartSlotAtEpoch.ref a.preset (u64At m₂ a.epoch) with
    | none => rfl
    | some slotVal => simp [inSlotWindow, hslot_eq]
  · simp only [fnProject, hW1, hW2, hepoch_eq, hrdx, hpf]
    cases href : ComputeStartSlotAtEpoch.ref a.preset (u64At m₂ a.epoch) with
    | none => rfl
    | some slotVal => simp [inSlotWindow, hslot_eq]
  · simp only [fnProject, hC1, hC2, hepoch_eq]
  · simp only [fnProject, hL1, hL2, stepBound, hepoch_eq, hslot_eq]

section Witness

private def wBase : Val := 0x0000000000010000#64
private def wC1Base : Val := 0x0000000000010100#64
private def wC2Base : Val := 0x0000000000010200#64
private def wDisp1 : Val := wC1Base - (wBase + 26#64)
private def wDisp2 : Val := wC2Base - (wBase + 50#64)
private def wCallerBytes : ByteArray := linkedBytes wDisp1 wDisp2
private def wC1Bytes : ByteArray := c1Bytes .minimal
private def wC2Bytes : ByteArray := c2Bytes .minimal
private def wArgs : Args := ⟨.minimal, 0x0000000000100000, 0x0000000000200000, 0x0000000000300000⟩
private def wRsp : Val := 0x00000000004000f8#64
private def wRet : Val := 0x0000000000020000#64

private def wMem : Mem :=
  { bytes :=
      ((List.range wCallerBytes.size).map fun i => (wBase + BitVec.ofNat 64 i, wCallerBytes[i]!.toBitVec)) ++
      ((List.range wC1Bytes.size).map fun i => (wC1Base + BitVec.ofNat 64 i, wC1Bytes[i]!.toBitVec)) ++
      ((List.range wC2Bytes.size).map fun i => (wC2Base + BitVec.ofNat 64 i, wC2Bytes[i]!.toBitVec)) ++
      ((List.range 8).map fun i => (wRsp + BitVec.ofNat 64 i, ((wRet >>> (8 * i)).setWidth 8))) }

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.state, rsi := addr wArgs.epoch, rdx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp1 wDisp2 wBase wC1Base wC2Base .minimal
    loaded := fun mem =>
      bytesLoaded wCallerBytes wBase mem ∧
      bytesLoaded wC1Bytes wC1Base mem ∧
      bytesLoaded wC2Bytes wC2Base mem
    valid := True
    calleeName := fun p =>
      if p = wC1Base then "lantern_compute_start_slot_at_epoch"
      else if p = wC2Base then "lantern_get_block_root_at_slot"
      else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 32 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56
        executable := fun p =>
          (p - wBase).toNat < bytes0.size ∨
          (p - wC1Base).toNat < wC1Bytes.size ∨
          (p - wC2Base).toNat < wC2Bytes.size }
    bound := 56
    entryOffset := 0 }

private theorem wLoaded :
    bytesLoaded wCallerBytes wBase wMem ∧
    bytesLoaded wC1Bytes wC1Base wMem ∧
    bytesLoaded wC2Bytes wC2Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin wCallerBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCallerBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wCallerBytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC1Bytes.size, canonical (wC1Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC1Bytes.size,
        wMem.read (wC1Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wC1Bytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC2Bytes.size, canonical (wC2Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC2Bytes.size,
        wMem.read (wC2Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wC2Bytes[j.val]).toNat := by decide
    exact hDec k

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, rfl, rfl, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro q hq
    refine ⟨trivial, Or.inr (Or.inl hq), ?_⟩
    change ¬(Within wArgs.out 32 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
    have hq' : (q - 0x10100#64).toNat < 28 := hq
    unfold Within wArgs wRsp; dsimp only
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq
    refine ⟨trivial, Or.inr (Or.inr hq), ?_⟩
    change ¬(Within wArgs.out 32 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
    have hq' : (q - 0x10200#64).toNat < 67 := hq
    unfold Within wArgs wRsp; dsimp only
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hcode
    unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode
    change ¬(q - 0x10100#64).toNat < 28; bv_omega
  · intro q hcode
    unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode
    change ¬(q - 0x10200#64).toNat < 67; bv_omega
  · intro q hq1
    have hq1' : (q - 0x10100#64).toNat < 28 := hq1
    change ¬(q - 0x10200#64).toNat < 67; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · show entry wM wArgs
    unfold entry Fits Apart GetBlockRootAtSlot.beaconStateMinBytes wArgs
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
          dsimp only [argsList, wArgs] at hx
          rcases hx with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
          · decide
          · decide
          · decide
          · cases h
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | _ + 3 => change _ < 3 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (by
          have hs' : (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56 := by
            simpa [stack, stackLow, wEnv, wCpu, Regs.get] using hs
          exact hs')⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      have hstk' : (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56 := by
        simpa [stack, stackLow, wEnv, wCpu, Regs.get] using hstk
      unfold wRsp at hstk'
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · intro hr; rcases hr with hrS | hrE
        · change Within wArgs.state (GetBlockRootAtSlot.beaconStateMinBytes wArgs.preset) p at hrS
          unfold Within wArgs GetBlockRootAtSlot.beaconStateMinBytes at hrS; dsimp only at hrS; bv_omega
        · change Within wArgs.epoch 8 p at hrE
          unfold Within wArgs at hrE; dsimp only at hrE; bv_omega
      · change ¬Within wArgs.out 32 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_block_root

namespace Lantern.X86_64.lantern_get_block_root

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetBlockRoot.Args :=
  Lantern.Proofs.X86_64.lantern_get_block_root.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetBlockRoot.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_block_root.stepBound

abbrev equal :
    Lantern.Reference.GetBlockRoot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_block_root.equal

abbrev publicTrace :
    Lantern.Reference.GetBlockRoot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_block_root.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetBlockRoot.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_block_root.nonVacuity

end Lantern.X86_64.lantern_get_block_root
