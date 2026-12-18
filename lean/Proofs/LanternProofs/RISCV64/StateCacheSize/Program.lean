import LanternProofs.RISCV64.SrLayout
import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Program
import LanternProofs.StateCacheSize
import LanternModels.RISCV64.lantern_state_cache_sizeImage

noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)

abbrev release : instruction := .Make_instruction_C (.C_ADDI16SP 2)

abbrev cpuStep := lantern_zero_deltas.cpuStep

def instCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, _, .Regidx 1#5)) => true
  | _ => false

abbrev instRet := isRetIns

def stepDepth (nested : Bool) (i : instruction) : Bool :=
  if nested then !instRet i else instCall i

def stepCPU (nested : Bool) (s : CPU) (i : instruction) : CPU :=
  if nested then SrLayout.cpuStep s i else cpuStep s i

def stepEvent (nested : Bool) (s : CPU) (i : instruction) : Event :=
  if nested then ⟨s.pc, s.reg 2#5, lantern_store_size.accesses s i, none⟩
  else ⟨s.pc, s.reg 2#5, accesses s i, if instCall i then some (cpuStep s i).pc else none⟩

/-- A two-frame run records each nested JALR and returns to the caller
before restoring the caller's saved return address. -/
inductive Walk (canRead : Lantern.Models.RISCV64.Addr → Nat → Bool) :
    Bool → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      instRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = stepCPU false s i →
      StateAgrees canRead m' s' →
      Walk canRead false m s m' s' [stepEvent false s i]
  | step {m m₁ m' : SailMachine} {s s₁ s' : CPU} {i : instruction} {nested : Bool} {evs : List Event} :
      (nested = true ∨ instRet i = false) →
      stepScalar.run m = .ok (some i) m₁ →
      s₁ = stepCPU nested s i →
      StateAgrees canRead m₁ s₁ →
      Walk canRead (stepDepth nested i) m₁ s₁ m' s' evs →
      Walk canRead nested m s m' s' (stepEvent nested s i :: evs)

theorem Walk.unique {canRead : Lantern.Models.RISCV64.Addr → Nat → Bool} {nested : Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : Walk canRead nested m s m₁' s₁' evs₁)
    (w₂ : Walk canRead nested m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hret hstep hs _ =>
    cases w₂ with
    | last _ hstep' hs' _ =>
      rw [hstep] at hstep'
      cases hstep'
      exact ⟨rfl, hs.trans hs'.symm, rfl⟩
    | step hn hstep' _ _ _ =>
      rw [hstep] at hstep'
      cases hstep'
      simp [hret] at hn
  | step hn hstep hs _ _ ih =>
    cases w₂ with
    | last hr hstep' _ _ =>
      rw [hstep] at hstep'
      cases hstep'
      simp [hr] at hn
    | step _ hstep' hs' _ hw' =>
      rw [hstep] at hstep'
      cases hstep'
      have hcpu := hs.trans hs'.symm
      subst hcpu
      obtain ⟨h₁,h₂,h₃⟩ := ih hw'
      exact ⟨h₁,h₂,congrArg (List.cons _) h₃⟩

theorem leafWalk {canRead : Lantern.Models.RISCV64.Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU} {observed : List Event}
    (h : SrLayout.SailWalk canRead m s m' s' observed)
    {m'' : SailMachine} {s'' : CPU} {rest : List Event}
    (after : Walk canRead false m' s' m'' s'' rest) :
    Walk canRead true m s m'' s'' (List.append observed rest) := by
  induction h with
  | last hr hs he ha =>
    apply Walk.step (Or.inl rfl) hs he ha
    simpa only [stepDepth, hr, ite_true, Bool.not_true, List.append] using after
  | step hn hs he ha _ ih =>
    apply Walk.step (Or.inl rfl) hs he ha
    simpa only [stepDepth, hn, ite_true, Bool.not_false] using ih after

abbrev rawImage := lantern_state_cache_size.bytes0
theorem bodySize : rawImage.size = 30 := by decide

theorem relocationTargets : lantern_state_cache_size.relocations0 = [
  ⟨0x6, "state_cache_trees", "R_RISCV_PCREL_HI20"⟩,
  ⟨0xa, ".local+0x6", "R_RISCV_PCREL_LO12_I"⟩,
  ⟨0x10, "lantern_sr_layout", "R_RISCV_CALL_PLT"⟩] := by decide

structure Reloc where
  hi : BitVec 20
  lo : BitVec 12

def reloc (base : Addr) (a : Args) : Reloc :=
  let delta := addr a.table - (base + 6)
  ⟨(delta+2048).extractLsb' 12 20,delta.truncate 12⟩

abbrev upper (hi : BitVec 20) := hi ++ 0x597#12
abbrev lower (lo : BitVec 12) := lo ++ 0x58593#20

def linkedByte (d : Reloc) (i : Nat) : BitVec 8 :=
  if 6 ≤ i ∧ i < 10 then (upper d.hi).extractLsb' (8*(i-6)) 8 else
  if 10 ≤ i ∧ i < 14 then (lower d.lo).extractLsb' (8*(i-10)) 8 else
  if i = 23 then 0xef else
  if h : i < rawImage.size then rawImage[i].toBitVec else 0

abbrev half (d : Reloc) (offset : Nat) := halfAt (linkedByte d) offset
abbrev word (d : Reloc) (offset : Nat) := wordAt (linkedByte d) offset

abbrev Dec16 (d : Reloc) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half d o)).run m = .ok i m

abbrev Dec32 (d : Reloc) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word d o)).run m = .ok i m

def BytesLoaded (d : Reloc) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 30, m (b + addr j) = linkedByte d j

/-- The last compressed return starts on a 4-byte boundary. Sail fetches
the whole aligned word, including two unconstrained padding bytes. -/
structure Placed (d : Reloc) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 32
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded d b m
  mapped : ∀ q, Within b.toNat 32 q → canRead q 1 = true

def target (e : Env) := e.base - 256
def innerCode (e : Env) := Within (target e).toNat 244

structure Image (e : Env) (a : Args) : Prop where
  reach : let d := reloc e.base a
          e.base + 6 + (d.hi.append (0#12)).signExtend 64 + d.lo.signExtend 64 = addr a.table
  name : e.calleeName (target e) = "lantern_sr_layout"
  inner : SrLayout.Placed e.canRead (target e) e.cpu.mem
  size : e.textBytes = 30
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed (reloc e.base a) e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 30 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = Walk e.canRead false

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 32 (Readable a) (Writable a) e m ∧
    (∀ q, innerCode e q → ¬stack e q ∧ ¬Writable a q) ∧
    RAMWindow (addr a.validators) 8 ∧
    RAMWindow (addr a.table) (SrLayout.header a.plan.rows) ∧ RAMWindow (addr a.size) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

variable {d : Reloc}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 2 ≤ 30) :
    readValue m (base + addr off) 2 = half d off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 4 ≤ 30) :
    readValue m (base + addr off) 4 = word d off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off : Nat} (ho : off < 32) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off n : Nat} (hn : off + n ≤ 32) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed d canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 30)
    (hpc : s.pc = base + addr off)
    (i : instruction) (narrow : isRVC (half d off) = true) (decode : Dec16 d m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  exact stepScalar_rvc m m' s agree b hpc2 win2 (fun _ => win4)
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) narrow i decode retire

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed d canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 30)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half d off) = false) (decode : Dec32 d m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire


end Lantern.Proofs.RISCV64.StateCacheSize
