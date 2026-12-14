import LanternReference.SaturatingSub
import LanternReference.DecreaseBalance
import LanternModels.X86_64.lantern_saturating_subImage
import LanternModels.X86_64.lantern_decrease_balanceImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_saturating_sub.Equal
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_decrease_balance` (`fork` object, 28 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`),
composing `Lantern.X86_64.lantern_saturating_sub.equal` across the tail jump at `+0x17`.
-/
namespace Lantern.X86_64.lantern_decrease_balance

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_decrease_balance
open Lantern.Reference
open Lantern.Reference.DecreaseBalance
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.DecreaseBalance.spec
abbrev argsList := Lantern.Reference.DecreaseBalance.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = 28 := by
  cases p <;> decide

def linkedBytes (p : Preset) (disp : Val) : ByteArray :=
  let bs := presetBytes p
  ByteArray.mk (Array.ofFn fun i : Fin 28 =>
    if i.val = 24 then UInt8.ofNat disp.toNat
    else if i.val = 25 then UInt8.ofNat (disp.toNat >>> 8)
    else if i.val = 26 then UInt8.ofNat (disp.toNat >>> 16)
    else if i.val = 27 then UInt8.ofNat (disp.toNat >>> 24)
    else bs[i.val]!)

private theorem linkedBytes_size (p : Preset) (disp : Val) :
    (linkedBytes p disp).size = 28 := by
  unfold linkedBytes; simp only [ByteArray.size, Array.size_ofFn]

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset p) }), 7⟩
private def i2 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i3 : Instr :=
  ⟨.lea .q .rdi { base := some .r8, index := some .rcx, scale := .s8 }, 4⟩
private def i4 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩
private def i5 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rdi), 3⟩
private def i6 (disp : Val) : Instr := ⟨.jmp (.rel disp), 5⟩

def instrAt (p : Preset) (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 3  => some (i1 p)
  | 10 => some i2
  | 13 => some i3
  | 17 => some i4
  | 20 => some i5
  | 23 => some (i6 disp)
  | _  => none

private theorem instrAt_lt {p : Preset} {disp : Val} {n : Nat} {i : Instr}
    (h : instrAt p disp n = some i) : n < 28 := by
  by_cases hlt : n < 28
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private abbrev calleeBytes := Lantern.Models.X86_64.lantern_saturating_sub.bytes0

private theorem calleeBytes_size : calleeBytes.size = 16 := rfl

def combinedFetch (p : Preset) (disp callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp) (instrAt p disp) callerBase s with
  | some i => some i
  | none => Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 28#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    canonical calleeBase = true ∧
    calleeBase.toNat + calleeBytes.size ≤ 2 ^ 64 ∧
    canonical (calleeBase + 10) = true ∧
    (∀ q, (q - calleeBase).toNat < calleeBytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < calleeBytes.size)) ∧
    e.fetch = combinedFetch p disp e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes p disp) e.base mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase mem)

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasCalleePreset e v.preset

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j)).filter
    (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
    (pubFilter e)

private theorem callee_fetch_off_lt {base : Val} {s : Cpu} {i : Instr}
    (hf : Lantern.X86_64.lantern_saturating_sub.fetchMem base s = some i) :
    (s.rip - base).toNat < calleeBytes.size := by
  unfold Lantern.X86_64.lantern_saturating_sub.fetchMem at hf
  split at hf
  · assumption
  · cases hf

private theorem fetchAt_callee_lift
    (p : Preset) (disp base calleeBase : Val)
    (hdisj : ∀ q, (q - base).toNat < 28 →
      ¬((q - calleeBase).toNat < calleeBytes.size))
    (s : Cpu) (i : Instr)
    (hf : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s = some i) :
    combinedFetch p disp base calleeBase s = some i := by
  have hmemC := callee_fetch_off_lt hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes p disp).size) := by
    rw [linkedBytes_size]
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes p disp) (instrAt p disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp (s.rip - base).toNat with
    | none => rfl
    | some ins =>
      have hlt := instrAt_lt hi
      rw [← linkedBytes_size p disp] at hlt
      exact absurd hlt hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hnr, hnc]

private theorem step_lea_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : Live s) (hlock : ea.lock = false) :
    X86.step ⟨.lea .q r ea, len⟩ s =
      { s with
        regs := s.regs.set r (ea.offset s (s.rip + BitVec.ofNat 64 len)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_lea .q r ea (s := s) (len := len) hlive hlock
  simpa [Value.writeView_q, Cpu.setRip, Cpu.setReg] using h

private theorem step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : Live s) :
    X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r'),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) hlive
  simpa [Value.writeView_q, getReg_q] using h

private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]

private theorem balancesOffset_fits (p : Preset) :
    balancesOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem c_fetch_at_offset (base : Val) (s : Cpu) (i : Nat)
    (hl : Lantern.X86_64.lantern_saturating_sub.bytesLoaded base s.mem)
    (hr : s.rip = base + BitVec.ofNat 64 i) (hi : i + 2 < calleeBytes.size) :
    Lantern.X86_64.lantern_saturating_sub.fetchMem base s =
      Lantern.X86_64.lantern_saturating_sub.decodeBytes
        (calleeBytes[i]!).toBitVec (calleeBytes[i + 1]!).toBitVec (calleeBytes[i + 2]!).toBitVec := by
  have hsz : calleeBytes.size = 16 := calleeBytes_size
  rw [hsz] at hi
  have hdiff : s.rip - base = BitVec.ofNat 64 i := by rw [hr, BitVec.add_comm, BitVec.add_sub_cancel]
  have hlt : (s.rip - base).toNat < calleeBytes.size := by
    rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]; omega
  have ha1 : s.rip + 1 = base + BitVec.ofNat 64 (i + 1) := by rw [hr]; bv_omega
  have ha2 : s.rip + 2 = base + BitVec.ofNat 64 (i + 2) := by rw [hr]; bv_omega
  have hr0 : s.mem.read s.rip = calleeBytes[i]!.toBitVec := by
    rw [hr, show calleeBytes[i]! = calleeBytes[i]'(by rw [hsz]; omega) from
      getElem!_pos calleeBytes i (by rw [hsz]; omega)]
    exact hl ⟨i, hsz ▸ (by omega)⟩
  have hr1 : s.mem.read (s.rip + 1) = calleeBytes[i + 1]!.toBitVec := by
    rw [ha1, show calleeBytes[i + 1]! = calleeBytes[i + 1]'(by rw [hsz]; omega) from
      getElem!_pos calleeBytes (i + 1) (by rw [hsz]; omega)]
    exact hl ⟨i + 1, hsz ▸ (by omega)⟩
  have hr2 : s.mem.read (s.rip + 2) = calleeBytes[i + 2]!.toBitVec := by
    rw [ha2, show calleeBytes[i + 2]! = calleeBytes[i + 2]'(by rw [hsz]; omega) from
      getElem!_pos calleeBytes (i + 2) (by rw [hsz]; omega)]
    exact hl ⟨i + 2, hsz ▸ (by omega)⟩
  unfold Lantern.X86_64.lantern_saturating_sub.fetchMem
  simp only [hlt, ↓reduceIte, hr0, hr1, hr2]

private theorem c_fetch_at_ret (base : Val) (s : Cpu)
    (hl : Lantern.X86_64.lantern_saturating_sub.bytesLoaded base s.mem)
    (hr : s.rip = base + BitVec.ofNat 64 15) :
    Lantern.X86_64.lantern_saturating_sub.fetchMem base s = some ⟨.ret, 1⟩ := by
  have hdiff : s.rip - base = BitVec.ofNat 64 15 := by rw [hr, BitVec.add_comm, BitVec.add_sub_cancel]
  have hlt : (s.rip - base).toNat < calleeBytes.size := by rw [hdiff]; decide
  have hr0 : s.mem.read s.rip = (calleeBytes[15]!).toBitVec := by
    rw [hr]; exact hl ⟨15, by decide⟩
  unfold Lantern.X86_64.lantern_saturating_sub.fetchMem
  simp only [hlt, ↓reduceIte, hr0]
  have hb : (calleeBytes[15]!).toBitVec = 0xc3#8 := by decide
  rw [hb]
  rfl

private abbrev ci0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private abbrev ci1 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private abbrev ci2 : Instr := ⟨.jcc .ae 2, 2⟩
private abbrev ci3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev ci4 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev ci5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev ci6 : Instr := ⟨.ret, 1⟩

private theorem step_sub_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .sub .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (Flags.subResult .q (s.regs.get r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))),
        flags := Flags.sub .q (s.regs.get r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live hlive, hl, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.readMem, wellFormed2, Operand.isMem, Value.writeView_q, getReg_q]

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : Live s) :
    X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s =
      { s with
        regs := s.regs.set r 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_xor_reg_reg (s := s) (len := len) .d r r hlive
  have htrunc : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  have hwv : Value.writeView .d (s.regs.get r) 0 = 0 := by
    simp [Value.writeView, Value.trunc, BitVec.zero_and]
  rw [htrunc, hwv] at h
  exact h

private theorem readSize_q_writeSize_q_outside (mem : Mem) (a : Nat) (v p : Val) (hfit : Fits a 8)
    (hnot : ∀ j < 8, ¬Within a 8 (p + BitVec.ofNat 64 j)) :
    (mem.writeSize .q (addr a) v).readSize .q p = mem.readSize .q p := by
  have hr : (mem.writeSize .q (addr a) v).readN p 8 = mem.readN p 8 := by
    suffices ∀ n (q : Val), (∀ j < n, ¬Within a 8 (q + BitVec.ofNat 64 j)) →
        (mem.writeSize .q (addr a) v).readN q n = mem.readN q n from this 8 p hnot
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro q hq
      have hq0 : ¬Within a 8 q := by simpa using hq 0 (by omega)
      have h0 := writeSize_q_unchanged mem a v hfit q hq0
      have ihn := ih (q + 1) fun j hj => by
        have hq1 := hq (j + 1) (by omega)
        have ha : q + 1 + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (j + 1) := by bv_omega
        rw [ha]; exact hq1
      simp only [Mem.readN, h0, ihn]
  exact hr

private theorem mem_write_preserves_callee_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8)
    (hl : Lantern.X86_64.lantern_saturating_sub.bytesLoaded base mem)
    (hdisj : ∀ q : Val, (q - base).toNat < calleeBytes.size → ¬Within a 8 q) :
    Lantern.X86_64.lantern_saturating_sub.bytesLoaded base (mem.writeSize .q (addr a) v) := by
  intro ⟨i, hi⟩
  have hsz : calleeBytes.size = 16 := calleeBytes_size
  have hi16 : i < 16 := by simpa [calleeBytes, hsz] using hi
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 i) := by
    apply hdisj
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    exact hi16
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact hl ⟨i, hi⟩

private theorem eval_callee_obs (e : Env) (calleeBase : Val) (s0 : Cpu)
    (aAddr bAddr : Nat)
    (hva_fit : Fits aAddr 8)
    (hlive0 : Live s0)
    (hrip0 : s0.rip = calleeBase)
    (hload0 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase s0.mem)
    (hrdi0 : s0.regs.get .rdi = addr aAddr)
    (hrsi0 : s0.regs.get .rsi = addr bAddr)
    (hrdx0 : s0.regs.get .rdx = addr aAddr)
    (hrsp0 : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcan10 : canonical (calleeBase + 10) = true)
    (hcanRet : canonical (s0.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hbound8 : e.bound = 8)
    (hstackApart : ∀ p, stack e p → ¬Within aAddr 8 p)
    (hdataApart : ∀ q : Val, (q - calleeBase).toNat < calleeBytes.size → ¬Within aAddr 8 q) :
    ∃ fc trC,
      Run (Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase) s0 trC fc ∧
      closes 0 trC = true ∧
      trC.length ≤ 7 ∧
      let obs := observe s0 (trC.map Prod.snd)
      dataBytes e false obs =
        (((List.range 8).map fun j => addr aAddr + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr bAddr + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      dataBytes e true obs =
        ((List.range 8).map fun j => addr aAddr + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e obs = [] ∧
      stackUse e obs = 8 ∧
      trC.length =
        (if (s0.mem.readSize .q (addr bAddr)).toNat ≤ (s0.mem.readSize .q (addr aAddr)).toNat
         then 6 else 7) := by
  have hf0 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s0 = some ci0 := by
    rw [c_fetch_at_offset calleeBase s0 0 hload0 (by simpa using hrip0) (by decide)]
    decide
  let s1 := X86.step ci0 s0
  have hs1_eq : s1 = { s0 with
      regs := s0.regs.set .rax (s0.mem.readSize .q (addr aAddr)),
      rip := calleeBase + 3 } := by
    have h := step_mov_reg_mem (s := s0) (len := 3) .q .rax { base := some .rdi } hlive0 rfl
    change X86.step ci0 s0 = _ at h
    dsimp [s1]; rw [h]
    simp [Value.writeView_q, Ea.addr, Ea.offset, hrdi0, hrip0]
  have hlive1 : Live s1 := by rw [hs1_eq]; exact hlive0
  have hrip1 : s1.rip = calleeBase + 3 := by rw [hs1_eq]
  have hmem1 : s1.mem = s0.mem := by rw [hs1_eq]
  have hrsi1 : s1.regs.get .rsi = addr bAddr := by
    rw [hs1_eq]; dsimp; rw [regs_set_ne _ .rax .rsi (by decide), hrsi0]
  have hrdx1 : s1.regs.get .rdx = addr aAddr := by
    rw [hs1_eq]; dsimp; rw [regs_set_ne _ .rax .rdx (by decide), hrdx0]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_eq]; dsimp; rw [regs_set_ne _ .rax .rsp (by decide), hrsp0]
  have hrax1 : s1.regs.get .rax = s0.mem.readSize .q (addr aAddr) := by
    rw [hs1_eq]; dsimp; rw [regs_set_same]
  have hf1 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s1 = some ci1 := by
    rw [c_fetch_at_offset calleeBase s1 3 (hmem1 ▸ hload0) hrip1 (by decide)]
    decide
  let s2 := X86.step ci1 s1
  have hs2_eq : s2 = { s1 with
      regs := s1.regs.set .rax (Flags.subResult .q (s1.regs.get .rax) (s1.mem.readSize .q (addr bAddr))),
      flags := Flags.sub .q (s1.regs.get .rax) (s1.mem.readSize .q (addr bAddr)) s1.flags,
      rip := calleeBase + 6 } := by
    have h := step_sub_reg_mem_q .rax { base := some .rsi } 3 s1 hlive1 rfl
    change X86.step ci1 s1 = _ at h
    dsimp [s2]; rw [h]
    simp [Ea.addr, Ea.offset, hrsi1, hrip1, BitVec.add_assoc]
  have hlive2 : Live s2 := by rw [hs2_eq]; exact hlive1
  have hrip2 : s2.rip = calleeBase + 6 := by rw [hs2_eq]
  have hmem2 : s2.mem = s0.mem := by rw [hs2_eq]; exact hmem1
  have hrdx2 : s2.regs.get .rdx = addr aAddr := by
    rw [hs2_eq]; dsimp; rw [regs_set_ne _ .rax .rdx (by decide), hrdx1]
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_eq]; dsimp; rw [regs_set_ne _ .rax .rsp (by decide), hrsp1]
  have hcf2 : s2.flags.cf = decide ((s0.mem.readSize .q (addr aAddr)).toNat < (s0.mem.readSize .q (addr bAddr)).toNat) := by
    rw [hs2_eq]; dsimp; simp [Flags.sub, Flags.subCF, Value.uval, hrax1, hmem1]
  have hf2 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s2 = some ci2 := by
    rw [c_fetch_at_offset calleeBase s2 6 (hmem2 ▸ hload0) hrip2 (by decide)]
    decide
  let s3 := X86.step ci2 s2
  have hcf_cond : (!s2.flags.cf = true) ↔
      (s0.mem.readSize .q (addr bAddr)).toNat ≤ (s0.mem.readSize .q (addr aAddr)).toNat := by
    rw [hcf2]
    cases h : decide ((s0.mem.readSize .q (addr aAddr)).toNat < (s0.mem.readSize .q (addr bAddr)).toNat) <;>
      simp_all [Nat.not_lt]
  have hs3_canon : (!s2.flags.cf) = true → canonical (s2.rip + 4) = true := by
    intro _
    rw [hrip2, show calleeBase + 6 + 4 = calleeBase + 10 by ac_rfl]
    exact hcan10
  have hs3_eq : s3 = { s2 with rip := if !s2.flags.cf then calleeBase + 10 else calleeBase + 8 } := by
    dsimp [s3, ci2]
    have hnr : s2.rip + BitVec.ofNat 64 2 + 2#64 = s2.rip + 4 := by ac_rfl
    have hc' : Cc.ae.eval s2.flags = true → canonical (s2.rip + BitVec.ofNat 64 2 + 2#64) = true := by
      intro hce; rw [hnr]; exact hs3_canon (by simpa [Cc.eval] using hce)
    have h64 : calleeBase + 6#64 + 4#64 = calleeBase + 10#64 := by bv_omega
    have h62 : calleeBase + 6#64 + 2#64 = calleeBase + 8#64 := by bv_omega
    rw [step_jcc (s := s2) (len := 2) .ae 2#64 hlive2 hc', hnr, hrip2]
    simp [Cc.eval, h64, h62]
  have hlive3 : Live s3 := by rw [hs3_eq]; exact hlive2
  have hmem3 : s3.mem = s0.mem := by rw [hs3_eq]; exact hmem2
  have hrdx3 : s3.regs.get .rdx = addr aAddr := by rw [hs3_eq]; exact hrdx2
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_eq]; exact hrsp2
  have ha_ci0 : accessOf ci0 s0 = [⟨false, addr aAddr, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.offset, hrdi0]
  have ha_ci1 : accessOf ci1 s1 = [⟨false, addr bAddr, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.offset, hrsi1]
  have ha_ci2 : accessOf ci2 s2 = [] := rfl
  have ha_ci3 : accessOf ci3 s3 = [] := rfl
  by_cases hle : (s0.mem.readSize .q (addr bAddr)).toNat ≤ (s0.mem.readSize .q (addr aAddr)).toNat
  · have hflagT : !s2.flags.cf = true := hcf_cond.mpr hle
    have hcfF : s2.flags.cf = false := by
      cases hc : s2.flags.cf
      · rfl
      · rw [hc] at hflagT; exact Bool.noConfusion hflagT
    have hrip3 : s3.rip = calleeBase + 10 := by rw [hs3_eq]; simp [hcfF]
    have hf3 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s3 = some ci4 := by
      rw [c_fetch_at_offset calleeBase s3 10 (hmem3 ▸ hload0) hrip3 (by decide)]
      decide
    let s4 := X86.step ci4 s3
    have hs4_eq : s4 = { s3 with
        mem := s3.mem.writeSize .q (addr aAddr) (s3.regs.get .rax),
        rip := calleeBase + 13 } := by
      have h := step_mov_mem_reg (s := s3) (len := 3) .q { base := some .rdx } .rax hlive3 rfl
      change X86.step ci4 s3 = _ at h
      dsimp [s4]; rw [h]
      simp [getReg_q, Ea.addr, Ea.offset, hrdx3, hrip3, BitVec.add_assoc]
    have hlive4 : Live s4 := by rw [hs4_eq]; exact hlive3
    have hrip4 : s4.rip = calleeBase + 13 := by rw [hs4_eq]
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_eq]; exact hrsp3
    have hload4 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase s4.mem := by
      rw [hs4_eq, hmem3]
      exact mem_write_preserves_callee_loaded calleeBase s0.mem aAddr _ hva_fit hload0 hdataApart
    have hf4 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s4 = some ci5 := by
      rw [c_fetch_at_offset calleeBase s4 13 hload4 hrip4 (by decide)]
      decide
    let s5 := X86.step ci5 s4
    have hs5_eq : s5 = { s4 with
        regs := s4.regs.set .rax 0,
        flags := Flags.logic .d 0 (s4.oracle.bits s4.oracle.cursor) s4.flags,
        oracle := { s4.oracle with cursor := s4.oracle.cursor + 1 },
        rip := calleeBase + 15 } := by
      dsimp [s5, ci5]
      rw [step_xor_d_self s4 .rax 2 hlive4, hrip4, BitVec.add_assoc]
      rfl
    have hlive5 : Live s5 := by rw [hs5_eq]; exact hlive4
    have hrip5 : s5.rip = calleeBase + 15 := by rw [hs5_eq]
    have hmem5 : s5.mem = s4.mem := by rw [hs5_eq]
    have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5_eq]; dsimp; rw [regs_set_ne _ .rax .rsp (by decide), hrsp4]
    have hcan5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hrsp5, hmem5, hs4_eq, hmem3]
      rw [readSize_q_writeSize_q_outside s0.mem aAddr _ (e.cpu.regs.get .rsp) hva_fit
        (fun j hj => hstackApart _ (by
          unfold stack stackLow
          rw [hbound8]
          have hsp_eq : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
          rw [hsp_eq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]; exact hj))]
      exact hcanRet
    have hf5 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s5 = some ci6 :=
      c_fetch_at_ret calleeBase s5 (hmem5 ▸ hload4) hrip5
    let s6 := X86.step ci6 s5
    let tr : List (Val × Instr) :=
      [(s0.rip, ci0), (s1.rip, ci1), (s2.rip, ci2), (s3.rip, ci4), (s4.rip, ci5), (s5.rip, ci6)]
    have hrun : Run (Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase) s0 tr s6 :=
      .step hlive0 hf0 (.step hlive1 hf1 (.step hlive2 hf2
        (.step hlive3 hf3 (.step hlive4 hf4 (.step hlive5 hf5 (.nil s6))))))
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isCall, isReturn]
    have hobs : observe s0 (tr.map Prod.snd) =
        [(s0, ci0), (s1, ci1), (s2, ci2), (s3, ci4), (s4, ci5)] ++ [(s5, ci6)] := rfl
    have ha_ci4 : accessOf ci4 s3 = [⟨true, addr aAddr, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.offset, hrdx3]
    have ha_ci5 : accessOf ci5 s4 = [] := rfl
    have hretFilt := ret_accesses_filtered e s5 ci6 rfl
      (by rw [hbound8]; omega) (by rw [hbound8]; omega) hrsp5
    have hret0 : dataBytes e false [(s5, ci6)] = [] := by simpa [dataBytes, accessList] using hretFilt.1
    have hret1 : dataBytes e true [(s5, ci6)] = [] := by simpa [dataBytes, accessList] using hretFilt.2
    refine ⟨s6, tr, hrun, hcl, by simp [tr], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hobs, dataBytes_append, hret0, List.append_nil]
      simp [dataBytes, accessList, ha_ci0, ha_ci1, ha_ci2, ha_ci4, ha_ci5,
        DataAccess.addresses, List.filter_append]; rfl
    · rw [hobs, dataBytes_append, hret1, List.append_nil]
      simp [dataBytes, accessList, ha_ci0, ha_ci1, ha_ci2, ha_ci4, ha_ci5,
        DataAccess.addresses]; rfl
    · rw [hobs]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl <;> rfl
    · rw [hobs]
      apply stackUse_eq_of_const e _ 8 _ (by simp)
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl
      · rw [hrsp0]; bv_omega
      · rw [hrsp1]; bv_omega
      · rw [hrsp2]; bv_omega
      · rw [hrsp3]; bv_omega
      · rw [hrsp4]; bv_omega
      · rw [hrsp5]; bv_omega
    · simp [tr, hle]
  · have hcfT : s2.flags.cf = true := by
      cases hc : s2.flags.cf
      · exfalso; apply hle; exact hcf_cond.mp (by simp [hc])
      · rfl
    have hrip3 : s3.rip = calleeBase + 8 := by rw [hs3_eq]; simp [hcfT]
    have hf3 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s3 = some ci3 := by
      rw [c_fetch_at_offset calleeBase s3 8 (hmem3 ▸ hload0) hrip3 (by decide)]
      decide
    let s4 := X86.step ci3 s3
    have hs4_eq : s4 = { s3 with
        regs := s3.regs.set .rax 0,
        flags := Flags.logic .d 0 (s3.oracle.bits s3.oracle.cursor) s3.flags,
        oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 },
        rip := calleeBase + 10 } := by
      dsimp [s4, ci3]
      rw [step_xor_d_self s3 .rax 2 hlive3, hrip3, BitVec.add_assoc]
      rfl
    have hlive4 : Live s4 := by rw [hs4_eq]; exact hlive3
    have hrip4 : s4.rip = calleeBase + 10 := by rw [hs4_eq]
    have hmem4 : s4.mem = s0.mem := by rw [hs4_eq]; exact hmem3
    have hrdx4 : s4.regs.get .rdx = addr aAddr := by
      rw [hs4_eq]; dsimp; rw [regs_set_ne _ .rax .rdx (by decide), hrdx3]
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_eq]; dsimp; rw [regs_set_ne _ .rax .rsp (by decide), hrsp3]
    have hf4 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s4 = some ci4 := by
      rw [c_fetch_at_offset calleeBase s4 10 (hmem4 ▸ hload0) hrip4 (by decide)]
      decide
    let s5 := X86.step ci4 s4
    have hs5_eq : s5 = { s4 with
        mem := s4.mem.writeSize .q (addr aAddr) (s4.regs.get .rax),
        rip := calleeBase + 13 } := by
      have h := step_mov_mem_reg (s := s4) (len := 3) .q { base := some .rdx } .rax hlive4 rfl
      change X86.step ci4 s4 = _ at h
      dsimp [s5]; rw [h]
      simp [getReg_q, Ea.addr, Ea.offset, hrdx4, hrip4, BitVec.add_assoc]
    have hlive5 : Live s5 := by rw [hs5_eq]; exact hlive4
    have hrip5 : s5.rip = calleeBase + 13 := by rw [hs5_eq]
    have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_eq]; exact hrsp4
    have hload5 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase s5.mem := by
      rw [hs5_eq, hmem4]
      exact mem_write_preserves_callee_loaded calleeBase s0.mem aAddr _ hva_fit hload0 hdataApart
    have hf5 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s5 = some ci5 := by
      rw [c_fetch_at_offset calleeBase s5 13 hload5 hrip5 (by decide)]
      decide
    let s6 := X86.step ci5 s5
    have hs6_eq : s6 = { s5 with
        regs := s5.regs.set .rax 0,
        flags := Flags.logic .d 0 (s5.oracle.bits s5.oracle.cursor) s5.flags,
        oracle := { s5.oracle with cursor := s5.oracle.cursor + 1 },
        rip := calleeBase + 15 } := by
      dsimp [s6, ci5]
      rw [step_xor_d_self s5 .rax 2 hlive5, hrip5, BitVec.add_assoc]
      rfl
    have hlive6 : Live s6 := by rw [hs6_eq]; exact hlive5
    have hrip6 : s6.rip = calleeBase + 15 := by rw [hs6_eq]
    have hmem6 : s6.mem = s5.mem := by rw [hs6_eq]
    have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs6_eq]; dsimp; rw [regs_set_ne _ .rax .rsp (by decide), hrsp5]
    have hcan6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hrsp6, hmem6, hs5_eq, hmem4]
      rw [readSize_q_writeSize_q_outside s0.mem aAddr _ (e.cpu.regs.get .rsp) hva_fit
        (fun j hj => hstackApart _ (by
          unfold stack stackLow
          rw [hbound8]
          have hsp_eq : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
          rw [hsp_eq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]; exact hj))]
      exact hcanRet
    have hf6 : Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s6 = some ci6 :=
      c_fetch_at_ret calleeBase s6 (hmem6 ▸ hload5) hrip6
    let s7 := X86.step ci6 s6
    let tr : List (Val × Instr) :=
      [(s0.rip, ci0), (s1.rip, ci1), (s2.rip, ci2), (s3.rip, ci3), (s4.rip, ci4), (s5.rip, ci5), (s6.rip, ci6)]
    have hrun : Run (Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase) s0 tr s7 :=
      .step hlive0 hf0 (.step hlive1 hf1 (.step hlive2 hf2
        (.step hlive3 hf3 (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.nil s7)))))))
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isCall, isReturn]
    have hobs : observe s0 (tr.map Prod.snd) =
        [(s0, ci0), (s1, ci1), (s2, ci2), (s3, ci3), (s4, ci4), (s5, ci5)] ++ [(s6, ci6)] := rfl
    have ha_ci4 : accessOf ci4 s4 = [⟨true, addr aAddr, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.offset, hrdx4]
    have ha_ci5 : accessOf ci5 s5 = [] := rfl
    have hretFilt := ret_accesses_filtered e s6 ci6 rfl
      (by rw [hbound8]; omega) (by rw [hbound8]; omega) hrsp6
    have hret0 : dataBytes e false [(s6, ci6)] = [] := by simpa [dataBytes, accessList] using hretFilt.1
    have hret1 : dataBytes e true [(s6, ci6)] = [] := by simpa [dataBytes, accessList] using hretFilt.2
    refine ⟨s7, tr, hrun, hcl, by simp [tr], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hobs, dataBytes_append, hret0, List.append_nil]
      simp [dataBytes, accessList, ha_ci0, ha_ci1, ha_ci2, ha_ci3, ha_ci4, ha_ci5,
        DataAccess.addresses, List.filter_append]; rfl
    · rw [hobs, dataBytes_append, hret1, List.append_nil]
      simp [dataBytes, accessList, ha_ci0, ha_ci1, ha_ci2, ha_ci3, ha_ci4, ha_ci5,
        DataAccess.addresses]; rfl
    · rw [hobs]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> rfl
    · rw [hobs]
      apply stackUse_eq_of_const e _ 8 _ (by simp)
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
      · rw [hrsp0]; bv_omega
      · rw [hrsp1]; bv_omega
      · rw [hrsp2]; bv_omega
      · rw [hrsp3]; bv_omega
      · rw [hrsp4]; bv_omega
      · rw [hrsp5]; bv_omega
      · rw [hrsp6]; bv_omega
    · simp [tr, hle]

private theorem saturatingSub_argFit {a b out : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (ho : out < 2 ^ 64) :
    ∀ x ∈ Lantern.Reference.SaturatingSub.argsList ⟨a, b, out⟩, x < 2 ^ 64 := by
  intro x hx
  simp only [Lantern.Reference.SaturatingSub.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hcp : HasCalleePreset e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = expectedReads e m a ∧
      (project e f trace).writes = expectedWrites e m a ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps =
        7 + (if u64At m a.delta ≤ u64At m (targetBalanceAddr m a) then 6 else 7) := by
  rcases hcp with ⟨htext, heo, hval, calleeBase, hdisp, hCalleeCanon, hCalleeFit, hCalleeCan10,
    hCalleeAuth, hCalleeDisj, hfetch, hload⟩
  let disp := calleeBase - (e.base + 28#64)
  have hloadPair : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase e.cpu.mem := by
    simpa [hload] using hadm.loaded
  obtain ⟨hloadCaller, hloadCallee⟩ := hloadPair
  have hsz28 : (linkedBytes a.preset disp).size = 28 := linkedBytes_size a.preset disp
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heo]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state :=
    hadm.argValues 0 (by simp [argsList, DecreaseBalance.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.index :=
    hadm.argValues 1 (by simp [argsList, DecreaseBalance.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.delta :=
    hadm.argValues 2 (by simp [argsList, DecreaseBalance.argsList])
  rcases hent with ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt,
    hdlt8, hdlt_fit, hapI, hapD⟩
  have hent_full : spec.entry m a :=
    ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt, hdlt8, hdlt_fit, hapI, hapD⟩
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := targetBalanceAddr_fits hent_full
  have hbal_lt_64 : targetBalanceAddr m a < 2 ^ 64 := by unfold Fits at hbal_fit; omega
  have hdlt_lt_64 : a.delta < 2 ^ 64 := by unfold Fits at hdlt_fit; omega
  have hcArgCount : (Lantern.Reference.SaturatingSub.argsList
      ⟨targetBalanceAddr m a, a.delta, targetBalanceAddr m a⟩).length ≤ 6 := by
    simp [Lantern.Reference.SaturatingSub.argsList]
  have hcArgFit := saturatingSub_argFit hbal_lt_64 hdlt_lt_64 hbal_lt_64
  have hbo_fit : Fits (a.state + balancesOffset a.preset) 8 := by
    have hbf := balancesOffset_fits a.preset
    unfold Fits at hst_fit ⊢; omega
  have hlive0 : Live e.cpu := hadm.live

  -- Step 0: mov (%rsi), %rcx
  have hfet0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base e.cpu 0 i0 hloadCaller hpc0 rfl (by rw [hsz28]; decide)]
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq := step_mov_reg_mem (s := e.cpu) (len := 3) .q .rcx { base := some .rsi } hlive0 rfl
  change X86.step i0 e.cpu = _ at hs1_eq; rw [← hs1_def] at hs1_eq
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hlive0
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    rw [hs1_eq]; dsimp only; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs1_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q]
    simp [Ea.addr, Ea.offset, hrsi0]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.index hmem0 hidx_fit
  have hs1_rdi : s1.regs.get .rdi = addr a.state := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdi (by decide), hrdi0]
  have hs1_rdx : s1.regs.get .rdx = addr a.delta := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdx (by decide), hrdx0]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide)]

  -- Step 1: mov balancesOffset(%rdi), %r8
  have hfet1 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s1 3 (i1 a.preset) (by rw [hs1_mem]; exact hloadCaller)
      hs1_rip rfl (by rw [hsz28]; simp [i1])]
  obtain ⟨s2, hs2_def⟩ : ∃ s2 : Cpu, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hs2_eq := step_mov_reg_mem (s := s1) (len := 7) .q .r8
    { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) } hs1_live rfl
  change X86.step (i1 a.preset) s1 = _ at hs2_eq; rw [← hs2_def] at hs2_eq
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 10 := by
    rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_ea : ({ base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) } : Ea).addr
      s1 (s1.rip + BitVec.ofNat 64 7) = addr (a.state + balancesOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs1_rdi, addr, BitVec.ofNat_add]
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (balancesPartOffset m a) := by
    rw [hs2_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q, hs1_mem, hs2_ea]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + balancesOffset a.preset) hmem0 hbo_fit
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .r8 .rcx (by decide), hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.state := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .r8 .rdi (by decide), hs1_rdi]
  have hs2_rdx : s2.regs.get .rdx = addr a.delta := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .r8 .rdx (by decide), hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .r8 .rsp (by decide), hs1_rsp]

  -- Step 2: add %rdi, %r8
  have hfet2 : e.fetch s2 = some i2 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s2 10 i2 (by rw [hs2_mem]; exact hloadCaller)
      hs2_rip rfl (by rw [hsz28]; decide)]
  obtain ⟨s3, hs3_def⟩ : ∃ s3 : Cpu, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3_eq := step_add_reg_reg (s := s2) (len := 3) .q .r8 .rdi hs2_live
  change X86.step i2 s2 = _ at hs3_eq; rw [← hs3_def] at hs3_eq
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 13 := by
    rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
  have hs3_r8 : s3.regs.get .r8 = addr (a.state + balancesPartOffset m a) := by
    rw [hs3_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q, Flags.addResult, trunc_q, getReg_q, getReg_q,
      hs2_r8, hs2_rdi, BitVec.add_comm]
    simp [addr, BitVec.ofNat_add]
  have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rcx (by decide), hs2_rcx]
  have hs3_rdx : s3.regs.get .rdx = addr a.delta := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rdx (by decide), hs2_rdx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rsp (by decide), hs2_rsp]

  -- Step 3: lea (%r8,%rcx,8), %rdi
  have hfet3 : e.fetch s3 = some i3 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s3 13 i3 (by rw [hs3_mem]; exact hloadCaller)
      hs3_rip rfl (by rw [hsz28]; decide)]
  obtain ⟨s4, hs4_def⟩ : ∃ s4 : Cpu, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs4_eq := step_lea_q s3 .rdi { base := some .r8, index := some .rcx, scale := .s8 } 4 hs3_live rfl
  change X86.step i3 s3 = _ at hs4_eq; rw [← hs4_def] at hs4_eq
  have hs4_live : s4.ms = none := by rw [hs4_eq]; exact hs3_live
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq]; exact hs3_mem
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 17 := by
    rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc]; rfl
  have hs4_rdi : s4.regs.get .rdi = addr (targetBalanceAddr m a) := by
    rw [hs4_eq]; dsimp only
    rw [regs_set_same]
    simp [Ea.offset, hs3_r8, hs3_rcx, Scale.toVal, targetBalanceAddr, balanceAddr, addr]
    apply BitVec.eq_of_toNat_eq
    have hidx_lt : u64At m a.index < 2 ^ 64 := DecreaseBalance.u64At_lt m a.index
    have hst_lt : a.state + balancesPartOffset m a < 2 ^ 64 := by
      unfold Fits at hbalArr_fit; omega
    have hbal_lt : targetBalanceAddr m a < 2 ^ 64 := by unfold Fits at hbal_fit; omega
    unfold targetBalanceAddr balanceAddr at hbal_lt
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hst_lt,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    have hmul : u64At m a.index * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt (by omega)]
    omega
  have hs4_rdx : s4.regs.get .rdx = addr a.delta := by
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .rdi .rdx (by decide), hs3_rdx]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .rdi .rsp (by decide), hs3_rsp]

  -- Step 4: mov %rdx, %rsi
  have hfet4 : e.fetch s4 = some i4 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s4 17 i4 (by rw [hs4_mem]; exact hloadCaller)
      hs4_rip rfl (by rw [hsz28]; decide)]
  obtain ⟨s5, hs5_def⟩ : ∃ s5 : Cpu, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs5_eq := step_mov_reg_reg_q s4 .rsi .rdx 3 hs4_live
  change X86.step i4 s4 = _ at hs5_eq; rw [← hs5_def] at hs5_eq
  have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_live
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 20 := by
    rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
  have hs5_rdi : s5.regs.get .rdi = addr (targetBalanceAddr m a) := by
    rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rsi .rdi (by decide), hs4_rdi]
  have hs5_rsi : s5.regs.get .rsi = addr a.delta := by
    rw [hs5_eq]; dsimp only; rw [regs_set_same, hs4_rdx]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rsi .rsp (by decide), hs4_rsp]

  -- Step 5: mov %rdi, %rdx
  have hfet5 : e.fetch s5 = some i5 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s5 20 i5 (by rw [hs5_mem]; exact hloadCaller)
      hs5_rip rfl (by rw [hsz28]; decide)]
  obtain ⟨s6, hs6_def⟩ : ∃ s6 : Cpu, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hs6_eq := step_mov_reg_reg_q s5 .rdx .rdi 3 hs5_live
  change X86.step i5 s5 = _ at hs6_eq; rw [← hs6_def] at hs6_eq
  have hs6_live : s6.ms = none := by rw [hs6_eq]; exact hs5_live
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 23 := by
    rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc]; rfl
  have hs6_rdi : s6.regs.get .rdi = addr (targetBalanceAddr m a) := by
    rw [hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx .rdi (by decide), hs5_rdi]
  have hs6_rsi : s6.regs.get .rsi = addr a.delta := by
    rw [hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsi (by decide), hs5_rsi]
  have hs6_rdx : s6.regs.get .rdx = addr (targetBalanceAddr m a) := by
    rw [hs6_eq]; dsimp only; rw [regs_set_same, hs5_rdi]
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs5_rsp]

  -- Step 6: jmp calleeBase
  have hfet6 : e.fetch s6 = some (i6 disp) := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded _ _ e.base s6 23 (i6 disp) (by rw [hs6_mem]; exact hloadCaller)
      hs6_rip rfl (by rw [hsz28]; simp [i6])]
  have hTarget6 : s6.rip + BitVec.ofNat 64 5 + disp = calleeBase := by
    rw [hs6_rip]; dsimp only [disp]; bv_omega
  obtain ⟨s7, hs7_def⟩ : ∃ s7 : Cpu, s7 = X86.step (i6 disp) s6 := ⟨_, rfl⟩
  have hs7_eq := step_jmp_rel s6 disp 5 hs6_live (by rw [hTarget6]; exact hCalleeCanon)
  change X86.step (i6 disp) s6 = _ at hs7_eq; rw [← hs7_def] at hs7_eq
  have hs7_live : s7.ms = none := by rw [hs7_eq]; exact hs6_live
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_rip : s7.rip = calleeBase := by rw [hs7_eq, hTarget6]
  have hs7_rdi : s7.regs.get .rdi = addr (targetBalanceAddr m a) := by rw [hs7_eq]; exact hs6_rdi
  have hs7_rsi : s7.regs.get .rsi = addr a.delta := by rw [hs7_eq]; exact hs6_rsi
  have hs7_rdx : s7.regs.get .rdx = addr (targetBalanceAddr m a) := by rw [hs7_eq]; exact hs6_rdx
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_eq]; exact hs6_rsp
  have hs7_df : s7.flags.df = false := by
    rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hadm.direction
  have hs7_saved : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rcx ∧ g ≠ .r8 ∧ g ≠ .rdi ∧ g ≠ .rsi ∧ g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs7_eq, hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx g hne.2.2.2.2.symm]
    rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rsi g hne.2.2.2.1.symm]
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .rdi g hne.2.2.1.symm]
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 g hne.2.1.symm]
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .r8 g hne.2.1.symm]
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx g hne.1.symm]

  -- Callee composition: Lantern.X86_64.lantern_saturating_sub.equal
  let cArgs : Lantern.Reference.SaturatingSub.Args :=
    ⟨targetBalanceAddr m a, a.delta, targetBalanceAddr m a⟩
  have hcEnt : Lantern.Reference.SaturatingSub.spec.entry s7.mem.read cArgs := by
    refine ⟨targetBalanceAddr_mod8 hent_full, hdlt8, targetBalanceAddr_mod8 hent_full,
      hbal_fit, hdlt_fit, hbal_fit⟩
  let eC : Env :=
    { base := calleeBase
      textSize := calleeBytes.size
      fetch := Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase
      loaded := Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s7
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hloadC : Lantern.X86_64.lantern_saturating_sub.bytesLoaded calleeBase s7.mem := by
    rw [hs7_mem]; exact hloadCallee
  have hcAdm : Lantern.X86_64.lantern_saturating_sub.machine.admissible eC s7.mem.read cArgs := by
    refine ⟨⟨rfl, rfl, hCalleeFit, hCalleeCan10, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hloadC
        live := hs7_live
        pc := by simpa [eC] using hs7_rip
        memory := fun _ => rfl
        argCount := hcArgCount
        argFit := hcArgFit
        argValues := fun i hi => by
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, sysvArgRegs] using hs7_rdi
          | 1 => simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, sysvArgRegs] using hs7_rsi
          | 2 => simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, sysvArgRegs] using hs7_rdx
          | _ + 3 => change _ < 3 at hi; omega
        direction := hs7_df
        aligned := by rw [hs7_rsp]; exact hadm.aligned
        stackFits := by rw [hs7_rsp]; have hsf := hadm.stackFits; rw [hb8] at hsf; exact hsf
        returnCanonical := by rw [hs7_mem, hs7_rsp]; exact hadm.returnCanonical
        stackApart := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            rw [hb8]; simpa [eC, hs7_rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hCalleeAuth p hc).2.2 (hadm.stackPerm p hp').2
          · intro hr
            rcases hr with hr | hr
            · exact (hadm.stackApart p hp').2.2 hr
            · exact (hadm.stackApart p hp').2.1 (Or.inr (Or.inr (Or.inr hr)))
          · exact (hadm.stackApart p hp').2.2
        dataApart := fun p hp hc => (hCalleeAuth p hc).2.2 (hadm.writePerm p hp).2
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            rw [hb8]; simpa [eC, hs7_rsp] using hp
          exact hadm.stackPerm p hp'
        readPerm := fun p hp => by
          apply hadm.readPerm p
          rcases hp with hp | hp
          · exact Or.inr (Or.inl (targetBalanceAddr_within_balances hent_full hp))
          · exact Or.inr (Or.inr (Or.inr hp))
        writePerm := fun p hp => hadm.writePerm p hp }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_saturating_sub.equal eC s7.mem.read cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  have hdataApartC : ∀ q : Val, (q - calleeBase).toNat < calleeBytes.size →
      ¬Within (targetBalanceAddr m a) 8 q :=
    fun q hq hw => (hCalleeAuth q hq).2.2 (hadm.writePerm q hw).2
  have hstackApartC : ∀ p, stack e p → ¬Within (targetBalanceAddr m a) 8 p :=
    fun p hp => (hadm.stackApart p hp).2.2
  obtain ⟨fc', trC', hrunC', hclC', _, hreadsC', hwritesC', hcallsC', hstackC', hlenEqC'⟩ :=
    eval_callee_obs e calleeBase s7 (targetBalanceAddr m a) a.delta hbal_fit hs7_live
      hs7_rip hloadC hs7_rdi hs7_rsi hs7_rdx hs7_rsp hCalleeCan10
      (hs7_mem ▸ hadm.returnCanonical) hb8 hstackApartC hdataApartC
  obtain ⟨htrC_eq, hfc_eq⟩ := closes_unique hrunC' hclC' hrunC hclC
  rw [htrC_eq] at hrunC' hclC' hreadsC' hwritesC' hcallsC' hstackC' hlenEqC'
  rw [hfc_eq] at hrunC'
  have hdisjCode : ∀ q, (q - e.base).toNat < 28 → ¬((q - calleeBase).toNat < calleeBytes.size) :=
    fun q hq => hCalleeDisj q (by simpa [code, htext, presetBytes_size] using hq)
  have hAgree : ∀ s i,
      Lantern.X86_64.lantern_saturating_sub.fetchMem calleeBase s = some i →
      e.fetch s = some i := by
    intro s i hf
    rw [hfetch]
    exact fetchAt_callee_lift a.preset disp e.base calleeBase hdisjCode s i hf
  let trace : List (Val × Instr) :=
    (e.cpu.rip, i0) :: (s1.rip, i1 a.preset) :: (s2.rip, i2) :: (s3.rip, i3) ::
    (s4.rip, i4) :: (s5.rip, i5) :: (s6.rip, i6 disp) :: trC
  have hrun : Run e.fetch e.cpu trace fc := by
    refine .step hlive0 hfet0 ?_
    rw [← hs1_def]; refine .step hs1_live hfet1 ?_
    rw [← hs2_def]; refine .step hs2_live hfet2 ?_
    rw [← hs3_def]; refine .step hs3_live hfet3 ?_
    rw [← hs4_def]; refine .step hs4_live hfet4 ?_
    rw [← hs5_def]; refine .step hs5_live hfet5 ?_
    rw [← hs6_def]; refine .step hs6_live hfet6 ?_
    rw [← hs7_def]; exact run_mono hAgree hrunC'
  have hcl : closes 0 trace = true := by
    dsimp only [trace]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl), hclC']
  have hs7_read : s7.mem.read = m := by
    rw [hs7_mem]; exact funext hmem0
  have hOk : (fc.regs.get .rax).toNat = Status.OK := by
    simpa [project] using hGC.result.1
  have hUnch_nw : ∀ p, ¬Within (targetBalanceAddr m a) 8 p → ¬stack e p → fc.mem.read p = m p := by
    intro p hnw hnst
    have h1 := hGC.unchanged p hnw (fun h => h) (fun hst => by
      change stack eC p at hst
      have hp' : stack e p := by
        unfold stack stackLow at hst ⊢
        rw [hb8]; simpa [eC, hs7_rsp] using hst
      exact hnst hp')
    dsimp only [project] at h1
    rw [h1, hs7_read]
  have hUnch_nonstk : ∀ p, ¬Within (targetBalanceAddr m a) 8 p →
      (Within a.state (beaconStateMinBytes a.preset) p ∨
       Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p) →
      fc.mem.read p = m p := by
    intro p hnw hst
    apply hUnch_nw p hnw
    intro hstk
    apply (hadm.stackApart p hstk).2.1
    rcases hst with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  have hResult : spec.result m a Status.OK fc.mem.read := by
    have hres_sub := hGC.result.2
    rw [hs7_read] at hres_sub
    rw [Lantern.Reference.SaturatingSub.saturatingSub_u64At] at hres_sub
    have hHolds : HoldsU64 fc.mem.read (targetBalanceAddr m a)
        (u64At m (targetBalanceAddr m a) - u64At m a.delta) := by
      refine ⟨by have := DecreaseBalance.u64At_lt m (targetBalanceAddr m a); omega, ?_⟩
      simpa [project] using hres_sub
    obtain ⟨s', hexp, hsz, hvals⟩ := expectedState_ok hidx_lt_cnt
    refine ⟨rfl, ⟨s', hexp, hsz, fun i hi => ?_⟩, ?_⟩
    · rw [hvals i hi]
      by_cases heq : i = u64At m a.index
      · subst heq; simp only [↓reduceIte]; exact hHolds
      · simp only [heq, ↓reduceIte]
        have hi_bc : i < balancesCount m a := hsz ▸ hi
        have hfiti : Fits (balanceAddr m a i) 8 := by
          unfold Fits at hbalArr_fit ⊢; unfold balanceAddr; omega
        refine ⟨DecreaseBalance.u64At_lt m (balanceAddr m a i), ?_⟩
        have hsame : ∀ k < 8, byteAt fc.mem.read (balanceAddr m a i + k) = byteAt m (balanceAddr m a i + k) := by
          intro k hk
          have hm : fc.mem.read (addr (balanceAddr m a i + k)) = m (addr (balanceAddr m a i + k)) := by
            apply hUnch_nonstk
            · unfold Within addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfiti; omega)]
              unfold targetBalanceAddr balanceAddr; omega
            · right
              unfold Within addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfiti; omega)]
              unfold balanceAddr; omega
          simp [byteAt, hm]
        have step : ∀ w off, off + w ≤ 8 →
            readLE fc.mem.read (balanceAddr m a i + off) w = readLE m (balanceAddr m a i + off) w := by
          intro w
          induction w with
          | zero => intro _ _; rfl
          | succ w ih =>
            intro off hw
            unfold readLE
            rw [hsame off (by omega), show balanceAddr m a i + off + 1 = balanceAddr m a i + (off + 1) by omega,
              ih (off + 1) (by omega)]
        simpa [u64At] using step 8 0 (by omega)
    · intro off hoff
      apply hUnch_nonstk
      · unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]
        unfold targetBalanceAddr balanceAddr; omega
      · left
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]
        omega
  have hobs_split : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)] ++
      observe s7 (trC.map Prod.snd) := by
    rw [show trace.map Prod.snd =
        [i0, i1 a.preset, i2, i3, i4, i5, i6 disp] ++ trC.map Prod.snd from rfl]
    rw [observe_append]
    simp [observe, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def, ← hs7_def]
  have ha_i0 : accessOf i0 e.cpu = [⟨false, addr a.index, 8⟩] := by
    simp [i0, accessOf, dataAccesses, operandAccess, Ea.offset, hrsi0]
  have ha_i1 : accessOf (i1 a.preset) s1 = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
    simp [i1, accessOf, dataAccesses, operandAccess, Ea.offset, hs1_rdi, addr, BitVec.ofNat_add]
  have ha_i2 : accessOf i2 s2 = [] := rfl
  have ha_i3 : accessOf i3 s3 = [] := rfl
  have ha_i4 : accessOf i4 s4 = [] := rfl
  have ha_i5 : accessOf i5 s5 = [] := rfl
  have ha_i6 : accessOf (i6 disp) s6 = [] := rfl
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) = expectedReads e m a := by
    rw [hobs_split, dataBytes_append]
    have hpre : dataBytes e false
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)] =
        (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) := by
      simp [dataBytes, accessList, ha_i0, ha_i1, ha_i2, ha_i3, ha_i4, ha_i5, ha_i6,
        DataAccess.addresses]
      rfl
    rw [hpre, hreadsC']
    simp [expectedReads, List.filter_append, List.append_assoc]
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) = expectedWrites e m a := by
    rw [hobs_split, dataBytes_append]
    have hpre : dataBytes e true
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)] = [] := by
      simp [dataBytes, accessList, ha_i0, ha_i1, ha_i2, ha_i3, ha_i4, ha_i5, ha_i6]
    rw [hpre, List.nil_append, hwritesC']
    rfl
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs_split, calls_append, hcallsC', List.append_nil]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · unfold isCall i1; cases a.preset <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hstk : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
    have hobs_pre : [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)] ≠ [] := by simp
    have hpre_max : stackUse e
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)] = 8 := by
      apply stackUse_eq_of_const e _ 8 _ hobs_pre
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hrsp0 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrsp0
      · dsimp only; rw [hs1_rsp]; exact hrsp0
      · dsimp only; rw [hs2_rsp]; exact hrsp0
      · dsimp only; rw [hs3_rsp]; exact hrsp0
      · dsimp only; rw [hs4_rsp]; exact hrsp0
      · dsimp only; rw [hs5_rsp]; exact hrsp0
      · dsimp only; rw [hs6_rsp]; exact hrsp0
    have hfold_shift : ∀ {α : Type} (f : α → Nat) (xs : List α) (b : Nat),
        xs.foldl (fun acc x => max acc (f x)) b = max b (xs.foldl (fun acc x => max acc (f x)) 0) := by
      intro α f xs
      induction xs with
      | nil => intro b; simp
      | cons y ys ih =>
        intro b
        simp only [List.foldl_cons, Nat.zero_max]
        rw [ih (max b (f y)), ih (f y), Nat.max_assoc]
    rw [hobs_split]
    unfold stackUse
    rw [List.foldl_append, hfold_shift]
    change max (stackUse e [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5), (s6, i6 disp)])
      (stackUse e (observe s7 (trC.map Prod.snd))) = 8
    rw [hpre_max, hstackC']; exact Nat.max_self 8
  have hret : Returned e fc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hRetC.1
      change fc.rip = s7.mem.readSize .q (s7.regs.get .rsp) at h1
      simpa [hs7_mem, hs7_rsp] using h1
    · have h1 := hRetC.2.1
      change fc.regs.get .rsp = s7.regs.get .rsp + 8 at h1
      simpa [hs7_rsp] using h1
    · intro g hg
      have h1 := hRetC.2.2.1 g hg
      change fc.regs.get g = s7.regs.get g at h1
      exact h1.trans (hs7_saved g hg)
    · exact hRetC.2.2.2
  have hreads_ok : ∀ p ∈ expectedReads e m a, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [expectedReads, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hidx_fit hj))))
    · have hbf := balancesOffset_fits a.preset
      have hsub : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) := by
        have hnat : (addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j).toNat =
            a.state + balancesOffset a.preset + j := by
          unfold Fits at hst_fit
          rw [addr_add_nat _ _ (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold Within; rw [hnat]; omega
      exact Or.inl (Or.inl hsub)
    · exact Or.inr (Or.inl (within_of_add hbal_fit hj))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (within_of_add hdlt_fit hj))))
  have hwrites_ok : ∀ p ∈ expectedWrites e m a, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [expectedWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_add hbal_fit hj)
  have hsteps : trace.length =
      7 + (if u64At m a.delta ≤ u64At m (targetBalanceAddr m a) then 6 else 7) := by
    have hra : (s7.mem.readSize .q (addr (targetBalanceAddr m a))).toNat = u64At m (targetBalanceAddr m a) := by
      rw [hs7_mem]
      exact readSize_q_u64At e.cpu.mem m (targetBalanceAddr m a) hmem0 hbal_fit
    have hrb : (s7.mem.readSize .q (addr a.delta)).toNat = u64At m a.delta := by
      rw [hs7_mem]
      exact readSize_q_u64At e.cpu.mem m a.delta hmem0 hdlt_fit
    simp only [trace, List.length_cons, hlenEqC', hra, hrb]
    omega
  refine ⟨fc, trace, hrun, hcl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hret, hreads, hwrites, hcalls, hsteps⟩
  · dsimp [project]; rw [hOk]; exact hResult
  · intro p hp; dsimp [project] at hp; rw [hwrites] at hp; exact hwrites_ok p hp
  · intro p hp; dsimp [project] at hp; rw [hreads] at hp; exact hreads_ok p hp
  · intro p hnw _ hnst; dsimp [project]; exact hUnch_nw p hnw hnst
  · intro hne; exact absurd hOk hne
  · intro hne; exact absurd hOk hne
  · intro c hc; dsimp [project] at hc; rw [hcalls] at hc; cases hc
  · dsimp [project]; rw [hstk]; exact Nat.le_refl 8
  · dsimp [project]; rw [hsteps]; dsimp [stepBound]
    split <;> omega
  · rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hcp⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hcp
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hbound1⟩, hcp1⟩ ⟨⟨hfix2, hadm2, hbound2⟩, hcp2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun1, hcl1, _, _, hreads1, hwrites1, hcalls1, hsteps1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hbound1 hcp1
  obtain ⟨f₂', tr₂', hrun2, hcl2, _, _, hreads2, hwrites2, hcalls2, hsteps2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hbound2 hcp2
  rcases hex1 with ⟨tr₁, hr1, hc1, rfl⟩
  rcases hex2 with ⟨tr₂, hr2, hc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2 hc2
  have heq_idx : u64At m₁ a.index = u64At m₂ a.index := by
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hif := hent1.2.2.2.2.2.2.1
    rw [← addr_add_nat _ _ (by unfold Fits at hif; omega)]
    exact hnonsec (addr a.index + BitVec.ofNat 64 j)
      (Or.inr (Or.inr (Or.inl (within_of_add hif hj)))) (fun h => h)
  have heq_bo : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hbf := balancesOffset_fits a.preset
    have hfit1 := hent1.2.1
    have hsub : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + balancesOffset a.preset + j)) := by
      unfold Fits at hfit1; unfold Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hnonsec (addr (a.state + balancesOffset a.preset + j)) (Or.inl hsub) (fun h => h)
  have heq_tgt : targetBalanceAddr m₁ a = targetBalanceAddr m₂ a := by
    simp only [targetBalanceAddr, balanceAddr, heq_idx, heq_bo]
  have heq_bal : u64At m₁ (targetBalanceAddr m₁ a) = u64At m₂ (targetBalanceAddr m₂ a) := by
    rw [heq_tgt]
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hfit1 := targetBalanceAddr_fits hent1
    rw [← heq_tgt, ← addr_add_nat _ _ (by unfold Fits at hfit1; omega)]
    have hw1 : Within (targetBalanceAddr m₁ a) 8 (addr (targetBalanceAddr m₁ a) + BitVec.ofNat 64 j) :=
      within_of_add hfit1 hj
    exact hnonsec (addr (targetBalanceAddr m₁ a) + BitVec.ofNat 64 j)
      (Or.inr (Or.inl (targetBalanceAddr_within_balances hent1 hw1))) (fun h => h)
  have heq_dlt : u64At m₁ a.delta = u64At m₂ a.delta := by
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hdf := hent1.2.2.2.2.2.2.2.2.2.1
    rw [← addr_add_nat _ _ (by unfold Fits at hdf; omega)]
    exact hnonsec (addr a.delta + BitVec.ofNat 64 j)
      (Or.inr (Or.inr (Or.inr (within_of_add hdf hj)))) (fun h => h)
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (project e₁ f₁' tr₁').reads = (project e₂ f₂' tr₂').reads
    rw [hreads1, hreads2]; unfold expectedReads; rw [heq_tgt, hpf]
  · change (project e₁ f₁' tr₁').writes = (project e₂ f₂' tr₂').writes
    rw [hwrites1, hwrites2]; unfold expectedWrites; rw [heq_tgt, hpf]
  · change (project e₁ f₁' tr₁').calls = (project e₂ f₂' tr₂').calls
    rw [hcalls1, hcalls2]
  · change (project e₁ f₁' tr₁').steps = (project e₂ f₂' tr₂').steps
    rw [hsteps1, hsteps2, heq_bal, heq_dlt]

/-! ## Non-vacuity witness -/

section Witness

private def wBase : Val := 0x10000#64
private def wCalleeBase : Val := 0x10100#64
private def wDisp : Val := wCalleeBase - (wBase + 28#64)
private def wCallerBytes : ByteArray := linkedBytes .minimal wDisp
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x200010⟩
private def wRsp : Val := 0x400008#64

private def wMem : Mem :=
  { bytes :=
      ((List.range wCallerBytes.size).map fun i => (wBase + BitVec.ofNat 64 i, wCallerBytes[i]!.toBitVec)) ++
      ((List.range calleeBytes.size).map fun i => (wCalleeBase + BitVec.ofNat 64 i, calleeBytes[i]!.toBitVec)) ++
      [ (0x101138#64, 0x00#8), (0x101139#64, 0x20#8), (0x101140#64, 0x01#8) ] }

private def wM : Lantern.Reference.Memory := wMem.read

private def wCpu : Cpu :=
  { regs := (((({} : Regs).set .rsp wRsp).set .rdi (addr wArgs.state)).set .rsi (addr wArgs.index)).set
      .rdx (addr wArgs.delta)
    rip := wBase
    mem := wMem }

private def wEnv : Env :=
  { base := wBase
    textSize := (presetBytes .minimal).size
    fetch := combinedFetch .minimal wDisp wBase wCalleeBase
    loaded := fun mem => bytesLoaded wCallerBytes wBase mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded wCalleeBase mem
    valid := True
    calleeName := fun _ => ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within (targetBalanceAddr wM wArgs) 8 p ∨
          (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
        executable := fun p =>
          (p - wBase).toNat < 28 ∨ (p - wCalleeBase).toNat < calleeBytes.size }
    bound := 8
    entryOffset := 0 }

private theorem wBo : balancesPartOffset wM wArgs = 0x2000 := by decide
private theorem wBc : balancesCount wM wArgs = 1 := by decide
private theorem wIdx : u64At wM wArgs.index = 0 := by decide
private theorem wTgt : targetBalanceAddr wM wArgs = 0x102000 := by
  unfold targetBalanceAddr balanceAddr
  rw [wBo, wIdx]
  rfl

private theorem wLoaded : bytesLoaded wCallerBytes wBase wMem ∧
    Lantern.X86_64.lantern_saturating_sub.bytesLoaded wCalleeBase wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, fun k => ?_⟩
  · have hDec : ∀ j : Fin wCallerBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCallerBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wCallerBytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin calleeBytes.size,
        wMem.read (wCalleeBase + BitVec.ofNat 64 j.val) = calleeBytes[j.val]!.toBitVec := by decide
    simpa [calleeBytes] using hDec k

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, ?_, by decide, by decide, by decide, ?_, ?_, rfl, rfl⟩
  · change (wCalleeBase - (wBase + 28#64)) = ((wCalleeBase - (wBase + 28#64)).setWidth 32).signExtend 64
    decide
  · intro q hq
    refine ⟨trivial, Or.inr hq, ?_⟩
    change ¬(Within (targetBalanceAddr wM wArgs) 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8)
    rw [wTgt]
    have hq' : (q - 0x10100#64).toNat < 16 := hq
    unfold Within wRsp
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hcode
    unfold code wEnv wBase at hcode; dsimp only at hcode
    rw [presetBytes_size] at hcode
    change ¬(q - 0x10100#64).toNat < 16
    bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hv : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨_, hv, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · refine ⟨by decide, by unfold Fits wArgs beaconStateMinBytes; decide,
      by rw [wBo], by rw [wBo]; unfold beaconStateMinBytes; decide,
      by rw [wBo, wBc]; unfold Fits wArgs; decide,
      by decide, by unfold Fits wArgs; decide, by rw [wIdx, wBc]; decide,
      by decide, by unfold Fits wArgs; decide,
      Or.inl (by rw [wBo, wBc]; unfold wArgs; decide),
      Or.inl (by rw [wBo, wBc]; unfold wArgs; decide)⟩
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, DecreaseBalance.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := by
          intro i hi
          match i with
          | 0 => simp [wEnv, wCpu, argsList, DecreaseBalance.argsList, wArgs, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
          | 1 => simp [wEnv, wCpu, argsList, DecreaseBalance.argsList, wArgs, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
          | 2 => simp [wEnv, wCpu, argsList, DecreaseBalance.argsList, wArgs, sysvArgRegs,
              Regs.get_set_same]
          | _ + 3 => change _ < 3 at hi; omega
        direction := rfl
        aligned := by
          have h : wEnv.cpu.regs.get .rsp = wRsp := by
            simp [wEnv, wCpu, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; decide
        stackFits := by
          have h : wEnv.cpu.regs.get .rsp = wRsp := by
            simp [wEnv, wCpu, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; change 8 ≤ wRsp.toNat + 8 ∧ wRsp.toNat + 8 ≤ 2 ^ 64; decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (by
          have hs' : (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 := hs
          exact hs')⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      have hstk' : (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 := hstk
      unfold wRsp at hstk'
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode
        rw [presetBytes_size] at hcode; bv_omega
      · intro hread
        rcases hread with h1 | h2 | h3 | h4
        · change Within wArgs.state (beaconStateMinBytes .minimal) p at h1
          unfold Within wArgs beaconStateMinBytes at h1; bv_omega
        · change Within (wArgs.state + balancesPartOffset wM wArgs) (8 * balancesCount wM wArgs) p at h2
          rw [wBo, wBc] at h2; unfold Within wArgs at h2; bv_omega
        · change Within wArgs.index 8 p at h3; unfold Within wArgs at h3; bv_omega
        · change Within wArgs.delta 8 p at h4; unfold Within wArgs at h4; bv_omega
      · change ¬Within (targetBalanceAddr wM wArgs) 8 p
        rw [wTgt]; unfold Within; bv_omega
    · intro p hw hcode
      change Within (targetBalanceAddr wM wArgs) 8 p at hw
      rw [wTgt] at hw; unfold Within at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [presetBytes_size] at hcode; bv_omega

end Witness

end Lantern.X86_64.lantern_decrease_balance
