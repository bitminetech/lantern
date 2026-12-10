import LanternReference.GetRandaoMix
import LanternModels.X86_64.lantern_get_randao_mixImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_randao_mix` (`fork` object, 43/40 bytes, presets
`mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_randao_mix

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_randao_mix
open Lantern.Reference
open Lantern.Reference.GetRandaoMix
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetRandaoMix.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetRandaoMix.argsList a

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = match p with | .mainnet => 43 | .minimal => 40 := by
  cases p <;> decide

private def off2 : Preset → Nat
  | .mainnet => 10
  | .minimal => 7

private def off3 : Preset → Nat
  | .mainnet => 14
  | .minimal => 11

private def tailOff : Preset → Nat
  | .mainnet => 22
  | .minimal => 19

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) : Instr :=
  ⟨.bin .and .q (.reg .rcx) (.imm (BitVec.ofNat 64 (epochsPerHistoricalVector p - 1))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private def i2 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩
private def i3 (p : Preset) : Instr :=
  ⟨.lea .q .rax { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 (randaoMixesOffset p) }, 8⟩
private def i4 : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private def i5 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private def i6 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private def i7 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 0x10#64 } .x1, 5⟩
private def i8 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i9 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  if off = 0 then some i0
  else if off = 3 then some (i1 p)
  else if off = off2 p then some i2
  else if off = off3 p then some (i3 p)
  else if off = tailOff p then some i4
  else if off = tailOff p + 4 then some i5
  else if off = tailOff p + 9 then some i6
  else if off = tailOff p + 13 then some i7
  else if off = tailOff p + 18 then some i8
  else if off = tailOff p + 20 then some i9
  else none

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

/-- Data accesses extending `Lantern.Models.X86_64.dataAccesses` with 16-byte `movdqu`
loads (`vload`) and stores (`vstore`) so SSE2 memory accesses are tracked accurately. -/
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

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a
    exec := fnExec }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem randao_fits (p : Preset) :
    randaoMixesOffset p + 32 * epochsPerHistoricalVector p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem mod_eq_and_mask (p : Preset) (x : Nat) (hx : x < 2 ^ 64) :
    ((BitVec.ofNat 64 x) &&& BitVec.ofNat 64 (epochsPerHistoricalVector p - 1)).toNat =
      x % epochsPerHistoricalVector p := by
  cases p
  · simp only [epochsPerHistoricalVector, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rw [show (65536 - 1) % 2 ^ 64 = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [epochsPerHistoricalVector, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rw [show (64 - 1) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi
  simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi, Nat.add_sub_cancel_left]

private theorem readN_getLsbD (mem : Mem) :
    ∀ (n : Nat) (_hn : n ≤ 8) (a : Val) (k : Nat) (_hk : k < 8 * n),
      (mem.readN a n).getLsbD k = (mem.read (a + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8)
  | 0, _, _, _, hk => by omega
  | n + 1, hn, a, k, hk => by
    have ih := readN_getLsbD mem n (by omega) (a + 1)
    by_cases hk8 : k < 8
    · have hk64 : k < 64 := by omega
      have hk0 : k / 8 = 0 := Nat.div_eq_of_lt hk8
      have hkm : k % 8 = k := Nat.mod_eq_of_lt hk8
      simp [Mem.readN, hk64, hk8, hk0, hkm]
    · have hk64 : k < 64 := by omega
      have hge8 : 8 ≤ k := by omega
      have hdiv : k / 8 = 1 + (k - 8) / 8 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      have hsub : k - 8 < 8 * n := by omega
      have hih := ih (k - 8) hsub
      have hadd : a + 1 + BitVec.ofNat 64 ((k - 8) / 8) = a + BitVec.ofNat 64 (k / 8) := by
        rw [hdiv, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [hadd, ← hmod] at hih
      have hhi : (mem.read a).getLsbD k = false := BitVec.getLsbD_of_ge (mem.read a) k (by omega)
      simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        hk64, decide_true, Bool.true_and, hk8, decide_false, Bool.not_false, hhi, Bool.or_false]
      exact hih

private theorem readN_getByte (mem : Mem) (a : Nat) (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    ((mem.readN (addr a) 8) >>> (8 * i)).setWidth 8 = mem.read (addr (a + i)) := by
  ext k hk
  have hlt64 : 8 * i + k < 64 := by omega
  have h1 := readN_getLsbD mem 8 (Nat.le_refl 8) (addr a) (8 * i + k) hlt64
  have hdiv : (8 * i + k) / 8 = i := by omega
  have hmod : (8 * i + k) % 8 = k := by omega
  have hadd : addr a + BitVec.ofNat 64 i = addr (a + i) :=
    addr_add_nat a i (by unfold Fits at hfit; omega)
  rw [hdiv, hmod, hadd] at h1
  simp [hk, h1]

private theorem readN_eq_of_agree (m1 m2 : Mem) (a : Val) :
    ∀ n ≤ 8, ∀ off,
      (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) = m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n
  | 0, _, _, _ => by simp [Mem.readN]
  | n + 1, hn, off, h => by
    have ih := readN_eq_of_agree m1 m2 a n (by omega) (off + 1) (fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show off + (j + 1) = (off + 1) + j by omega] at h1)
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hadd : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
      rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Mem.readN, hadd, ih, h0]

private theorem readLE_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ (w off : Nat),
      (∀ j < w, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j)) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_eq_of_bytes m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readLE, Nat.add_assoc, h0, ih]

private theorem writeMem_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p :=
  writeSize_q_unchanged mem a v hfit p hnw

private theorem writeMem_q_inside (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    (mem.writeSize .q (addr a) v).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8) := by
  change (mem.writeN (addr a) v 8).read (addr (a + i)) = _
  exact writeN_read_inside mem v 8 a hfit i hi

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem fnRet_filtered_ok (e : Env) (s : Cpu)
    (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, i9)] = [] := by
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, accessOf, i9] using
    (ret_accesses_filtered e s i9 rfl hbound hbound_lt hrsp).1

private theorem fetch_at_off (e : Env) (p : Preset) (s : Cpu) (off : Nat) (ins : Instr)
    (hload : bytesLoaded (presetBytes p) e.base s.mem)
    (hfetch : e.fetch = fetchAt (presetBytes p) (instrAt p) e.base)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hins : instrAt p off = some ins)
    (hfit : off + ins.len ≤ (presetBytes p).size)
    (hoff_lt : off < 2 ^ 64 := by omega) :
    e.fetch s = some ins := by
  rw [hfetch]
  exact fetchAt_of_loaded (presetBytes p) (instrAt p) e.base s off ins hload hrip hins hfit hoff_lt

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        ((List.range 8).map (fun j => addr (a.epoch + j)) ++
         (List.range 16).map (fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + j)) ++
         (List.range 16).map (fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16 + j))).filter (pubFilter e) ∧
      (fnProject e f trace).writes =
        ((List.range 16).map (fun j => addr (a.out + j)) ++
         (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps = 10 := by
  rcases hent with ⟨hStateAl, hStateFit, hEpochAl, hEpochFit, hOutAl, hOutFit, hApartState, hApartEpoch⟩
  rcases himg with ⟨hts, hfetch, hloaded, hentryOff, hvalid⟩
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hloaded]; exact hadm.loaded
  have hStateVal : e.cpu.regs.get .rdi = addr a.state := by
    have h := hadm.argValues 0 (by simp [argsList, GetRandaoMix.argsList])
    simpa [argsList, GetRandaoMix.argsList, sysvArgRegs] using h
  have hEpochVal : e.cpu.regs.get .rsi = addr a.epoch := by
    have h := hadm.argValues 1 (by simp [argsList, GetRandaoMix.argsList])
    simpa [argsList, GetRandaoMix.argsList, sysvArgRegs] using h
  have hOutVal : e.cpu.regs.get .rdx = addr a.out := by
    have h := hadm.argValues 2 (by simp [argsList, GetRandaoMix.argsList])
    simpa [argsList, GetRandaoMix.argsList, sysvArgRegs] using h
  have hRip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    simpa [hentryOff] using hadm.pc
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live

  -- Step 0: mov (%rsi), %rcx
  have hFetch0 : e.fetch s0 = some i0 :=
    fetch_at_off e a.preset s0 0 i0 hload0 hfetch hRip0 (by simp [instrAt])
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rcx (BitVec.ofNat 64 (u64At m a.epoch))
      rip := e.base + BitVec.ofNat 64 3 } := by
    rw [hs1_raw]
    dsimp only [i0]
    rw [step_mov_reg_mem .q .rcx _ hLive0 rfl]
    have hEa : Ea.addr { base := some .rsi } s0 (s0.rip + BitVec.ofNat 64 3) = addr a.epoch := by
      simp [Ea.addr, Ea.offset, s0, hEpochVal]
    have hread : s0.mem.readSize .q (addr a.epoch) = BitVec.ofNat 64 (u64At m a.epoch) :=
      readSize_q_eq_ofNat_u64At s0.mem m a.epoch hadm.memory hEpochFit
    have hRip1 : s0.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 3 := by
      rw [hRip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hread, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1]; exact hload0

  -- Step 1: and $(V - 1), %rcx
  have hFetch1 : e.fetch s1 = some (i1 a.preset) :=
    fetch_at_off e a.preset s1 3 (i1 a.preset) hLoad1 hfetch (by rw [hs1])
      (by simp [instrAt]) (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  let idx := u64At m a.epoch % epochsPerHistoricalVector a.preset
  have hidx_lt : idx < epochsPerHistoricalVector a.preset :=
    Nat.mod_lt _ (by cases a.preset <;> decide)
  have hidx_lt64 : idx < 2 ^ 64 := by
    have : epochsPerHistoricalVector a.preset ≤ 65536 := by cases a.preset <;> decide
    omega
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rcx (BitVec.ofNat 64 idx)
      flags := Flags.logic .q (BitVec.ofNat 64 idx) (s1.oracle.bits s1.oracle.cursor) s1.flags
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 (off2 a.preset) } := by
    rw [hs2_raw]
    dsimp only [i1]
    rw [step_and_reg_op .q .rcx false _ hLive1 rfl]
    have hrcx1 : s1.getReg .q .rcx false = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs1]; exact (getReg_q _ .rcx).trans (regs_set_same s0.regs .rcx _)
    have hro : s1.readOperand .q
        (s1.rip + BitVec.ofNat 64 (match a.preset with | .mainnet => 7 | .minimal => 4))
        (.imm (BitVec.ofNat 64 (epochsPerHistoricalVector a.preset - 1))) =
        BitVec.ofNat 64 (epochsPerHistoricalVector a.preset - 1) := by
      simp [Cpu.readOperand]
    have hval : Value.trunc .q (BitVec.ofNat 64 (u64At m a.epoch) &&&
        BitVec.ofNat 64 (epochsPerHistoricalVector a.preset - 1)) = BitVec.ofNat 64 idx := by
      rw [trunc_q]
      apply BitVec.eq_of_toNat_eq
      rw [mod_eq_and_mask a.preset _ (GetRandaoMix.u64At_lt m a.epoch), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_lt64]
    have hwv : Value.writeView .q (s1.regs.get .rcx) (BitVec.ofNat 64 idx) = BitVec.ofNat 64 idx := rfl
    have hRip2 : s1.rip + BitVec.ofNat 64 (match a.preset with | .mainnet => 7 | .minimal => 4) =
        e.base + BitVec.ofNat 64 (off2 a.preset) := by
      rw [hs1]; cases a.preset <;> simp [off2, BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only
    rw [hrcx1, hro, hval, hwv, hRip2]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2]; exact hLoad1

  -- Step 2: shl $5, %rcx
  have hFetch2 : e.fetch s2 = some i2 :=
    fetch_at_off e a.preset s2 (off2 a.preset) i2 hLoad2 hfetch (by rw [hs2])
      (by cases a.preset <;> simp [instrAt, off2])
      (by rw [presetBytes_size]; cases a.preset <;> simp [off2] <;> decide)
      (by cases a.preset <;> simp [off2])
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hmul32_lt : 32 * idx < 2 ^ 64 := by
    have : epochsPerHistoricalVector a.preset ≤ 65536 := by cases a.preset <;> decide
    omega
  have hs3_rcx_val : (BitVec.ofNat 64 idx <<< 5) = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hidx_lt64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [show (2 ^ 5 : Nat) = 32 by decide]; omega),
      Nat.mod_eq_of_lt hmul32_lt, Nat.mul_comm]
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (32 * idx))
      flags := Flags.shiftFlags .shl .q (BitVec.ofNat 64 idx) (BitVec.ofNat 64 (32 * idx)) 5
        (s2.oracle.bits s2.oracle.cursor)
        (s2.oracle.bits (s2.oracle.cursor + 1))
        (s2.oracle.bits (s2.oracle.cursor + 2)) s2.flags
      oracle := { s2.oracle with cursor := s2.oracle.cursor + 3 }
      rip := e.base + BitVec.ofNat 64 (off3 a.preset) } := by
    rw [hs3_raw]
    dsimp only [i2]
    rw [step_shift_reg_nonzero .shl .q .rcx 5#8 hLive2 (by decide)]
    have hsc : Flags.shiftCount .q 5#8 = 5 := by decide
    have hrcx2 : s2.getReg .q .rcx = BitVec.ofNat 64 idx := by
      rw [hs2]; exact (getReg_q _ .rcx).trans (regs_set_same s1.regs .rcx _)
    have hRip3 : s2.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (off3 a.preset) := by
      rw [hs2]; cases a.preset <;> simp [off2, off3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hwv : Value.writeView .q (s2.regs.get .rcx) (BitVec.ofNat 64 (32 * idx)) =
        BitVec.ofNat 64 (32 * idx) := rfl
    simp only [hsc, hrcx2, trunc_q, hs3_rcx_val, hwv, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3]; exact hLoad2

  -- Step 3: lea offset(%rdi, %rcx, 1), %rax
  let src := a.state + randaoMixesOffset a.preset + 32 * idx
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hrf := randao_fits a.preset
    have hmul : 32 * idx + 32 ≤ 32 * epochsPerHistoricalVector a.preset := by
      have : idx + 1 ≤ epochsPerHistoricalVector a.preset := hidx_lt
      omega
    dsimp only [src]
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; omega
  have hsrc_fit_q0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit_q1 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit_q2 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit_q3 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hFetch3 : e.fetch s3 = some (i3 a.preset) :=
    fetch_at_off e a.preset s3 (off3 a.preset) (i3 a.preset) hLoad3 hfetch (by rw [hs3])
      (by cases a.preset <;> simp [instrAt, off2, off3])
      (by rw [presetBytes_size]; cases a.preset <;> simp [off3] <;> decide)
      (by cases a.preset <;> simp [off3])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i3 a.preset) s3 := ⟨_, rfl⟩
  have hrdi3 : s3.regs.get .rdi = addr a.state := by
    rw [hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact hStateVal
  have hrcx3 : s3.regs.get .rcx = BitVec.ofNat 64 (32 * idx) := by
    rw [hs3]; exact regs_set_same s2.regs .rcx _
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rax (addr src)
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset) } := by
    rw [hs4_raw]
    dsimp only [i3]
    rw [step_lea .q .rax _ hLive3 rfl]
    have hOff : Ea.offset { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 (randaoMixesOffset a.preset) } s3 (s3.rip + BitVec.ofNat 64 8) = addr src := by
      simp only [Ea.offset, Scale.toVal, hrdi3, hrcx3]
      apply BitVec.eq_of_toNat_eq
      have h1 : a.state < 2 ^ 64 := by unfold Fits at hStateFit; omega
      have h2 : randaoMixesOffset a.preset < 2 ^ 64 := by
        have := randao_fits a.preset; unfold Fits at hStateFit; omega
      have h4 : src < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hmul32_lt, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4, src]
      omega
    have hRip4 : s3.rip + BitVec.ofNat 64 8 = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs3]; cases a.preset <;> simp [off3, tailOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hOff, hRip4]
    simp [Value.writeView]
  have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
  have hLoad4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4]; exact hLoad3

  -- Step 4: vload .dqu .x0 (%rax)
  have hFetch4 : e.fetch s4 = some i4 :=
    fetch_at_off e a.preset s4 (tailOff a.preset) i4 hLoad4 hfetch (by rw [hs4])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  let q0 := s0.mem.readSize .q (addr src)
  let q1 := s0.mem.readSize .q (addr (src + 8))
  let q2 := s0.mem.readSize .q (addr (src + 16))
  let q3 := s0.mem.readSize .q (addr (src + 24))
  let v0 : BitVec 128 := q1.setWidth 128 <<< 64 ||| q0.setWidth 128
  let v1 : BitVec 128 := q3.setWidth 128 <<< 64 ||| q2.setWidth 128
  have hrax4 : s4.regs.get .rax = addr src := by
    rw [hs4]; exact regs_set_same s3.regs .rax _
  have hs4_mem : s4.mem = s0.mem := by rw [hs4, hs3, hs2, hs1]
  have hs5 : s5 = { s4 with
      xmm := s4.xmm.set .x0 v0
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 4) } := by
    rw [hs5_raw]
    dsimp only [i4]
    rw [step_vload_dqu .x0 _ hLive4 rfl]
    have hEa : Ea.addr { base := some .rax } s4 (s4.rip + BitVec.ofNat 64 4) = addr src := by
      simp [Ea.addr, Ea.offset, hrax4]
    have hadd8 : addr src + 8 = addr (src + 8) :=
      addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s4.readMem128 (addr src) = v0 := by
      simp only [Cpu.readMem128, Cpu.readMem, hs4_mem, hadd8, q0, q1, v0]
    have hRip5 : s4.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
      rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip5]
  have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hLive4
  have hLoad5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5]; exact hLoad4

  -- Step 5: vload .dqu .x1 0x10(%rax)
  have hFetch5 : e.fetch s5 = some i5 :=
    fetch_at_off e a.preset s5 (tailOff a.preset + 4) i5 hLoad5 hfetch (by rw [hs5])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hrax5 : s5.regs.get .rax = addr src := by rw [hs5]; exact hrax4
  have hs5_mem : s5.mem = s0.mem := by rw [hs5, hs4_mem]
  have hs6 : s6 = { s5 with
      xmm := s5.xmm.set .x1 v1
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 9) } := by
    rw [hs6_raw]
    dsimp only [i5]
    rw [step_vload_dqu .x1 _ hLive5 rfl]
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    have hEa : Ea.addr { base := some .rax, disp := 0x10#64 } s5 (s5.rip + BitVec.ofNat 64 5) =
        addr (src + 16) := by
      simp [Ea.addr, Ea.offset, hrax5, hadd16]
    have hadd24 : addr (src + 16) + 8 = addr (src + 24) :=
      addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s5.readMem128 (addr (src + 16)) = v1 := by
      simp only [Cpu.readMem128, Cpu.readMem, hs5_mem, hadd24, q2, q3, v1]
    have hRip6 : s5.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 9) := by
      rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip6]
  have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
  have hLoad6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6]; exact hLoad5

  -- Step 6: vstore .dqu (%rdx), %x0
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit1 : Fits (a.out + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit2 : Fits (a.out + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit3 : Fits (a.out + 24) 8 := by unfold Fits at hOutFit ⊢; omega
  have hFetch6 : e.fetch s6 = some i6 :=
    fetch_at_off e a.preset s6 (tailOff a.preset + 9) i6 hLoad6 hfetch (by rw [hs6])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i6 s6 := ⟨_, rfl⟩
  have hrdx6 : s6.regs.get .rdx = addr a.out := by
    rw [hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide),
      hs3, Regs.get_set_ne _ _ _ _ (by decide),
      hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact hOutVal
  have hs6_x0 : s6.getXmm .x0 = v0 := by
    rw [hs6]
    change (s5.xmm.set .x1 v1).get .x0 = v0
    rw [Xmms.get_set_ne s5.xmm .x1 .x0 v1 (by decide), hs5]
    exact Xmms.get_set_same s4.xmm .x0 v0
  have hs6_mem : s6.mem = s0.mem := by rw [hs6, hs5_mem]
  let mem1 := (s0.mem.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1
  have hs7 : s7 = { s6 with
      mem := mem1
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 13) } := by
    rw [hs7_raw]
    dsimp only [i6]
    rw [step_vstore_dqu _ .x0 hLive6 rfl]
    have hEa : Ea.addr { base := some .rdx } s6 (s6.rip + BitVec.ofNat 64 4) = addr a.out := by
      simp [Ea.addr, Ea.offset, hrdx6]
    have hadd8 : addr a.out + 8 = addr (a.out + 8) :=
      addr_add_nat a.out 8 (by unfold Fits at hOutFit; omega)
    have hRip7 : s6.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (tailOff a.preset + 13) := by
      rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs6_x0, hRip7]
    simp only [Cpu.writeMem128, Cpu.writeMem, hs6_mem, hadd8, v0, xmm_lo64, xmm_hi64]
    rfl
  have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
  have hLoad7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hs7]
    have hnotW : ¬Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk64 : k.val < 2 ^ 64 :=
        Nat.lt_trans k.isLt (by rw [presetBytes_size]; cases a.preset <;> decide)
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk64, hts]
      exact k.isLt
    have hnot0 : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnot1 : ¬Within (a.out + 8) 8 (e.base + BitVec.ofNat 64 k.val) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    change mem1.read _ = _
    rw [writeMem_q_unchanged _ _ _ hOutFit1 _ hnot1, writeMem_q_unchanged _ _ _ hOutFit0 _ hnot0]
    exact (hload0.2 k).2

  -- Step 7: vstore .dqu 0x10(%rdx), %x1
  have hFetch7 : e.fetch s7 = some i7 :=
    fetch_at_off e a.preset s7 (tailOff a.preset + 13) i7 hLoad7 hfetch (by rw [hs7])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i7 s7 := ⟨_, rfl⟩
  have hrdx7 : s7.regs.get .rdx = addr a.out := by rw [hs7]; exact hrdx6
  have hs7_x1 : s7.getXmm .x1 = v1 := by
    simp only [hs7, Cpu.getXmm, hs6, Xmms.get_set_same]
  let mem2 := (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3
  have hs8 : s8 = { s7 with
      mem := mem2
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 18) } := by
    rw [hs8_raw]
    dsimp only [i7]
    rw [step_vstore_dqu _ .x1 hLive7 rfl]
    have hadd16 : addr a.out + 0x10#64 = addr (a.out + 16) :=
      addr_add_nat a.out 16 (by unfold Fits at hOutFit; omega)
    have hEa : Ea.addr { base := some .rdx, disp := 0x10#64 } s7 (s7.rip + BitVec.ofNat 64 5) =
        addr (a.out + 16) := by
      simp [Ea.addr, Ea.offset, hrdx7, hadd16]
    have hadd24 : addr (a.out + 16) + 8 = addr (a.out + 24) :=
      addr_add_nat (a.out + 16) 8 (by unfold Fits at hOutFit; omega)
    have hRip8 : s7.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      rw [hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs7_x1, hRip8]
    simp only [Cpu.writeMem128, Cpu.writeMem, hs7, hadd24, v1, xmm_lo64, xmm_hi64]
    rfl
  have hLive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hLive7
  have hLoad8 : bytesLoaded (presetBytes a.preset) e.base s8.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hs8]
    have hnotW : ¬Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk64 : k.val < 2 ^ 64 :=
        Nat.lt_trans k.isLt (by rw [presetBytes_size]; cases a.preset <;> decide)
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk64, hts]
      exact k.isLt
    have hnot2 : ¬Within (a.out + 16) 8 (e.base + BitVec.ofNat 64 k.val) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnot3 : ¬Within (a.out + 24) 8 (e.base + BitVec.ofNat 64 k.val) := fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    change mem2.read _ = _
    rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnot3, writeMem_q_unchanged _ _ _ hOutFit2 _ hnot2]
    have hk7 := (hLoad7.2 k).2
    rw [hs7] at hk7
    exact hk7

  -- Step 8: xorl %eax, %eax
  have hFetch8 : e.fetch s8 = some i8 :=
    fetch_at_off e a.preset s8 (tailOff a.preset + 18) i8 hLoad8 hfetch (by rw [hs8])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i8 s8 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with
      regs := s8.regs.set .rax 0#64
      flags := Flags.logic .d 0#64 (s8.oracle.bits s8.oracle.cursor) s8.flags
      oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 20) } := by
    rw [hs9_raw]
    dsimp only [i8]
    rw [step_xor_reg_reg .d .rax .rax hLive8]
    have hRip9 : s8.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
      rw [hs8, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip9]
  have hLive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hLive8
  have hLoad9 : bytesLoaded (presetBytes a.preset) e.base s9.mem := by rw [hs9]; exact hLoad8

  -- Step 9: ret
  have hFetch9 : e.fetch s9 = some i9 :=
    fetch_at_off e a.preset s9 (tailOff a.preset + 20) i9 hLoad9 hfetch (by rw [hs9])
      (by cases a.preset <;> simp [instrAt, off2, off3, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i9 s9 := ⟨_, rfl⟩
  have hs9_rsp : s9.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs9, Regs.get_set_ne _ _ _ _ (by decide), hs8, hs7, hs6, hs5,
      hs4, Regs.get_set_ne _ _ _ _ (by decide),
      hs3, Regs.get_set_ne _ _ _ _ (by decide),
      hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs9_mem : s9.mem = mem2 := by rw [hs9, hs8]
  have hRspNotOut : ∀ j < 8, ¬Within a.out 32 (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      have hb8 : e.bound = 8 := by rw [hbound]; rfl
      rw [hb8]
      have hsub : s0.regs.get .rsp + BitVec.ofNat 64 j -
          (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hst).2.2 hw
  have hs9_retSlot : s9.mem.readSize .q (s9.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
    rw [hs9_rsp, hs9_mem]
    have hread_eq : ∀ j < 8, mem2.read (s0.regs.get .rsp + BitVec.ofNat 64 j) =
        s0.mem.read (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hnw := hRspNotOut j hj
      have hnot0 : ¬Within a.out 8 (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot1 : ¬Within (a.out + 8) 8 (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot2 : ¬Within (a.out + 16) 8 (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot3 : ¬Within (a.out + 24) 8 (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2, mem1]
      rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnot3,
        writeMem_q_unchanged _ _ _ hOutFit2 _ hnot2,
        writeMem_q_unchanged _ _ _ hOutFit1 _ hnot1,
        writeMem_q_unchanged _ _ _ hOutFit0 _ hnot0]
    simpa [Mem.readSize] using readN_eq_of_agree mem2 s0.mem (s0.regs.get .rsp) 8 (Nat.le_refl 8) 0 (by simpa using hread_eq)
  have hcanon9 : canonical (s9.readMem .q (s9.regs.get .rsp)) = true := by
    change canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true
    rw [hs9_retSlot]
    exact hadm.returnCanonical
  have hs10 : s10 = { s9.setReg .q .rsp (s9.regs.get .rsp + 8) with
      rip := s0.mem.readSize .q (s0.regs.get .rsp) } := by
    rw [hs10_raw]
    dsimp only [i9]
    rw [step_ret_taken hLive9 hcanon9]
    change _ = { s9.setReg .q .rsp (s9.regs.get .rsp + 8) with rip := s0.mem.readSize .q (s0.regs.get .rsp) }
    simp only [Cpu.readMem, hs9_retSlot]

  let trace : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3 a.preset),
     (s4.rip, i4), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)]
  have hrun9 : Run e.fetch s9 [(s9.rip, i9)] s10 :=
    .step hLive9 hFetch9 (hs10_raw ▸ .nil s10)
  have hrun8 : Run e.fetch s8 [(s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive8 hFetch8 (hs9_raw ▸ hrun9)
  have hrun7 : Run e.fetch s7 [(s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive7 hFetch7 (hs8_raw ▸ hrun8)
  have hrun6 : Run e.fetch s6 [(s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive6 hFetch6 (hs7_raw ▸ hrun7)
  have hrun5 : Run e.fetch s5 [(s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive5 hFetch5 (hs6_raw ▸ hrun6)
  have hrun4 : Run e.fetch s4 [(s4.rip, i4), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive4 hFetch4 (hs5_raw ▸ hrun5)
  have hrun3 : Run e.fetch s3 [(s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive3 hFetch3 (hs4_raw ▸ hrun4)
  have hrun2 : Run e.fetch s2 [(s2.rip, i2), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive2 hFetch2 (hs3_raw ▸ hrun3)
  have hrun1 : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8), (s9.rip, i9)] s10 :=
    .step hLive1 hFetch1 (hs2_raw ▸ hrun2)
  have hrun : Run e.fetch s0 trace s10 :=
    .step hLive0 hFetch0 (hs1_raw ▸ hrun1)
  have hcl : closes 0 trace = true := by dsimp only [trace, closes, isReturn, isCall]; rfl

  have hs10_mem : s10.mem = mem2 := by rw [hs10, Cpu.setReg, hs9_mem]
  have hs10_rax : s10.regs.get .rax = 0#64 := by
    rw [hs10, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide), hs9, regs_set_same s8.regs .rax 0#64]
  have hs10_df : s10.flags.df = false := by
    rw [hs10, Cpu.setReg, hs9, Flags.logic, hs8, hs7, hs6, hs5, hs4, hs3]
    unfold Flags.shiftFlags
    simp [hs2, Flags.logic, hs1]; exact hadm.direction
  have hret : Returned e s10 := by
    refine ⟨by rw [hs10], by rw [hs10, Cpu.setReg, Regs.get_set_same, hs9_rsp]; rfl, ?_, hs10_df⟩
    intro g hg
    have hne_rsp : g ≠ .rsp := by
      rcases List.mem_cons.mp hg with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      cases h
    have hne_rax : g ≠ .rax := by
      rcases List.mem_cons.mp hg with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      cases h
    have hne_rcx : g ≠ .rcx := by
      rcases List.mem_cons.mp hg with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      rcases List.mem_cons.mp h with rfl | h
      · decide
      cases h
    rw [hs10, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne_rsp.symm,
      hs9, Regs.get_set_ne _ _ _ _ hne_rax.symm, hs8, hs7, hs6, hs5,
      hs4, Regs.get_set_ne _ _ _ _ hne_rax.symm,
      hs3, Regs.get_set_ne _ _ _ _ hne_rcx.symm,
      hs2, Regs.get_set_ne _ _ _ _ hne_rcx.symm,
      hs1, Regs.get_set_ne _ _ _ _ hne_rcx.symm]

  -- Post-memory proofs
  have hResult : spec.result m a (fnProject e s10 trace).status (fnProject e s10 trace).after := by
    refine ⟨by simp [fnProject, hs10_rax, Status.OK], ?_⟩
    intro i
    have hi32 : i.val < 32 := by rw [← randaoMixBytes_size m a]; exact i.isLt
    have hbyte_ref := randaoMixBytes_get m a ⟨i.val, hi32⟩
    dsimp only at hbyte_ref
    change byteAt s10.mem.read (a.out + i.val) = (randaoMixBytes m a)[i.val]'i.isLt
    rw [hbyte_ref]
    have hmem_byte : s10.mem.read (addr (a.out + i.val)) = s0.mem.read (addr (src + i.val)) := by
      rw [hs10_mem]
      dsimp only [mem2, mem1]
      by_cases hi8 : i.val < 8
      · have hnw1 : ¬Within (a.out + 8) 8 (addr (a.out + i.val)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        have hnw2 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3,
          writeMem_q_unchanged _ _ _ hOutFit2 _ hnw2,
          writeMem_q_unchanged _ _ _ hOutFit1 _ hnw1,
          writeMem_q_inside _ _ _ hOutFit0 i.val hi8]
        exact readN_getByte s0.mem src hsrc_fit_q0 i.val hi8
      · by_cases hi16 : i.val < 16
        · have hnw2 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
          have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
          have heq : a.out + i.val = (a.out + 8) + (i.val - 8) := by omega
          have heqs : src + i.val = (src + 8) + (i.val - 8) := by omega
          rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3,
            writeMem_q_unchanged _ _ _ hOutFit2 _ hnw2, heq,
            writeMem_q_inside _ _ _ hOutFit1 (i.val - 8) (by omega), heqs]
          exact readN_getByte s0.mem (src + 8) hsrc_fit_q1 (i.val - 8) (by omega)
        · by_cases hi24 : i.val < 24
          · have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
              unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
            have heq : a.out + i.val = (a.out + 16) + (i.val - 16) := by omega
            have heqs : src + i.val = (src + 16) + (i.val - 16) := by omega
            rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3, heq,
              writeMem_q_inside _ _ _ hOutFit2 (i.val - 16) (by omega), heqs]
            exact readN_getByte s0.mem (src + 16) hsrc_fit_q2 (i.val - 16) (by omega)
          · have heq : a.out + i.val = (a.out + 24) + (i.val - 24) := by omega
            have heqs : src + i.val = (src + 24) + (i.val - 24) := by omega
            rw [heq, writeMem_q_inside _ _ _ hOutFit3 (i.val - 24) (by omega), heqs]
            exact readN_getByte s0.mem (src + 24) hsrc_fit_q3 (i.val - 24) (by omega)
    have hm1 := hadm.memory (addr (src + i.val))
    simp only [byteAt]
    rw [hmem_byte, hm1]

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Lantern.Proofs.X86_64.Contract.stack e p → (fnProject e s10 trace).after p = m p := by
    intro p hnw _ _
    have hnot0 : ¬Within a.out 8 p := fun h => hnw (show Within a.out 32 p by unfold Within at h ⊢; omega)
    have hnot1 : ¬Within (a.out + 8) 8 p := fun h => hnw (show Within a.out 32 p by unfold Within at h ⊢; omega)
    have hnot2 : ¬Within (a.out + 16) 8 p := fun h => hnw (show Within a.out 32 p by unfold Within at h ⊢; omega)
    have hnot3 : ¬Within (a.out + 24) 8 p := fun h => hnw (show Within a.out 32 p by unfold Within at h ⊢; omega)
    change s10.mem.read p = m p
    rw [hs10_mem]
    dsimp only [mem2, mem1]
    rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnot3,
      writeMem_q_unchanged _ _ _ hOutFit2 _ hnot2,
      writeMem_q_unchanged _ _ _ hOutFit1 _ hnot1,
      writeMem_q_unchanged _ _ _ hOutFit0 _ hnot0]
    exact hadm.memory p

  -- Trace projection: reads, writes, calls, stack, steps
  have hobs : observe s0 (trace.map Prod.snd) =
      [(s0, i0), (s1, i1 a.preset), (s2, i2), (s3, i3 a.preset), (s4, i4),
       (s5, i5), (s6, i6), (s7, i7), (s8, i8), (s9, i9)] := by
    simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
      ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hRetFilt : fnDataBytes e false [(s9, i9)] = [] :=
    fnRet_filtered_ok e s9 (by omega) (by omega) hs9_rsp
  have hacc0 : fnAccessOf i0 s0 = [⟨false, addr a.epoch, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
      i0, s0, hEpochVal]
  have hacc1 : fnAccessOf (i1 a.preset) s1 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i1]
  have hacc2 : fnAccessOf i2 s2 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i2]
  have hacc3 : fnAccessOf (i3 a.preset) s3 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, i3]
  have hacc4 : fnAccessOf i4 s4 = [⟨false, addr src, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i4, hrax4]
  have hacc5 : fnAccessOf i5 s5 = [⟨false, addr (src + 16), 16⟩] := by
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i5, hrax5, hadd16]
  have hacc6 : fnAccessOf i6 s6 = [⟨true, addr a.out, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i6, hrdx6]
  have hacc7 : fnAccessOf i7 s7 = [⟨true, addr (a.out + 16), 16⟩] := by
    have hadd16 : addr a.out + 0x10#64 = addr (a.out + 16) :=
      addr_add_nat a.out 16 (by unfold Fits at hOutFit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i7, hrdx7, hadd16]
  have hacc8 : fnAccessOf i8 s8 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i8]
  have hacc9 : fnAccessOf i9 s9 = [⟨false, s9.regs.get .rsp, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, i9]

  have hReadsEq : (fnProject e s10 trace).reads =
      ((List.range 8).map (fun j => addr (a.epoch + j)) ++
       (List.range 16).map (fun j => addr (src + j)) ++
       (List.range 16).map (fun j => addr (src + 16 + j))).filter (pubFilter e) := by
    have hSplit :
        observe s0 (trace.map Prod.snd) =
          [(s0, i0), (s1, i1 a.preset), (s2, i2), (s3, i3 a.preset), (s4, i4),
           (s5, i5), (s6, i6), (s7, i7), (s8, i8)] ++ [(s9, i9)] := by
      rw [hobs]; rfl
    change fnDataBytes e false (observe s0 (trace.map Prod.snd)) = _
    rw [hSplit, fnDataBytes_append, hRetFilt, List.append_nil]
    have hmapE : (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) =
        (List.range 8).map (fun j => addr (a.epoch + j)) := by
      apply List.map_congr_left
      intro j hj
      exact addr_add_nat a.epoch j (by unfold Fits at hEpochFit; have := List.mem_range.mp hj; omega)
    have hmapS0 : (List.range 16).map (fun j => addr src + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (src + j)) := by
      apply List.map_congr_left
      intro j hj
      exact addr_add_nat src j (by unfold Fits at hsrc_fit; have := List.mem_range.mp hj; omega)
    have hmapS1 : (List.range 16).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (src + 16 + j)) := by
      apply List.map_congr_left
      intro j hj
      exact addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; have := List.mem_range.mp hj; omega)
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
      DataAccess.addresses]
    unfold pubFilter
    rw [hmapE, hmapS0, hmapS1]

  have hWritesEq : (fnProject e s10 trace).writes =
      ((List.range 16).map (fun j => addr (a.out + j)) ++
       (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e) := by
    change fnDataBytes e true (observe s0 (trace.map Prod.snd)) = _
    rw [hobs]
    have hmapO0 : (List.range 16).map (fun j => addr a.out + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.out + j)) := by
      apply List.map_congr_left
      intro j hj
      exact addr_add_nat a.out j (by unfold Fits at hOutFit; have := List.mem_range.mp hj; omega)
    have hmapO1 : (List.range 16).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.out + 16 + j)) := by
      apply List.map_congr_left
      intro j hj
      exact addr_add_nat (a.out + 16) j (by unfold Fits at hOutFit; have := List.mem_range.mp hj; omega)
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9,
      DataAccess.addresses]
    unfold pubFilter
    rw [hmapO0, hmapO1]

  have hReadsPerm : ∀ p ∈ (fnProject e s10 trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
    · have hadd : addr (a.epoch + j) = addr a.epoch + BitVec.ofNat 64 j := (addr_add_nat a.epoch j (by unfold Fits at hEpochFit; omega)).symm
      rw [hadd]; exact Or.inl (Or.inr (within_of_add hEpochFit hj))
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (src + j)) := by
        have hlt : src + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        dsimp only [src] at *; omega
      exact Or.inl (Or.inl hw)
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (src + 16 + j)) := by
        have hlt : src + 16 + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        dsimp only [src] at *; omega
      exact Or.inl (Or.inl hw)

  have hWritesPerm : ∀ p ∈ (fnProject e s10 trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
    · have hadd : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := (addr_add_nat a.out j (by unfold Fits at hOutFit; omega)).symm
      rw [hadd]; exact Or.inl (within_of_add hOutFit (by omega))
    · have hw : Within a.out 32 (addr (a.out + 16 + j)) := by
        have hlt : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hOutFit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      exact Or.inl hw

  have hCalls : (fnProject e s10 trace).calls = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

  have hStack : (fnProject e s10 trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hstk : (fnProject e s10 trace).stack = 8 := by
      have hrsp8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      apply stackUse_eq_of_const e (observe s0 (trace.map Prod.snd)) 8
      · intro x hx
        rw [hobs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrsp8
        · rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs7, hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs8, hs7, hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp8
        · rw [hs9_rsp]; exact hrsp8
      · rw [hobs]; simp
    rw [hstk]; exact Nat.le_refl 8

  have hSteps : (fnProject e s10 trace).steps = 10 := rfl

  refine ⟨s10, trace, hrun, hcl, ?_, hret, hReadsEq, hWritesEq, hCalls, rfl, hSteps⟩
  exact
    { result := hResult
      writes := hWritesPerm
      reads := hReadsPerm
      unchanged := hUnchanged
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCalls] at hc; cases hc
      stack := hStack
      steps := by rw [hSteps]; exact Nat.le_refl 10
      effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨himg, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent himg hadm hbound
  refine ⟨⟨f, fnProject e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨himg1, hadm1, hb1⟩ ⟨himg2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 himg1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 himg2 hadm2 hb2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁' hcl₁' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂' hcl₂' hr₂ hc₂
  rw [hproj₁, hproj₂]
  have hEpochEq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.epoch + j) = byteAt m₂ (a.epoch + j) := by
      intro j hj
      have hfit : Fits a.epoch 8 := hent1.2.2.2.1
      have hw : Within a.epoch 8 (addr (a.epoch + j)) := by
        rw [← addr_add_nat a.epoch j (by unfold Fits at hfit; omega)]
        exact within_of_add hfit hj
      have hm := hnonsec (addr (a.epoch + j)) (Or.inr hw) (fun h => h)
      simp only [byteAt, hm]
    exact readLE_eq_of_bytes m₁ m₂ a.epoch 8 0 (by simpa using hbytes)
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, hstp₁.trans hstp₂.symm⟩
  · rw [hrds₁, hrds₂, hEpochEq, hpf]
  · rw [hwrs₁, hwrs₂, hpf]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes1
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.epoch)).set .rdx (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 32 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes1.size }
  let e : Env :=
    { base := base
      textSize := bytes1.size
      fetch := fetchAt bytes1 (instrAt .minimal) base
      loaded := bytesLoaded bytes1 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes1 base mem :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  refine ⟨e, mem.read, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide,
      by decide, by unfold Fits a; decide,
      by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes; decide),
      Or.inr (by unfold a; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, GetRandaoMix.argsList, a, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h <;> rw [h] <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => simp [e, cpu, regs, argsList, GetRandaoMix.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 1 => simp [e, cpu, regs, argsList, GetRandaoMix.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 2 => simp [e, cpu, regs, argsList, GetRandaoMix.argsList, a, sysvArgRegs, Regs.get_set_same]
          | n + 3 => exfalso; revert hi; simp [argsList, GetRandaoMix.argsList]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr : mem.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 40
            bv_omega
          · intro hr
            rcases hr with h1 | h2
            · change Within 0x100000 0x1be8 p at h1
              unfold Within at h1
              bv_omega
            · change Within 0x200000 8 p at h2
              unfold Within at h2
              bv_omega
          · change ¬Within 0x300000 32 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within 0x300000 32 p at hp
          change ¬(p - 0x10000#64).toNat < 40
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_get_randao_mix
