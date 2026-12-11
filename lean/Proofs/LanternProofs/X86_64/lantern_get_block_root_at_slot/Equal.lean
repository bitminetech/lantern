import LanternReference.GetBlockRootAtSlot
import LanternModels.X86_64.lantern_get_block_root_at_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_block_root_at_slot` (`fork` object, 73/67 bytes, presets
`mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_block_root_at_slot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_block_root_at_slot
open Lantern.Reference
open Lantern.Reference.GetBlockRootAtSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBlockRootAtSlot.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetBlockRootAtSlot.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 17

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = match p with | .mainnet => 73 | .minimal => 67 := by
  cases p <;> decide

private def offJA : Preset → Nat
  | .mainnet => 0x19
  | .minimal => 0x16

private def offAnd : Preset → Nat
  | .mainnet => 0x1b
  | .minimal => 0x18

private def tailOff : Preset → Nat
  | .mainnet => 0x22
  | .minimal => 0x1c

private def errOff : Preset → Nat
  | .mainnet => 0x43
  | .minimal => 0x3d

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 0x30#64 }), 4⟩
private def i2 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
private def i3 (p : Preset) : Instr :=
  ⟨.jcc .ae (match p with | .mainnet => 0x37#64 | .minimal => 0x31#64), 2⟩
private def i4 : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
private def i5 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rcx), 3⟩
private def i6 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .r9) (.imm (BitVec.ofNat 64 (slotsPerHistoricalRoot p))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private def i7 (p : Preset) : Instr :=
  ⟨.jcc .a (match p with | .mainnet => 0x28#64 | .minimal => 0x25#64), 2⟩
private def i8 (p : Preset) : Instr :=
  ⟨.bin .and .q (.reg .rcx) (.imm (BitVec.ofNat 64 (slotsPerHistoricalRoot p - 1))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private def i9 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩
private def i10 : Instr :=
  ⟨.lea .q .rax { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 beaconStateBlockRootsOffset }, 8⟩
private def i11 : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private def i12 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private def i13 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private def i14 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 0x10#64 } .x1, 5⟩
private def i15 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i16 : Instr := ⟨.ret, 1⟩
private def iErr0 : Instr := ⟨.mov .d (.reg .rax) (.imm 2#64), 5⟩
private def iErr1 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  if off = 0 then some i0
  else if off = 3 then some i1
  else if off = 7 then some i2
  else if off = 10 then some (i3 p)
  else if off = 12 then some i4
  else if off = 15 then some i5
  else if off = 18 then some (i6 p)
  else if off = offJA p then some (i7 p)
  else if off = offAnd p then some (i8 p)
  else if off = tailOff p then some i9
  else if off = tailOff p + 4 then some i10
  else if off = tailOff p + 12 then some i11
  else if off = tailOff p + 16 then some i12
  else if off = tailOff p + 21 then some i13
  else if off = tailOff p + 25 then some i14
  else if off = tailOff p + 30 then some i15
  else if off = tailOff p + 32 then some i16
  else if off = errOff p then some iErr0
  else if off = errOff p + 5 then some iErr1
  else none

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

/-- Data accesses extending `Lantern.Models.X86_64.dataAccesses` with 16-byte `movdqu`
loads (`vload`) and stores (`vstore`). -/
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

private theorem step_and_reg_imm (sz : Size) (r : GPR) (v : Val) {s : Cpu} {len : Nat}
    (h : Live s) :
    X86.step ⟨.bin .and sz (.reg r) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView sz (s.regs.get r)
          (Value.trunc sz (s.getReg sz r &&& Value.trunc sz v)))
        flags := Flags.logic sz (Value.trunc sz (s.getReg sz r &&& Value.trunc sz v))
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  simpa [Cpu.readOperand] using X86.step_and_reg_op sz r false (.imm v) h rfl

private theorem flags_logic_df (sz : Size) (v : Val) (b : Bool) (f : Flags) :
    (Flags.logic sz v b f).df = f.df := by
  simp [Flags.logic, Flags.fromResult]

private theorem flags_shiftFlags_df (op : ShiftKind) (sz : Size) (a b : Val) (cnt : Nat)
    (b0 b1 b2 : Bool) (f : Flags) :
    (Flags.shiftFlags op sz a b cnt b0 b1 b2 f).df = f.df := by
  unfold Flags.shiftFlags Flags.fromResult
  rfl

private theorem block_bounds (p : Preset) :
    beaconStateBlockRootsOffset + 32 * slotsPerHistoricalRoot p ≤ beaconStateMinBytes p ∧
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem mask_mod_eq (x : Nat) (p : Preset) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& BitVec.ofNat 64 (slotsPerHistoricalRoot p - 1)) =
      BitVec.ofNat 64 (x % slotsPerHistoricalRoot p) := by
  apply BitVec.eq_of_toNat_eq
  cases p
  · have hmod : x % 8192 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt x (by decide)) (by decide)
    simp only [slotsPerHistoricalRoot, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hmod, show (8192 - 1) % 2 ^ 64 = 2 ^ 13 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  · have hmod : x % 64 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt x (by decide)) (by decide)
    simp only [slotsPerHistoricalRoot, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hmod, show (64 - 1) % 2 ^ 64 = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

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

private theorem fnRet_filtered_ok (e : Env) (s : Cpu) (ins : Instr) (hret : ins = ⟨.ret, 1⟩)
    (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, ins)] = [] := by
  subst hret
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, accessOf] using
    (ret_accesses_filtered e s ⟨.ret, 1⟩ rfl hbound hbound_lt hrsp).1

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

private theorem step_jcc_ae (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ae d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, hcf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcf_f : s.flags.cf = false := by cases h : s.flags.cf <;> simp_all
    have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf_f, Cpu.setRipChecked, hcan hcf_f, Cpu.setRip]
    rw [heq, hcf_f]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_a (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : (!s.flags.cf && !s.flags.zf) = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .a d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf && !s.flags.zf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcond : (!s.flags.cf && !s.flags.zf) = true
  · have hcc : Cc.eval .a s.flags = true := hcond
    have heq : X86.step ⟨.jcc .a d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hcc, Cpu.setRipChecked, hcan hcond, Cpu.setRip]
    rw [heq, hcond]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcond_f : (!s.flags.cf && !s.flags.zf) = false := by
      cases hc : s.flags.cf <;> cases hz : s.flags.zf <;> simp_all
    have hcc : Cc.eval .a s.flags = false := hcond_f
    have heq : X86.step ⟨.jcc .a d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, hcc, Cpu.setRip]
    rw [heq, hcond_f]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem flags_sub_q_cf (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, uval_q]

private theorem flags_sub_q_a (a b : Val) (f : Flags) :
    (!(Flags.sub .q a b f).cf && !(Flags.sub .q a b f).zf) = decide (b.toNat < a.toNat) := by
  have hcf : (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := flags_sub_q_cf a b f
  have hzf : (Flags.sub .q a b f).zf = decide (a.toNat = b.toNat) := by
    simp only [Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, Value.isZero]
    by_cases heq : a = b
    · subst heq; simp [BitVec.sub_self]
    · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hnz : a - b ≠ 0#64 := fun h => heq (by
        have h0 : (a - b).toNat = 0 := by rw [h]; rfl
        rw [BitVec.toNat_sub] at h0
        apply BitVec.eq_of_toNat_eq
        have ha := a.isLt; have hb := b.isLt; omega)
      simp [hnz, hne]
  rw [hcf, hzf]
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬(b.toNat < a.toNat) := by omega
    simp [h1, h2]
  · by_cases h2 : a.toNat = b.toNat
    · simp [h2]
    · have h3 : b.toNat < a.toNat := by omega
      simp [h2, h3]; omega

private theorem stackUse_append_le (e : Env) (l1 l2 : List (Cpu × Instr)) (b : Nat)
    (h1 : ∀ x ∈ l1, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ b)
    (h2 : ∀ x ∈ l2, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ b) :
    stackUse e (l1 ++ l2) ≤ b := by
  apply stackUse_le_of_all
  intro x hx
  rcases List.mem_append.mp hx with hx1 | hx2
  · exact h1 x hx1
  · exact h2 x hx2

private theorem run_err_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (s : Cpu) (hlive : s.ms = none) (hmem : s.mem = e.cpu.mem)
    (hrip : s.rip = e.base + BitVec.ofNat 64 (errOff a.preset))
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hdf : s.flags.df = false)
    (hpres : ∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r) :
    ∃ f trace, Run e.fetch s trace f ∧ closes 0 trace = true ∧
      f.regs.get .rax = 2#64 ∧
      f.mem = e.cpu.mem ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.flags.df = false ∧
      (∀ r ∈ sysvCalleeSaved, f.regs.get r = e.cpu.regs.get r) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ obs, obs = observe s (trace.map Prod.snd) →
       fnDataBytes e false obs = [] ∧
       fnDataBytes e true obs = [] ∧
       calls e obs = [] ∧
       (∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8)) ∧
      trace.length = 2 := by
  rcases himg with ⟨hts, hfetch, hloaded, hentryOff, hvalid⟩
  have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by
    rw [hmem, ← hloaded]; exact hadm.loaded
  have hFetch0 : e.fetch s = some iErr0 :=
    fetch_at_off e a.preset s (errOff a.preset) iErr0 hload hfetch hrip
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff, errOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [errOff] <;> decide)
      (by cases a.preset <;> simp [errOff])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step iErr0 s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      regs := s.regs.set .rax 2#64
      rip := e.base + BitVec.ofNat 64 (errOff a.preset + 5) } := by
    rw [hs1_raw]
    dsimp only [iErr0]
    rw [step_mov_reg_imm .d .rax 2#64 hlive]
    have hRip1 : s.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (errOff a.preset + 5) := by
      rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hRip1]
    have hwv : Value.writeView .d (s.regs.get .rax) (Value.trunc .d 2#64) = 2#64 := by
      have : Value.trunc .d 2#64 = 2#64 := by decide
      rw [this]; rfl
    rw [hwv]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hlive
  have hLoad1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1]; exact hload
  have hFetch1 : e.fetch s1 = some iErr1 :=
    fetch_at_off e a.preset s1 (errOff a.preset + 5) iErr1 hLoad1 hfetch (by rw [hs1])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff, errOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [errOff] <;> decide)
      (by cases a.preset <;> simp [errOff])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step iErr1 s1 := ⟨_, rfl⟩
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsp
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, hmem]
  have hs1_retSlot : s1.mem.readSize .q (s1.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs1_rsp, hs1_mem]
  have hcanon1 : canonical (s1.readMem .q (s1.regs.get .rsp)) = true := by
    change canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true
    rw [hs1_retSlot]; exact hadm.returnCanonical
  have hs2 : s2 = { s1.setReg .q .rsp (e.cpu.regs.get .rsp + 8) with
      rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    rw [hs2_raw]
    dsimp only [iErr1]
    rw [step_ret_taken hLive1 hcanon1, hs1_rsp]
    change _ = { s1.setReg .q .rsp (e.cpu.regs.get .rsp + 8) with
        rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
    simp only [Cpu.readMem, ← hs1_rsp, hs1_retSlot]
  have hrun1 : Run e.fetch s1 [(s1.rip, iErr1)] s2 :=
    .step hLive1 hFetch1 (hs2_raw ▸ .nil s2)
  have hrun : Run e.fetch s [(s.rip, iErr0), (s1.rip, iErr1)] s2 :=
    .step hlive hFetch0 (hs1_raw ▸ hrun1)
  have hcl : closes 0 [(s.rip, iErr0), (s1.rip, iErr1)] = true := by
    dsimp only [closes, isReturn, isCall]; rfl
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hobs : observe s ([(s.rip, iErr0), (s1.rip, iErr1)].map Prod.snd) = [(s, iErr0), (s1, iErr1)] := by
    simp only [observe, List.map, ← hs1_raw]
  have hacc0 : fnAccessOf iErr0 s = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, iErr0]
  have hacc1 : fnAccessOf iErr1 s1 = [⟨false, s1.regs.get .rsp, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, iErr1]
  have hRetFilt : fnDataBytes e false [(s1, iErr1)] = [] :=
    fnRet_filtered_ok e s1 iErr1 rfl (by omega) (by omega) hs1_rsp
  have hReads : fnDataBytes e false [(s, iErr0), (s1, iErr1)] = [] := by
    rw [show [(s, iErr0), (s1, iErr1)] = [(s, iErr0)] ++ [(s1, iErr1)] from rfl,
      fnDataBytes_append, hRetFilt]
    simp [fnDataBytes, fnAccessList, hacc0]
  have hWrites : fnDataBytes e true [(s, iErr0), (s1, iErr1)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc0, hacc1]
  have hCalls : calls e [(s, iErr0), (s1, iErr1)] = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hrsp8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hStack : ∀ x ∈ [(s, iErr0), (s1, iErr1)],
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hrsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs1_rsp, hrsp8]; exact Nat.le_refl 8
  refine ⟨s2, [(s.rip, iErr0), (s1.rip, iErr1)], hrun, hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hs2, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_same]
  · rw [hs2, Cpu.setReg, hs1, hmem]
  · rw [hs2]; simp [Cpu.setReg, Value.writeView, Regs.get_set_same]
  · rw [hs2, Cpu.setReg, hs1]; exact hdf
  · intro r hr
    have hneRsp : r ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hneRax : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2, Cpu.setReg, Regs.get_set_ne _ _ _ _ hneRsp.symm, hs1, Regs.get_set_ne _ _ _ _ hneRax.symm]
    exact hpres r hr
  · rw [hs2]
  · intro obs hobsEq
    rw [hobsEq, hobs]
    exact ⟨hReads, hWrites, hCalls, hStack⟩

private theorem run_ok_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hStateFit : Fits a.state (beaconStateMinBytes a.preset))
    (hOutFit : Fits a.out 32)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (s8 : Cpu)
    (hs8_live : Live s8)
    (hs8_mem_eq : s8.mem = e.cpu.mem)
    (hs8_rip_eq : s8.rip = e.base + BitVec.ofNat 64 (offAnd a.preset))
    (hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs8_df_eq : s8.flags.df = false)
    (hs8_pres : ∀ r ∈ sysvCalleeSaved, s8.regs.get r = e.cpu.regs.get r)
    (hs8_rdi : s8.regs.get .rdi = addr a.state)
    (hs8_rdx : s8.regs.get .rdx = addr a.out)
    (hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 (u64At m a.slot)) :
    let slotVal := u64At m a.slot
    let idx := slotVal % slotsPerHistoricalRoot a.preset
    let src := a.state + beaconStateBlockRootsOffset + 32 * idx
    let q0 := e.cpu.mem.readN (addr src) 8
    let q1 := e.cpu.mem.readN (addr (src + 8)) 8
    let q2 := e.cpu.mem.readN (addr (src + 16)) 8
    let q3 := e.cpu.mem.readN (addr (src + 24)) 8
    let mem1 := (e.cpu.mem.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1
    let mem2 := (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3
    ∃ f trOk,
      Run e.fetch s8 trOk f ∧
      closes 0 trOk = true ∧
      f.regs.get .rax = 0#64 ∧
      f.mem = mem2 ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.flags.df = false ∧
      (∀ r ∈ sysvCalleeSaved, f.regs.get r = e.cpu.regs.get r) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ obs, obs = observe s8 (trOk.map Prod.snd) →
        fnDataBytes e false obs =
          ((List.range 16).map (fun j => addr (src + j)) ++
           (List.range 16).map (fun j => addr (src + 16 + j))).filter (pubFilter e) ∧
        fnDataBytes e true obs =
          ((List.range 16).map (fun j => addr (a.out + j)) ++
           (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e) ∧
        calls e obs = [] ∧
        (∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8)) ∧
      trOk.length = 9 := by
  rcases himg with ⟨hts, hfetch, _hloaded, _hentryOff, _hvalid⟩
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hrsp8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hLoad8 : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem_eq]; exact hload0
  let slotVal := u64At m a.slot
  have hSlotLt : slotVal < 2 ^ 64 := GetBlockRootAtSlot.u64At_lt m a.slot
  let idx := slotVal % slotsPerHistoricalRoot a.preset
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  have hidx_lt64 : idx < 2 ^ 64 := Nat.lt_trans hidx_lt (by cases a.preset <;> decide)
  -- Step 8: and $(N - 1), %rcx
  have hFetch8 : e.fetch s8 = some (i8 a.preset) :=
    fetch_at_off e a.preset s8 (offAnd a.preset) (i8 a.preset) hLoad8 hfetch hs8_rip_eq
      (by cases a.preset <;> simp [instrAt, offJA, offAnd])
      (by rw [presetBytes_size]; cases a.preset <;> simp [offAnd] <;> decide)
      (by cases a.preset <;> simp [offAnd])
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step (i8 a.preset) s8 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with
      regs := s8.regs.set .rcx (BitVec.ofNat 64 idx)
      flags := Flags.logic .q (BitVec.ofNat 64 idx) (s8.oracle.bits s8.oracle.cursor) s8.flags
      oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset) } := by
    rw [hs9_raw]
    dsimp only [i8]
    rw [step_and_reg_imm .q .rcx _ hs8_live]
    have hgc : s8.getReg .q .rcx = BitVec.ofNat 64 slotVal := (getReg_q s8 .rcx).trans hs8_rcx
    have hand : BitVec.ofNat 64 slotVal &&& Value.trunc .q (BitVec.ofNat 64 (slotsPerHistoricalRoot a.preset - 1)) =
        BitVec.ofNat 64 idx := by
      rw [trunc_q]
      exact mask_mod_eq slotVal a.preset hSlotLt
    have hRip9 : s8.rip + BitVec.ofNat 64 (match a.preset with | .mainnet => 7 | .minimal => 4) =
        e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs8_rip_eq]; cases a.preset <;> simp [offAnd, tailOff, BitVec.add_assoc] <;> decide
    rw [hgc, hand, hRip9]
    simp [Value.writeView]
  have hLive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hs8_live
  have hLoad9 : bytesLoaded (presetBytes a.preset) e.base s9.mem := by rw [hs9]; exact hLoad8
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9, Regs.get_set_ne _ _ _ _ (by decide), hs8_rsp]
  have hs9_df : s9.flags.df = false := by rw [hs9, flags_logic_df, hs8_df_eq]
  have hs9_pres : ∀ r ∈ sysvCalleeSaved, s9.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hneC : r ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs9, Regs.get_set_ne _ _ _ _ hneC.symm]; exact hs8_pres r hr
  have hs9_rdi : s9.regs.get .rdi = addr a.state := by rw [hs9, Regs.get_set_ne _ _ _ _ (by decide), hs8_rdi]
  have hs9_rdx : s9.regs.get .rdx = addr a.out := by rw [hs9, Regs.get_set_ne _ _ _ _ (by decide), hs8_rdx]
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, hs8_mem_eq]

  -- Step 9: shl $5, %rcx
  have hFetch9 : e.fetch s9 = some i9 :=
    fetch_at_off e a.preset s9 (tailOff a.preset) i9 hLoad9 hfetch (by rw [hs9])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i9 s9 := ⟨_, rfl⟩
  have hmul32_lt : 32 * idx < 2 ^ 64 := by
    have : slotsPerHistoricalRoot a.preset ≤ 8192 := by cases a.preset <;> decide
    omega
  have hs10_rcx_val : (BitVec.ofNat 64 idx <<< 5) = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hidx_lt64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [show (2 ^ 5 : Nat) = 32 by decide]; omega),
      Nat.mod_eq_of_lt hmul32_lt, Nat.mul_comm]
  have hs10 : s10 = { s9 with
      regs := s9.regs.set .rcx (BitVec.ofNat 64 (32 * idx))
      flags := Flags.shiftFlags .shl .q (BitVec.ofNat 64 idx) (BitVec.ofNat 64 (32 * idx)) 5
        (s9.oracle.bits s9.oracle.cursor)
        (s9.oracle.bits (s9.oracle.cursor + 1))
        (s9.oracle.bits (s9.oracle.cursor + 2)) s9.flags
      oracle := { s9.oracle with cursor := s9.oracle.cursor + 3 }
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 4) } := by
    rw [hs10_raw]
    dsimp only [i9]
    rw [step_shift_reg_nonzero .shl .q .rcx 5#8 hLive9 (by decide)]
    have hsc : Flags.shiftCount .q 5#8 = 5 := by decide
    have hrcx9 : s9.getReg .q .rcx = BitVec.ofNat 64 idx :=
      (getReg_q s9 .rcx).trans (by rw [hs9, Regs.get_set_same])
    have hRip10 : s9.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
      rw [hs9, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [hsc, hrcx9, trunc_q, hs10_rcx_val, hRip10]
    rfl
  have hLive10 : Live s10 := by change s10.ms = none; rw [hs10]; exact hLive9
  have hLoad10 : bytesLoaded (presetBytes a.preset) e.base s10.mem := by rw [hs10]; exact hLoad9
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs10, Regs.get_set_ne _ _ _ _ (by decide), hs9_rsp]
  have hs10_df : s10.flags.df = false := by rw [hs10, flags_shiftFlags_df, hs9_df]
  have hs10_pres : ∀ r ∈ sysvCalleeSaved, s10.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hneC : r ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs10, Regs.get_set_ne _ _ _ _ hneC.symm]; exact hs9_pres r hr
  have hrdi10 : s10.regs.get .rdi = addr a.state := by rw [hs10, Regs.get_set_ne _ _ _ _ (by decide), hs9_rdi]
  have hs10_rdx : s10.regs.get .rdx = addr a.out := by rw [hs10, Regs.get_set_ne _ _ _ _ (by decide), hs9_rdx]
  have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10, hs9_mem]

  -- Step 10: lea 0xb8(%rdi, %rcx, 1), %rax
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hrf := (block_bounds a.preset).1
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt
      omega
    dsimp only [src]; omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; omega
  have hFetch10 : e.fetch s10 = some i10 :=
    fetch_at_off e a.preset s10 (tailOff a.preset + 4) i10 hLoad10 hfetch (by rw [hs10])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i10 s10 := ⟨_, rfl⟩
  have hrcx10 : s10.regs.get .rcx = BitVec.ofNat 64 (32 * idx) := by
    rw [hs10, Regs.get_set_same]
  have hs11 : s11 = { s10 with
      regs := s10.regs.set .rax (addr src)
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 12) } := by
    rw [hs11_raw]
    dsimp only [i10]
    rw [step_lea .q .rax _ hLive10 rfl]
    have hOff : Ea.offset { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 beaconStateBlockRootsOffset } s10 (s10.rip + BitVec.ofNat 64 8) = addr src := by
      simp only [Ea.offset, Scale.toVal, hrdi10, hrcx10]
      apply BitVec.eq_of_toNat_eq
      have h1 : a.state < 2 ^ 64 := by unfold Fits at hStateFit; omega
      have h2 : beaconStateBlockRootsOffset < 2 ^ 64 := by decide
      have h4 : src < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt hmul32_lt, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4, src]
      omega
    have hRip11 : s10.rip + BitVec.ofNat 64 8 = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
      rw [hs10, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hOff, hRip11]
    simp [Value.writeView]
  have hLive11 : Live s11 := by change s11.ms = none; rw [hs11]; exact hLive10
  have hLoad11 : bytesLoaded (presetBytes a.preset) e.base s11.mem := by rw [hs11]; exact hLoad10
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11, Regs.get_set_ne _ _ _ _ (by decide), hs10_rsp]
  have hs11_df : s11.flags.df = false := by rw [hs11, hs10_df]
  have hs11_pres : ∀ r ∈ sysvCalleeSaved, s11.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hneA : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs11, Regs.get_set_ne _ _ _ _ hneA.symm]; exact hs10_pres r hr
  have hs11_rdx : s11.regs.get .rdx = addr a.out := by rw [hs11, Regs.get_set_ne _ _ _ _ (by decide), hs10_rdx]
  have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11, hs10_mem]

  -- Step 11: movdqu (%rax), %xmm0
  have hFetch11 : e.fetch s11 = some i11 :=
    fetch_at_off e a.preset s11 (tailOff a.preset + 12) i11 hLoad11 hfetch (by rw [hs11])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i11 s11 := ⟨_, rfl⟩
  have hrax11 : s11.regs.get .rax = addr src := by rw [hs11, Regs.get_set_same]
  let q0 := e.cpu.mem.readN (addr src) 8
  let q1 := e.cpu.mem.readN (addr (src + 8)) 8
  let v0 : BitVec 128 := q1.setWidth 128 <<< 64 ||| q0.setWidth 128
  have hs12 : s12 = { s11 with
      xmm := s11.xmm.set .x0 v0
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 16) } := by
    rw [hs12_raw]
    dsimp only [i11]
    rw [step_vload_dqu .x0 _ hLive11 rfl]
    have hEa : Ea.addr { base := some .rax } s11 (s11.rip + BitVec.ofNat 64 4) = addr src := by
      simp [Ea.addr, Ea.offset, hrax11]
    have hadd8 : addr src + 8 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s11.readMem128 (addr src) = v0 := by
      simp only [Cpu.readMem128, Cpu.readMem, Mem.readSize, Size.bytes, hs11_mem, hadd8, q0, q1, v0]
    have hRip12 : s11.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
      rw [hs11, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip12]
  have hLive12 : Live s12 := by change s12.ms = none; rw [hs12]; exact hLive11
  have hLoad12 : bytesLoaded (presetBytes a.preset) e.base s12.mem := by rw [hs12]; exact hLoad11
  have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs12, hs11_rsp]
  have hs12_df : s12.flags.df = false := by rw [hs12, hs11_df]
  have hs12_pres : ∀ r ∈ sysvCalleeSaved, s12.regs.get r = e.cpu.regs.get r := by intro r hr; rw [hs12]; exact hs11_pres r hr
  have hs12_rdx : s12.regs.get .rdx = addr a.out := by rw [hs12, hs11_rdx]
  have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12, hs11_mem]

  -- Step 12: movdqu 0x10(%rax), %xmm1
  have hFetch12 : e.fetch s12 = some i12 :=
    fetch_at_off e a.preset s12 (tailOff a.preset + 16) i12 hLoad12 hfetch (by rw [hs12])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i12 s12 := ⟨_, rfl⟩
  have hrax12 : s12.regs.get .rax = addr src := by rw [hs12, hrax11]
  let q2 := e.cpu.mem.readN (addr (src + 16)) 8
  let q3 := e.cpu.mem.readN (addr (src + 24)) 8
  let v1 : BitVec 128 := q3.setWidth 128 <<< 64 ||| q2.setWidth 128
  have hs13 : s13 = { s12 with
      xmm := s12.xmm.set .x1 v1
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 21) } := by
    rw [hs13_raw]
    dsimp only [i12]
    rw [step_vload_dqu .x1 _ hLive12 rfl]
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    have hEa : Ea.addr { base := some .rax, disp := 0x10#64 } s12 (s12.rip + BitVec.ofNat 64 5) =
        addr (src + 16) := by
      simp [Ea.addr, Ea.offset, hrax12, hadd16]
    have hadd24 : addr (src + 16) + 8 = addr (src + 24) :=
      addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s12.readMem128 (addr (src + 16)) = v1 := by
      simp only [Cpu.readMem128, Cpu.readMem, Mem.readSize, Size.bytes, hs12_mem, hadd24, q2, q3, v1]
    have hRip13 : s12.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 21) := by
      rw [hs12, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip13]
  have hLive13 : Live s13 := by change s13.ms = none; rw [hs13]; exact hLive12
  have hLoad13 : bytesLoaded (presetBytes a.preset) e.base s13.mem := by rw [hs13]; exact hLoad12
  have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13, hs12_rsp]
  have hs13_df : s13.flags.df = false := by rw [hs13, hs12_df]
  have hs13_pres : ∀ r ∈ sysvCalleeSaved, s13.regs.get r = e.cpu.regs.get r := by intro r hr; rw [hs13]; exact hs12_pres r hr
  have hrdx13 : s13.regs.get .rdx = addr a.out := by rw [hs13, hs12_rdx]
  have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13, hs12_mem]

  -- Step 13: movdqu %xmm0, (%rdx)
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit1 : Fits (a.out + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit2 : Fits (a.out + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit3 : Fits (a.out + 24) 8 := by unfold Fits at hOutFit ⊢; omega
  have hFetch13 : e.fetch s13 = some i13 :=
    fetch_at_off e a.preset s13 (tailOff a.preset + 21) i13 hLoad13 hfetch (by rw [hs13])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i13 s13 := ⟨_, rfl⟩
  have hs13_x0 : s13.getXmm .x0 = v0 := by
    rw [hs13]
    change (s12.xmm.set .x1 v1).get .x0 = v0
    rw [Xmms.get_set_ne s12.xmm .x1 .x0 v1 (by decide), hs12]
    exact Xmms.get_set_same s11.xmm .x0 v0
  let mem1 := (e.cpu.mem.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1
  have hs14 : s14 = { s13 with
      mem := mem1
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 25) } := by
    rw [hs14_raw]
    dsimp only [i13]
    rw [step_vstore_dqu _ .x0 hLive13 rfl]
    have hEa : Ea.addr { base := some .rdx } s13 (s13.rip + BitVec.ofNat 64 4) = addr a.out := by
      simp [Ea.addr, Ea.offset, hrdx13]
    have hadd8 : addr a.out + 8 = addr (a.out + 8) := addr_add_nat a.out 8 (by unfold Fits at hOutFit; omega)
    have hRip14 : s13.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (tailOff a.preset + 25) := by
      rw [hs13, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs13_x0, hRip14]
    simp only [Cpu.writeMem128, Cpu.writeMem, hs13_mem, hadd8, v0, xmm_lo64, xmm_hi64]
    rfl
  have hLive14 : Live s14 := by change s14.ms = none; rw [hs14]; exact hLive13
  have hLoad14 : bytesLoaded (presetBytes a.preset) e.base s14.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hs14]
    have hnotW : ¬Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk64 : k.val < 2 ^ 64 :=
        Nat.lt_trans k.isLt (by rw [presetBytes_size]; cases a.preset <;> decide)
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hts]
      exact k.isLt
    have hnot0 : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) :=
      fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnot1 : ¬Within (a.out + 8) 8 (e.base + BitVec.ofNat 64 k.val) :=
      fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    change mem1.read _ = _
    rw [writeMem_q_unchanged _ _ _ hOutFit1 _ hnot1, writeMem_q_unchanged _ _ _ hOutFit0 _ hnot0]
    exact (hload0.2 k).2
  have hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs14, hs13_rsp]
  have hs14_df : s14.flags.df = false := by rw [hs14, hs13_df]
  have hs14_pres : ∀ r ∈ sysvCalleeSaved, s14.regs.get r = e.cpu.regs.get r := by intro r hr; rw [hs14]; exact hs13_pres r hr
  have hrdx14 : s14.regs.get .rdx = addr a.out := by rw [hs14]; exact hrdx13

  -- Step 14: movdqu %xmm1, 0x10(%rdx)
  have hFetch14 : e.fetch s14 = some i14 :=
    fetch_at_off e a.preset s14 (tailOff a.preset + 25) i14 hLoad14 hfetch (by rw [hs14])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step i14 s14 := ⟨_, rfl⟩
  have hs14_x1 : s14.getXmm .x1 = v1 := by
    simp only [hs14, Cpu.getXmm, hs13, Xmms.get_set_same]
  let mem2 := (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3
  have hs15 : s15 = { s14 with
      mem := mem2
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 30) } := by
    rw [hs15_raw]
    dsimp only [i14]
    rw [step_vstore_dqu _ .x1 hLive14 rfl]
    have hadd16 : addr a.out + 0x10#64 = addr (a.out + 16) :=
      addr_add_nat a.out 16 (by unfold Fits at hOutFit; omega)
    have hEa : Ea.addr { base := some .rdx, disp := 0x10#64 } s14 (s14.rip + BitVec.ofNat 64 5) =
        addr (a.out + 16) := by
      simp [Ea.addr, Ea.offset, hrdx14, hadd16]
    have hadd24 : addr (a.out + 16) + 8 = addr (a.out + 24) :=
      addr_add_nat (a.out + 16) 8 (by unfold Fits at hOutFit; omega)
    have hRip15 : s14.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 30) := by
      rw [hs14, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs14_x1, hRip15]
    simp only [Cpu.writeMem128, Cpu.writeMem, hs14, hadd24, v1, xmm_lo64, xmm_hi64]
    rfl
  have hLive15 : Live s15 := by change s15.ms = none; rw [hs15]; exact hLive14
  have hLoad15 : bytesLoaded (presetBytes a.preset) e.base s15.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hs15]
    have hnotW : ¬Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk64 : k.val < 2 ^ 64 :=
        Nat.lt_trans k.isLt (by rw [presetBytes_size]; cases a.preset <;> decide)
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hts]
      exact k.isLt
    have hnot2 : ¬Within (a.out + 16) 8 (e.base + BitVec.ofNat 64 k.val) :=
      fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnot3 : ¬Within (a.out + 24) 8 (e.base + BitVec.ofNat 64 k.val) :=
      fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    change mem2.read _ = _
    rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnot3, writeMem_q_unchanged _ _ _ hOutFit2 _ hnot2]
    have hk14 := (hLoad14.2 k).2
    rw [hs14] at hk14
    exact hk14
  have hs15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs15, hs14_rsp]
  have hs15_df : s15.flags.df = false := by rw [hs15, hs14_df]
  have hs15_pres : ∀ r ∈ sysvCalleeSaved, s15.regs.get r = e.cpu.regs.get r := by intro r hr; rw [hs15]; exact hs14_pres r hr

  -- Step 15: xor %eax, %eax
  have hFetch15 : e.fetch s15 = some i15 :=
    fetch_at_off e a.preset s15 (tailOff a.preset + 30) i15 hLoad15 hfetch (by rw [hs15])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s16, hs16_raw⟩ : ∃ s16, s16 = X86.step i15 s15 := ⟨_, rfl⟩
  have hs16 : s16 = { s15 with
      regs := s15.regs.set .rax 0#64
      flags := Flags.logic .d 0#64 (s15.oracle.bits s15.oracle.cursor) s15.flags
      oracle := { s15.oracle with cursor := s15.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 (tailOff a.preset + 32) } := by
    rw [hs16_raw]
    dsimp only [i15]
    rw [step_xor_reg_reg .d .rax .rax hLive15]
    have hRip16 : s15.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 (tailOff a.preset + 32) := by
      rw [hs15, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip16]
  have hLive16 : Live s16 := by change s16.ms = none; rw [hs16]; exact hLive15
  have hLoad16 : bytesLoaded (presetBytes a.preset) e.base s16.mem := by rw [hs16]; exact hLoad15
  have hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs16, Regs.get_set_ne _ _ _ _ (by decide), hs15_rsp]
  have hs16_df : s16.flags.df = false := by rw [hs16, flags_logic_df, hs15_df]
  have hs16_pres : ∀ r ∈ sysvCalleeSaved, s16.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hneA : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs16, Regs.get_set_ne _ _ _ _ hneA.symm]; exact hs15_pres r hr
  have hs16_mem : s16.mem = mem2 := by rw [hs16, hs15]

  -- Step 16: ret
  have hFetch16 : e.fetch s16 = some i16 :=
    fetch_at_off e a.preset s16 (tailOff a.preset + 32) i16 hLoad16 hfetch (by rw [hs16])
      (by cases a.preset <;> simp [instrAt, offJA, offAnd, tailOff])
      (by rw [presetBytes_size]; cases a.preset <;> simp [tailOff] <;> decide)
      (by cases a.preset <;> simp [tailOff])
  obtain ⟨s17, hs17_raw⟩ : ∃ s17, s17 = X86.step i16 s16 := ⟨_, rfl⟩
  have hRspNotOut : ∀ j < 8, ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Lantern.Proofs.X86_64.Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [hb8]
      have hsub : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        rw [show e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp from by
          rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]]
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hst).2.2 hw
  have hs16_retSlot : s16.mem.readSize .q (s16.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs16_rsp, hs16_mem]
    have hread_eq : ∀ j < 8, mem2.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hnw := hRspNotOut j hj
      have hnw0 : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw1 : ¬Within (a.out + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw2 : ¬Within (a.out + 16) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnw3 : ¬Within (a.out + 24) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2, mem1]
      rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3,
        writeMem_q_unchanged _ _ _ hOutFit2 _ hnw2,
        writeMem_q_unchanged _ _ _ hOutFit1 _ hnw1,
        writeMem_q_unchanged _ _ _ hOutFit0 _ hnw0]
    dsimp only [Mem.readSize, Size.bytes]
    have hagree : mem2.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 0) 8 =
        e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 0) 8 :=
      readN_eq_of_agree mem2 e.cpu.mem (e.cpu.regs.get .rsp) 8 (Nat.le_refl 8) 0 (fun j hj => by rw [Nat.zero_add]; exact hread_eq j hj)
    simpa [BitVec.add_zero] using hagree
  have hcanon16 : canonical (s16.readMem .q (s16.regs.get .rsp)) = true := by
    change canonical (s16.mem.readSize .q (s16.regs.get .rsp)) = true
    rw [hs16_retSlot]; exact hadm.returnCanonical
  have hs17 : s17 = { s16.setReg .q .rsp (e.cpu.regs.get .rsp + 8) with
      rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    rw [hs17_raw]
    dsimp only [i16]
    rw [step_ret_taken hLive16 hcanon16, hs16_rsp]
    change _ = { s16.setReg .q .rsp (e.cpu.regs.get .rsp + 8) with
        rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
    simp only [Cpu.readMem, ← hs16_rsp, hs16_retSlot]
  let trOk : List (Val × Instr) :=
    [(s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11),
     (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15), (s16.rip, i16)]
  have hrun : Run e.fetch s8 trOk s17 :=
    .step hs8_live hFetch8 (hs9_raw ▸
    .step hLive9 hFetch9 (hs10_raw ▸
    .step hLive10 hFetch10 (hs11_raw ▸
    .step hLive11 hFetch11 (hs12_raw ▸
    .step hLive12 hFetch12 (hs13_raw ▸
    .step hLive13 hFetch13 (hs14_raw ▸
    .step hLive14 hFetch14 (hs15_raw ▸
    .step hLive15 hFetch15 (hs16_raw ▸
    .step hLive16 hFetch16 (hs17_raw ▸ .nil s17)))))))))
  have hcl : closes 0 trOk = true := by
    dsimp only [trOk, closes, isReturn, isCall]
    cases a.preset <;> rfl
  have hobs : observe s8 (trOk.map Prod.snd) =
      [(s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11),
       (s12, i12), (s13, i13), (s14, i14), (s15, i15), (s16, i16)] := by
    simp only [observe, trOk, List.map, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw,
      ← hs13_raw, ← hs14_raw, ← hs15_raw, ← hs16_raw]
  have hRetFilt : fnDataBytes e false [(s16, i16)] = [] :=
    fnRet_filtered_ok e s16 i16 rfl (by omega) (by omega) hs16_rsp
  have hacc8 : fnAccessOf (i8 a.preset) s8 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i8]
  have hacc9 : fnAccessOf i9 s9 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i9]
  have hacc10 : fnAccessOf i10 s10 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, i10]
  have hacc11 : fnAccessOf i11 s11 = [⟨false, addr src, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i11, hrax11]
  have hacc12 : fnAccessOf i12 s12 = [⟨false, addr (src + 16), 16⟩] := by
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i12, hrax12, hadd16]
  have hacc13 : fnAccessOf i13 s13 = [⟨true, addr a.out, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i13, hrdx13]
  have hacc14 : fnAccessOf i14 s14 = [⟨true, addr (a.out + 16), 16⟩] := by
    have hadd16 : addr a.out + 0x10#64 = addr (a.out + 16) :=
      addr_add_nat a.out 16 (by unfold Fits at hOutFit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, i14, hrdx14, hadd16]
  have hacc15 : fnAccessOf i15 s15 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i15]
  have hacc16 : fnAccessOf i16 s16 = [⟨false, s16.regs.get .rsp, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, i16]
  have hReads : fnDataBytes e false (observe s8 (trOk.map Prod.snd)) =
      ((List.range 16).map (fun j => addr (src + j)) ++
       (List.range 16).map (fun j => addr (src + 16 + j))).filter (pubFilter e) := by
    have hSplit : observe s8 (trOk.map Prod.snd) =
        [(s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11),
         (s12, i12), (s13, i13), (s14, i14), (s15, i15)] ++ [(s16, i16)] := by
      rw [hobs]; rfl
    rw [hSplit, fnDataBytes_append, hRetFilt, List.append_nil]
    have hmapS0 : (List.range 16).map (fun j => addr src + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (src + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat src j (by unfold Fits at hsrc_fit; have := List.mem_range.mp hj; omega)
    have hmapS1 : (List.range 16).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (src + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; have := List.mem_range.mp hj; omega)
    simp [fnDataBytes, fnAccessList, hacc8, hacc9, hacc10, hacc11, hacc12, hacc13, hacc14, hacc15,
      DataAccess.addresses]
    unfold pubFilter
    rw [hmapS0, hmapS1]
  have hWrites : fnDataBytes e true (observe s8 (trOk.map Prod.snd)) =
      ((List.range 16).map (fun j => addr (a.out + j)) ++
       (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e) := by
    rw [hobs]
    have hmapO0 : (List.range 16).map (fun j => addr a.out + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.out + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat a.out j (by unfold Fits at hOutFit; have := List.mem_range.mp hj; omega)
    have hmapO1 : (List.range 16).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.out + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (a.out + 16) j (by unfold Fits at hOutFit; have := List.mem_range.mp hj; omega)
    simp [fnDataBytes, fnAccessList, hacc8, hacc9, hacc10, hacc11, hacc12, hacc13, hacc14, hacc15,
      hacc16, DataAccess.addresses]
    unfold pubFilter
    rw [hmapO0, hmapO1]
  have hCalls : calls e (observe s8 (trOk.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases a.preset <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hStack : ∀ x ∈ observe s8 (trOk.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 := by
    intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs8_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs9_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs10_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs11_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs12_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs13_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs14_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs15_rsp, hrsp8]; exact Nat.le_refl 8
    · rw [hs16_rsp, hrsp8]; exact Nat.le_refl 8
  refine ⟨s17, trOk, hrun, hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [trOk]⟩
  · rw [hs17, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide), hs16, Regs.get_set_same]
  · rw [hs17, Cpu.setReg, hs16_mem]
  · rw [hs17]; simp [Cpu.setReg, Value.writeView, Regs.get_set_same]
  · rw [hs17, Cpu.setReg, hs16_df]
  · intro r hr
    have hneRsp : r ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs17, Cpu.setReg, Regs.get_set_ne _ _ _ _ hneRsp.symm]
    exact hs16_pres r hr
  · rw [hs17]
  · intro obs hobsEq
    rw [hobsEq]
    exact ⟨hReads, hWrites, hCalls, hStack⟩

private theorem mem2_read_byte (m : Lantern.Reference.Memory) (a : Args)
    (mem0 : Mem) (hmem0 : ∀ p, mem0.read p = m p)
    (hStateFit : Fits a.state (beaconStateMinBytes a.preset))
    (hOutFit : Fits a.out 32)
    (src : Nat) (hsrc : src = a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset))
    (q0 q1 q2 q3 : Val)
    (hq0 : q0 = mem0.readN (addr src) 8)
    (hq1 : q1 = mem0.readN (addr (src + 8)) 8)
    (hq2 : q2 = mem0.readN (addr (src + 16)) 8)
    (hq3 : q3 = mem0.readN (addr (src + 24)) 8)
    (mem1 : Mem) (hmem1 : mem1 = (mem0.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1)
    (mem2 : Mem) (hmem2 : mem2 = (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3)
    (i : Nat) (hi32 : i < 32) :
    mem2.read (addr (a.out + i)) =
      m (addr (a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i)) := by
  have hidx_lt : u64At m a.slot % slotsPerHistoricalRoot a.preset < slotsPerHistoricalRoot a.preset := by
    apply Nat.mod_lt; cases a.preset <;> decide
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hrf := (block_bounds a.preset).1
    have hmul : 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : u64At m a.slot % slotsPerHistoricalRoot a.preset + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt
      omega
    rw [hsrc]; omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; omega
  have hsrc0_fit : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc1_fit : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc2_fit : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc3_fit : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit1 : Fits (a.out + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit2 : Fits (a.out + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit3 : Fits (a.out + 24) 8 := by unfold Fits at hOutFit ⊢; omega
  have hlt_out_0 : ∀ p, ¬Within (a.out + 16) 8 p → ¬Within (a.out + 24) 8 p → mem2.read p = mem1.read p := by
    intro p h2 h3
    rw [hmem2, writeMem_q_unchanged _ _ _ hOutFit3 _ h3, writeMem_q_unchanged _ _ _ hOutFit2 _ h2]
  by_cases h0 : i < 8
  · have hnw1 : ¬Within (a.out + 8) 8 (addr (a.out + i)) := by
      unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
    have hnw2 : ¬Within (a.out + 16) 8 (addr (a.out + i)) := by
      unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
    have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i)) := by
      unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
    rw [hlt_out_0 _ hnw2 hnw3, hmem1, writeMem_q_unchanged _ _ _ hOutFit1 _ hnw1]
    rw [writeMem_q_inside _ _ _ hOutFit0 i h0, hq0, readN_getByte _ _ hsrc0_fit i h0, hmem0]
    rw [show src + i = a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i by rw [hsrc]]
  · by_cases h1 : i < 16
    · have hnw2 : ¬Within (a.out + 16) 8 (addr (a.out + i)) := by
        unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
      have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i)) := by
        unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
      rw [hlt_out_0 _ hnw2 hnw3, hmem1]
      rw [show a.out + i = (a.out + 8) + (i - 8) by omega]
      rw [writeMem_q_inside _ _ _ hOutFit1 (i - 8) (by omega), hq1, readN_getByte _ _ hsrc1_fit (i - 8) (by omega), hmem0]
      rw [show src + 8 + (i - 8) = a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i by rw [hsrc]; omega]
    · by_cases h2 : i < 24
      · have hnw3 : ¬Within (a.out + 24) 8 (addr (a.out + i)) := by
          unfold Within addr; have : a.out + i < 2 ^ 64 := by unfold Fits at hOutFit; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega
        rw [hmem2, writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3]
        rw [show a.out + i = (a.out + 16) + (i - 16) by omega]
        rw [writeMem_q_inside _ _ _ hOutFit2 (i - 16) (by omega), hq2, readN_getByte _ _ hsrc2_fit (i - 16) (by omega), hmem0]
        rw [show src + 16 + (i - 16) = a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i by rw [hsrc]; omega]
      · rw [hmem2]
        rw [show a.out + i = (a.out + 24) + (i - 24) by omega]
        rw [writeMem_q_inside _ _ _ hOutFit3 (i - 24) (by omega), hq3, readN_getByte _ _ hsrc3_fit (i - 24) (by omega), hmem0]
        rw [show src + 24 + (i - 24) = a.state + beaconStateBlockRootsOffset + 32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i by rw [hsrc]; omega]

private theorem mem2_holds_blockRoot (m : Lantern.Reference.Memory) (a : Args)
    (mem0 : Mem) (hmem0 : ∀ p, mem0.read p = m p)
    (hStateFit : Fits a.state (beaconStateMinBytes a.preset))
    (hOutFit : Fits a.out 32) :
    let idx := u64At m a.slot % slotsPerHistoricalRoot a.preset
    let src := a.state + beaconStateBlockRootsOffset + 32 * idx
    let q0 := mem0.readN (addr src) 8
    let q1 := mem0.readN (addr (src + 8)) 8
    let q2 := mem0.readN (addr (src + 16)) 8
    let q3 := mem0.readN (addr (src + 24)) 8
    let mem1 := (mem0.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1
    let mem2 := (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3
    HoldsBytes mem2.read a.out (blockRootBytes m a) := by
  intro idx src q0 q1 q2 q3 mem1 mem2 i
  have hi32 : i.val < 32 := Nat.lt_of_lt_of_eq i.isLt (blockRootBytes_size m a)
  rw [blockRootBytes_get_fin m a i]
  dsimp only [byteAt]
  exact congrArg UInt8.ofBitVec
    (mem2_read_byte m a mem0 hmem0 hStateFit hOutFit src rfl q0 q1 q2 q3 rfl rfl rfl rfl mem1 rfl mem2 rfl i.val hi32)

private theorem eval_branch3 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himgCopy : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hStateFit : Fits a.state (beaconStateMinBytes a.preset))
    (hSlotFit : Fits a.slot 8)
    (hOutFit : Fits a.out 32)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hrsp8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (s1 s2 s3 s4 s5 s6 s7 s8 : Cpu)
    (hs1_raw : s1 = X86.step i0 e.cpu)
    (hs2_raw : s2 = X86.step i1 s1)
    (hs3_raw : s3 = X86.step i2 s2)
    (hs4_raw : s4 = X86.step (i3 a.preset) s3)
    (hs5_raw : s5 = X86.step i4 s4)
    (hs6_raw : s6 = X86.step i5 s5)
    (hs7_raw : s7 = X86.step (i6 a.preset) s6)
    (hs8_raw : s8 = X86.step (i7 a.preset) s7)
    (hLive0 : Live e.cpu) (hLive1 : Live s1) (hLive2 : Live s2) (hLive3 : Live s3)
    (hs4_live : Live s4) (hLive5 : Live s5) (hLive6 : Live s6) (hLive7 : Live s7)
    (hs8_live : Live s8)
    (hFetch0 : e.fetch e.cpu = some i0) (hFetch1 : e.fetch s1 = some i1)
    (hFetch2 : e.fetch s2 = some i2) (hFetch3 : e.fetch s3 = some (i3 a.preset))
    (hFetch4 : e.fetch s4 = some i4) (hFetch5 : e.fetch s5 = some i5)
    (hFetch6 : e.fetch s6 = some (i6 a.preset)) (hFetch7 : e.fetch s7 = some (i7 a.preset))
    (hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs8_mem_eq : s8.mem = e.cpu.mem)
    (hs8_df_eq : s8.flags.df = false)
    (hs8_pres : ∀ r ∈ sysvCalleeSaved, s8.regs.get r = e.cpu.regs.get r)
    (hs8_rip : s8.rip = (if (!s7.flags.cf && !s7.flags.zf) = true then s7.rip + 2#64 + (match a.preset with | .mainnet => 0x28#64 | .minimal => 0x25#64) else s7.rip + 2#64))
    (_hs7 : s7 = { s6 with
        flags := Flags.sub .q (BitVec.ofNat 64 (u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
          (BitVec.ofNat 64 (slotsPerHistoricalRoot a.preset)) s6.flags
        rip := e.base + BitVec.ofNat 64 (offJA a.preset) })
    (hs7_a : (!s7.flags.cf && !s7.flags.zf) =
      decide (slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot))
    (hs8_rdi : s8.regs.get .rdi = addr a.state)
    (hs8_rdx : s8.regs.get .rdx = addr a.out)
    (hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 (u64At m a.slot))
    (hs7_rip : s7.rip = e.base + BitVec.ofNat 64 (offJA a.preset))
    (hPreReads : fnDataBytes e false [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] =
      ((List.range 8).map (fun j => addr (a.slot + j)) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e))
    (hPreWrites : fnDataBytes e true [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] = [])
    (hacc4 : fnAccessOf i4 s4 = []) (hacc5 : fnAccessOf i5 s5 = [])
    (hacc6 : fnAccessOf (i6 a.preset) s6 = []) (hacc7 : fnAccessOf (i7 a.preset) s7 = [])
    (hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))
    (hgt : ¬(slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot)) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + 16 + j))).filter (pubFilter e)) ∧
      (fnProject e f trace).writes =
        (if inWindow m a then
          ((List.range 16).map (fun j => addr (a.out + j)) ++
           (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e)
         else []) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 10
         else 17) := by
  let s0 := e.cpu
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  have hwin : inWindow m a := ⟨hlt, by omega⟩
  have ha_f : (!s7.flags.cf && !s7.flags.zf) = false := by rw [hs7_a]; exact decide_eq_false hgt
  have hs8_rip_eq : s8.rip = e.base + BitVec.ofNat 64 (offAnd a.preset) := by
    rw [hs8_rip, ha_f]
    simp only [Bool.false_eq_true, ↓reduceIte, hs7_rip]
    cases a.preset <;> simp [offJA, offAnd, BitVec.add_assoc] <;> decide
  obtain ⟨f, trOk, hrunOk, hclOk, hraxOk, hmemOk, hrspOk, hdfOk, hpresOk, hripOk,
    hObsOk, hLenOk⟩ :=
    run_ok_tail e m a himgCopy hadm hbound hStateFit hOutFit hload0 s8
      hs8_live hs8_mem_eq hs8_rip_eq hs8_rsp hs8_df_eq hs8_pres hs8_rdi hs8_rdx hs8_rcx
  let idx := slotVal % slotsPerHistoricalRoot a.preset
  have hidx_lt : idx < slotsPerHistoricalRoot a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + beaconStateBlockRootsOffset + 32 * idx
  have hsrc_bound : src + 32 ≤ a.state + beaconStateMinBytes a.preset := by
    have hrf := (block_bounds a.preset).1
    have hmul : 32 * idx + 32 ≤ 32 * slotsPerHistoricalRoot a.preset := by
      have : idx + 1 ≤ slotsPerHistoricalRoot a.preset := hidx_lt
      omega
    show a.state + beaconStateBlockRootsOffset + 32 * idx + 32 ≤ a.state + beaconStateMinBytes a.preset
    omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; omega
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit1 : Fits (a.out + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit2 : Fits (a.out + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit3 : Fits (a.out + 24) 8 := by unfold Fits at hOutFit ⊢; omega
  let q0 := s0.mem.readN (addr src) 8
  let q1 := s0.mem.readN (addr (src + 8)) 8
  let q2 := s0.mem.readN (addr (src + 16)) 8
  let q3 := s0.mem.readN (addr (src + 24)) 8
  let mem1 := (s0.mem.writeSize .q (addr a.out) q0).writeSize .q (addr (a.out + 8)) q1
  let mem2 := (mem1.writeSize .q (addr (a.out + 16)) q2).writeSize .q (addr (a.out + 24)) q3
  let preTrace : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i3 a.preset),
     (s4.rip, i4), (s5.rip, i5), (s6.rip, i6 a.preset), (s7.rip, i7 a.preset)]
  let trace := preTrace ++ trOk
  have hrun : Run e.fetch s0 trace f :=
    .step hLive0 hFetch0 (hs1_raw ▸
    .step hLive1 hFetch1 (hs2_raw ▸
    .step hLive2 hFetch2 (hs3_raw ▸
    .step hLive3 hFetch3 (hs4_raw ▸
    .step hs4_live hFetch4 (hs5_raw ▸
    .step hLive5 hFetch5 (hs6_raw ▸
    .step hLive6 hFetch6 (hs7_raw ▸
    .step hLive7 hFetch7 (hs8_raw ▸ hrunOk))))))))
  have hcl : closes 0 trace = true := by
    have : ∀ (t1 t2 : List (Val × Instr)),
        (∀ x ∈ t1, isCall x.2 = false ∧ isReturn x.2 = false) →
        closes 0 t2 = true → closes 0 (t1 ++ t2) = true := by
      intro t1 t2 ht1 ht2
      induction t1 with
      | nil => exact ht2
      | cons hd tl ih =>
        have hh := ht1 hd List.mem_cons_self
        rcases hd with ⟨_, inst⟩
        dsimp only at hh
        simp only [List.cons_append, closes, hh.1, hh.2, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => ht1 x (List.mem_cons_of_mem _ hx))
    apply this preTrace trOk _ hclOk
    intro x hx
    simp only [preTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · cases a.preset <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · cases a.preset <;> exact ⟨rfl, rfl⟩
    · cases a.preset <;> exact ⟨rfl, rfl⟩
  have hfold8 : (preTrace.map Prod.snd).foldl (fun st i => X86.step i st) e.cpu = s8 := by
    simp only [preTrace, List.map, List.foldl_cons, List.foldl_nil,
      ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
  have hobsSplit : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset),
       (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] ++
      observe s8 (trOk.map Prod.snd) := by
    rw [show trace = preTrace ++ trOk from rfl, List.map_append, observe_append, hfold8]
    congr 1
    simp only [preTrace, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
      ← hs5_raw, ← hs6_raw, ← hs7_raw]
  obtain ⟨hReadsOk, hWritesOk, hCallsOk, hStackOk⟩ := hObsOk _ rfl
  have hReadsEq : (fnProject e f trace).reads =
      ((List.range 8).map (fun j => addr (a.slot + j)) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j)) ++
       (List.range 16).map (fun j => addr (src + j)) ++
       (List.range 16).map (fun j => addr (src + 16 + j))).filter (pubFilter e) := by
    dsimp only [fnProject]
    rw [hobsSplit, fnDataBytes_append, hReadsOk]
    rw [show [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset), (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] =
        [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] ++ [(s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] from rfl,
      fnDataBytes_append, hPreReads]
    have hmidW : fnDataBytes e false [(s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc4, hacc5, hacc6, hacc7]
    rw [hmidW, List.append_nil, ← List.filter_append]
    exact congrArg (List.filter (pubFilter e)) (by
      dsimp only [src, idx, slotVal]
      simp only [List.append_assoc])
  have hWritesEq : (fnProject e f trace).writes =
      ((List.range 16).map (fun j => addr (a.out + j)) ++
       (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e) := by
    dsimp only [fnProject]
    rw [hobsSplit, fnDataBytes_append, hWritesOk]
    rw [show [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset), (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] =
        [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] ++ [(s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] from rfl,
      fnDataBytes_append, hPreWrites]
    simp [fnDataBytes, fnAccessList, hacc4, hacc5, hacc6, hacc7]
  have hCalls : (fnProject e f trace).calls = [] := by
    dsimp only [fnProject]
    rw [hobsSplit, calls_append, hCallsOk, List.append_nil]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · cases a.preset <;> rfl
    · rfl
    · rfl
    · cases a.preset <;> rfl
    · cases a.preset <;> rfl
  have hStack : (fnProject e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    dsimp only [fnProject, spec, GetBlockRootAtSlot.spec]
    rw [hobsSplit]
    apply stackUse_append_le
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hrsp8]; exact Nat.le_refl 8
      · rw [hs1_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs2_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs3_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs4_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs5_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs6_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs7_rsp, hrsp8]; exact Nat.le_refl 8
    · exact hStackOk
  have hSteps : (fnProject e f trace).steps = 17 := by
    simp [fnProject, trace, preTrace, hLenOk]
  have hResult : spec.result m a (fnProject e f trace).status (fnProject e f trace).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_ok_iff m a _ _ hwin]
    refine ⟨by change (f.regs.get .rax).toNat = Status.OK; rw [hraxOk]; rfl, ?_⟩
    dsimp only [fnProject]
    rw [hmemOk]
    exact mem2_holds_blockRoot m a e.cpu.mem hadm.memory hStateFit hOutFit
  have hReadsPerm : ∀ p ∈ (fnProject e f trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
    · have hadd : addr (a.slot + j) = addr a.slot + BitVec.ofNat 64 j :=
        (addr_add_nat a.slot j (by unfold Fits at hSlotFit; omega)).symm
      rw [hadd]; exact Or.inl (Or.inr (within_of_add hSlotFit hj))
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset + j)) := by
        have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
        have := (block_bounds a.preset).2; omega
      exact Or.inl (Or.inl hw)
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (src + j)) := by
        have hlt' : src + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
        dsimp only [src] at *; omega
      exact Or.inl (Or.inl hw)
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (src + 16 + j)) := by
        have hlt' : src + 16 + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
        dsimp only [src] at *; omega
      exact Or.inl (Or.inl hw)
  have hWritesPerm : ∀ p ∈ (fnProject e f trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
    · have hadd : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j :=
        (addr_add_nat a.out j (by unfold Fits at hOutFit; omega)).symm
      rw [hadd]; exact Or.inl (within_of_add hOutFit (by omega))
    · have hw : Within a.out 32 (addr (a.out + 16 + j)) := by
        have hlt' : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hOutFit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
        omega
      exact Or.inl hw
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Lantern.Proofs.X86_64.Contract.stack e p → (fnProject e f trace).after p = m p := by
    intro p hnw _ _
    have hnW : ¬Within a.out 32 p := hnw
    have hnw0 : ¬Within a.out 8 p := fun h => hnW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnw1 : ¬Within (a.out + 8) 8 p := fun h => hnW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnw2 : ¬Within (a.out + 16) 8 p := fun h => hnW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hnw3 : ¬Within (a.out + 24) 8 p := fun h => hnW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    change f.mem.read p = m p
    rw [hmemOk]
    rw [writeMem_q_unchanged _ _ _ hOutFit3 _ hnw3,
      writeMem_q_unchanged _ _ _ hOutFit2 _ hnw2,
      writeMem_q_unchanged _ _ _ hOutFit1 _ hnw1,
      writeMem_q_unchanged _ _ _ hOutFit0 _ hnw0]
    exact hadm.memory p
  have hRet : Returned e f := ⟨hripOk, hrspOk, hpresOk, hdfOk⟩
  refine ⟨f, trace, hrun, hcl, ?_, hRet, ?_, ?_, hCalls, rfl, ?_⟩
  · exact
      { result := hResult
        writes := hWritesPerm
        reads := hReadsPerm
        unchanged := hUnchanged
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCalls] at hc; cases hc
        stack := hStack
        steps := by rw [hSteps]; dsimp only [stepBound]; decide
        effects := rfl }
  · have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
    have hgt' : ¬(slotsPerHistoricalRoot a.preset <
        u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot) := hgt
    rw [hReadsEq]; simp only [hlt', not_true_eq_false, hgt', ↓reduceIte]
    rfl
  · simp [hwin, hWritesEq]
  · have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
    have hgt' : ¬(slotsPerHistoricalRoot a.preset <
        u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot) := hgt
    rw [hSteps]; simp only [hlt', not_true_eq_false, hgt', ↓reduceIte]


private theorem eval_branch1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himgCopy : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hSlotFit : Fits a.slot 8)
    (hrsp8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8)
    (hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8)
    (s1 s2 s3 s4 : Cpu)
    (hs1_raw : s1 = X86.step i0 e.cpu)
    (hs2_raw : s2 = X86.step i1 s1)
    (hs3_raw : s3 = X86.step i2 s2)
    (hs4_raw : s4 = X86.step (i3 a.preset) s3)
    (hLive0 : Live e.cpu) (hLive1 : Live s1) (hLive2 : Live s2) (hLive3 : Live s3)
    (hs4_live : Live s4)
    (hFetch0 : e.fetch e.cpu = some i0) (hFetch1 : e.fetch s1 = some i1)
    (hFetch2 : e.fetch s2 = some i2) (hFetch3 : e.fetch s3 = some (i3 a.preset))
    (hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs4_mem_eq : s4.mem = e.cpu.mem)
    (hs4_df_eq : s4.flags.df = false)
    (hs4_pres : ∀ r ∈ sysvCalleeSaved, s4.regs.get r = e.cpu.regs.get r)
    (hs3_cf : s3.flags.cf = decide (u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)))
    (hs4_rip : s4.rip = (if (!s3.flags.cf) = true then s3.rip + 2#64 + (match a.preset with | .mainnet => 0x37#64 | .minimal => 0x31#64) else s3.rip + 2#64))
    (hErrTgt3 : s3.rip + 2#64 + (match a.preset with | .mainnet => 0x37#64 | .minimal => 0x31#64) = e.base + BitVec.ofNat 64 (errOff a.preset))
    (hPreReads : fnDataBytes e false [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] =
      ((List.range 8).map (fun j => addr (a.slot + j)) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e))
    (hPreWrites : fnDataBytes e true [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] = [])
    (hlt : ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset))) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + 16 + j))).filter (pubFilter e)) ∧
      (fnProject e f trace).writes =
        (if inWindow m a then
          ((List.range 16).map (fun j => addr (a.out + j)) ++
           (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e)
         else []) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 10
         else 17) := by
  let s0 := e.cpu
  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  have hout : ¬inWindow m a := by unfold inWindow; exact fun h => hlt h.1
  have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false hlt
  have hs4_rip_err : s4.rip = e.base + BitVec.ofNat 64 (errOff a.preset) := by
    rw [hs4_rip, hcf_f]; simp only [Bool.not_false, ite_true]; exact hErrTgt3
  obtain ⟨f, trErr, hrunErr, hclErr, hraxErr, hmemErr, hrspErr, hdfErr, hpresErr, hripErr,
    hObsErr, hLenErr⟩ :=
    run_err_tail e m a himgCopy hadm hbound s4 hs4_live hs4_mem_eq hs4_rip_err hs4_rsp hs4_df_eq hs4_pres
  let preTrace : List (Val × Instr) := [(s0.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i3 a.preset)]
  let trace := preTrace ++ trErr
  have hrun : Run e.fetch s0 trace f :=
    .step hLive0 hFetch0 (hs1_raw ▸
    .step hLive1 hFetch1 (hs2_raw ▸
    .step hLive2 hFetch2 (hs3_raw ▸
    .step hLive3 hFetch3 (hs4_raw ▸ hrunErr))))
  have hcl : closes 0 trace = true := by
    have : ∀ (t1 t2 : List (Val × Instr)),
        (∀ x ∈ t1, isCall x.2 = false ∧ isReturn x.2 = false) →
        closes 0 t2 = true → closes 0 (t1 ++ t2) = true := by
      intro t1 t2 ht1 ht2
      induction t1 with
      | nil => exact ht2
      | cons hd tl ih =>
        have hh := ht1 hd List.mem_cons_self
        rcases hd with ⟨_, inst⟩
        dsimp only at hh
        simp only [List.cons_append, closes, hh.1, hh.2, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun x hx => ht1 x (List.mem_cons_of_mem _ hx))
    apply this preTrace trErr _ hclErr
    intro x hx
    simp only [preTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · cases a.preset <;> exact ⟨rfl, rfl⟩
  have hfold4 : (preTrace.map Prod.snd).foldl (fun st i => X86.step i st) e.cpu = s4 := by
    simp only [preTrace, List.map, List.foldl_cons, List.foldl_nil,
      ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
  have hobsSplit : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] ++ observe s4 (trErr.map Prod.snd) := by
    rw [show trace = preTrace ++ trErr from rfl, List.map_append, observe_append, hfold4]
    congr 1
    simp only [preTrace, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
  obtain ⟨hReadsErr, hWritesErr, hCallsErr, hStackErr⟩ := hObsErr _ rfl
  have hReads : (fnProject e f trace).reads =
      ((List.range 8).map (fun j => addr (a.slot + j)) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e) := by
    dsimp only [fnProject]
    rw [hobsSplit, fnDataBytes_append, hReadsErr, List.append_nil, hPreReads]
  have hWrites : (fnProject e f trace).writes = [] := by
    dsimp only [fnProject]
    rw [hobsSplit, fnDataBytes_append, hWritesErr, List.append_nil, hPreWrites]
  have hCalls : (fnProject e f trace).calls = [] := by
    dsimp only [fnProject]
    rw [hobsSplit, calls_append, hCallsErr, List.append_nil]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · cases a.preset <;> rfl
  have hStack : (fnProject e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    dsimp only [fnProject, spec, GetBlockRootAtSlot.spec]
    rw [hobsSplit]
    apply stackUse_append_le
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hrsp8]; exact Nat.le_refl 8
      · rw [hs1_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs2_rsp, hrsp8]; exact Nat.le_refl 8
      · rw [hs3_rsp, hrsp8]; exact Nat.le_refl 8
    · exact hStackErr
  have hSteps : (fnProject e f trace).steps = 6 := by
    simp [fnProject, trace, preTrace, hLenErr]
  have hResult : spec.result m a (fnProject e f trace).status (fnProject e f trace).after := by
    dsimp only [spec, GetBlockRootAtSlot.spec]
    rw [result_err_iff m a _ _ hout]
    refine ⟨by change (f.regs.get .rax).toNat = Status.INVALID_BLOCK_ROOT_SLOT; rw [hraxErr]; rfl, ?_⟩
    intro i _
    change f.mem.read (addr (a.out + i)) = m (addr (a.out + i))
    rw [hmemErr]
    exact hadm.memory (addr (a.out + i))
  have hReadsPerm : ∀ p ∈ (fnProject e f trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReads] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
    · have hadd : addr (a.slot + j) = addr a.slot + BitVec.ofNat 64 j :=
        (addr_add_nat a.slot j (by unfold Fits at hSlotFit; omega)).symm
      rw [hadd]; exact Or.inl (Or.inr (within_of_add hSlotFit hj))
    · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset + j)) := by
        have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
        have := (block_bounds a.preset).2; omega
      exact Or.inl (Or.inl hw)
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Lantern.Proofs.X86_64.Contract.stack e p → (fnProject e f trace).after p = m p := by
    intro p _ _ _
    change f.mem.read p = m p
    rw [hmemErr]; exact hadm.memory p
  have hRet : Returned e f := ⟨hripErr, hrspErr, hpresErr, hdfErr⟩
  refine ⟨f, trace, hrun, hcl, ?_, hRet, ?_, ?_, hCalls, rfl, ?_⟩
  · exact
      { result := hResult
        writes := fun p hp => by rw [hWrites] at hp; cases hp
        reads := hReadsPerm
        unchanged := hUnchanged
        rollback := fun _ _ hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCalls] at hc; cases hc
        stack := hStack
        steps := by rw [hSteps]; dsimp only [stepBound]; decide
        effects := rfl }
  · have hle : u64At m (a.state + beaconStateSlotOffset) ≤ u64At m a.slot := by omega
    simp [hle, hReads]
  · simp [hout, hWrites]
  · have hle : u64At m (a.state + beaconStateSlotOffset) ≤ u64At m a.slot := by omega
    simp [hle, hSteps]
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e)
         else
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + j)) ++
           (List.range 16).map (fun j => addr (a.state + beaconStateBlockRootsOffset +
             32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + 16 + j))).filter (pubFilter e)) ∧
      (fnProject e f trace).writes =
        (if inWindow m a then
          ((List.range 16).map (fun j => addr (a.out + j)) ++
           (List.range 16).map (fun j => addr (a.out + 16 + j))).filter (pubFilter e)
         else []) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps =
        (if ¬(u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)) then 6
         else if slotsPerHistoricalRoot a.preset <
             u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot then 10
         else 17) := by
  rcases hent with ⟨_hStateAl, hStateFit, _hSlotAl, hSlotFit, _hOutAl, hOutFit, _hApartState, _hApartSlot⟩
  have himgCopy := himg
  rcases himg with ⟨hts, hfetch, hloaded, hentryOff, _hvalid⟩
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hloaded]; exact hadm.loaded
  have hStateVal : e.cpu.regs.get .rdi = addr a.state := by
    have h := hadm.argValues 0 (by simp [argsList, GetBlockRootAtSlot.argsList])
    simpa [argsList, GetBlockRootAtSlot.argsList, sysvArgRegs] using h
  have hSlotVal : e.cpu.regs.get .rsi = addr a.slot := by
    have h := hadm.argValues 1 (by simp [argsList, GetBlockRootAtSlot.argsList])
    simpa [argsList, GetBlockRootAtSlot.argsList, sysvArgRegs] using h
  have hOutVal : e.cpu.regs.get .rdx = addr a.out := by
    have h := hadm.argValues 2 (by simp [argsList, GetBlockRootAtSlot.argsList])
    simpa [argsList, GetBlockRootAtSlot.argsList, sysvArgRegs] using h
  have hRip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    simpa [hentryOff] using hadm.pc
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hrsp8 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide

  let slotVal := u64At m a.slot
  let stateSlotVal := u64At m (a.state + beaconStateSlotOffset)
  have hSlotLt : slotVal < 2 ^ 64 := GetBlockRootAtSlot.u64At_lt m a.slot
  have hStateSlotLt : stateSlotVal < 2 ^ 64 :=
    GetBlockRootAtSlot.u64At_lt m (a.state + beaconStateSlotOffset)
  have hStateSlotFit : Fits (a.state + beaconStateSlotOffset) 8 := by
    have hb := (block_bounds a.preset).2
    unfold Fits at hStateFit ⊢; omega

  -- Step 0: mov (%rsi), %rcx
  have hFetch0 : e.fetch s0 = some i0 :=
    fetch_at_off e a.preset s0 0 i0 hload0 hfetch hRip0 (by simp [instrAt])
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rcx (BitVec.ofNat 64 slotVal)
      rip := e.base + BitVec.ofNat 64 3 } := by
    rw [hs1_raw]
    dsimp only [i0]
    rw [step_mov_reg_mem .q .rcx _ hLive0 rfl]
    have hEa : Ea.addr { base := some .rsi } s0 (s0.rip + BitVec.ofNat 64 3) = addr a.slot := by
      simp [Ea.addr, Ea.offset, s0, hSlotVal]
    have hread : s0.mem.readSize .q (addr a.slot) = BitVec.ofNat 64 slotVal :=
      readSize_q_eq_ofNat_u64At s0.mem m a.slot hadm.memory hSlotFit
    have hRip1 : s0.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 3 := by
      rw [hRip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hread, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1]; exact hload0
  have hs1_rsp : s1.regs.get .rsp = s0.regs.get .rsp := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]

  -- Step 1: mov 0x30(%rdi), %r8
  have hFetch1 : e.fetch s1 = some i1 :=
    fetch_at_off e a.preset s1 3 i1 hLoad1 hfetch (by rw [hs1]) (by simp [instrAt])
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hrdi1 : s1.regs.get .rdi = addr a.state := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hStateVal
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .r8 (BitVec.ofNat 64 stateSlotVal)
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs2_raw]
    dsimp only [i1]
    rw [step_mov_reg_mem .q .r8 _ hLive1 rfl]
    have hadd30 : addr a.state + 0x30#64 = addr (a.state + beaconStateSlotOffset) :=
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hStateSlotFit; omega)
    have hEa : Ea.addr { base := some .rdi, disp := 0x30#64 } s1 (s1.rip + BitVec.ofNat 64 4) =
        addr (a.state + beaconStateSlotOffset) := by
      simp [Ea.addr, Ea.offset, hrdi1, hadd30]
    have hmem1 : s1.mem = s0.mem := by rw [hs1]
    have hread : s1.mem.readSize .q (addr (a.state + beaconStateSlotOffset)) =
        BitVec.ofNat 64 stateSlotVal := by
      rw [hmem1]
      exact readSize_q_eq_ofNat_u64At s0.mem m (a.state + beaconStateSlotOffset) hadm.memory hStateSlotFit
    have hRip2 : s1.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 7 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hread, hRip2]
    simp [Value.writeView]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2]; exact hLoad1
  have hs2_rsp : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1_rsp]

  -- Step 2: cmp %r8, %rcx
  have hFetch2 : e.fetch s2 = some i2 :=
    fetch_at_off e a.preset s2 7 i2 hLoad2 hfetch (by rw [hs2]) (by simp [instrAt])
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hrcx2 : s2.regs.get .rcx = BitVec.ofNat 64 slotVal := by
    rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_same]
  have hr8_2 : s2.regs.get .r8 = BitVec.ofNat 64 stateSlotVal := by
    rw [hs2, Regs.get_set_same]
  have hs3 : s3 = { s2 with
      flags := Flags.sub .q (BitVec.ofNat 64 slotVal) (BitVec.ofNat 64 stateSlotVal) s2.flags
      rip := e.base + BitVec.ofNat 64 10 } := by
    rw [hs3_raw]
    dsimp only [i2]
    rw [step_cmp_reg_reg .q .rcx .r8 hLive2]
    have hgc : s2.getReg .q .rcx = BitVec.ofNat 64 slotVal := (getReg_q s2 .rcx).trans hrcx2
    have hgr8 : s2.getReg .q .r8 = BitVec.ofNat 64 stateSlotVal := (getReg_q s2 .r8).trans hr8_2
    have hRip3 : s2.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 10 := by
      rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hgc, hgr8, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hs3_rsp : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hs2_rsp]
  have hLoad3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3]; exact hLoad2
  have hs3_cf : s3.flags.cf = decide (slotVal < stateSlotVal) := by
    rw [hs3, flags_sub_q_cf, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt]

  -- Step 3: jae errOff
  have hFetch3 : e.fetch s3 = some (i3 a.preset) :=
    fetch_at_off e a.preset s3 10 (i3 a.preset) hLoad3 hfetch (by rw [hs3]) (by simp [instrAt])
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  let disp3 : Val := match a.preset with | .mainnet => 0x37#64 | .minimal => 0x31#64
  have hErrTgt3 : s3.rip + 2#64 + disp3 = e.base + BitVec.ofNat 64 (errOff a.preset) := by
    rw [hs3]
    dsimp only [disp3]
    cases a.preset <;> simp [errOff, BitVec.add_assoc] <;> decide
  have hcanErr3 : s3.flags.cf = false → canonical (s3.rip + 2#64 + disp3) = true := by
    intro _
    rw [hErrTgt3]
    exact bytesLoaded_canonical_at hload0 (errOff a.preset)
      (by rw [presetBytes_size]; cases a.preset <;> simp [errOff])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i3 a.preset) s3 := ⟨_, rfl⟩
  have hst4 := step_jcc_ae disp3 s3 hLive3 hcanErr3
  have hs4_raw2 : s4 = X86.step ⟨.jcc .ae disp3, 2⟩ s3 := hs4_raw.trans (by dsimp only [i3, disp3])
  rw [← hs4_raw2] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩ := hst4
  have hs4_mem_eq : s4.mem = s0.mem := by rw [hs4_mem, hs3, hs2, hs1]
  have hs4_rsp : s4.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs4_regs, hs3, hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs4_df_eq : s4.flags.df = false := by
    rw [hs4_df, hs3, hs2, hs1]; exact hadm.direction
  have hs4_pres : ∀ r ∈ sysvCalleeSaved, s4.regs.get r = s0.regs.get r := by
    intro r hr
    have hne1 : r ≠ .r8 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne2 : r ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs4_regs, hs3, hs2, Regs.get_set_ne _ _ _ _ hne1.symm, hs1, Regs.get_set_ne _ _ _ _ hne2.symm]

  have hacc0 : fnAccessOf i0 s0 = [⟨false, addr a.slot, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
      i0, s0, hSlotVal]
  have hacc1 : fnAccessOf i1 s1 = [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩] := by
    have hadd30 : addr a.state + 0x30#64 = addr (a.state + beaconStateSlotOffset) :=
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hStateSlotFit; omega)
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
      i1, hrdi1, hadd30]
  have hacc2 : fnAccessOf i2 s2 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i2]
  have hacc3 : fnAccessOf (i3 a.preset) s3 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, i3]

  have hPreReads : fnDataBytes e false [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] =
      ((List.range 8).map (fun j => addr (a.slot + j)) ++
       (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e) := by
    have hmapSlot : (List.range 8).map (fun j => addr a.slot + BitVec.ofNat 64 j) =
        (List.range 8).map (fun j => addr (a.slot + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat a.slot j (by unfold Fits at hSlotFit; have := List.mem_range.mp hj; omega)
    have hmapSS : (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) =
        (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (a.state + beaconStateSlotOffset) j
        (by unfold Fits at hStateSlotFit; have := List.mem_range.mp hj; omega)
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, DataAccess.addresses]
    unfold pubFilter
    rw [hmapSlot, hmapSS]
  have hPreWrites : fnDataBytes e true [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3]

  by_cases hlt : slotVal < stateSlotVal
  · -- Branch 1 not taken (`slot < state.slot`)
    have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true hlt
    have hs4_rip_eq : s4.rip = e.base + BitVec.ofNat 64 12 := by
      rw [hs4_rip, hcf_t]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs3]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hLoad4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem_eq]; exact hload0

    -- Step 4: mov %r8, %r9
    have hFetch4 : e.fetch s4 = some i4 :=
      fetch_at_off e a.preset s4 12 i4 hLoad4 hfetch hs4_rip_eq (by simp [instrAt])
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
    have hr8_4 : s4.regs.get .r8 = BitVec.ofNat 64 stateSlotVal := by
      rw [hs4_regs, hs3]; exact hr8_2
    have hs5 : s5 = { s4 with
        regs := s4.regs.set .r9 (BitVec.ofNat 64 stateSlotVal)
        rip := e.base + BitVec.ofNat 64 15 } := by
      rw [hs5_raw]
      dsimp only [i4]
      rw [step_mov_reg_reg .q .r9 .r8 hs4_live]
      have hgr8 : s4.getReg .q .r8 = BitVec.ofNat 64 stateSlotVal := (getReg_q s4 .r8).trans hr8_4
      have hRip5 : s4.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 15 := by
        rw [hs4_rip_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hgr8, hRip5]
      simp [Value.writeView]
    have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hs4_live
    have hLoad5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5]; exact hLoad4
    have hs5_rsp : s5.regs.get .rsp = s0.regs.get .rsp := by rw [hs5, Regs.get_set_ne _ _ _ _ (by decide), hs4_rsp]
    have hs5_df : s5.flags.df = false := by rw [hs5]; exact hs4_df_eq
    have hs5_pres : ∀ r ∈ sysvCalleeSaved, s5.regs.get r = s0.regs.get r := by
      intro r hr
      have hne9 : r ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5, Regs.get_set_ne _ _ _ _ hne9.symm]; exact hs4_pres r hr

    -- Step 5: sub %rcx, %r9
    have hFetch5 : e.fetch s5 = some i5 :=
      fetch_at_off e a.preset s5 15 i5 hLoad5 hfetch (by rw [hs5]) (by simp [instrAt])
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
    have hrcx5 : s5.regs.get .rcx = BitVec.ofNat 64 slotVal := by
      rw [hs5, Regs.get_set_ne _ _ _ _ (by decide), hs4_regs, hs3]; exact hrcx2
    have hr9_5 : s5.regs.get .r9 = BitVec.ofNat 64 stateSlotVal := by
      rw [hs5, Regs.get_set_same]
    have hsubVal : BitVec.ofNat 64 stateSlotVal - BitVec.ofNat 64 slotVal =
        BitVec.ofNat 64 (stateSlotVal - slotVal) := by
      apply BitVec.eq_of_toNat_eq
      have hle : BitVec.ofNat 64 slotVal ≤ BitVec.ofNat 64 stateSlotVal := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt]
        omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hSlotLt, Nat.mod_eq_of_lt hStateSlotLt,
        Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64)]
    have hs6 : s6 = { s5 with
        regs := s5.regs.set .r9 (BitVec.ofNat 64 (stateSlotVal - slotVal))
        flags := Flags.sub .q (BitVec.ofNat 64 stateSlotVal) (BitVec.ofNat 64 slotVal) s5.flags
        rip := e.base + BitVec.ofNat 64 18 } := by
      rw [hs6_raw]
      dsimp only [i5]
      rw [step_sub_reg_reg .q .r9 .rcx hLive5]
      have hgr9 : s5.getReg .q .r9 = BitVec.ofNat 64 stateSlotVal := (getReg_q s5 .r9).trans hr9_5
      have hgc : s5.getReg .q .rcx = BitVec.ofNat 64 slotVal := (getReg_q s5 .rcx).trans hrcx5
      have hRip6 : s5.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 18 := by
        rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hgr9, hgc, hRip6]
      simp [Flags.subResult, hsubVal, Value.writeView]
    have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
    have hLoad6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6]; exact hLoad5
    have hs6_rsp : s6.regs.get .rsp = s0.regs.get .rsp := by rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), hs5_rsp]
    have hs6_df : s6.flags.df = false := by rw [hs6]; exact hs5_df
    have hs6_pres : ∀ r ∈ sysvCalleeSaved, s6.regs.get r = s0.regs.get r := by
      intro r hr
      have hne9 : r ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6, Regs.get_set_ne _ _ _ _ hne9.symm]; exact hs5_pres r hr

    -- Step 6: cmp $N, %r9
    have hFetch6 : e.fetch s6 = some (i6 a.preset) :=
      fetch_at_off e a.preset s6 18 (i6 a.preset) hLoad6 hfetch (by rw [hs6]) (by simp [instrAt])
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step (i6 a.preset) s6 := ⟨_, rfl⟩
    have hr9_6 : s6.regs.get .r9 = BitVec.ofNat 64 (stateSlotVal - slotVal) := by
      rw [hs6, Regs.get_set_same]
    have hs7 : s7 = { s6 with
        flags := Flags.sub .q (BitVec.ofNat 64 (stateSlotVal - slotVal))
          (BitVec.ofNat 64 (slotsPerHistoricalRoot a.preset)) s6.flags
        rip := e.base + BitVec.ofNat 64 (offJA a.preset) } := by
      rw [hs7_raw]
      dsimp only [i6]
      rw [step_cmp_reg_imm .q .r9 _ hLive6]
      have hgr9 : s6.getReg .q .r9 = BitVec.ofNat 64 (stateSlotVal - slotVal) :=
        (getReg_q s6 .r9).trans hr9_6
      have hRip7 : s6.rip + BitVec.ofNat 64 (match a.preset with | .mainnet => 7 | .minimal => 4) =
          e.base + BitVec.ofNat 64 (offJA a.preset) := by
        rw [hs6]; cases a.preset <;> simp [offJA, BitVec.add_assoc] <;> decide
      rw [hgr9, trunc_q, hRip7]
    have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
    have hLoad7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7]; exact hLoad6
    have hs7_rsp : s7.regs.get .rsp = s0.regs.get .rsp := by rw [hs7]; exact hs6_rsp
    have hs7_df : s7.flags.df = false := by rw [hs7]; exact hs6_df
    have hs7_pres : ∀ r ∈ sysvCalleeSaved, s7.regs.get r = s0.regs.get r := by
      intro r hr; rw [hs7]; exact hs6_pres r hr
    have hs7_a : (!s7.flags.cf && !s7.flags.zf) =
        decide (slotsPerHistoricalRoot a.preset < stateSlotVal - slotVal) := by
      rw [hs7, flags_sub_q_a, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : stateSlotVal - slotVal < 2 ^ 64),
        Nat.mod_eq_of_lt (by cases a.preset <;> decide : slotsPerHistoricalRoot a.preset < 2 ^ 64)]

    -- Step 7: ja errOff
    have hFetch7 : e.fetch s7 = some (i7 a.preset) :=
      fetch_at_off e a.preset s7 (offJA a.preset) (i7 a.preset) hLoad7 hfetch (by rw [hs7])
        (by cases a.preset <;> simp [instrAt, offJA])
        (by rw [presetBytes_size]; cases a.preset <;> simp [offJA] <;> decide)
        (by cases a.preset <;> simp [offJA])
    let disp7 : Val := match a.preset with | .mainnet => 0x28#64 | .minimal => 0x25#64
    have hErrTgt7 : s7.rip + 2#64 + disp7 = e.base + BitVec.ofNat 64 (errOff a.preset) := by
      rw [hs7]
      dsimp only [disp7]
      cases a.preset <;> simp [offJA, errOff, BitVec.add_assoc] <;> decide
    have hcanErr7 : (!s7.flags.cf && !s7.flags.zf) = true →
        canonical (s7.rip + 2#64 + disp7) = true := by
      intro _
      rw [hErrTgt7]
      exact bytesLoaded_canonical_at hload0 (errOff a.preset)
        (by rw [presetBytes_size]; cases a.preset <;> simp [errOff])
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (i7 a.preset) s7 := ⟨_, rfl⟩
    have hst8 := step_jcc_a disp7 s7 hLive7 hcanErr7
    have hs8_raw2 : s8 = X86.step ⟨.jcc .a disp7, 2⟩ s7 := hs8_raw.trans (by dsimp only [i7, disp7])
    rw [← hs8_raw2] at hst8
    obtain ⟨hs8_live, hs8_mem, hs8_rip, hs8_df, hs8_regs⟩ := hst8
    have hs8_mem_eq : s8.mem = s0.mem := by rw [hs8_mem, hs7, hs6, hs5]; exact hs4_mem_eq
    have hs8_rsp : s8.regs.get .rsp = s0.regs.get .rsp := by rw [hs8_regs]; exact hs7_rsp
    have hs8_df_eq : s8.flags.df = false := by rw [hs8_df]; exact hs7_df
    have hs8_pres : ∀ r ∈ sysvCalleeSaved, s8.regs.get r = s0.regs.get r := by
      intro r hr; rw [hs8_regs]; exact hs7_pres r hr

    have hacc4 : fnAccessOf i4 s4 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i4]
    have hacc5 : fnAccessOf i5 s5 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i5]
    have hacc6 : fnAccessOf (i6 a.preset) s6 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i6]
    have hacc7 : fnAccessOf (i7 a.preset) s7 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, i7]

    by_cases hgt : slotsPerHistoricalRoot a.preset < stateSlotVal - slotVal
    · -- Branch 2 taken (`state.slot - slot > SLOTS_PER_HISTORICAL_ROOT`)
      have hout : ¬inWindow m a := by unfold inWindow; dsimp only [slotVal, stateSlotVal] at *; omega
      have ha_t : (!s7.flags.cf && !s7.flags.zf) = true := by rw [hs7_a]; exact decide_eq_true hgt
      have hs8_rip_err : s8.rip = e.base + BitVec.ofNat 64 (errOff a.preset) := by
        rw [hs8_rip, ha_t]; simp only [ite_true]; exact hErrTgt7
      obtain ⟨f, trErr, hrunErr, hclErr, hraxErr, hmemErr, hrspErr, hdfErr, hpresErr, hripErr,
        hObsErr, hLenErr⟩ :=
        run_err_tail e m a himgCopy hadm hbound s8 hs8_live hs8_mem_eq hs8_rip_err hs8_rsp hs8_df_eq hs8_pres
      let preTrace : List (Val × Instr) :=
        [(s0.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i3 a.preset),
         (s4.rip, i4), (s5.rip, i5), (s6.rip, i6 a.preset), (s7.rip, i7 a.preset)]
      let trace := preTrace ++ trErr
      have hrun : Run e.fetch s0 trace f :=
        .step hLive0 hFetch0 (hs1_raw ▸
        .step hLive1 hFetch1 (hs2_raw ▸
        .step hLive2 hFetch2 (hs3_raw ▸
        .step hLive3 hFetch3 (hs4_raw ▸
        .step hs4_live hFetch4 (hs5_raw ▸
        .step hLive5 hFetch5 (hs6_raw ▸
        .step hLive6 hFetch6 (hs7_raw ▸
        .step hLive7 hFetch7 (hs8_raw ▸ hrunErr))))))))
      have hcl : closes 0 trace = true := by
        have : ∀ (t1 t2 : List (Val × Instr)),
            (∀ x ∈ t1, isCall x.2 = false ∧ isReturn x.2 = false) →
            closes 0 t2 = true → closes 0 (t1 ++ t2) = true := by
          intro t1 t2 ht1 ht2
          induction t1 with
          | nil => exact ht2
          | cons hd tl ih =>
            have hh := ht1 hd List.mem_cons_self
            rcases hd with ⟨_, inst⟩
            dsimp only at hh
            simp only [List.cons_append, closes, hh.1, hh.2, Bool.false_eq_true, ↓reduceIte]
            exact ih (fun x hx => ht1 x (List.mem_cons_of_mem _ hx))
        apply this preTrace trErr _ hclErr
        intro x hx
        simp only [preTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · cases a.preset <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · cases a.preset <;> exact ⟨rfl, rfl⟩
        · cases a.preset <;> exact ⟨rfl, rfl⟩
      have hfold8 : (preTrace.map Prod.snd).foldl (fun st i => X86.step i st) s0 = s8 := by
        simp only [preTrace, List.map, List.foldl_cons, List.foldl_nil,
          ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
      have hobsSplit : observe s0 (trace.map Prod.snd) =
          [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset),
           (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] ++
          observe s8 (trErr.map Prod.snd) := by
        rw [show trace = preTrace ++ trErr from rfl, List.map_append, observe_append, hfold8]
        congr 1
        simp only [preTrace, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
          ← hs5_raw, ← hs6_raw, ← hs7_raw]
      obtain ⟨hReadsErr, hWritesErr, hCallsErr, hStackErr⟩ := hObsErr _ rfl
      have hReads : (fnProject e f trace).reads =
          ((List.range 8).map (fun j => addr (a.slot + j)) ++
           (List.range 8).map (fun j => addr (a.state + beaconStateSlotOffset + j))).filter (pubFilter e) := by
        change fnDataBytes e false (observe s0 (trace.map Prod.snd)) = _
        rw [hobsSplit, fnDataBytes_append, hReadsErr, List.append_nil]
        rw [show [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset), (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] =
            [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] ++ [(s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] from rfl,
          fnDataBytes_append, hPreReads]
        simp [fnDataBytes, fnAccessList, hacc4, hacc5, hacc6, hacc7]
      have hWrites : (fnProject e f trace).writes = [] := by
        change fnDataBytes e true (observe s0 (trace.map Prod.snd)) = []
        rw [hobsSplit, fnDataBytes_append, hWritesErr, List.append_nil]
        rw [show [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset), (s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] =
            [(s0, i0), (s1, i1), (s2, i2), (s3, i3 a.preset)] ++ [(s4, i4), (s5, i5), (s6, i6 a.preset), (s7, i7 a.preset)] from rfl,
          fnDataBytes_append, hPreWrites]
        simp [fnDataBytes, fnAccessList, hacc4, hacc5, hacc6, hacc7]
      have hCalls : (fnProject e f trace).calls = [] := by
        change calls e (observe s0 (trace.map Prod.snd)) = []
        rw [hobsSplit, calls_append, hCallsErr, List.append_nil]
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · cases a.preset <;> rfl
        · rfl
        · rfl
        · cases a.preset <;> rfl
        · cases a.preset <;> rfl
      have hStack : (fnProject e f trace).stack ≤ spec.stackBound .x86_64 m a := by
        dsimp only [fnProject, spec, GetBlockRootAtSlot.spec]
        rw [hobsSplit]
        apply stackUse_append_le
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hrsp8]; exact Nat.le_refl 8
          · rw [hs1_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs2_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs3_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs4_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs5_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs6_rsp, hrsp8]; exact Nat.le_refl 8
          · rw [hs7_rsp, hrsp8]; exact Nat.le_refl 8
        · exact hStackErr
      have hSteps : (fnProject e f trace).steps = 10 := by
        simp [fnProject, trace, preTrace, hLenErr]
      have hResult : spec.result m a (fnProject e f trace).status (fnProject e f trace).after := by
        dsimp only [spec, GetBlockRootAtSlot.spec]
        rw [result_err_iff m a _ _ hout]
        refine ⟨by change (f.regs.get .rax).toNat = Status.INVALID_BLOCK_ROOT_SLOT; rw [hraxErr]; rfl, ?_⟩
        intro i _
        change f.mem.read (addr (a.out + i)) = m (addr (a.out + i))
        rw [hmemErr]
        exact hadm.memory (addr (a.out + i))
      have hReadsPerm : ∀ p ∈ (fnProject e f trace).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [hReads] at hp
        simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), _⟩
        · have hadd : addr (a.slot + j) = addr a.slot + BitVec.ofNat 64 j :=
            (addr_add_nat a.slot j (by unfold Fits at hSlotFit; omega)).symm
          rw [hadd]; exact Or.inl (Or.inr (within_of_add hSlotFit hj))
        · have hw : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + beaconStateSlotOffset + j)) := by
            have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hStateSlotFit; omega
            simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
            have := (block_bounds a.preset).2; omega
          exact Or.inl (Or.inl hw)
      have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
          ¬Lantern.Proofs.X86_64.Contract.stack e p → (fnProject e f trace).after p = m p := by
        intro p _ _ _
        change f.mem.read p = m p
        rw [hmemErr]; exact hadm.memory p
      have hRet : Returned e f := ⟨hripErr, hrspErr, hpresErr, hdfErr⟩
      refine ⟨f, trace, hrun, hcl, ?_, hRet, ?_, ?_, hCalls, rfl, ?_⟩
      · exact
          { result := hResult
            writes := fun p hp => by rw [hWrites] at hp; cases hp
            reads := hReadsPerm
            unchanged := hUnchanged
            rollback := fun _ _ hp => False.elim hp
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCalls] at hc; cases hc
            stack := hStack
            steps := by rw [hSteps]; dsimp only [stepBound]; decide
            effects := rfl }
      · have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
        have hgt' : slotsPerHistoricalRoot a.preset <
            u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot := hgt
        rw [hReads]; simp only [hlt', not_true_eq_false, hgt', ↓reduceIte]
      · simp [hout, hWrites]
      · have hlt' : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) := hlt
        have hgt' : slotsPerHistoricalRoot a.preset <
            u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot := hgt
        rw [hSteps]; simp only [hlt', not_true_eq_false, hgt', ↓reduceIte]

    · have hs8_rdi : s8.regs.get .rdi = addr a.state := by
        have h2 : s2.regs.get .rdi = addr a.state := by rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hrdi1]
        have h4 : s4.regs.get .rdi = addr a.state := by rw [hs4_regs, hs3, h2]
        have h5 : s5.regs.get .rdi = addr a.state := by rw [hs5, Regs.get_set_ne _ _ _ _ (by decide), h4]
        have h6 : s6.regs.get .rdi = addr a.state := by rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), h5]
        have h7 : s7.regs.get .rdi = addr a.state := by rw [hs7, h6]
        rw [hs8_regs, h7]
      have hs8_rdx : s8.regs.get .rdx = addr a.out := by
        have h1 : s1.regs.get .rdx = addr a.out := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hOutVal
        have h2 : s2.regs.get .rdx = addr a.out := by rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), h1]
        have h4 : s4.regs.get .rdx = addr a.out := by rw [hs4_regs, hs3, h2]
        have h5 : s5.regs.get .rdx = addr a.out := by rw [hs5, Regs.get_set_ne _ _ _ _ (by decide), h4]
        have h6 : s6.regs.get .rdx = addr a.out := by rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), h5]
        have h7 : s7.regs.get .rdx = addr a.out := by rw [hs7, h6]
        rw [hs8_regs, h7]
      have hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 slotVal := by
        have h6 : s6.regs.get .rcx = BitVec.ofNat 64 slotVal := by rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), hrcx5]
        have h7 : s7.regs.get .rcx = BitVec.ofNat 64 slotVal := by rw [hs7, h6]
        rw [hs8_regs, h7]
      have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 (offJA a.preset) := by rw [hs7]
      exact eval_branch3 e m a himgCopy hadm hbound hStateFit hSlotFit hOutFit hload0 hrsp8 hStateSlotFit
        s1 s2 s3 s4 s5 s6 s7 s8 hs1_raw hs2_raw hs3_raw hs4_raw hs5_raw hs6_raw hs7_raw hs8_raw
        hLive0 hLive1 hLive2 hLive3 hs4_live hLive5 hLive6 hLive7 hs8_live
        hFetch0 hFetch1 hFetch2 hFetch3 hFetch4 hFetch5 hFetch6 hFetch7
        hs1_rsp hs2_rsp hs3_rsp hs4_rsp hs5_rsp hs6_rsp hs7_rsp hs8_rsp
        hs8_mem_eq hs8_df_eq hs8_pres hs8_rip hs7 hs7_a hs8_rdi hs8_rdx hs8_rcx hs7_rip
        hPreReads hPreWrites hacc4 hacc5 hacc6 hacc7 hlt hgt
  · exact eval_branch1 e m a himgCopy hadm hbound hSlotFit hrsp8 hStateSlotFit
      s1 s2 s3 s4 hs1_raw hs2_raw hs3_raw hs4_raw hLive0 hLive1 hLive2 hLive3 hs4_live
      hFetch0 hFetch1 hFetch2 hFetch3 hs1_rsp hs2_rsp hs3_rsp hs4_rsp
      hs4_mem_eq hs4_df_eq hs4_pres hs3_cf hs4_rip hErrTgt3 hPreReads hPreWrites hlt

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
  have hSlotEq : u64At m₁ a.slot = u64At m₂ a.slot := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.slot + j) = byteAt m₂ (a.slot + j) := by
      intro j hj
      have hfit : Fits a.slot 8 := hent1.2.2.2.1
      have hw : Within a.slot 8 (addr (a.slot + j)) := by
        rw [← addr_add_nat a.slot j (by unfold Fits at hfit; omega)]
        exact within_of_add hfit hj
      have hm := hnonsec (addr (a.slot + j)) (Or.inr hw) (fun h => h)
      simp only [byteAt, hm]
    exact readLE_eq_of_bytes m₁ m₂ a.slot 8 0 (by simpa using hbytes)
  have hStateSlotEq : u64At m₁ (a.state + beaconStateSlotOffset) =
      u64At m₂ (a.state + beaconStateSlotOffset) := by
    have hbytes : ∀ j < 8, byteAt m₁ (a.state + beaconStateSlotOffset + j) =
        byteAt m₂ (a.state + beaconStateSlotOffset + j) := by
      intro j hj
      have hfit : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
      have hb := (block_bounds a.preset).2
      have hlt' : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by unfold Fits at hfit; omega
      have hw : Within a.state (beaconStateMinBytes a.preset)
          (addr (a.state + beaconStateSlotOffset + j)) := by
        simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega
      have hm := hnonsec (addr (a.state + beaconStateSlotOffset + j)) (Or.inl hw) (fun h => h)
      simp only [byteAt, hm]
    have h1 := readLE_eq_of_bytes m₁ m₂ (a.state + beaconStateSlotOffset) 8 0 (by simpa using hbytes)
    simpa [u64At] using h1
  have hWinEq : inWindow m₁ a ↔ inWindow m₂ a := by
    unfold inWindow; rw [hSlotEq, hStateSlotEq]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds₁, hrds₂, hSlotEq, hStateSlotEq, hpf]
  · rw [hwrs₁, hwrs₂, hpf]
    by_cases hw : inWindow m₁ a
    · have hw2 : inWindow m₂ a := hWinEq.mp hw
      simp [hw, hw2]
    · have hw2 : ¬inWindow m₂ a := fun h => hw (hWinEq.mpr h)
      simp [hw, hw2]
  · rw [hstp₁, hstp₂, hSlotEq, hStateSlotEq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes1
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.slot)).set .rdx (addr a.out)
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
          simp only [argsList, GetBlockRootAtSlot.argsList, a, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h <;> rw [h] <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => simp [e, cpu, regs, argsList, GetBlockRootAtSlot.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 1 => simp [e, cpu, regs, argsList, GetBlockRootAtSlot.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 2 => simp [e, cpu, regs, argsList, GetBlockRootAtSlot.argsList, a, sysvArgRegs, Regs.get_set_same]
          | n + 3 => exfalso; revert hi; simp [argsList, GetBlockRootAtSlot.argsList]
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
          · change ¬(p - 0x10000#64).toNat < 67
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
          change ¬(p - 0x10000#64).toNat < 67
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_get_block_root_at_slot
