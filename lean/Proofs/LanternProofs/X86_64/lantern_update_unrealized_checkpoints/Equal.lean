import LanternReference.UpdateUnrealizedCheckpoints
import LanternModels.X86_64.lantern_update_unrealized_checkpointsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Program

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_update_unrealized_checkpoints` (`fork` object, 80 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_update_unrealized_checkpoints

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_update_unrealized_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateUnrealizedCheckpoints
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateUnrealizedCheckpoints.spec
abbrev argsList := Lantern.Reference.UpdateUnrealizedCheckpoints.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 21

private theorem bytes0_size : bytes0.size = 80 := by decide

private def i00 : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x68#64 }, 4⟩
private def i26 : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x90#64 }, 7⟩
private def i4f : Instr := ⟨.ret, 1⟩

private def iMovEpoch (src : GPR) : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some src }), 3⟩
private def iCmpEpoch : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rax }), 3⟩
private def iJbe : Instr := ⟨.jcc .be 0x1a#64, 2⟩
private def iLoad0 (src : GPR) : Instr := ⟨.vload .dqu .x0 { base := some src }, 4⟩
private def iLoad1 (src : GPR) : Instr := ⟨.vload .dqu .x1 { base := some src, disp := 0x10#64 }, 5⟩
private def iStore0 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private def iStore1 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 0x10#64 } .x1, 5⟩
private def iLoad4 (src : GPR) : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some src, disp := 0x20#64 }), 4⟩
private def iStore4 : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 0x20#64 }) (.reg .r11), 4⟩

def instrAt : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some (iMovEpoch .rsi)
  | 0x07 => some iCmpEpoch
  | 0x0a => some iJbe
  | 0x0c => some (iLoad0 .rsi)
  | 0x10 => some (iLoad1 .rsi)
  | 0x15 => some iStore0
  | 0x19 => some iStore1
  | 0x1e => some (iLoad4 .rsi)
  | 0x22 => some iStore4
  | 0x26 => some i26
  | 0x2d => some (iMovEpoch .rdx)
  | 0x30 => some iCmpEpoch
  | 0x33 => some iJbe
  | 0x35 => some (iLoad0 .rdx)
  | 0x39 => some (iLoad1 .rdx)
  | 0x3e => some iStore0
  | 0x42 => some iStore1
  | 0x47 => some (iLoad4 .rdx)
  | 0x4b => some iStore4
  | 0x4f => some i4f
  | _    => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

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
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with exec := fnExec }

/-! ## Step & Memory Helpers -/

private theorem step_lea_base_disp (dst src : GPR) (disp : Val) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) :
    X86.step ⟨.lea .q dst { base := some src, disp := disp }, len⟩ s =
      { s with
        regs := s.regs.set dst (s.regs.get src + disp)
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView]

private theorem step_cmp_reg_mem_base (r base : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg r) (.mem { base := some base }), len⟩ s =
      { s with
        flags := Flags.sub .q (s.getReg .q r) (s.mem.readSize .q (s.regs.get base)) s.flags
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.setRip]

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

private theorem cc_be_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  have hm : ∀ x : Val, x &&& Size.q.mask = x := fun x => by
    rw [show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  change (Flags.subCF .q a b || Value.isZero .q (Flags.subResult .q a b)) = decide (a.toNat ≤ b.toNat)
  unfold Flags.subCF Flags.subResult Value.isZero Value.uval Value.trunc
  simp only [hm]
  by_cases hlt : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : (a - b == 0#64) = false := beq_false_of_ne (fun h => heq (by bv_omega))
      have hnle : ¬(a.toNat ≤ b.toNat) := fun h => heq (by bv_omega)
      simp [hlt, hnle, hne]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi, Nat.add_sub_cancel_left]

private theorem readN_toNat_eq_readLE_local (mem : Mem) (m : Lantern.Reference.Memory) :
    ∀ (n a : Nat), a + n ≤ 2 ^ 64 → n ≤ 8 →
      (∀ j < n, mem.read (addr (a + j)) = m (addr (a + j))) →
      (mem.readN (addr a) n).toNat = readLE m a n
  | 0, _, _, _, _ => by simp [Mem.readN, readLE]
  | n + 1, a, hfit, hn, hm => by
    have ih' : (mem.readN (addr a + 1) n).toNat = readLE m (a + 1) n := by
      cases n with
      | zero => simp [Mem.readN, readLE]
      | succ k =>
        have h1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
        have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
        rw [hadd]
        exact readN_toNat_eq_readLE_local mem m (k + 1) (a + 1) h1 (by omega) (fun j hj => by
          rw [show a + 1 + j = a + (j + 1) by omega]; exact hm (j + 1) (by omega))
    have htail_lt : readLE m (a + 1) n < 256 ^ n := Mem.readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
    have hhi_lt : (mem.readN (addr a + 1) n).toNat < 2 ^ 56 := by omega
    have hlo_lt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
    have hbyte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      have h0 := hm 0 (by omega)
      simp only [Nat.add_zero] at h0
      simp [byteAt, h0]
    unfold Mem.readN readLE
    let hi := mem.readN (addr a + 1) n
    let lo := (mem.read (addr a)).setWidth 64
    have hlo_val : lo.toNat = (mem.read (addr a)).toNat := by
      dsimp [lo]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt (by decide : 256 < 2 ^ 64))]
    have hshl : (hi <<< 8).toNat = hi.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
    have hdisj : (hi <<< 8) &&& lo = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk : k < 8
      · have : (hi <<< 8).getLsbD k = false := by simp [BitVec.getLsbD_shiftLeft, hk]
        simp [this]
      · have hlo_bit : lo.getLsbD k = false := by
          change lo.toNat.testBit k = false
          rw [hlo_val]
          have hpow' : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) hpow'))
        simp [hlo_bit]
    have hor : (hi <<< 8 ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      have hadd_or := BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
      rw [← hadd_or, BitVec.toNat_add, hshl, hlo_val, Nat.mod_eq_of_lt]
      have : hi.toNat < 2 ^ 56 := hhi_lt
      omega
    show (hi <<< 8 ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor, hlo_val, ih', hbyte]
    omega

private theorem readSize_q_eq_of_bytes (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ j < 8, mem.read (addr (a + j)) = m (addr (a + j))) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  unfold Mem.readSize Size.bytes
  rw [readN_toNat_eq_readLE_local mem m 8 a hfit (by omega) hm,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mem.u64At_lt m a)]
  rfl

private theorem fetch_at_off (e : Env) (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded bytes0 e.base s.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hinstr : instrAt off = some i)
    (hfit : off + i.len ≤ bytes0.size) :
    e.fetch s = some i := by
  rw [hfetch]
  exact fetchAt_of_loaded bytes0 instrAt e.base s off i hload hrip hinstr hfit (by rw [bytes0_size] at hfit; omega)

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem fnDataBytes_append (e : Env) (w : Bool) (xs ys : List (Cpu × Instr)) :
    fnDataBytes e w (xs ++ ys) = fnDataBytes e w xs ++ fnDataBytes e w ys := by
  simp [fnDataBytes, fnAccessList, List.flatMap_append, List.filter_append]

private theorem fnDataBytes_cons (e : Env) (w : Bool) (x : Cpu × Instr) (xs : List (Cpu × Instr)) :
    fnDataBytes e w (x :: xs) = fnDataBytes e w [x] ++ fnDataBytes e w xs :=
  fnDataBytes_append e w [x] xs

private theorem fnDataBytes_nil (e : Env) (w : Bool) :
    fnDataBytes e w [] = [] := by
  simp [fnDataBytes, fnAccessList]

private theorem mem_readN_succ2 (m : Mem) (a : Val) (n : Nat) :
    m.readN a (n + 2) = (m.readN (a + 1) (n + 1) <<< 8) ||| (m.read a).setWidth 64 := rfl

private theorem mem_readN_eq_of_bytes (m₁ m₂ : Mem) :
    ∀ (n : Nat) (a : Val),
      (∀ j < n, m₁.read (a + BitVec.ofNat 64 j) = m₂.read (a + BitVec.ofNat 64 j)) →
      m₁.readN a n = m₂.readN a n
  | 0, _, _ => rfl
  | 1, a, h => by
    have h0 : m₁.read a = m₂.read a := by simpa using h 0 (by omega)
    simp [Mem.readN, h0]
  | n + 2, a, h => by
    have h0 : m₁.read a = m₂.read a := by simpa using h 0 (by omega)
    have htail := mem_readN_eq_of_bytes m₁ m₂ (n + 1) (a + 1) (fun j hj => by
      have ha : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [ha]; exact h (j + 1) (by omega))
    rw [mem_readN_succ2 m₁, mem_readN_succ2 m₂, h0, htail]

private theorem write_q_preserves_code (mem : Mem) (base : Nat) (v : Val) (hfit : Fits base 8)
    (eBase : Val) (hnot : ∀ k : Nat, k < bytes0.size → ¬Within base 8 (eBase + BitVec.ofNat 64 k))
    (hload : bytesLoaded bytes0 eBase mem) :
    bytesLoaded bytes0 eBase (mem.writeSize .q (addr base) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem base v hfit _ (hnot k.val k.isLt)]
  exact (hload.2 k).2

private theorem readLE_div_eq_byteAt (m : Lantern.Reference.Memory) (src : Nat) :
    ∀ (n k : Nat), k < n →
      readLE m src n / 256 ^ k % 256 = (m (addr (src + k))).toNat
  | 0, k, hk => by omega
  | n + 1, 0, _ => by
    simp only [Nat.pow_zero, Nat.div_one, readLE, byteAt, Nat.add_zero, UInt8.toNat_ofBitVec]
    have hb : (m (addr src)).toNat < 256 := (m _).isLt
    omega
  | n + 1, k + 1, hk => by
    have ih := readLE_div_eq_byteAt m (src + 1) n k (by omega)
    have hb : (byteAt m src).toNat < 256 := (byteAt m src).toBitVec.isLt
    simp only [readLE, Nat.pow_succ, Nat.mul_comm _ 256]
    rw [← Nat.div_div_eq_div_mul]
    have hdiv1 : ((byteAt m src).toNat + 256 * readLE m (src + 1) n) / 256 =
        readLE m (src + 1) n := by omega
    rw [hdiv1, ih, show src + 1 + k = src + (k + 1) by omega]

private theorem write_q_byte (mem : Mem) (base : Nat) (v : Val) (hfit : Fits base 8)
    (j : Nat) (hj : j < 8) :
    (mem.writeSize .q (addr base) v).read (addr (base + j)) =
      BitVec.ofNat 8 (v.toNat / 256 ^ j) := by
  have h1 : (mem.writeSize .q (addr base) v).read (addr (base + j)) =
      ((v >>> (8 * j)).setWidth 8) :=
    writeN_read_inside mem v 8 base hfit j hj
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h256 : 2 ^ (8 * j) = 256 ^ j := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have h28 : 2 ^ 8 = 256 := by decide
  rw [h256, h28]

private theorem write_q_read_eq_byteAt (mem : Mem) (mRef : Lantern.Reference.Memory)
    (base src : Nat) (v : Val) (hfit : Fits base 8)
    (hv : v = BitVec.ofNat 64 (u64At mRef src)) (j : Nat) (hj : j < 8) :
    (mem.writeSize .q (addr base) v).read (addr (base + j)) = mRef (addr (src + j)) := by
  rw [write_q_byte mem base v hfit j hj, hv]
  have hlt : u64At mRef src < 2 ^ 64 := Mem.u64At_lt mRef src
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact readLE_div_eq_byteAt mRef src 8 j hj

private theorem list_range_map_add (base len : Nat) (hfit : Fits base len) :
    (List.range len).map (fun j => addr base + BitVec.ofNat 64 j) =
      (List.range len).map (fun j => addr (base + j)) := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact addr_add_nat base j (by unfold Fits at hfit; omega)

private theorem fnDataBytes_single (e : Env) (s : Cpu) (i : Instr) (w : Bool) (base len : Nat)
    (hfit : Fits base len) (hacc : fnAccessOf i s = [⟨w, addr base, len⟩]) :
    fnDataBytes e w [(s, i)] =
      ((List.range len).map (fun j => addr (base + j))).filter (pubFilter e) := by
  cases w <;>
    simp [fnDataBytes, fnAccessList, hacc, DataAccess.addresses,
      list_range_map_add base len hfit] <;> rfl

private theorem fnDataBytes_split9 (e : Env) (w : Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Cpu × Instr) :
    fnDataBytes e w [x0, x1, x2, x3, x4, x5, x6, x7, x8] =
      fnDataBytes e w [x0] ++ fnDataBytes e w [x1] ++ fnDataBytes e w [x2] ++
      fnDataBytes e w [x3] ++ fnDataBytes e w [x4] ++ fnDataBytes e w [x5] ++
      fnDataBytes e w [x6] ++ fnDataBytes e w [x7] ++ fnDataBytes e w [x8] := by
  simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_append, List.flatMap_append, List.append_assoc]

private theorem fnDataBytes_split3 (e : Env) (w : Bool) (x0 x1 x2 : Cpu × Instr) :
    fnDataBytes e w [x0, x1, x2] =
      fnDataBytes e w [x0] ++ fnDataBytes e w [x1] ++ fnDataBytes e w [x2] := by
  simp only [fnDataBytes, fnAccessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_append, List.flatMap_append, List.append_assoc]

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

private theorem run_append {fetch : Cpu → Option Instr} {s s1 f : Cpu}
    {t1 t2 : List (Val × Instr)}
    (r1 : Run fetch s t1 s1) (r2 : Run fetch s1 t2 f) :
    Run fetch s (t1 ++ t2) f := by
  induction r1 with
  | nil => exact r2
  | step hlive hfetch _ ih => exact .step hlive hfetch (ih r2)

private theorem u64At_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (b₁ b₂ : Nat)
    (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  have go : ∀ (n o₁ o₂ : Nat), (∀ j < n, m₁ (addr (o₁ + j)) = m₂ (addr (o₂ + j))) →
      readLE m₁ o₁ n = readLE m₂ o₂ n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro o₁ o₂ hbytes
      have h0 : byteAt m₁ o₁ = byteAt m₂ o₂ := by
        simp only [byteAt]
        exact congrArg UInt8.ofBitVec (by simpa using hbytes 0 (by omega))
      have hrest := ih (o₁ + 1) (o₂ + 1) (fun j hj => by
        rw [show o₁ + 1 + j = o₁ + (j + 1) by omega, show o₂ + 1 + j = o₂ + (j + 1) by omega]
        exact hbytes (j + 1) (by omega))
      simp only [readLE, h0, hrest]
  exact go 8 b₁ b₂ h

private theorem holdsCheckpoint_of_mem_eq {m₁ m₂ : Lantern.Reference.Memory} {dst : Nat}
    {cp : EthLib.Consensus.Checkpoint} (h : HoldsCheckpoint m₁ dst cp)
    (heq : ∀ i < 40, m₂ (addr (dst + i)) = m₁ (addr (dst + i))) :
    HoldsCheckpoint m₂ dst cp := by
  refine ⟨?_, fun i => ?_⟩
  · have hu := u64At_eq_of_bytes m₂ m₁ dst dst (fun j hj => heq j (by omega))
    simpa [CHECKPOINT_EPOCH] using hu.trans h.1
  · have hb := h.2 i
    simp only [CHECKPOINT_ROOT, byteAt] at hb ⊢
    have hi8 : m₂ (addr (dst + 8 + i.val)) = m₁ (addr (dst + 8 + i.val)) := by
      rw [Nat.add_assoc]; exact heq (8 + i.val) (by omega)
    rw [hi8]; exact hb

private theorem holdsCheckpoint_of_copy (m₁ m₂ : Lantern.Reference.Memory) (dst src : Nat)
    (h : ∀ i < 40, m₁ (addr (dst + i)) = m₂ (addr (src + i))) :
    HoldsCheckpoint m₁ dst (checkpointAt m₂ src) := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [checkpointAt, CHECKPOINT_EPOCH, Nat.add_zero]
    rw [UInt64.toNat_ofNat_of_lt' (Mem.u64At_lt m₂ src)]
    exact u64At_eq_of_bytes m₁ m₂ dst src (fun j hj => h j (by omega))
  · have hc := (holdsCheckpoint_checkpointAt m₂ src).2 i
    dsimp only [CHECKPOINT_ROOT, byteAt] at hc ⊢
    rw [← hc]
    have hbi : m₁ (addr (dst + 8 + i.val)) = m₂ (addr (src + 8 + i.val)) := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact h (8 + i.val) (by omega)
    exact congrArg UInt8.ofBitVec hbi

private theorem write5_q_read (m0 m1 m2 m3 m4 m5 : Mem) (mRef : Lantern.Reference.Memory)
    (dst src : Nat) (hDst : Fits dst 40) (_hSrc : Fits src 40)
    (q0 q1 q2 q3 q4 : Val)
    (hm1 : m1 = m0.writeSize .q (addr dst) q0)
    (hm2 : m2 = m1.writeSize .q (addr (dst + 8)) q1)
    (hm3 : m3 = m2.writeSize .q (addr (dst + 16)) q2)
    (hm4 : m4 = m3.writeSize .q (addr (dst + 24)) q3)
    (hm5 : m5 = m4.writeSize .q (addr (dst + 32)) q4)
    (hq0 : q0 = BitVec.ofNat 64 (u64At mRef src))
    (hq1 : q1 = BitVec.ofNat 64 (u64At mRef (src + 8)))
    (hq2 : q2 = BitVec.ofNat 64 (u64At mRef (src + 16)))
    (hq3 : q3 = BitVec.ofNat 64 (u64At mRef (src + 24)))
    (hq4 : q4 = BitVec.ofNat 64 (u64At mRef (src + 32))) :
    ∀ i < 40, m5.read (addr (dst + i)) = mRef (addr (src + i)) := by
  have hF0 : Fits dst 8 := by unfold Fits at hDst ⊢; omega
  have hF1 : Fits (dst + 8) 8 := by unfold Fits at hDst ⊢; omega
  have hF2 : Fits (dst + 16) 8 := by unfold Fits at hDst ⊢; omega
  have hF3 : Fits (dst + 24) 8 := by unfold Fits at hDst ⊢; omega
  have hF4 : Fits (dst + 32) 8 := by unfold Fits at hDst ⊢; omega
  intro i hi
  by_cases h32 : 32 ≤ i
  · rw [hm5, show dst + i = (dst + 32) + (i - 32) by omega,
        show src + i = (src + 32) + (i - 32) by omega]
    exact write_q_read_eq_byteAt m4 mRef (dst + 32) (src + 32) q4 hF4 hq4 (i - 32) (by omega)
  · have hnot4 : ¬Within (dst + 32) 8 (addr (dst + i)) := by
      unfold Within
      have hlt64 : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
    rw [hm5, writeSize_q_unchanged m4 (dst + 32) q4 hF4 _ hnot4]
    by_cases h24 : 24 ≤ i
    · rw [hm4, show dst + i = (dst + 24) + (i - 24) by omega,
          show src + i = (src + 24) + (i - 24) by omega]
      exact write_q_read_eq_byteAt m3 mRef (dst + 24) (src + 24) q3 hF3 hq3 (i - 24) (by omega)
    · have hnot3 : ¬Within (dst + 24) 8 (addr (dst + i)) := by
        unfold Within
        have hlt64 : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
      rw [hm4, writeSize_q_unchanged m3 (dst + 24) q3 hF3 _ hnot3]
      by_cases h16 : 16 ≤ i
      · rw [hm3, show dst + i = (dst + 16) + (i - 16) by omega,
            show src + i = (src + 16) + (i - 16) by omega]
        exact write_q_read_eq_byteAt m2 mRef (dst + 16) (src + 16) q2 hF2 hq2 (i - 16) (by omega)
      · have hnot2 : ¬Within (dst + 16) 8 (addr (dst + i)) := by
          unfold Within
          have hlt64 : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
        rw [hm3, writeSize_q_unchanged m2 (dst + 16) q2 hF2 _ hnot2]
        by_cases h8 : 8 ≤ i
        · rw [hm2, show dst + i = (dst + 8) + (i - 8) by omega,
              show src + i = (src + 8) + (i - 8) by omega]
          exact write_q_read_eq_byteAt m1 mRef (dst + 8) (src + 8) q1 hF1 hq1 (i - 8) (by omega)
        · have hnot1 : ¬Within (dst + 8) 8 (addr (dst + i)) := by
            unfold Within
            have hlt64 : dst + i < 2 ^ 64 := by unfold Fits at hDst; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
          rw [hm2, writeSize_q_unchanged m1 (dst + 8) q1 hF1 _ hnot1, hm1]
          exact write_q_read_eq_byteAt m0 mRef dst src q0 hF0 hq0 i (by omega)

private def raiseReads (e : Env) (srcAddr dstAddr : Nat) (take : Bool) :
    List Lantern.Reference.Address :=
  (if take then
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + j)) ++
    (List.range 16).map (fun j => addr (srcAddr + j)) ++
    (List.range 16).map (fun j => addr (srcAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (srcAddr + 32 + j))
  else
    (List.range 8).map (fun j => addr (srcAddr + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + j))).filter (pubFilter e)

private def raiseWrites (e : Env) (dstAddr : Nat) (take : Bool) :
    List Lantern.Reference.Address :=
  (if take then
    (List.range 16).map (fun j => addr (dstAddr + j)) ++
    (List.range 16).map (fun j => addr (dstAddr + 16 + j)) ++
    (List.range 8).map (fun j => addr (dstAddr + 32 + j))
  else []).filter (pubFilter e)

private theorem raiseWrites_mem {e : Env} {dstAddr : Nat} {take : Bool}
    {p : Lantern.Reference.Address} (hp : p ∈ raiseWrites e dstAddr take) (hfit : Fits dstAddr 40) :
    Within dstAddr 40 p := by
  dsimp only [raiseWrites] at hp
  rw [List.mem_filter] at hp
  have hp1 := hp.1
  cases take
  · simp at hp1
  · simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp1
    rcases hp1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · dsimp only [Within, addr]; have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · dsimp only [Within, addr]; have hlt : dstAddr + 16 + j < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · dsimp only [Within, addr]; have hlt : dstAddr + 32 + j < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

private theorem raiseReads_mem {e : Env} {srcAddr dstAddr : Nat} {take : Bool}
    {p : Lantern.Reference.Address} (hp : p ∈ raiseReads e srcAddr dstAddr take)
    (hSrcFit : Fits srcAddr 40) (hDstFit : Fits dstAddr 40) :
    Within srcAddr 40 p ∨ Within dstAddr 8 p := by
  dsimp only [raiseReads] at hp
  rw [List.mem_filter] at hp
  have hp1 := hp.1
  cases take
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp1
    rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · left; dsimp only [Within, addr]; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · right; dsimp only [Within, addr]; have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hDstFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  · simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hp1
    rcases hp1 with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · left; dsimp only [Within, addr]; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · right; dsimp only [Within, addr]; have hlt : dstAddr + j < 2 ^ 64 := by unfold Fits at hDstFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; dsimp only [Within, addr]; have hlt : srcAddr + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; dsimp only [Within, addr]; have hlt : srcAddr + 16 + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · left; dsimp only [Within, addr]; have hlt : srcAddr + 32 + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

/-! ## Reusable `RAISE` Block Verification -/

private theorem raise_exec (e : Env) (s : Cpu) (off : Nat) (srcReg : GPR)
    (srcAddr dstAddr : Nat) (mInit : Lantern.Reference.Memory)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hload : bytesLoaded bytes0 e.base s.mem)
    (hlive : Live s)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hrax : s.regs.get .rax = addr dstAddr)
    (hsrcReg : s.regs.get srcReg = addr srcAddr)
    (hSrcNe : srcReg ≠ .r10 ∧ srcReg ≠ .r11 ∧ srcReg ≠ .rax ∧ srcReg ≠ .rsp)
    (hSrcFit : Fits srcAddr 40)
    (hDstFit : Fits dstAddr 40)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hMemSrc : ∀ i < 40, s.mem.read (addr (srcAddr + i)) = mInit (addr (srcAddr + i)))
    (hMemDst : ∀ i < 8, s.mem.read (addr (dstAddr + i)) = mInit (addr (dstAddr + i)))
    (hNoWrapCode : ∀ k : Nat, k < bytes0.size → ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 k))
    (hCanTarget : canonical (e.base + BitVec.ofNat 64 (off + 0x22)) = true)
    (hinstr0 : instrAt off = some (iMovEpoch srcReg))
    (hinstr1 : instrAt (off + 3) = some iCmpEpoch)
    (hinstr2 : instrAt (off + 6) = some iJbe)
    (hinstr3 : instrAt (off + 8) = some (iLoad0 srcReg))
    (hinstr4 : instrAt (off + 12) = some (iLoad1 srcReg))
    (hinstr5 : instrAt (off + 17) = some iStore0)
    (hinstr6 : instrAt (off + 21) = some iStore1)
    (hinstr7 : instrAt (off + 26) = some (iLoad4 srcReg))
    (hinstr8 : instrAt (off + 30) = some iStore4)
    (hfit_end : off + 34 ≤ bytes0.size) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch s tr f ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      tr.length = (if u64At mInit dstAddr < u64At mInit srcAddr then 9 else 3) ∧
      Live f ∧
      f.rip = e.base + BitVec.ofNat 64 (off + 0x22) ∧
      f.flags.df = s.flags.df ∧
      f.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g, g ≠ .r10 → g ≠ .r11 → f.regs.get g = s.regs.get g) ∧
      bytesLoaded bytes0 e.base f.mem ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.read p = s.mem.read p) ∧
      (if u64At mInit dstAddr < u64At mInit srcAddr then
        HoldsCheckpoint f.mem.read dstAddr (checkpointAt mInit srcAddr)
      else
        f.mem = s.mem) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) =
        raiseReads e srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) =
        raiseWrites e dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) ∧
      calls e (observe s (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  -- Step 0: movq (%srcReg), %r10
  have hf0 : e.fetch s = some (iMovEpoch srcReg) :=
    fetch_at_off e s off (iMovEpoch srcReg) hload hfetch hrip hinstr0 (by dsimp only [iMovEpoch]; omega)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (iMovEpoch srcReg) s := ⟨_, rfl⟩
  have hSrcFit8 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hDstFit8 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hSrcRead0 : s.mem.readSize .q (addr srcAddr) = BitVec.ofNat 64 (u64At mInit srcAddr) :=
    readSize_q_eq_of_bytes s.mem mInit srcAddr (fun j hj => hMemSrc j (by omega)) hSrcFit8
  have hs1 : s1 = { s with
      regs := s.regs.set .r10 (BitVec.ofNat 64 (u64At mInit srcAddr))
      rip := e.base + BitVec.ofNat 64 (off + 3) } := by
    rw [hs1_raw]; dsimp only [iMovEpoch]
    rw [step_mov_reg_mem .q .r10 { base := some srcReg } hlive rfl]
    have hea : Ea.addr { base := some srcReg } s (s.rip + BitVec.ofNat 64 3) = addr srcAddr := by
      simp [Ea.addr, Ea.offset, hsrcReg]
    have hrip1 : s.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 (off + 3) := by
      rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hwv : Value.writeView .q (s.regs.get .r10) (s.mem.readSize .q (addr srcAddr)) =
        BitVec.ofNat 64 (u64At mInit srcAddr) := by
      rw [hSrcRead0]; simp [Value.writeView]
    rw [hea, hrip1, hwv]
  have hlive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hlive
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1]; exact hload
  have hrax1 : s1.regs.get .rax = addr dstAddr := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrax
  have hsrc1 : s1.regs.get srcReg = addr srcAddr := by
    rw [hs1, Regs.get_set_ne _ _ _ _ hSrcNe.1.symm]; exact hsrcReg
  have hr10_1 : s1.regs.get .r10 = BitVec.ofNat 64 (u64At mInit srcAddr) := by
    rw [hs1]; exact Regs.get_set_same s.regs .r10 _

  -- Step 1: cmpq (%rax), %r10
  have hf1 : e.fetch s1 = some iCmpEpoch :=
    fetch_at_off e s1 (off + 3) iCmpEpoch hload1 hfetch (by rw [hs1]) hinstr1 (by dsimp only [iCmpEpoch]; omega)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step iCmpEpoch s1 := ⟨_, rfl⟩
  have hDstRead0 : s1.mem.readSize .q (addr dstAddr) = BitVec.ofNat 64 (u64At mInit dstAddr) := by
    have hm1 : s1.mem = s.mem := by rw [hs1]
    rw [hm1]
    exact readSize_q_eq_of_bytes s.mem mInit dstAddr hMemDst hDstFit8
  have hs2 : s2 = { s1 with
      flags := Flags.sub .q (BitVec.ofNat 64 (u64At mInit srcAddr))
        (BitVec.ofNat 64 (u64At mInit dstAddr)) s1.flags
      rip := e.base + BitVec.ofNat 64 (off + 6) } := by
    rw [hs2_raw]; dsimp only [iCmpEpoch]
    rw [step_cmp_reg_mem_base .r10 .rax 3 s1 hlive1]
    have hrip2 : s1.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 (off + 6) := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hgr10 : s1.getReg .q .r10 = BitVec.ofNat 64 (u64At mInit srcAddr) := by
      simp [Cpu.getReg, hr10_1]
    rw [hrax1, hDstRead0, hgr10, hrip2]
  have hlive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hlive1
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2]; exact hload1

  -- Step 2: jbe +0x1a
  have hf2 : e.fetch s2 = some iJbe :=
    fetch_at_off e s2 (off + 6) iJbe hload2 hfetch (by rw [hs2]) hinstr2 (by dsimp only [iJbe]; omega)
  have hcc : Cc.eval .be s2.flags =
      decide ((u64At mInit srcAddr) ≤ (u64At mInit dstAddr)) := by
    rw [hs2]; dsimp only
    rw [cc_be_of_sub_q]
    have hs_lt : u64At mInit srcAddr < 2 ^ 64 := Mem.u64At_lt mInit srcAddr
    have hd_lt : u64At mInit dstAddr < 2 ^ 64 := Mem.u64At_lt mInit dstAddr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_lt]

  -- Accesses of steps 0..2
  have hacc0 : fnAccessOf (iMovEpoch srcReg) s = [⟨false, addr srcAddr, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
      iMovEpoch, hsrcReg]
  have hacc1 : fnAccessOf iCmpEpoch s1 = [⟨false, addr dstAddr, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
      iCmpEpoch, hrax1]
  have hacc2 : fnAccessOf iJbe s2 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, iJbe]
  have hAcc0_r : fnDataBytes e false [(s, iMovEpoch srcReg)] =
      ((List.range 8).map (fun j => addr (srcAddr + j))).filter (pubFilter e) :=
    fnDataBytes_single e s (iMovEpoch srcReg) false srcAddr 8 hSrcFit8 hacc0
  have hAcc0_w : fnDataBytes e true [(s, iMovEpoch srcReg)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc0]
  have hAcc1_r : fnDataBytes e false [(s1, iCmpEpoch)] =
      ((List.range 8).map (fun j => addr (dstAddr + j))).filter (pubFilter e) :=
    fnDataBytes_single e s1 iCmpEpoch false dstAddr 8 hDstFit8 hacc1
  have hAcc1_w : fnDataBytes e true [(s1, iCmpEpoch)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc1]
  have hAcc2_r : fnDataBytes e false [(s2, iJbe)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc2]
  have hAcc2_w : fnDataBytes e true [(s2, iJbe)] = [] := by
    simp [fnDataBytes, fnAccessList, hacc2]

  by_cases hlt : u64At mInit dstAddr < u64At mInit srcAddr
  · -- Branch NOT taken: copy 40 bytes (steps 3..8)
    have hcc_f : Cc.eval .be s2.flags = false := by
      rw [hcc]; exact decide_eq_false (by omega)
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step iJbe s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 (off + 8) } := by
      rw [hs3_raw]; dsimp only [iJbe]
      rw [step_jcc .be 0x1a#64 hlive2 (fun h => by simp [hcc_f] at h), hcc_f]
      have hrip3 : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 (off + 8) := by
        rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [hrip3]
    have hlive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hlive2
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3]; exact hload2
    have hs3_mem : s3.mem = s.mem := by rw [hs3, hs2, hs1]
    have hrax3 : s3.regs.get .rax = addr dstAddr := by rw [hs3, hs2]; exact hrax1
    have hsrc3 : s3.regs.get srcReg = addr srcAddr := by rw [hs3, hs2]; exact hsrc1

    -- Step 3: movdqu (%srcReg), %xmm0
    have hf3 : e.fetch s3 = some (iLoad0 srcReg) :=
      fetch_at_off e s3 (off + 8) (iLoad0 srcReg) hload3 hfetch (by rw [hs3]) hinstr3 (by dsimp only [iLoad0]; omega)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (iLoad0 srcReg) s3 := ⟨_, rfl⟩
    have hSrcFit0 : Fits srcAddr 8 := hSrcFit8
    have hSrcFit1 : Fits (srcAddr + 8) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSrcFit2 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSrcFit3 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSrcFit4 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega
    have hSrcFit16a : Fits srcAddr 16 := by unfold Fits at hSrcFit ⊢; omega
    have hSrcFit16b : Fits (srcAddr + 16) 16 := by unfold Fits at hSrcFit ⊢; omega
    let q0 : Val := BitVec.ofNat 64 (u64At mInit srcAddr)
    let q1 : Val := BitVec.ofNat 64 (u64At mInit (srcAddr + 8))
    let q2 : Val := BitVec.ofNat 64 (u64At mInit (srcAddr + 16))
    let q3 : Val := BitVec.ofNat 64 (u64At mInit (srcAddr + 24))
    let q4 : Val := BitVec.ofNat 64 (u64At mInit (srcAddr + 32))
    let v0 : BitVec 128 := q1.setWidth 128 <<< 64 ||| q0.setWidth 128
    let v1 : BitVec 128 := q3.setWidth 128 <<< 64 ||| q2.setWidth 128
    have hq0 : s3.mem.readSize .q (addr srcAddr) = q0 := by
      rw [hs3_mem]; exact readSize_q_eq_of_bytes s.mem mInit srcAddr (fun j hj => hMemSrc j (by omega)) hSrcFit0
    have hq1 : s3.mem.readSize .q (addr (srcAddr + 8)) = q1 := by
      rw [hs3_mem]; exact readSize_q_eq_of_bytes s.mem mInit (srcAddr + 8)
        (fun j hj => by rw [show srcAddr + 8 + j = srcAddr + (8 + j) by omega]; exact hMemSrc (8 + j) (by omega)) hSrcFit1
    have hq2 : s3.mem.readSize .q (addr (srcAddr + 16)) = q2 := by
      rw [hs3_mem]; exact readSize_q_eq_of_bytes s.mem mInit (srcAddr + 16)
        (fun j hj => by rw [show srcAddr + 16 + j = srcAddr + (16 + j) by omega]; exact hMemSrc (16 + j) (by omega)) hSrcFit2
    have hq3 : s3.mem.readSize .q (addr (srcAddr + 24)) = q3 := by
      rw [hs3_mem]; exact readSize_q_eq_of_bytes s.mem mInit (srcAddr + 24)
        (fun j hj => by rw [show srcAddr + 24 + j = srcAddr + (24 + j) by omega]; exact hMemSrc (24 + j) (by omega)) hSrcFit3
    have hs4 : s4 = { s3 with
        xmm := s3.xmm.set .x0 v0
        rip := e.base + BitVec.ofNat 64 (off + 12) } := by
      rw [hs4_raw]; dsimp only [iLoad0]
      rw [step_vload_dqu .x0 _ hlive3 rfl]
      have hea : Ea.addr { base := some srcReg } s3 (s3.rip + BitVec.ofNat 64 4) = addr srcAddr := by
        simp [Ea.addr, Ea.offset, hsrc3]
      have hadd8 : addr srcAddr + 8 = addr (srcAddr + 8) := addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
      have hrip4 : s3.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (off + 12) := by
        rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hea, hrip4]
      simp only [Cpu.readMem128, Cpu.readMem, hadd8, hq0, hq1]; rfl
    have hlive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hlive3
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4]; exact hload3
    have hrax4 : s4.regs.get .rax = addr dstAddr := by rw [hs4]; exact hrax3
    have hsrc4 : s4.regs.get srcReg = addr srcAddr := by rw [hs4]; exact hsrc3

    -- Step 4: movdqu 0x10(%srcReg), %xmm1
    have hf4 : e.fetch s4 = some (iLoad1 srcReg) :=
      fetch_at_off e s4 (off + 12) (iLoad1 srcReg) hload4 hfetch (by rw [hs4]) hinstr4 (by dsimp only [iLoad1]; omega)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (iLoad1 srcReg) s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4 with
        xmm := s4.xmm.set .x1 v1
        rip := e.base + BitVec.ofNat 64 (off + 17) } := by
      rw [hs5_raw]; dsimp only [iLoad1]
      rw [step_vload_dqu .x1 _ hlive4 rfl]
      have hadd16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) :=
        addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
      have hea : Ea.addr { base := some srcReg, disp := 0x10#64 } s4 (s4.rip + BitVec.ofNat 64 5) =
          addr (srcAddr + 16) := by
        simp [Ea.addr, Ea.offset, hsrc4, hadd16]
      have hadd24 : addr (srcAddr + 16) + 8 = addr (srcAddr + 24) :=
        addr_add_nat (srcAddr + 16) 8 (by unfold Fits at hSrcFit; omega)
      have hrip5 : s4.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (off + 17) := by
        rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hm4 : s4.mem = s3.mem := by rw [hs4]
      rw [hea, hrip5]
      simp only [Cpu.readMem128, Cpu.readMem, hm4, hadd24, hq2, hq3]; rfl
    have hlive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hlive4
    have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5]; exact hload4
    have hrax5 : s5.regs.get .rax = addr dstAddr := by rw [hs5]; exact hrax4
    have hsrc5 : s5.regs.get srcReg = addr srcAddr := by rw [hs5]; exact hsrc4
    have hs5_x0 : s5.getXmm .x0 = v0 := by
      simp only [hs5, Cpu.getXmm, Xmms.get_set_ne _ .x1 .x0 _ (by decide), hs4, Xmms.get_set_same]
    have hs5_x1 : s5.getXmm .x1 = v1 := by
      simp only [hs5, Cpu.getXmm, Xmms.get_set_same]

    -- Step 5: movdqu %xmm0, (%rax)
    have hf5 : e.fetch s5 = some iStore0 :=
      fetch_at_off e s5 (off + 17) iStore0 hload5 hfetch (by rw [hs5]) hinstr5 (by dsimp only [iStore0]; omega)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step iStore0 s5 := ⟨_, rfl⟩
    have hDstFit0 : Fits dstAddr 8 := hDstFit8
    have hDstFit1 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDstFit2 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDstFit3 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDstFit4 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
    have hDstFit16a : Fits dstAddr 16 := by unfold Fits at hDstFit ⊢; omega
    have hDstFit16b : Fits (dstAddr + 16) 16 := by unfold Fits at hDstFit ⊢; omega
    let mem1 := (s5.mem.writeSize .q (addr dstAddr) q0).writeSize .q (addr (dstAddr + 8)) q1
    have hs6 : s6 = { s5 with
        mem := mem1
        rip := e.base + BitVec.ofNat 64 (off + 21) } := by
      rw [hs6_raw]; dsimp only [iStore0]
      rw [step_vstore_dqu _ .x0 hlive5 rfl]
      have hea : Ea.addr { base := some .rax } s5 (s5.rip + BitVec.ofNat 64 4) = addr dstAddr := by
        simp [Ea.addr, Ea.offset, hrax5]
      have hadd8 : addr dstAddr + 8 = addr (dstAddr + 8) :=
        addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
      have hrip6 : s5.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (off + 21) := by
        rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hea, hs5_x0, hrip6]
      simp only [Cpu.writeMem128, Cpu.writeMem, hadd8, v0, xmm_lo64, xmm_hi64]; rfl
    have hlive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hlive5
    have hload6 : bytesLoaded bytes0 e.base s6.mem := by
      rw [hs6]; dsimp only [mem1]
      exact write_q_preserves_code _ (dstAddr + 8) q1 hDstFit1 e.base
        (fun k hk hw => hNoWrapCode k hk ⟨by dsimp only [Within] at hw ⊢; omega, by dsimp only [Within] at hw ⊢; omega⟩)
        (write_q_preserves_code _ dstAddr q0 hDstFit0 e.base
          (fun k hk hw => hNoWrapCode k hk ⟨by dsimp only [Within] at hw ⊢; omega, by dsimp only [Within] at hw ⊢; omega⟩) hload5)
    have hrax6 : s6.regs.get .rax = addr dstAddr := by rw [hs6]; exact hrax5
    have hsrc6 : s6.regs.get srcReg = addr srcAddr := by rw [hs6]; exact hsrc5
    have hs6_x1 : s6.getXmm .x1 = v1 := by rw [hs6]; exact hs5_x1

    -- Step 6: movdqu %xmm1, 0x10(%rax)
    have hf6 : e.fetch s6 = some iStore1 :=
      fetch_at_off e s6 (off + 21) iStore1 hload6 hfetch (by rw [hs6]) hinstr6 (by dsimp only [iStore1]; omega)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step iStore1 s6 := ⟨_, rfl⟩
    let mem2 := (mem1.writeSize .q (addr (dstAddr + 16)) q2).writeSize .q (addr (dstAddr + 24)) q3
    have hs7 : s7 = { s6 with
        mem := mem2
        rip := e.base + BitVec.ofNat 64 (off + 26) } := by
      rw [hs7_raw]; dsimp only [iStore1]
      rw [step_vstore_dqu _ .x1 hlive6 rfl]
      have hadd16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) :=
        addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
      have hea : Ea.addr { base := some .rax, disp := 0x10#64 } s6 (s6.rip + BitVec.ofNat 64 5) =
          addr (dstAddr + 16) := by
        simp [Ea.addr, Ea.offset, hrax6, hadd16]
      have hadd24 : addr (dstAddr + 16) + 8 = addr (dstAddr + 24) :=
        addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
      have hrip7 : s6.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (off + 26) := by
        rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hm6 : s6.mem = mem1 := by rw [hs6]
      rw [hea, hs6_x1, hrip7]
      simp only [Cpu.writeMem128, Cpu.writeMem, hm6, hadd24, v1, xmm_lo64, xmm_hi64]; rfl
    have hlive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hlive6
    have hload7 : bytesLoaded bytes0 e.base s7.mem := by
      rw [hs7]; dsimp only [mem2]
      have hm6 : s6.mem = mem1 := by rw [hs6]
      have hload_m1 : bytesLoaded bytes0 e.base mem1 := hm6 ▸ hload6
      exact write_q_preserves_code _ (dstAddr + 24) q3 hDstFit3 e.base
        (fun k hk hw => hNoWrapCode k hk ⟨by dsimp only [Within] at hw ⊢; omega, by dsimp only [Within] at hw ⊢; omega⟩)
        (write_q_preserves_code _ (dstAddr + 16) q2 hDstFit2 e.base
          (fun k hk hw => hNoWrapCode k hk ⟨by dsimp only [Within] at hw ⊢; omega, by dsimp only [Within] at hw ⊢; omega⟩) hload_m1)
    have hrax7 : s7.regs.get .rax = addr dstAddr := by rw [hs7]; exact hrax6
    have hsrc7 : s7.regs.get srcReg = addr srcAddr := by rw [hs7]; exact hsrc6

    -- Step 7: movq 0x20(%srcReg), %r11
    have hf7 : e.fetch s7 = some (iLoad4 srcReg) :=
      fetch_at_off e s7 (off + 26) (iLoad4 srcReg) hload7 hfetch (by rw [hs7]) hinstr7 (by dsimp only [iLoad4]; omega)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (iLoad4 srcReg) s7 := ⟨_, rfl⟩
    have hSrc32_not_dst : ∀ j < 8, ¬Within dstAddr 40 (addr (srcAddr + 32 + j)) := by
      intro j hj hw
      unfold Within at hw
      have hlt64 : srcAddr + 32 + j < 2 ^ 64 := by unfold Fits at hSrcFit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw
      rcases hApart with h1 | h2 <;> omega
    have hs7_read_src32 : s7.mem.readSize .q (addr (srcAddr + 32)) = q4 := by
      have hm7 : s7.mem = mem2 := by rw [hs7]
      rw [hm7]
      refine readSize_q_eq_of_bytes mem2 mInit (srcAddr + 32) (fun j hj => ?_) hSrcFit4
      have hnot0 : ¬Within dstAddr 8 (addr (srcAddr + 32 + j)) := fun h => hSrc32_not_dst j hj ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot1 : ¬Within (dstAddr + 8) 8 (addr (srcAddr + 32 + j)) := fun h => hSrc32_not_dst j hj ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot2 : ¬Within (dstAddr + 16) 8 (addr (srcAddr + 32 + j)) := fun h => hSrc32_not_dst j hj ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot3 : ¬Within (dstAddr + 24) 8 (addr (srcAddr + 32 + j)) := fun h => hSrc32_not_dst j hj ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      dsimp only [mem2, mem1]
      rw [writeSize_q_unchanged _ _ _ hDstFit3 _ hnot3,
          writeSize_q_unchanged _ _ _ hDstFit2 _ hnot2,
          writeSize_q_unchanged _ _ _ hDstFit1 _ hnot1,
          writeSize_q_unchanged _ _ _ hDstFit0 _ hnot0]
      have hm5 : s5.mem = s.mem := by rw [hs5, hs4, hs3, hs2, hs1]
      rw [hm5, show srcAddr + 32 + j = srcAddr + (32 + j) by omega]
      exact hMemSrc (32 + j) (by omega)
    have hs8 : s8 = { s7 with
        regs := s7.regs.set .r11 q4
        rip := e.base + BitVec.ofNat 64 (off + 30) } := by
      rw [hs8_raw]; dsimp only [iLoad4]
      rw [step_mov_reg_mem .q .r11 { base := some srcReg, disp := 0x20#64 } hlive7 rfl]
      have hadd32 : addr srcAddr + 0x20#64 = addr (srcAddr + 32) :=
        addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
      have hea : Ea.addr { base := some srcReg, disp := 0x20#64 } s7 (s7.rip + BitVec.ofNat 64 4) =
          addr (srcAddr + 32) := by
        simp [Ea.addr, Ea.offset, hsrc7, hadd32]
      have hrip8 : s7.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (off + 30) := by
        rw [hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwv : Value.writeView .q (s7.regs.get .r11) q4 = q4 := by
        simp [Value.writeView]
      rw [hea, hs7_read_src32, hwv, hrip8]
    have hlive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hlive7
    have hload8 : bytesLoaded bytes0 e.base s8.mem := by rw [hs8]; exact hload7
    have hrax8 : s8.regs.get .rax = addr dstAddr := by
      rw [hs8, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrax7
    have hr11_8 : s8.regs.get .r11 = q4 := by rw [hs8]; exact Regs.get_set_same s7.regs .r11 _

    -- Step 8: movq %r11, 0x20(%rax)
    have hf8 : e.fetch s8 = some iStore4 :=
      fetch_at_off e s8 (off + 30) iStore4 hload8 hfetch (by rw [hs8]) hinstr8 (by dsimp only [iStore4]; omega)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step iStore4 s8 := ⟨_, rfl⟩
    let mem3 := mem2.writeSize .q (addr (dstAddr + 32)) q4
    have hs9 : s9 = { s8 with
        mem := mem3
        rip := e.base + BitVec.ofNat 64 (off + 0x22) } := by
      rw [hs9_raw]; dsimp only [iStore4]
      rw [step_mov_mem_reg .q { base := some .rax, disp := 0x20#64 } .r11 hlive8 rfl]
      have hadd32 : addr dstAddr + 0x20#64 = addr (dstAddr + 32) :=
        addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
      have hea : Ea.addr { base := some .rax, disp := 0x20#64 } s8 (s8.rip + BitVec.ofNat 64 4) =
          addr (dstAddr + 32) := by
        simp [Ea.addr, Ea.offset, hrax8, hadd32]
      have hrip9 : s8.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (off + 0x22) := by
        rw [hs8, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hgr11 : s8.getReg .q .r11 = q4 := by simp [Cpu.getReg, hr11_8]
      have hm8 : s8.mem = mem2 := by rw [hs8, hs7]
      rw [hea, hgr11, hm8, hrip9]
    have hlive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hlive8
    have hload9 : bytesLoaded bytes0 e.base s9.mem := by
      rw [hs9]; dsimp only [mem3]
      have hm8 : s8.mem = mem2 := by rw [hs8, hs7]
      have hload_m2 : bytesLoaded bytes0 e.base mem2 := by rw [← hm8]; exact hload8
      exact write_q_preserves_code _ (dstAddr + 32) q4 hDstFit4 e.base
        (fun k hk hw => hNoWrapCode k hk ⟨by dsimp only [Within] at hw ⊢; omega, by dsimp only [Within] at hw ⊢; omega⟩) hload_m2

    let tr : List (Val × Instr) :=
      [(s.rip, iMovEpoch srcReg), (s1.rip, iCmpEpoch), (s2.rip, iJbe),
       (s3.rip, iLoad0 srcReg), (s4.rip, iLoad1 srcReg), (s5.rip, iStore0),
       (s6.rip, iStore1), (s7.rip, iLoad4 srcReg), (s8.rip, iStore4)]
    have hrun : Run e.fetch s tr s9 :=
      run_cons hlive hf0 rfl hs1_raw
      (run_cons hlive1 hf1 rfl hs2_raw
      (run_cons hlive2 hf2 rfl hs3_raw
      (run_cons hlive3 hf3 rfl hs4_raw
      (run_cons hlive4 hf4 rfl hs5_raw
      (run_cons hlive5 hf5 rfl hs6_raw
      (run_cons hlive6 hf6 rfl hs7_raw
      (run_cons hlive7 hf7 rfl hs8_raw
      (run_cons hlive8 hf8 rfl hs9_raw (Run.nil (s := s9))))))))))

    have htr_nc : ∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall, isReturn, iMovEpoch, iCmpEpoch, iJbe, iLoad0, iLoad1, iStore0, iStore1, iLoad4, iStore4]

    have hregs9 : ∀ g, g ≠ .r10 → g ≠ .r11 → s9.regs.get g = s.regs.get g := by
      intro g hg10 hg11
      rw [hs9, hs8, Regs.get_set_ne _ _ _ _ hg11.symm, hs7, hs6, hs5, hs4, hs3, hs2, hs1,
        Regs.get_set_ne _ _ _ _ hg10.symm]

    have hrsp9 : s9.regs.get .rsp = s.regs.get .rsp := hregs9 .rsp (by decide) (by decide)

    have hmem9_out : ∀ p, ¬Within dstAddr 40 p → s9.mem.read p = s.mem.read p := by
      intro p hp
      have hnot0 : ¬Within dstAddr 8 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot1 : ¬Within (dstAddr + 8) 8 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot2 : ¬Within (dstAddr + 16) 8 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot3 : ¬Within (dstAddr + 24) 8 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hnot4 : ¬Within (dstAddr + 32) 8 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
      have hm9 : s9.mem = mem3 := by rw [hs9]
      have hm5 : s5.mem = s.mem := by rw [hs5, hs4, hs3, hs2, hs1]
      rw [hm9]; dsimp only [mem3, mem2, mem1]
      rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnot4,
          writeSize_q_unchanged _ _ _ hDstFit3 _ hnot3,
          writeSize_q_unchanged _ _ _ hDstFit2 _ hnot2,
          writeSize_q_unchanged _ _ _ hDstFit1 _ hnot1,
          writeSize_q_unchanged _ _ _ hDstFit0 _ hnot0, hm5]

    have hholds : HoldsCheckpoint s9.mem.read dstAddr (checkpointAt mInit srcAddr) := by
      apply holdsCheckpoint_of_copy
      have hm9 : s9.mem = mem3 := by rw [hs9]
      rw [hm9]
      exact write5_q_read s5.mem (s5.mem.writeSize .q (addr dstAddr) q0) mem1
        (mem1.writeSize .q (addr (dstAddr + 16)) q2) mem2 mem3 mInit dstAddr srcAddr hDstFit hSrcFit
        q0 q1 q2 q3 q4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

    have hobs : observe s (tr.map Prod.snd) =
        [(s, iMovEpoch srcReg), (s1, iCmpEpoch), (s2, iJbe),
         (s3, iLoad0 srcReg), (s4, iLoad1 srcReg), (s5, iStore0),
         (s6, iStore1), (s7, iLoad4 srcReg), (s8, iStore4)] := by
      simp [tr, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
        ← hs6_raw, ← hs7_raw, ← hs8_raw]

    have hacc3 : fnAccessOf (iLoad0 srcReg) s3 = [⟨false, addr srcAddr, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, iLoad0, hsrc3]
    have hacc4 : fnAccessOf (iLoad1 srcReg) s4 = [⟨false, addr (srcAddr + 16), 16⟩] := by
      have hadd16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) :=
        addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, iLoad1, hsrc4, hadd16]
    have hacc5 : fnAccessOf iStore0 s5 = [⟨true, addr dstAddr, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, iStore0, hrax5]
    have hacc6 : fnAccessOf iStore1 s6 = [⟨true, addr (dstAddr + 16), 16⟩] := by
      have hadd16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) :=
        addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, iStore1, hrax6, hadd16]
    have hacc7 : fnAccessOf (iLoad4 srcReg) s7 = [⟨false, addr (srcAddr + 32), 8⟩] := by
      have hadd32 : addr srcAddr + 0x20#64 = addr (srcAddr + 32) :=
        addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
        iLoad4, hsrc7, hadd32]
    have hacc8 : fnAccessOf iStore4 s8 = [⟨true, addr (dstAddr + 32), 8⟩] := by
      have hadd32 : addr dstAddr + 0x20#64 = addr (dstAddr + 32) :=
        addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
        iStore4, hrax8, hadd32]
    have hAcc3_r : fnDataBytes e false [(s3, iLoad0 srcReg)] =
        ((List.range 16).map (fun j => addr (srcAddr + j))).filter (pubFilter e) :=
      fnDataBytes_single e s3 (iLoad0 srcReg) false srcAddr 16 hSrcFit16a hacc3
    have hAcc3_w : fnDataBytes e true [(s3, iLoad0 srcReg)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc3]
    have hAcc4_r : fnDataBytes e false [(s4, iLoad1 srcReg)] =
        ((List.range 16).map (fun j => addr (srcAddr + 16 + j))).filter (pubFilter e) :=
      fnDataBytes_single e s4 (iLoad1 srcReg) false (srcAddr + 16) 16 hSrcFit16b hacc4
    have hAcc4_w : fnDataBytes e true [(s4, iLoad1 srcReg)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc4]
    have hAcc5_r : fnDataBytes e false [(s5, iStore0)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc5]
    have hAcc5_w : fnDataBytes e true [(s5, iStore0)] =
        ((List.range 16).map (fun j => addr (dstAddr + j))).filter (pubFilter e) :=
      fnDataBytes_single e s5 iStore0 true dstAddr 16 hDstFit16a hacc5
    have hAcc6_r : fnDataBytes e false [(s6, iStore1)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc6]
    have hAcc6_w : fnDataBytes e true [(s6, iStore1)] =
        ((List.range 16).map (fun j => addr (dstAddr + 16 + j))).filter (pubFilter e) :=
      fnDataBytes_single e s6 iStore1 true (dstAddr + 16) 16 hDstFit16b hacc6
    have hAcc7_r : fnDataBytes e false [(s7, iLoad4 srcReg)] =
        ((List.range 8).map (fun j => addr (srcAddr + 32 + j))).filter (pubFilter e) :=
      fnDataBytes_single e s7 (iLoad4 srcReg) false (srcAddr + 32) 8 hSrcFit4 hacc7
    have hAcc7_w : fnDataBytes e true [(s7, iLoad4 srcReg)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc7]
    have hAcc8_r : fnDataBytes e false [(s8, iStore4)] = [] := by
      simp [fnDataBytes, fnAccessList, hacc8]
    have hAcc8_w : fnDataBytes e true [(s8, iStore4)] =
        ((List.range 8).map (fun j => addr (dstAddr + 32 + j))).filter (pubFilter e) :=
      fnDataBytes_single e s8 iStore4 true (dstAddr + 32) 8 hDstFit4 hacc8

    have hReads : fnDataBytes e false (observe s (tr.map Prod.snd)) =
        raiseReads e srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) := by
      rw [hobs, fnDataBytes_split9]
      rw [hAcc0_r, hAcc1_r, hAcc2_r, hAcc3_r, hAcc4_r, hAcc5_r, hAcc6_r, hAcc7_r, hAcc8_r]
      simp only [hlt, decide_true, raiseReads, ite_true, List.append_nil, List.filter_append, List.append_assoc]

    have hWrites : fnDataBytes e true (observe s (tr.map Prod.snd)) =
        raiseWrites e dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) := by
      rw [hobs, fnDataBytes_split9]
      rw [hAcc0_w, hAcc1_w, hAcc2_w, hAcc3_w, hAcc4_w, hAcc5_w, hAcc6_w, hAcc7_w, hAcc8_w]
      simp only [hlt, decide_true, raiseWrites, ite_true, List.append_nil, List.nil_append, List.filter_append, List.append_assoc]

    have hCalls : calls e (observe s (tr.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall, iMovEpoch, iCmpEpoch, iJbe, iLoad0, iLoad1, iStore0, iStore1, iLoad4, iStore4]

    have hRspObs : ∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp := by
      intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs4, hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs5, hs4, hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs6, hs5, hs4, hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs8, Regs.get_set_ne _ _ _ _ (by decide), hs7, hs6, hs5, hs4, hs3, hs2, hs1,
          Regs.get_set_ne _ _ _ _ (by decide)]

    refine ⟨s9, tr, hrun, htr_nc, ?_, hlive9, ?_, ?_, hrsp9, hregs9, hload9, hmem9_out, ?_, hReads, hWrites, hCalls, hRspObs⟩
    · simp [tr, hlt]
    · rw [hs9]
    · rw [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl
    · simp only [hlt, ↓reduceIte]; exact hholds

  · -- Branch TAKEN: skip copy (steps 0..2)
    have hcc_t : Cc.eval .be s2.flags = true := by
      rw [hcc]; exact decide_eq_true (by omega)
    have hcan : canonical (s2.rip + BitVec.ofNat 64 2 + 0x1a#64) = true := by
      have hrip3 : s2.rip + BitVec.ofNat 64 2 + 0x1a#64 = e.base + BitVec.ofNat 64 (off + 0x22) := by
        rw [hs2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rw [hrip3]; exact hCanTarget
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step iJbe s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 (off + 0x22) } := by
      rw [hs3_raw]; dsimp only [iJbe]
      rw [step_jcc .be 0x1a#64 hlive2 (fun _ => hcan), hcc_t]
      have hrip3 : s2.rip + BitVec.ofNat 64 2 + 0x1a#64 = e.base + BitVec.ofNat 64 (off + 0x22) := by
        rw [hs2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp [hrip3]
    have hlive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hlive2
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3]; exact hload2

    let tr : List (Val × Instr) := [(s.rip, iMovEpoch srcReg), (s1.rip, iCmpEpoch), (s2.rip, iJbe)]
    have hrun : Run e.fetch s tr s3 :=
      run_cons hlive hf0 rfl hs1_raw
      (run_cons hlive1 hf1 rfl hs2_raw
      (run_cons hlive2 hf2 rfl hs3_raw (Run.nil (s := s3))))

    have htr_nc : ∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [isCall, isReturn, iMovEpoch, iCmpEpoch, iJbe]

    have hregs3 : ∀ g, g ≠ .r10 → g ≠ .r11 → s3.regs.get g = s.regs.get g := by
      intro g hg10 _
      rw [hs3, hs2, hs1, Regs.get_set_ne _ _ _ _ hg10.symm]

    have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := hregs3 .rsp (by decide) (by decide)

    have hobs : observe s (tr.map Prod.snd) = [(s, iMovEpoch srcReg), (s1, iCmpEpoch), (s2, iJbe)] := by
      simp [tr, observe, ← hs1_raw, ← hs2_raw]

    have hReads : fnDataBytes e false (observe s (tr.map Prod.snd)) =
        raiseReads e srcAddr dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) := by
      rw [hobs, fnDataBytes_split3]
      rw [hAcc0_r, hAcc1_r, hAcc2_r]
      simp only [hlt, decide_false, raiseReads, Bool.false_eq_true, ite_false, List.append_nil, List.filter_append, List.append_assoc]

    have hWrites : fnDataBytes e true (observe s (tr.map Prod.snd)) =
        raiseWrites e dstAddr (decide (u64At mInit dstAddr < u64At mInit srcAddr)) := by
      rw [hobs, fnDataBytes_split3]
      rw [hAcc0_w, hAcc1_w, hAcc2_w]
      simp [hlt, raiseWrites]

    have hCalls : calls e (observe s (tr.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [isCall, iMovEpoch, iCmpEpoch, iJbe]

    have hRspObs : ∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp := by
      intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
      · rw [hs2, hs1, Regs.get_set_ne _ _ _ _ (by decide)]

    refine ⟨s3, tr, hrun, htr_nc, ?_, hlive3, ?_, ?_, hrsp3, hregs3, hload3, ?_, ?_, hReads, hWrites, hCalls, hRspObs⟩
    · simp [tr, hlt]
    · rw [hs3]
    · rw [hs3, hs2, hs1]; rfl
    · intro p _; rw [hs3, hs2, hs1]
    · simp only [hlt, ↓reduceIte]; rw [hs3, hs2, hs1]

/-! ## Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        raiseReads e a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseReads e a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized)) ∧
      (fnProject e f trace).writes =
        raiseWrites e (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
        raiseWrites e (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized)) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps =
        1 + (if u64At m (a.store + 104) < u64At m a.justified then 9 else 3) + 1 +
        (if u64At m (a.store + 144) < u64At m a.finalized then 9 else 3) + 1 := by
  rcases hfix with ⟨hts, hfetch, hload, hentry, _⟩
  rcases hent with ⟨_, hStoreFit, _, hJusFit, _, hFinFit, hApartSJ, hApartSF⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hmem_eq : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hlive0 : Live e.cpu := hadm.live
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.justified := hadm.argValues 1 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.finalized := hadm.argValues 2 (by simp [argsList, UpdateUnrealizedCheckpoints.argsList])
  have hbound_eq : e.bound = 8 := by rw [hbound]; rfl
  have hbound_ge : 8 ≤ e.bound := by omega
  have hbound_lt : e.bound < 2 ^ 64 := by omega

  have hDst1Fit : Fits (a.store + 104) 40 := by unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega
  have hDst2Fit : Fits (a.store + 144) 40 := by unfold Fits at hStoreFit ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega

  have hApart1 : Apart (a.store + 104) 40 a.justified 40 := by
    unfold Apart at hApartSJ ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSJ; omega
  have hApart2 : Apart (a.store + 144) 40 a.finalized 40 := by
    unfold Apart at hApartSF ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSF; omega
  have hApart12 : Apart (a.store + 104) 40 (a.store + 144) 40 := Or.inl (by omega)
  have hApart1Fin : Apart (a.store + 104) 40 a.finalized 40 := by
    unfold Apart at hApartSF ⊢; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE CHECKPOINT_BYTES at hApartSF; omega

  have hNoWrapCode1 : ∀ k : Nat, k < bytes0.size → ¬Within (a.store + 104) 40 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hk_lt : k < 2 ^ 64 := Nat.lt_trans hk (by rw [bytes0_size]; decide)
    apply hadm.dataApart (e.base + BitVec.ofNat 64 k)
    · dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega
    · show (e.base + BitVec.ofNat 64 k - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, hts]; exact hk

  have hNoWrapCode2 : ∀ k : Nat, k < bytes0.size → ¬Within (a.store + 144) 40 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hk_lt : k < 2 ^ 64 := Nat.lt_trans hk (by rw [bytes0_size]; decide)
    apply hadm.dataApart (e.base + BitVec.ofNat 64 k)
    · dsimp only [Within] at hw
      unfold spec UpdateUnrealizedCheckpoints.spec UpdateUnrealizedCheckpoints.writable
        STORE_UNREALIZED_JUSTIFIED_CHECKPOINT CHECKPOINT_BYTES Within
      omega
    · show (e.base + BitVec.ofNat 64 k - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, hts]; exact hk

  -- Step 0: leaq 0x68(%rdi), %rax
  have hf0 : e.fetch e.cpu = some i00 :=
    fetch_at_off e e.cpu 0 i00 hload0 hfetch hrip0 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (addr (a.store + 104))
      rip := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1_raw]; dsimp only [i00]
    rw [step_lea_base_disp .rax .rdi 0x68#64 4 e.cpu hlive0]
    have hadd : addr a.store + 0x68#64 = addr (a.store + 104) :=
      addr_add_nat a.store 104 (by unfold Fits at hStoreFit; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega)
    have hrip1 : e.cpu.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 4 := by
      rw [hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hrdi0, hadd, hrip1]
  have hlive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hlive0
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1]; exact hload0
  have hCan38 : canonical (e.base + BitVec.ofNat 64 (4 + 0x22)) = true :=
    bytesLoaded_canonical_at hload0 38 (by rw [bytes0_size]; decide)

  -- First RAISE block (offset 4 .. 0x26)
  obtain ⟨sA, trA, hrunA, hncA, hlenA, hliveA, hripA, hdfA, hrspA, hregsA, hloadA, hmemOutA,
      hchkA, hreadsA, hwritesA, hcallsA, hrspObsA⟩ :=
    raise_exec e s1 4 .rsi a.justified (a.store + 104) m
      hfetch hload1 hlive1 (by rw [hs1])
      (by rw [hs1]; exact Regs.get_set_same e.cpu.regs .rax _)
      (by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrsi0)
      ⟨by decide, by decide, by decide, by decide⟩
      hJusFit hDst1Fit hApart1
      (fun i _ => by rw [hs1]; exact hmem_eq _)
      (fun i _ => by rw [hs1]; exact hmem_eq _)
      hNoWrapCode1 hCan38
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [bytes0_size]; decide)

  -- Step at 0x26: leaq 0x90(%rdi), %rax
  have hf26 : e.fetch sA = some i26 :=
    fetch_at_off e sA 0x26 i26 hloadA hfetch hripA rfl (by rw [bytes0_size]; decide)
  obtain ⟨sB, hsB_raw⟩ : ∃ sB, sB = X86.step i26 sA := ⟨_, rfl⟩
  have hrdiA : sA.regs.get .rdi = addr a.store := by
    rw [hregsA .rdi (by decide) (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hrdi0]
  have hrdxA : sA.regs.get .rdx = addr a.finalized := by
    rw [hregsA .rdx (by decide) (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hrdx0]
  have hsB : sB = { sA with
      regs := sA.regs.set .rax (addr (a.store + 144))
      rip := e.base + BitVec.ofNat 64 0x2d } := by
    rw [hsB_raw]; dsimp only [i26]
    rw [step_lea_base_disp .rax .rdi 0x90#64 7 sA hliveA]
    have hadd : addr a.store + 0x90#64 = addr (a.store + 144) :=
      addr_add_nat a.store 144 (by unfold Fits at hStoreFit; unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hStoreFit; omega)
    have hripB : sA.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 0x2d := by
      rw [hripA, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hrdiA, hadd, hripB]
  have hliveB : Live sB := by change sB.ms = none; rw [hsB]; exact hliveA
  have hloadB : bytesLoaded bytes0 e.base sB.mem := by rw [hsB]; exact hloadA
  have hCan79 : canonical (e.base + BitVec.ofNat 64 (0x2d + 0x22)) = true :=
    bytesLoaded_canonical_at hload0 79 (by rw [bytes0_size]; decide)

  -- Second RAISE block (offset 0x2d .. 0x4f)
  obtain ⟨sC, trC, hrunC, hncC, hlenC, hliveC, hripC, hdfC, hrspC, hregsC, hloadC, hmemOutC,
      hchkC, hreadsC, hwritesC, hcallsC, hrspObsC⟩ :=
    raise_exec e sB 0x2d .rdx a.finalized (a.store + 144) m
      hfetch hloadB hliveB (by rw [hsB])
      (by rw [hsB]; exact Regs.get_set_same sA.regs .rax _)
      (by rw [hsB, Regs.get_set_ne _ _ _ _ (by decide)]; exact hrdxA)
      ⟨by decide, by decide, by decide, by decide⟩
      hFinFit hDst2Fit hApart2
      (fun i _ => by
        have hmB : sB.mem = sA.mem := by rw [hsB]
        rw [hmB, hmemOutA (addr (a.finalized + i)) (by
          unfold Within
          have hlt64 : a.finalized + i < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hFinFit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
          rcases hApart1Fin with h1 | h2 <;> omega), hs1]
        exact hmem_eq _)
      (fun i _ => by
        have hmB : sB.mem = sA.mem := by rw [hsB]
        rw [hmB, hmemOutA (addr (a.store + 144 + i)) (by
          unfold Within
          have hlt64 : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
          dsimp only [Within] at *; omega), hs1]
        exact hmem_eq _)
      hNoWrapCode2 hCan79
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [bytes0_size]; decide)

  -- Final ret at 0x4f
  have hf4f : e.fetch sC = some i4f :=
    fetch_at_off e sC 0x4f i4f hloadC hfetch hripC rfl (by rw [bytes0_size]; decide)
  have hrspC_eq : sC.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrspC, hsB, Regs.get_set_ne _ _ _ _ (by decide), hrspA, hs1,
      Regs.get_set_ne _ _ _ _ (by decide)]
  have hMemC_out : ∀ p, ¬Within (a.store + 104) 80 p → sC.mem.read p = e.cpu.mem.read p := by
    intro p hp
    have hp2 : ¬Within (a.store + 144) 40 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
    have hp1 : ¬Within (a.store + 104) 40 p := fun h => hp ⟨by dsimp only [Within] at h ⊢; omega, by dsimp only [Within] at h ⊢; omega⟩
    have hmB : sB.mem = sA.mem := by rw [hsB]
    have hm1 : s1.mem = e.cpu.mem := by rw [hs1]
    rw [hmemOutC p hp2, hmB, hmemOutA p hp1, hm1]
  have hRetRead : sC.mem.readSize .q (sC.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrspC_eq]
    have hstk : ∀ j < 8, sC.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hpin : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Lantern.Proofs.X86_64.Contract.stack stackLow
        rw [hbound_eq]
        have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
            (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
          bv_omega
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hnotW : ¬Within (a.store + 104) 80 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
        (hadm.stackApart _ hpin).2.2 hw
      exact hMemC_out _ hnotW
    exact mem_readN_eq_of_bytes sC.mem e.cpu.mem 8 (e.cpu.regs.get .rsp) hstk

  obtain ⟨sRet, hsRet_raw⟩ : ∃ sRet, sRet = X86.step i4f sC := ⟨_, rfl⟩
  have hsRet : sRet = { sC with
      regs := sC.regs.set .rsp (e.cpu.regs.get .rsp + 8#64)
      rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    rw [hsRet_raw]; dsimp only [i4f]
    have hcan : canonical (sC.mem.readSize .q (sC.regs.get .rsp)) = true := by
      rw [hRetRead]; exact hadm.returnCanonical
    rw [step_ret_taken (len := 1) hliveC (by simpa [Cpu.readMem] using hcan)]
    rw [hrspC_eq] at hRetRead
    simp [Cpu.setReg, Cpu.readMem, Value.writeView, hrspC_eq, hRetRead]

  -- Assemble full trace
  let trace : List (Val × Instr) := [(e.cpu.rip, i00)] ++ trA ++ [(sA.rip, i26)] ++ trC ++ [(sC.rip, i4f)]
  have hpreRun : Run e.fetch e.cpu ([(e.cpu.rip, i00)] ++ trA ++ [(sA.rip, i26)] ++ trC) sC := by
    have r0 : Run e.fetch e.cpu [(e.cpu.rip, i00)] s1 := run_cons hlive0 hf0 rfl hs1_raw (Run.nil (s := s1))
    have r26 : Run e.fetch sA [(sA.rip, i26)] sB := run_cons hliveA hf26 rfl hsB_raw (Run.nil (s := sB))
    exact run_append (run_append (run_append r0 hrunA) r26) hrunC
  have hrun : Run e.fetch e.cpu trace sRet :=
    run_append hpreRun (run_cons hliveC hf4f rfl hsRet_raw (Run.nil (s := sRet)))
  have hcl : closes 0 trace = true := by
    apply closes_append_ret
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((rfl | hpA) | rfl) | hpC
      · simp [isCall, isReturn, i00]
      · exact hncA p hpA
      · simp [isCall, isReturn, i26]
      · exact hncC p hpC
    · simp [isReturn, i4f]

  -- Observations & project
  have hpreInstrs : trace.map Prod.snd =
      [i00] ++ trA.map Prod.snd ++ [i26] ++ trC.map Prod.snd ++ [i4f] := by
    simp [trace]
  have hfold0 : ([i00]).foldl (fun st i => X86.step i st) e.cpu = s1 := by
    simp [← hs1_raw]
  have hfoldA : (trA.map Prod.snd).foldl (fun st i => X86.step i st) s1 = sA := run_foldl_eq hrunA
  have hfold26 : ([i26]).foldl (fun st i => X86.step i st) sA = sB := by
    simp [← hsB_raw]
  have hfoldC : (trC.map Prod.snd).foldl (fun st i => X86.step i st) sB = sC := run_foldl_eq hrunC

  have hobs : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i00)] ++ observe s1 (trA.map Prod.snd) ++ [(sA, i26)] ++
      observe sB (trC.map Prod.snd) ++ [(sC, i4f)] := by
    rw [hpreInstrs]
    have ho0 : observe e.cpu [i00] = [(e.cpu, i00)] := rfl
    have ho26 : observe sA [i26] = [(sA, i26)] := rfl
    have ho4f : observe sC [i4f] = [(sC, i4f)] := rfl
    simp only [observe_append, List.foldl_append, hfold0, hfoldA, hfold26, hfoldC, ho0, ho26, ho4f]

  have hAcc00_r : fnDataBytes e false [(e.cpu, i00)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i00]
  have hAcc00_w : fnDataBytes e true [(e.cpu, i00)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i00]
  have hAcc26_r : fnDataBytes e false [(sA, i26)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i26]
  have hAcc26_w : fnDataBytes e true [(sA, i26)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i26]
  have hAcc4f_rw : fnDataBytes e false [(sC, i4f)] = [] ∧ fnDataBytes e true [(sC, i4f)] = [] := by
    have hr := ret_accesses_filtered e sC i4f rfl hbound_ge hbound_lt hrspC_eq
    have hacc_eq : fnAccessOf i4f sC = accessOf i4f sC := rfl
    simpa [fnDataBytes, fnAccessList, hacc_eq] using hr

  have hReads : (fnProject e sRet trace).reads =
      raiseReads e a.justified (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
      raiseReads e a.finalized (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized)) := by
    dsimp only [fnProject]
    rw [hobs, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hAcc00_r, hAcc26_r, hAcc4f_rw.1, hreadsA, hreadsC]
    simp

  have hWrites : (fnProject e sRet trace).writes =
      raiseWrites e (a.store + 104) (decide (u64At m (a.store + 104) < u64At m a.justified)) ++
      raiseWrites e (a.store + 144) (decide (u64At m (a.store + 144) < u64At m a.finalized)) := by
    dsimp only [fnProject]
    rw [hobs, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hAcc00_w, hAcc26_w, hAcc4f_rw.2, hwritesA, hwritesC]
    simp

  have hCalls : (fnProject e sRet trace).calls = [] := by
    dsimp only [fnProject]
    rw [hobs, calls_append, calls_append, calls_append, calls_append, hcallsA, hcallsC]
    have hc0 : calls e [(e.cpu, i00)] = [] := calls_eq_nil_of_no_call _ _ (by simp [isCall, i00])
    have hc26 : calls e [(sA, i26)] = [] := calls_eq_nil_of_no_call _ _ (by simp [isCall, i26])
    have hc4f : calls e [(sC, i4f)] = [] := calls_eq_nil_of_no_call _ _ (by simp [isCall, i4f])
    rw [hc0, hc26, hc4f]; rfl

  have hStack : (fnProject e sRet trace).stack ≤ spec.stackBound .x86_64 m a := by
    dsimp only [fnProject, spec, UpdateUnrealizedCheckpoints.spec]
    have hconst : (stackUse e (observe e.cpu (trace.map Prod.snd))) = 8 := by
      apply stackUse_eq_of_const
      · intro x hx
        rw [hobs] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hxrsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          rcases hx with (((rfl | hxA) | rfl) | hxC) | rfl
          · rfl
          · rw [hrspObsA x hxA, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
          · rw [hrspA, hs1, Regs.get_set_ne _ _ _ _ (by decide)]
          · rw [hrspObsC x hxC, hsB, Regs.get_set_ne _ _ _ _ (by decide), hrspA, hs1,
              Regs.get_set_ne _ _ _ _ (by decide)]
          · exact hrspC_eq
        rw [hxrsp]
        have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
        rw [h8]; decide
      · rw [hobs]; simp
    rw [hconst]; exact Nat.le_refl 8

  have hSteps : (fnProject e sRet trace).steps =
      1 + (if u64At m (a.store + 104) < u64At m a.justified then 9 else 3) + 1 +
      (if u64At m (a.store + 144) < u64At m a.finalized then 9 else 3) + 1 := by
    dsimp only [fnProject]
    simp only [trace, List.length_append, List.length_cons, List.length_nil, hlenA, hlenC]

  have hStepsLe : (fnProject e sRet trace).steps ≤ stepBound m a := by
    rw [hSteps]; unfold stepBound
    by_cases h1 : u64At m (a.store + 104) < u64At m a.justified <;>
      by_cases h2 : u64At m (a.store + 144) < u64At m a.finalized <;>
      simp [h1, h2]

  -- Result proof
  have hResult : spec.result m a (fnProject e sRet trace).status (fnProject e sRet trace).after := by
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.result,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, STORE_UNREALIZED_FINALIZED_CHECKPOINT, fnProject]
    have hAfter : sRet.mem.read = sC.mem.read := by rw [hsRet]
    rw [hAfter]
    refine ⟨?_, ?_⟩
    · rw [expectedStore_unrealizedJustifiedCheckpoint]
      have hnot2 : ∀ i < 40, ¬Within (a.store + 144) 40 (addr (a.store + 104 + i)) := by
        intro i hi hw
        unfold Within at hw
        have hlt64 : a.store + 104 + i < 2 ^ 64 := by unfold Fits at hDst1Fit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
      by_cases h1 : u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) < u64At m a.justified
      · simp only [h1, ↓reduceIte]
        have h1p : u64At m (a.store + 104) < u64At m a.justified := h1
        simp only [h1p, ↓reduceIte] at hchkA
        exact holdsCheckpoint_of_mem_eq hchkA (fun i hi => by
          have hmB : sB.mem = sA.mem := by rw [hsB]
          rw [hmemOutC _ (hnot2 i hi), hmB])
      · simp only [h1, ↓reduceIte]
        have h1p : ¬(u64At m (a.store + 104) < u64At m a.justified) := h1
        simp only [h1p, ↓reduceIte] at hchkA
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 104)) (fun i hi => by
          have hmB : sB.mem = sA.mem := by rw [hsB]
          have hm1 : s1.mem = e.cpu.mem := by rw [hs1]
          rw [hmemOutC _ (hnot2 i hi), hmB, hchkA, hm1]
          exact hmem_eq _)
    · rw [expectedStore_unrealizedFinalizedCheckpoint]
      by_cases h2 : u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) < u64At m a.finalized
      · simp only [h2, ↓reduceIte]
        have h2p : u64At m (a.store + 144) < u64At m a.finalized := h2
        simp only [h2p, ↓reduceIte] at hchkC
        exact hchkC
      · simp only [h2, ↓reduceIte]
        have h2p : ¬(u64At m (a.store + 144) < u64At m a.finalized) := h2
        simp only [h2p, ↓reduceIte] at hchkC
        exact holdsCheckpoint_of_mem_eq (holdsCheckpoint_checkpointAt m (a.store + 144)) (fun i hi => by
          have hnot1 : ¬Within (a.store + 104) 40 (addr (a.store + 144 + i)) := by
            unfold Within
            have hlt64 : a.store + 144 + i < 2 ^ 64 := by unfold Fits at hDst2Fit; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact fun ⟨_, _⟩ => by omega
          have hmB : sB.mem = sA.mem := by rw [hsB]
          have hm1 : s1.mem = e.cpu.mem := by rw [hs1]
          rw [hchkC, hmB, hmemOutA _ hnot1, hm1]
          exact hmem_eq _)

  -- Returned proof
  have hRet : Returned e sRet := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsRet]
    · rw [hsRet]; simp only [Regs.get_set_same]; rfl
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hne_rsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_r10 : g ≠ .r10 := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_r11 : g ≠ .r11 := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsRet, Regs.get_set_ne _ _ _ _ hne_rsp.symm,
          hregsC g hne_r10 hne_r11, hsB, Regs.get_set_ne _ _ _ _ hne_rax.symm,
          hregsA g hne_r10 hne_r11, hs1, Regs.get_set_ne _ _ _ _ hne_rax.symm]
    · rw [hsRet, hdfC, hsB, hdfA, hs1]; exact hadm.direction

  -- Writes & Reads permission
  have hWritesPerm : ∀ p ∈ (fnProject e sRet trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWrites, List.mem_append] at hp
    left
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.writable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp with hp | hp
    · have hw := raiseWrites_mem hp hDst1Fit
      dsimp only [Within] at hw; omega
    · have hw := raiseWrites_mem hp hDst2Fit
      dsimp only [Within] at hw; omega

  have hReadsPerm : ∀ p ∈ (fnProject e sRet trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReads, List.mem_append] at hp
    left
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within]
    rcases hp with hp | hp
    · rcases raiseReads_mem hp hJusFit hDst1Fit with hr | hr
      · right; left; exact hr
      · left; dsimp only [Within] at hr; omega
    · rcases raiseReads_mem hp hFinFit hDst2Fit with hr | hr
      · right; right; exact hr
      · left; dsimp only [Within] at hr; omega

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (fnProject e sRet trace).after p = m p := by
    intro p hnw _ _
    dsimp only [fnProject]
    rw [show sRet.mem.read = sC.mem.read from by rw [hsRet], hMemC_out p hnw]
    exact hmem_eq p

  refine ⟨sRet, trace, hrun, hcl, ?_, hRet, hReads, hWrites, hCalls, rfl, hSteps⟩
  exact
    { result := hResult
      writes := hWritesPerm
      reads := hReadsPerm
      unchanged := hUnchanged
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCalls] at hc; cases hc
      stack := hStack
      steps := hStepsLe
      effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, fnProject e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁' hcl₁' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂' hcl₂' hr₂ hc₂
  rw [hproj₁, hproj₂]
  rcases hent1 with ⟨_, hSF, _, hJF, _, hFF, _⟩
  have hEqAt : ∀ base, (∀ j < 8, spec.readable m₁ a (addr (base + j))) →
      u64At m₁ base = u64At m₂ base := by
    intro base hrad
    apply u64At_eq_of_bytes
    intro j hj
    exact hnonsec (addr (base + j)) (hrad j hj) (fun h => h)
  have hJusDst : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) := by
    apply hEqAt (a.store + 104)
    intro j hj
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within, addr]
    left
    have hlt64 : a.store + 104 + j < 2 ^ 64 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hSF; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hJusSrc : u64At m₁ a.justified = u64At m₂ a.justified := by
    apply hEqAt a.justified
    intro j hj
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      CHECKPOINT_BYTES, Within, addr]
    right; left
    have hlt64 : a.justified + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hJF; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hFinDst : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) := by
    apply hEqAt (a.store + 144)
    intro j hj
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      STORE_UNREALIZED_JUSTIFIED_CHECKPOINT, CHECKPOINT_BYTES, Within, addr]
    left
    have hlt64 : a.store + 144 + j < 2 ^ 64 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hSF; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hFinSrc : u64At m₁ a.finalized = u64At m₂ a.finalized := by
    apply hEqAt a.finalized
    intro j hj
    dsimp only [spec, UpdateUnrealizedCheckpoints.spec, UpdateUnrealizedCheckpoints.readable,
      CHECKPOINT_BYTES, Within, addr]
    right; right
    have hlt64 : a.finalized + j < 2 ^ 64 := by unfold Fits CHECKPOINT_BYTES at hFF; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds₁, hrds₂, hJusDst, hJusSrc, hFinDst, hFinSrc]
    simp [raiseReads, hpf]
  · rw [hwrs₁, hwrs₂, hJusDst, hJusSrc, hFinDst, hFinSrc]
    simp [raiseWrites, hpf]
  · rw [hstp₁, hstp₂, hJusDst, hJusSrc, hFinDst, hFinSrc]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x100000, 0x200000, 0x300000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.justified)).set .rdx (addr a.finalized)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within (a.store + 104) 80 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · refine ⟨by decide, by unfold Fits a STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
      by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
      by decide, by unfold Fits a CHECKPOINT_BYTES; decide,
      Or.inl (by unfold a STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide),
      Or.inl (by unfold a STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, UpdateUnrealizedCheckpoints.argsList, a, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h <;> rw [h] <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => simp [e, cpu, regs, argsList, UpdateUnrealizedCheckpoints.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 1 => simp [e, cpu, regs, argsList, UpdateUnrealizedCheckpoints.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 2 => simp [e, cpu, regs, argsList, UpdateUnrealizedCheckpoints.argsList, a, sysvArgRegs, Regs.get_set_same]
          | n + 3 => exfalso; revert hi; simp [argsList, UpdateUnrealizedCheckpoints.argsList]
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
          · change ¬(p - 0x10000#64).toNat < 80
            bv_omega
          · intro hr
            rcases hr with h0 | h1 | h2
            · change Within (0x100000 + 104) 80 p at h0
              unfold Within at h0
              bv_omega
            · change Within 0x200000 40 p at h1
              unfold Within at h1
              bv_omega
            · change Within 0x300000 40 p at h2
              unfold Within at h2
              bv_omega
          · change ¬Within (0x100000 + 104) 80 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within (0x100000 + 104) 80 p at hp
          change ¬(p - 0x10000#64).toNat < 80
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_update_unrealized_checkpoints
