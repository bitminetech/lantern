import LanternReference.UpdateCheckpoints
import LanternModels.X86_64.lantern_update_checkpointsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_update_checkpoints` (`fork` object, 77 bytes, presets
`mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_update_checkpoints

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_update_checkpoints
open Lantern.Reference
open Lantern.Reference.UpdateCheckpoints
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateCheckpoints.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.UpdateCheckpoints.argsList a

private theorem bytes0_size : bytes0.size = 77 := by decide

private abbrev iLeaJust : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x18#64 }, 4⟩
private abbrev iLeaFin : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x40#64 }, 4⟩
private abbrev iRet : Instr := ⟨.ret, 1⟩

private abbrev rMovEpoch (src : GPR) : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some src, disp := 0#64 }), 3⟩
private abbrev rCmpEpoch : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rax, disp := 0#64 }), 3⟩
private abbrev rJbe : Instr := ⟨.jcc .be 0x1a#64, 2⟩
private abbrev rVload0 (src : GPR) : Instr := ⟨.vload .dqu .x0 { base := some src }, 4⟩
private abbrev rVload1 (src : GPR) : Instr := ⟨.vload .dqu .x1 { base := some src, disp := 0x10#64 }, 5⟩
private abbrev rVstore0 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev rVstore1 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 0x10#64 } .x1, 5⟩
private abbrev rMovTail (src : GPR) : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some src, disp := 0x20#64 }), 4⟩
private abbrev rStoreTail : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 0x20#64 }) (.reg .r11), 4⟩

private def raiseInstrAt (src : GPR) (off : Nat) : Option Instr :=
  match off with
  | 0 => some (rMovEpoch src)
  | 3 => some rCmpEpoch
  | 6 => some rJbe
  | 8 => some (rVload0 src)
  | 12 => some (rVload1 src)
  | 17 => some rVstore0
  | 21 => some rVstore1
  | 26 => some (rMovTail src)
  | 30 => some rStoreTail
  | _ => none

def instrAt (off : Nat) : Option Instr :=
  if off = 0 then some iLeaJust
  else if 4 ≤ off ∧ off < 38 then raiseInstrAt .rsi (off - 4)
  else if off = 38 then some iLeaFin
  else if 42 ≤ off ∧ off < 76 then raiseInstrAt .rdx (off - 42)
  else if off = 76 then some iRet
  else none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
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
      HasImage e ∧
      Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a
    exec := fnExec }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 21

private theorem step_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_cmp_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = rhs) ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < rhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases h1 : s.regs.get dst = s.mem.readSize .q (s.regs.get base + disp)
    · rw [h1, BitVec.sub_self]; simp
    · have hnz : s.regs.get dst - s.mem.readSize .q (s.regs.get base + disp) ≠ 0#64 := by
        intro hsub; apply h1; bv_omega
      simp [hnz, h1]
  · simp only [Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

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

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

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
      have hih := ih (k - 8) (by omega)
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
      (∀ j < w, m₁ (addr (base + off + j)) = m₂ (addr (base + off + j))) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_eq_of_bytes m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hbyte : byteAt m₁ (base + off) = byteAt m₂ (base + off) := UInt8.eq_of_toBitVec_eq h0
    simp only [readLE, Nat.add_assoc, hbyte, ih]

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
    fnDataBytes e false [(s, iRet)] = [] := by
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, accessOf, iRet] using
    (ret_accesses_filtered e s iRet rfl hbound hbound_lt hrsp).1

private theorem fetch_at_off (e : Env) (s : Cpu) (off : Nat) (ins : Instr)
    (hload : bytesLoaded bytes0 e.base s.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hins : instrAt off = some ins)
    (hfit : off + ins.len ≤ bytes0.size)
    (hoff_lt : off < 2 ^ 64 := by omega) :
    e.fetch s = some ins := by
  rw [hfetch]
  exact fetchAt_of_loaded bytes0 instrAt e.base s off ins hload hrip hins hfit hoff_lt

private theorem stackUse_foldl_const (e : Env) {obs : List (Cpu × Instr)}
    (hrsp0 : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) :
    ∀ acc, obs.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc =
      if obs.isEmpty then acc else max acc 8 := by
  induction obs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    have hx := hrsp0 x (by simp)
    have hxs : ∀ y ∈ xs, y.1.regs.get .rsp = e.cpu.regs.get .rsp := fun y hy => hrsp0 y (by simp [hy])
    have hval : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
      rw [hx]
      have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    simp only [List.foldl_cons, hval, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ih hxs]
    cases xs with
    | nil => simp
    | cons y ys => simp [Nat.max_assoc]

private theorem closes_append_nonret {d : Nat} {t1 t2 : List (Val × Instr)}
    (hnr : ∀ x ∈ t1, isReturn x.2 = false ∧ isCall x.2 = false)
    (hcl : closes d t2 = true) :
    closes d (t1 ++ t2) = true := by
  induction t1 with
  | nil => exact hcl
  | cons x xs ih =>
    have hx := hnr x (by simp)
    have hxs : ∀ y ∈ xs, isReturn y.2 = false ∧ isCall y.2 = false := fun y hy => hnr y (by simp [hy])
    simp [closes, hx.1, hx.2, ih hxs]

private theorem mem_map_range_within {base off len total : Nat}
    (hfit : Fits base total) (hle : off + len ≤ total) {p : Lantern.Reference.Address}
    (hp : p ∈ (List.range len).map (fun j => addr (base + off + j))) :
    Within base total p := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hj_lt : j < len := List.mem_range.mp hj
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  exact ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
         by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

private theorem eval_raise (e : Env) (s : Cpu) (srcReg : GPR) (baseOff dstAddr srcAddr : Nat)
    (hblock : ∀ k, k < 34 → instrAt (baseOff + k) = raiseInstrAt srcReg k)
    (hboundOff : baseOff + 34 ≤ 76)
    (hSrcNe : srcReg ≠ .rax ∧ srcReg ≠ .r10 ∧ srcReg ≠ .r11 ∧ srcReg ≠ .rsp)
    (hlive : s.ms = none)
    (hload : bytesLoaded bytes0 e.base s.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hrip : s.rip = e.base + BitVec.ofNat 64 baseOff)
    (hrax : s.regs.get .rax = addr dstAddr)
    (hsrcReg : s.regs.get srcReg = addr srcAddr)
    (hDstFit : Fits dstAddr 40)
    (hSrcFit : Fits srcAddr 40)
    (hApart : Apart dstAddr 40 srcAddr 40)
    (hDstNotCode : ∀ p, Within dstAddr 40 p → ¬code e p)
    (hhts : e.textSize = bytes0.size) :
    ∃ f trace, Run e.fetch s trace f ∧
      f.ms = none ∧
      f.rip = e.base + BitVec.ofNat 64 (baseOff + 34) ∧
      f.flags.df = s.flags.df ∧
      bytesLoaded bytes0 e.base f.mem ∧
      (∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r11 → f.regs.get g = s.regs.get g) ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.read p = s.mem.read p) ∧
      (if u64At s.mem.read dstAddr < u64At s.mem.read srcAddr then
        (∀ i < 40, f.mem.read (addr (dstAddr + i)) = s.mem.read (addr (srcAddr + i))) ∧
        fnDataBytes e false (observe s (trace.map Prod.snd)) =
          ((List.range 8).map (fun j => addr (srcAddr + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + j)) ++
           (List.range 16).map (fun j => addr (srcAddr + j)) ++
           (List.range 16).map (fun j => addr (srcAddr + 16 + j)) ++
           (List.range 8).map (fun j => addr (srcAddr + 32 + j))).filter (pubFilter e) ∧
        fnDataBytes e true (observe s (trace.map Prod.snd)) =
          ((List.range 16).map (fun j => addr (dstAddr + j)) ++
           (List.range 16).map (fun j => addr (dstAddr + 16 + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + 32 + j))).filter (pubFilter e) ∧
        calls e (observe s (trace.map Prod.snd)) = [] ∧
        (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
        (∀ x ∈ trace, isReturn x.2 = false ∧ isCall x.2 = false) ∧
        trace.length = 9
      else
        f.mem = s.mem ∧
        fnDataBytes e false (observe s (trace.map Prod.snd)) =
          ((List.range 8).map (fun j => addr (srcAddr + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + j))).filter (pubFilter e) ∧
        fnDataBytes e true (observe s (trace.map Prod.snd)) = [] ∧
        calls e (observe s (trace.map Prod.snd)) = [] ∧
        (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
        (∀ x ∈ trace, isReturn x.2 = false ∧ isCall x.2 = false) ∧
        trace.length = 3) := by
  have hDstFit0 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit1 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit2 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit3 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit4 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
  have hSrcFit0 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit1 : Fits (srcAddr + 8) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit2 : Fits (srcAddr + 16) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit3 : Fits (srcAddr + 24) 8 := by unfold Fits at hSrcFit ⊢; omega
  have hSrcFit4 : Fits (srcAddr + 32) 8 := by unfold Fits at hSrcFit ⊢; omega

  -- Step 0: mov (%srcReg), %r10
  have hFetch0 : e.fetch s = some (rMovEpoch srcReg) :=
    fetch_at_off e s baseOff (rMovEpoch srcReg) hload hfetch hrip
      (by rw [show baseOff = baseOff + 0 from rfl, hblock 0 (by omega)]; rfl)
      (by rw [bytes0_size]; dsimp only [rMovEpoch]; omega) (by omega)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (rMovEpoch srcReg) s := ⟨_, rfl⟩
  have hst0 := step_mov_rm .r10 srcReg 0#64 3 s hlive
  dsimp only at hst0
  have hs1_eq : s1 = X86.step ⟨.mov .q (.reg .r10) (.mem { base := some srcReg, disp := 0#64 }), 3⟩ s := hs1_raw
  rw [← hs1_eq] at hst0
  rcases hst0 with ⟨hlive1, hmem1, hrip1, hdf1, hr10_1, hreg1⟩
  have hr10_val : s1.regs.get .r10 = s.mem.readSize .q (addr srcAddr) := by
    rw [hr10_1, hsrcReg]; simp
  have hrip1' : s1.rip = e.base + BitVec.ofNat 64 (baseOff + 3) := by
    rw [hrip1, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hmem1]; exact hload
  have hrax1 : s1.regs.get .rax = addr dstAddr := by rw [hreg1 .rax (by decide), hrax]
  have hsrc1 : s1.regs.get srcReg = addr srcAddr := by rw [hreg1 srcReg hSrcNe.2.1, hsrcReg]
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := hreg1 .rsp (by decide)

  -- Step 1: cmp (%rax), %r10
  have hFetch1 : e.fetch s1 = some rCmpEpoch :=
    fetch_at_off e s1 (baseOff + 3) rCmpEpoch hload1 hfetch hrip1'
      (by rw [hblock 3 (by omega)]; rfl)
      (by rw [bytes0_size]; dsimp only [rCmpEpoch]; omega) (by omega)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step rCmpEpoch s1 := ⟨_, rfl⟩
  have hst1 := step_cmp_rm .r10 .rax 0#64 3 s1 hlive1
  dsimp only at hst1
  have hs2_eq : s2 = X86.step ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rax, disp := 0#64 }), 3⟩ s1 := hs2_raw
  rw [← hs2_eq] at hst1
  rcases hst1 with ⟨hlive2, hmem2, hrip2, hdf2, hzf2, hcf2, hreg2⟩
  have hrip2' : s2.rip = e.base + BitVec.ofNat 64 (baseOff + 6) := by
    rw [hrip2, hrip1', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hmem2]; exact hload1
  have hrax2 : s2.regs.get .rax = addr dstAddr := by rw [hreg2 .rax, hrax1]
  have hsrc2 : s2.regs.get srcReg = addr srcAddr := by rw [hreg2 srcReg, hsrc1]
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by rw [hreg2 .rsp, hrsp1]

  have hDstRead : (s1.mem.readSize .q (s1.regs.get .rax + 0#64)).toNat = u64At s.mem.read dstAddr := by
    rw [hrax1, BitVec.add_zero, hmem1]
    exact readSize_q_u64At s.mem s.mem.read dstAddr (fun _ => rfl) hDstFit0
  have hSrcRead : (s1.regs.get .r10).toNat = u64At s.mem.read srcAddr := by
    rw [hr10_val]
    exact readSize_q_u64At s.mem s.mem.read srcAddr (fun _ => rfl) hSrcFit0
  have hFetch2 : e.fetch s2 = some rJbe :=
    fetch_at_off e s2 (baseOff + 6) rJbe hload2 hfetch hrip2'
      (by rw [hblock 6 (by omega)]; rfl)
      (by rw [bytes0_size]; dsimp only [rJbe]; omega) (by omega)

  by_cases hlt : u64At s.mem.read dstAddr < u64At s.mem.read srcAddr
  · -- Branch NOT taken (fall through to COPY40)
    have hbe_false : Cc.be.eval s2.flags = false := by
      have hcf_f : s2.flags.cf = false := by
        rw [hcf2, hDstRead, hSrcRead]
        simp [show ¬(u64At s.mem.read srcAddr < u64At s.mem.read dstAddr) by omega]
      have hzf_f : s2.flags.zf = false := by
        have hne : s1.regs.get .r10 ≠ s1.mem.readSize .q (s1.regs.get .rax + 0#64) := by
          intro heq
          have := congrArg BitVec.toNat heq
          rw [hSrcRead, hDstRead] at this
          omega
        rw [hzf2, decide_eq_false hne]
      rw [Cc.eval, hcf_f, hzf_f]; rfl
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step rJbe s2 := ⟨_, rfl⟩
    have hst2 := step_jcc_fall .be 0x1a#64 2 s2 hlive2 hbe_false
    change let s' := X86.step rJbe s2; _ at hst2
    dsimp only at hst2; rw [← hs3_raw] at hst2
    rcases hst2 with ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩
    have hrip3' : s3.rip = e.base + BitVec.ofNat 64 (baseOff + 8) := by
      rw [hrip3, hrip2', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hmem3]; exact hload2
    have hrax3 : s3.regs.get .rax = addr dstAddr := by rw [hreg3 .rax, hrax2]
    have hsrc3 : s3.regs.get srcReg = addr srcAddr := by rw [hreg3 srcReg, hsrc2]
    have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by rw [hreg3 .rsp, hrsp2]
    have hs3_mem : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1]

    -- Step 3: movdqu (%srcReg), %xmm0
    have hFetch3 : e.fetch s3 = some (rVload0 srcReg) :=
      fetch_at_off e s3 (baseOff + 8) (rVload0 srcReg) hload3 hfetch hrip3'
        (by rw [hblock 8 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rVload0]; omega) (by omega)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (rVload0 srcReg) s3 := ⟨_, rfl⟩
    let q0 := s.mem.readSize .q (addr srcAddr)
    let q1 := s.mem.readSize .q (addr (srcAddr + 8))
    let q2 := s.mem.readSize .q (addr (srcAddr + 16))
    let q3 := s.mem.readSize .q (addr (srcAddr + 24))
    let q4 := s.mem.readSize .q (addr (srcAddr + 32))
    let v0 : BitVec 128 := q1.setWidth 128 <<< 64 ||| q0.setWidth 128
    let v1 : BitVec 128 := q3.setWidth 128 <<< 64 ||| q2.setWidth 128
    have hs4 : s4 = { s3 with
        xmm := s3.xmm.set .x0 v0
        rip := e.base + BitVec.ofNat 64 (baseOff + 12) } := by
      rw [hs4_raw]; dsimp only [rVload0]
      rw [step_vload_dqu .x0 _ hlive3 rfl]
      have hEa : Ea.addr { base := some srcReg } s3 (s3.rip + BitVec.ofNat 64 4) = addr srcAddr := by
        simp [Ea.addr, Ea.offset, hsrc3]
      have hadd8 : addr srcAddr + 8 = addr (srcAddr + 8) :=
        addr_add_nat srcAddr 8 (by unfold Fits at hSrcFit; omega)
      have hrm : s3.readMem128 (addr srcAddr) = v0 := by
        simp only [Cpu.readMem128, Cpu.readMem, hs3_mem, hadd8, q0, q1, v0]
      have hrip4' : s3.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (baseOff + 12) := by
        rw [hrip3', BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa, hrm, hrip4']
    have hlive4 : s4.ms = none := by rw [hs4]; exact hlive3
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4]; exact hload3
    have hrax4 : s4.regs.get .rax = addr dstAddr := by rw [hs4]; exact hrax3
    have hsrc4 : s4.regs.get srcReg = addr srcAddr := by rw [hs4]; exact hsrc3
    have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by rw [hs4]; exact hrsp3
    have hs4_mem : s4.mem = s.mem := by rw [hs4]; exact hs3_mem

    -- Step 4: movdqu 0x10(%srcReg), %xmm1
    have hFetch4 : e.fetch s4 = some (rVload1 srcReg) :=
      fetch_at_off e s4 (baseOff + 12) (rVload1 srcReg) hload4 hfetch (by rw [hs4])
        (by rw [hblock 12 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rVload1]; omega) (by omega)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (rVload1 srcReg) s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4 with
        xmm := s4.xmm.set .x1 v1
        rip := e.base + BitVec.ofNat 64 (baseOff + 17) } := by
      rw [hs5_raw]; dsimp only [rVload1]
      rw [step_vload_dqu .x1 _ hlive4 rfl]
      have hadd16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) :=
        addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
      have hEa : Ea.addr { base := some srcReg, disp := 0x10#64 } s4 (s4.rip + BitVec.ofNat 64 5) =
          addr (srcAddr + 16) := by
        simp [Ea.addr, Ea.offset, hsrc4, hadd16]
      have hadd24 : addr (srcAddr + 16) + 8 = addr (srcAddr + 24) :=
        addr_add_nat (srcAddr + 16) 8 (by unfold Fits at hSrcFit; omega)
      have hrm : s4.readMem128 (addr (srcAddr + 16)) = v1 := by
        simp only [Cpu.readMem128, Cpu.readMem, hs4_mem, hadd24, q2, q3, v1]
      have hrip5' : s4.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (baseOff + 17) := by
        rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa, hrm, hrip5']
    have hlive5 : s5.ms = none := by rw [hs5]; exact hlive4
    have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5]; exact hload4
    have hrax5 : s5.regs.get .rax = addr dstAddr := by rw [hs5]; exact hrax4
    have hsrc5 : s5.regs.get srcReg = addr srcAddr := by rw [hs5]; exact hsrc4
    have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5]; exact hrsp4
    have hs5_mem : s5.mem = s.mem := by rw [hs5]; exact hs4_mem
    have hs5_x0 : s5.getXmm .x0 = v0 := by
      rw [hs5]
      change (s4.xmm.set .x1 v1).get .x0 = v0
      rw [Xmms.get_set_ne s4.xmm .x1 .x0 v1 (by decide), hs4]
      exact Xmms.get_set_same s3.xmm .x0 v0

    -- Step 5: movdqu %xmm0, (%rax)
    have hFetch5 : e.fetch s5 = some rVstore0 :=
      fetch_at_off e s5 (baseOff + 17) rVstore0 hload5 hfetch (by rw [hs5])
        (by rw [hblock 17 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rVstore0]; omega) (by omega)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step rVstore0 s5 := ⟨_, rfl⟩
    let mem1 := (s.mem.writeSize .q (addr dstAddr) q0).writeSize .q (addr (dstAddr + 8)) q1
    have hs6 : s6 = { s5 with
        mem := mem1
        rip := e.base + BitVec.ofNat 64 (baseOff + 21) } := by
      rw [hs6_raw]; dsimp only [rVstore0]
      rw [step_vstore_dqu _ .x0 hlive5 rfl]
      have hEa : Ea.addr { base := some .rax } s5 (s5.rip + BitVec.ofNat 64 4) = addr dstAddr := by
        simp [Ea.addr, Ea.offset, hrax5]
      have hadd8 : addr dstAddr + 8 = addr (dstAddr + 8) :=
        addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
      have hrip6' : s5.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 (baseOff + 21) := by
        rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa, hs5_x0, hrip6']
      simp only [Cpu.writeMem128, Cpu.writeMem, hs5_mem, hadd8, v0, xmm_lo64, xmm_hi64]
      rfl
    have hlive6 : s6.ms = none := by rw [hs6]; exact hlive5
    have hload6 : bytesLoaded bytes0 e.base s6.mem := by
      refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
      rw [hs6]
      have hnotW : ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        apply hDstNotCode _ hw
        show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hhts]
        exact k.isLt
      have hnot0 : ¬Within dstAddr 8 (e.base + BitVec.ofNat 64 k.val) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot1 : ¬Within (dstAddr + 8) 8 (e.base + BitVec.ofNat 64 k.val) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      change mem1.read _ = _
      rw [writeSize_q_unchanged _ _ _ hDstFit1 _ hnot1,
        writeSize_q_unchanged _ _ _ hDstFit0 _ hnot0]
      exact (hload.2 k).2
    have hrax6 : s6.regs.get .rax = addr dstAddr := by rw [hs6]; exact hrax5
    have hsrc6 : s6.regs.get srcReg = addr srcAddr := by rw [hs6]; exact hsrc5
    have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by rw [hs6]; exact hrsp5
    have hs6_x1 : s6.getXmm .x1 = v1 := by
      simp only [hs6, Cpu.getXmm, hs5, Xmms.get_set_same]

    -- Step 6: movdqu %xmm1, 0x10(%rax)
    have hFetch6 : e.fetch s6 = some rVstore1 :=
      fetch_at_off e s6 (baseOff + 21) rVstore1 hload6 hfetch (by rw [hs6])
        (by rw [hblock 21 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rVstore1]; omega) (by omega)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step rVstore1 s6 := ⟨_, rfl⟩
    let mem2 := (mem1.writeSize .q (addr (dstAddr + 16)) q2).writeSize .q (addr (dstAddr + 24)) q3
    have hs7 : s7 = { s6 with
        mem := mem2
        rip := e.base + BitVec.ofNat 64 (baseOff + 26) } := by
      rw [hs7_raw]; dsimp only [rVstore1]
      rw [step_vstore_dqu _ .x1 hlive6 rfl]
      have hadd16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) :=
        addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
      have hEa : Ea.addr { base := some .rax, disp := 0x10#64 } s6 (s6.rip + BitVec.ofNat 64 5) =
          addr (dstAddr + 16) := by
        simp [Ea.addr, Ea.offset, hrax6, hadd16]
      have hadd24 : addr (dstAddr + 16) + 8 = addr (dstAddr + 24) :=
        addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
      have hrip7' : s6.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 (baseOff + 26) := by
        rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa, hs6_x1, hrip7']
      simp only [Cpu.writeMem128, Cpu.writeMem, hs6, hadd24, v1, xmm_lo64, xmm_hi64]
      rfl
    have hlive7 : s7.ms = none := by rw [hs7]; exact hlive6
    have hload7 : bytesLoaded bytes0 e.base s7.mem := by
      refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
      rw [hs7]
      have hnotW : ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        apply hDstNotCode _ hw
        show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hhts]
        exact k.isLt
      have hnot2 : ¬Within (dstAddr + 16) 8 (e.base + BitVec.ofNat 64 k.val) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot3 : ¬Within (dstAddr + 24) 8 (e.base + BitVec.ofNat 64 k.val) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      change mem2.read _ = _
      rw [writeSize_q_unchanged _ _ _ hDstFit3 _ hnot3,
        writeSize_q_unchanged _ _ _ hDstFit2 _ hnot2]
      have hk := (hload6.2 k).2
      rw [hs6] at hk
      exact hk
    have hrax7 : s7.regs.get .rax = addr dstAddr := by rw [hs7]; exact hrax6
    have hsrc7 : s7.regs.get srcReg = addr srcAddr := by rw [hs7]; exact hsrc6
    have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp := by rw [hs7]; exact hrsp6

    -- Step 7: mov 0x20(%srcReg), %r11
    have hFetch7 : e.fetch s7 = some (rMovTail srcReg) :=
      fetch_at_off e s7 (baseOff + 26) (rMovTail srcReg) hload7 hfetch (by rw [hs7])
        (by rw [hblock 26 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rMovTail]; omega) (by omega)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (rMovTail srcReg) s7 := ⟨_, rfl⟩
    have hst7 := step_mov_rm .r11 srcReg 0x20#64 4 s7 hlive7
    change let s' := X86.step (rMovTail srcReg) s7; _ at hst7
    dsimp only at hst7; rw [← hs8_raw] at hst7
    rcases hst7 with ⟨hlive8, hmem8, hrip8, hdf8, hr11_8, hreg8⟩
    have hadd32_s : addr srcAddr + 0x20#64 = addr (srcAddr + 32) :=
      addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
    have hsrc4_read : ∀ j < 8, mem2.read (addr (srcAddr + 32) + BitVec.ofNat 64 j) =
        s.mem.read (addr (srcAddr + 32) + BitVec.ofNat 64 j) := by
      intro j hj
      have haddj : addr (srcAddr + 32) + BitVec.ofNat 64 j = addr (srcAddr + 32 + j) :=
        addr_add_nat (srcAddr + 32) j (by unfold Fits at hSrcFit4; omega)
      rw [haddj]
      have hnotW : ¬Within dstAddr 40 (addr (srcAddr + 32 + j)) := by
        intro hw
        unfold Within at hw
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hSrcFit; omega)] at hw
        unfold Apart at hApart; omega
      have hnot0 : ¬Within dstAddr 8 (addr (srcAddr + 32 + j)) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot1 : ¬Within (dstAddr + 8) 8 (addr (srcAddr + 32 + j)) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot2 : ¬Within (dstAddr + 16) 8 (addr (srcAddr + 32 + j)) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnot3 : ¬Within (dstAddr + 24) 8 (addr (srcAddr + 32 + j)) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2, mem1]
      rw [writeSize_q_unchanged _ _ _ hDstFit3 _ hnot3,
        writeSize_q_unchanged _ _ _ hDstFit2 _ hnot2,
        writeSize_q_unchanged _ _ _ hDstFit1 _ hnot1,
        writeSize_q_unchanged _ _ _ hDstFit0 _ hnot0]
    have hr11_val : s8.regs.get .r11 = q4 := by
      rw [hr11_8, hsrc7, hadd32_s, hs7]
      simpa [Mem.readSize, q4] using readN_eq_of_agree mem2 s.mem (addr (srcAddr + 32)) 8 (Nat.le_refl 8) 0 (by simpa using hsrc4_read)
    have hrip8' : s8.rip = e.base + BitVec.ofNat 64 (baseOff + 30) := by
      rw [hrip8, hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload8 : bytesLoaded bytes0 e.base s8.mem := by rw [hmem8]; exact hload7
    have hrax8 : s8.regs.get .rax = addr dstAddr := by rw [hreg8 .rax (by decide), hrax7]
    have hrsp8 : s8.regs.get .rsp = s.regs.get .rsp := by rw [hreg8 .rsp (by decide), hrsp7]

    -- Step 8: mov %r11, 0x20(%rax)
    have hFetch8 : e.fetch s8 = some rStoreTail :=
      fetch_at_off e s8 (baseOff + 30) rStoreTail hload8 hfetch hrip8'
        (by rw [hblock 30 (by omega)]; rfl)
        (by rw [bytes0_size]; dsimp only [rStoreTail]; omega) (by omega)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step rStoreTail s8 := ⟨_, rfl⟩
    have hst8 := step_mov_mem_reg .q { base := some .rax, disp := 0x20#64 } .r11 (s := s8) (len := 4) hlive8 rfl
    have hadd32_d : addr dstAddr + 0x20#64 = addr (dstAddr + 32) :=
      addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
    have hEa8 : Ea.addr { base := some .rax, disp := 0x20#64 } s8 (s8.rip + BitVec.ofNat 64 4) =
        addr (dstAddr + 32) := by
      simp [Ea.addr, Ea.offset, hrax8, hadd32_d]
    let mem3 := mem2.writeSize .q (addr (dstAddr + 32)) q4
    have hs9 : s9 = { s8 with
        mem := mem3
        rip := e.base + BitVec.ofNat 64 (baseOff + 34) } := by
      rw [hs9_raw]; dsimp only [rStoreTail]
      rw [hst8, hEa8, getReg_q, hr11_val, hrip8', BitVec.add_assoc, ← BitVec.ofNat_add, show baseOff + 30 + 4 = baseOff + 34 by omega]
      rw [hmem8, hs7]
    have hlive9 : s9.ms = none := by rw [hs9]; exact hlive8
    have hrip9 : s9.rip = e.base + BitVec.ofNat 64 (baseOff + 34) := by rw [hs9]
    have hdf9 : s9.flags.df = s.flags.df := by
      rw [hs9]; change s8.flags.df = s.flags.df
      rw [hdf8, hs7, hs6, hs5, hs4, hdf3, hdf2, hdf1]
    have hload9 : bytesLoaded bytes0 e.base s9.mem := by
      refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
      rw [hs9]
      have hnotW : ¬Within dstAddr 40 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        apply hDstNotCode _ hw
        show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hhts]
        exact k.isLt
      have hnot4 : ¬Within (dstAddr + 32) 8 (e.base + BitVec.ofNat 64 k.val) :=
        fun h => hnotW ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      change mem3.read _ = _
      rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnot4]
      have hk := (hload8.2 k).2
      rw [hmem8, hs7] at hk
      exact hk

    let trace : List (Val × Instr) :=
      [(s.rip, rMovEpoch srcReg), (s1.rip, rCmpEpoch), (s2.rip, rJbe),
       (s3.rip, rVload0 srcReg), (s4.rip, rVload1 srcReg),
       (s5.rip, rVstore0), (s6.rip, rVstore1),
       (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)]
    have hrun8 : Run e.fetch s8 [(s8.rip, rStoreTail)] s9 := .step hlive8 hFetch8 (hs9_raw ▸ .nil s9)
    have hrun7 : Run e.fetch s7 [(s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive7 hFetch7 (hs8_raw ▸ hrun8)
    have hrun6 : Run e.fetch s6 [(s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive6 hFetch6 (hs7_raw ▸ hrun7)
    have hrun5 : Run e.fetch s5 [(s5.rip, rVstore0), (s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive5 hFetch5 (hs6_raw ▸ hrun6)
    have hrun4 : Run e.fetch s4 [(s4.rip, rVload1 srcReg), (s5.rip, rVstore0), (s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive4 hFetch4 (hs5_raw ▸ hrun5)
    have hrun3 : Run e.fetch s3 [(s3.rip, rVload0 srcReg), (s4.rip, rVload1 srcReg), (s5.rip, rVstore0), (s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive3 hFetch3 (hs4_raw ▸ hrun4)
    have hrun2 : Run e.fetch s2 [(s2.rip, rJbe), (s3.rip, rVload0 srcReg), (s4.rip, rVload1 srcReg), (s5.rip, rVstore0), (s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive2 hFetch2 (hs3_raw ▸ hrun3)
    have hrun1 : Run e.fetch s1 [(s1.rip, rCmpEpoch), (s2.rip, rJbe), (s3.rip, rVload0 srcReg), (s4.rip, rVload1 srcReg), (s5.rip, rVstore0), (s6.rip, rVstore1), (s7.rip, rMovTail srcReg), (s8.rip, rStoreTail)] s9 :=
      .step hlive1 hFetch1 (hs2_raw ▸ hrun2)
    have hrun0 : Run e.fetch s trace s9 := .step hlive hFetch0 (hs1_raw ▸ hrun1)

    refine ⟨s9, trace, hrun0, hlive9, hrip9, hdf9, hload9, ?_, ?_, ?_⟩
    · intro g hg_rax hg_r10 hg_r11
      rw [hs9, hreg8 g hg_r11, hs7, hs6, hs5, hs4, hreg3 g, hreg2 g, hreg1 g hg_r10]
    · intro p hnw
      have hnot0 : ¬Within dstAddr 8 p := fun h => hnw (by unfold Within at h ⊢; omega)
      have hnot1 : ¬Within (dstAddr + 8) 8 p := fun h => hnw (by unfold Within at h ⊢; omega)
      have hnot2 : ¬Within (dstAddr + 16) 8 p := fun h => hnw (by unfold Within at h ⊢; omega)
      have hnot3 : ¬Within (dstAddr + 24) 8 p := fun h => hnw (by unfold Within at h ⊢; omega)
      have hnot4 : ¬Within (dstAddr + 32) 8 p := fun h => hnw (by unfold Within at h ⊢; omega)
      rw [hs9]; change mem3.read p = s.mem.read p
      dsimp only [mem3, mem2, mem1]
      rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnot4,
        writeSize_q_unchanged _ _ _ hDstFit3 _ hnot3,
        writeSize_q_unchanged _ _ _ hDstFit2 _ hnot2,
        writeSize_q_unchanged _ _ _ hDstFit1 _ hnot1,
        writeSize_q_unchanged _ _ _ hDstFit0 _ hnot0]
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · intro i hi
        rw [hs9]; change mem3.read (addr (dstAddr + i)) = s.mem.read (addr (srcAddr + i))
        dsimp only [mem3, mem2, mem1]
        by_cases hi8 : i < 8
        · have hnw1 : ¬Within (dstAddr + 8) 8 (addr (dstAddr + i)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw2 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw3 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          have hnw4 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
          rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnw4,
            writeSize_q_unchanged _ _ _ hDstFit3 _ hnw3,
            writeSize_q_unchanged _ _ _ hDstFit2 _ hnw2,
            writeSize_q_unchanged _ _ _ hDstFit1 _ hnw1,
            Mem.writeSize, Size.bytes]
          rw [writeN_read_inside _ _ _ dstAddr hDstFit0 i hi8]
          exact readN_getByte s.mem srcAddr hSrcFit0 i hi8
        · by_cases hi16 : i < 16
          · have hnw2 : ¬Within (dstAddr + 16) 8 (addr (dstAddr + i)) := by
              unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
            have hnw3 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by
              unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
            have hnw4 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by
              unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
            have heq : dstAddr + i = (dstAddr + 8) + (i - 8) := by omega
            have heqs : srcAddr + i = (srcAddr + 8) + (i - 8) := by omega
            rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnw4,
              writeSize_q_unchanged _ _ _ hDstFit3 _ hnw3,
              writeSize_q_unchanged _ _ _ hDstFit2 _ hnw2,
              heq, heqs, Mem.writeSize, Size.bytes]
            rw [writeN_read_inside _ _ _ (dstAddr + 8) hDstFit1 (i - 8) (by omega)]
            exact readN_getByte s.mem (srcAddr + 8) hSrcFit1 (i - 8) (by omega)
          · by_cases hi24 : i < 24
            · have hnw3 : ¬Within (dstAddr + 24) 8 (addr (dstAddr + i)) := by
                unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
              have hnw4 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by
                unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
              have heq : dstAddr + i = (dstAddr + 16) + (i - 16) := by omega
              have heqs : srcAddr + i = (srcAddr + 16) + (i - 16) := by omega
              rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnw4,
                writeSize_q_unchanged _ _ _ hDstFit3 _ hnw3,
                heq, heqs, Mem.writeSize, Size.bytes]
              rw [writeN_read_inside _ _ _ (dstAddr + 16) hDstFit2 (i - 16) (by omega)]
              exact readN_getByte s.mem (srcAddr + 16) hSrcFit2 (i - 16) (by omega)
            · by_cases hi32 : i < 32
              · have hnw4 : ¬Within (dstAddr + 32) 8 (addr (dstAddr + i)) := by
                  unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hDstFit; omega)]; omega
                have heq : dstAddr + i = (dstAddr + 24) + (i - 24) := by omega
                have heqs : srcAddr + i = (srcAddr + 24) + (i - 24) := by omega
                rw [writeSize_q_unchanged _ _ _ hDstFit4 _ hnw4,
                  heq, heqs, Mem.writeSize, Size.bytes]
                rw [writeN_read_inside _ _ _ (dstAddr + 24) hDstFit3 (i - 24) (by omega)]
                exact readN_getByte s.mem (srcAddr + 24) hSrcFit3 (i - 24) (by omega)
              · have heq : dstAddr + i = (dstAddr + 32) + (i - 32) := by omega
                have heqs : srcAddr + i = (srcAddr + 32) + (i - 32) := by omega
                rw [heq, heqs]; simp only [Mem.writeSize, Size.bytes]; rw [writeN_read_inside _ _ _ (dstAddr + 32) hDstFit4 (i - 32) (by omega)]
                exact readN_getByte s.mem (srcAddr + 32) hSrcFit4 (i - 32) (by omega)
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe),
             (s3, rVload0 srcReg), (s4, rVload1 srcReg),
             (s5, rVstore0), (s6, rVstore1),
             (s7, rMovTail srcReg), (s8, rStoreTail)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hmapS0 : (List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (srcAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat srcAddr j (by unfold Fits at hSrcFit; have := List.mem_range.mp hj; omega)
        have hmapD0 : (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (dstAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat dstAddr j (by unfold Fits at hDstFit; have := List.mem_range.mp hj; omega)
        have hmapS16_0 : (List.range 16).map (fun j => addr srcAddr + BitVec.ofNat 64 j) =
            (List.range 16).map (fun j => addr (srcAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat srcAddr j (by unfold Fits at hSrcFit; have := List.mem_range.mp hj; omega)
        have hmapS16_1 : (List.range 16).map (fun j => addr (srcAddr + 16) + BitVec.ofNat 64 j) =
            (List.range 16).map (fun j => addr (srcAddr + 16 + j)) :=
          List.map_congr_left fun j hj => addr_add_nat (srcAddr + 16) j (by unfold Fits at hSrcFit; have := List.mem_range.mp hj; omega)
        have hmapS32 : (List.range 8).map (fun j => addr (srcAddr + 32) + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (srcAddr + 32 + j)) :=
          List.map_congr_left fun j hj => addr_add_nat (srcAddr + 32) j (by unfold Fits at hSrcFit; have := List.mem_range.mp hj; omega)
        have hadd16_s : addr srcAddr + 0x10#64 = addr (srcAddr + 16) := addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
        have hadd16_d : addr dstAddr + 0x10#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
        have ha0 : fnAccessOf (rMovEpoch srcReg) s = [⟨false, addr srcAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrcReg]
        have ha1 : fnAccessOf rCmpEpoch s1 = [⟨false, addr dstAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrax1]
        have ha2 : fnAccessOf rJbe s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses]
        have ha3 : fnAccessOf (rVload0 srcReg) s3 = [⟨false, addr srcAddr, 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hsrc3]
        have ha4 : fnAccessOf (rVload1 srcReg) s4 = [⟨false, addr (srcAddr + 16), 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hsrc4, hadd16_s]
        have ha5 : fnAccessOf rVstore0 s5 = [⟨true, addr dstAddr, 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax5]
        have ha6 : fnAccessOf rVstore1 s6 = [⟨true, addr (dstAddr + 16), 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax6, hadd16_d]
        have ha7 : fnAccessOf (rMovTail srcReg) s7 = [⟨false, addr (srcAddr + 32), 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrc7, hadd32_s]
        have ha8 : fnAccessOf rStoreTail s8 = [⟨true, addr (dstAddr + 32), 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrax8, hadd32_d]
        rw [hobs]
        simp [fnDataBytes, fnAccessList, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, DataAccess.addresses, hmapS0, hmapD0, hmapS16_0, hmapS16_1, hmapS32]; rfl
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe),
             (s3, rVload0 srcReg), (s4, rVload1 srcReg),
             (s5, rVstore0), (s6, rVstore1),
             (s7, rMovTail srcReg), (s8, rStoreTail)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hmapD16_0 : (List.range 16).map (fun j => addr dstAddr + BitVec.ofNat 64 j) =
            (List.range 16).map (fun j => addr (dstAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat dstAddr j (by unfold Fits at hDstFit; have := List.mem_range.mp hj; omega)
        have hmapD16_1 : (List.range 16).map (fun j => addr (dstAddr + 16) + BitVec.ofNat 64 j) =
            (List.range 16).map (fun j => addr (dstAddr + 16 + j)) :=
          List.map_congr_left fun j hj => addr_add_nat (dstAddr + 16) j (by unfold Fits at hDstFit; have := List.mem_range.mp hj; omega)
        have hmapD32 : (List.range 8).map (fun j => addr (dstAddr + 32) + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (dstAddr + 32 + j)) :=
          List.map_congr_left fun j hj => addr_add_nat (dstAddr + 32) j (by unfold Fits at hDstFit; have := List.mem_range.mp hj; omega)
        have hadd16_d : addr dstAddr + 0x10#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
        have ha0 : fnAccessOf (rMovEpoch srcReg) s = [⟨false, addr srcAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrcReg]
        have ha1 : fnAccessOf rCmpEpoch s1 = [⟨false, addr dstAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrax1]
        have ha2 : fnAccessOf rJbe s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses]
        have ha3 : fnAccessOf (rVload0 srcReg) s3 = [⟨false, addr srcAddr, 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hsrc3]
        have ha4 : fnAccessOf (rVload1 srcReg) s4 = [⟨false, addr (srcAddr + 16), 16⟩] := by
          have hadd16_s : addr srcAddr + 0x10#64 = addr (srcAddr + 16) := addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hsrc4, hadd16_s]
        have ha5 : fnAccessOf rVstore0 s5 = [⟨true, addr dstAddr, 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax5]
        have ha6 : fnAccessOf rVstore1 s6 = [⟨true, addr (dstAddr + 16), 16⟩] := by
          simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax6, hadd16_d]
        have ha7 : fnAccessOf (rMovTail srcReg) s7 = [⟨false, addr (srcAddr + 32), 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrc7, hadd32_s]
        have ha8 : fnAccessOf rStoreTail s8 = [⟨true, addr (dstAddr + 32), 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrax8, hadd32_d]
        rw [hobs]
        simp [fnDataBytes, fnAccessList, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, DataAccess.addresses, hmapD16_0, hmapD16_1, hmapD32]; rfl
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe),
             (s3, rVload0 srcReg), (s4, rVload1 srcReg),
             (s5, rVstore0), (s6, rVstore1),
             (s7, rMovTail srcReg), (s8, rStoreTail)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        rw [hobs]
        simp [calls, callName]
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe),
             (s3, rVload0 srcReg), (s4, rVload1 srcReg),
             (s5, rVstore0), (s6, rVstore1),
             (s7, rMovTail srcReg), (s8, rStoreTail)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        rw [hobs]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        all_goals assumption
      · intro x hx
        simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isReturn, isCall]

  · -- Branch TAKEN (`jbe` jumps to `baseOff + 34`)
    have hbe_true : Cc.be.eval s2.flags = true := by
      have hge : u64At s.mem.read srcAddr ≤ u64At s.mem.read dstAddr := by omega
      by_cases heq : u64At s.mem.read srcAddr = u64At s.mem.read dstAddr
      · have hzf_t : s2.flags.zf = true := by
          rw [hzf2]
          have hbv : s1.regs.get .r10 = s1.mem.readSize .q (s1.regs.get .rax + 0#64) := by
            apply BitVec.eq_of_toNat_eq; rw [hSrcRead, hDstRead, heq]
          simp [hbv]
        simp [Cc.eval, hzf_t]
      · have hcf_t : s2.flags.cf = true := by
          rw [hcf2, hDstRead, hSrcRead]
          simp [show u64At s.mem.read srcAddr < u64At s.mem.read dstAddr by omega]
        simp [Cc.eval, hcf_t]
    have hcan_target : canonical (s2.rip + BitVec.ofNat 64 2 + 0x1a#64) = true := by
      have htarg : s2.rip + BitVec.ofNat 64 2 + 0x1a#64 = e.base + BitVec.ofNat 64 (baseOff + 34) := by
        rw [hrip2', BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rw [htarg]
      exact bytesLoaded_canonical_at hload (baseOff + 34) (by rw [bytes0_size]; omega)
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step rJbe s2 := ⟨_, rfl⟩
    have hst2 := step_jcc_taken .be 0x1a#64 2 s2 hlive2 hbe_true hcan_target
    dsimp only [rJbe] at hs3_raw
    dsimp only at hst2; rw [← hs3_raw] at hst2
    rcases hst2 with ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩
    have hrip3' : s3.rip = e.base + BitVec.ofNat 64 (baseOff + 34) := by
      rw [hrip3, hrip2', BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hmem3]; exact hload2
    have hs3_mem : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1]
    have hdf3' : s3.flags.df = s.flags.df := by rw [hdf3, hdf2, hdf1]
    let trace : List (Val × Instr) := [(s.rip, rMovEpoch srcReg), (s1.rip, rCmpEpoch), (s2.rip, rJbe)]
    have hrun2 : Run e.fetch s2 [(s2.rip, rJbe)] s3 := .step hlive2 hFetch2 (hs3_raw ▸ .nil s3)
    have hrun1 : Run e.fetch s1 [(s1.rip, rCmpEpoch), (s2.rip, rJbe)] s3 := .step hlive1 hFetch1 (hs2_raw ▸ hrun2)
    have hrun0 : Run e.fetch s trace s3 := .step hlive hFetch0 (hs1_raw ▸ hrun1)
    refine ⟨s3, trace, hrun0, hlive3, hrip3', hdf3', hload3, ?_, ?_, ?_⟩
    · intro g _ hg_r10 _
      rw [hreg3 g, hreg2 g, hreg1 g hg_r10]
    · intro p _; rw [hs3_mem]
    · simp only [hlt, ↓reduceIte]
      refine ⟨hs3_mem, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw]
        have hmapS0 : (List.range 8).map (fun j => addr srcAddr + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (srcAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat srcAddr j (by unfold Fits at hSrcFit; have := List.mem_range.mp hj; omega)
        have hmapD0 : (List.range 8).map (fun j => addr dstAddr + BitVec.ofNat 64 j) =
            (List.range 8).map (fun j => addr (dstAddr + j)) :=
          List.map_congr_left fun j hj => addr_add_nat dstAddr j (by unfold Fits at hDstFit; have := List.mem_range.mp hj; omega)
        have ha0 : fnAccessOf (rMovEpoch srcReg) s = [⟨false, addr srcAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrcReg]
        have ha1 : fnAccessOf rCmpEpoch s1 = [⟨false, addr dstAddr, 8⟩] := by
          simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrax1]
        have ha2 : fnAccessOf rJbe s2 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses]
        rw [hobs]
        simp [fnDataBytes, fnAccessList, ha0, ha1, ha2, DataAccess.addresses, hmapS0, hmapD0]; rfl
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw]
        rw [hobs]
        simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw]
        rw [hobs]
        simp [calls, callName]
      · have hobs : observe s (trace.map Prod.snd) =
            [(s, rMovEpoch srcReg), (s1, rCmpEpoch), (s2, rJbe)] := by
          simp only [observe, trace, List.map, ← hs1_raw, ← hs2_raw]
        rw [hobs]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact hrsp1
        · exact hrsp2
      · intro x hx
        simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [isReturn, isCall]

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let r1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 8).map (fun j => addr (a.justified + j)) ++
      (List.range 8).map (fun j => addr (justPtr + j)) ++
      (List.range 16).map (fun j => addr (a.justified + j)) ++
      (List.range 16).map (fun j => addr (a.justified + 16 + j)) ++
      (List.range 8).map (fun j => addr (a.justified + 32 + j))
    else
      (List.range 8).map (fun j => addr (a.justified + j)) ++
      (List.range 8).map (fun j => addr (justPtr + j))
  let r2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 8).map (fun j => addr (a.finalized + j)) ++
      (List.range 8).map (fun j => addr (finPtr + j)) ++
      (List.range 16).map (fun j => addr (a.finalized + j)) ++
      (List.range 16).map (fun j => addr (a.finalized + 16 + j)) ++
      (List.range 8).map (fun j => addr (a.finalized + 32 + j))
    else
      (List.range 8).map (fun j => addr (a.finalized + j)) ++
      (List.range 8).map (fun j => addr (finPtr + j))
  (r1 ++ r2).filter (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  let w1 :=
    if u64At m justPtr < u64At m a.justified then
      (List.range 16).map (fun j => addr (justPtr + j)) ++
      (List.range 16).map (fun j => addr (justPtr + 16 + j)) ++
      (List.range 8).map (fun j => addr (justPtr + 32 + j))
    else []
  let w2 :=
    if u64At m finPtr < u64At m a.finalized then
      (List.range 16).map (fun j => addr (finPtr + j)) ++
      (List.range 16).map (fun j => addr (finPtr + 16 + j)) ++
      (List.range 8).map (fun j => addr (finPtr + 32 + j))
    else []
  (w1 ++ w2).filter (pubFilter e)

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  3 + (if u64At m justPtr < u64At m a.justified then 9 else 3) +
    (if u64At m finPtr < u64At m a.finalized then 9 else 3)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads = expectedReads e m a ∧
      (fnProject e f trace).writes = expectedWrites e m a ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).effects = [] ∧
      (fnProject e f trace).steps = expectedSteps m a := by
  rcases hent with ⟨hStoreAl, hStoreFit, hJustAl, hJustFit, hFinAl, hFinFit, hApartJust, hApartFin⟩
  rcases himg with ⟨hts, hfetch, hloaded, hentryOff, hvalid⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hloaded]; exact hadm.loaded
  have hStoreVal : e.cpu.regs.get .rdi = addr a.store := by
    have h := hadm.argValues 0 (by simp [argsList, UpdateCheckpoints.argsList])
    simpa [argsList, UpdateCheckpoints.argsList, sysvArgRegs] using h
  have hJustVal : e.cpu.regs.get .rsi = addr a.justified := by
    have h := hadm.argValues 1 (by simp [argsList, UpdateCheckpoints.argsList])
    simpa [argsList, UpdateCheckpoints.argsList, sysvArgRegs] using h
  have hFinVal : e.cpu.regs.get .rdx = addr a.finalized := by
    have h := hadm.argValues 2 (by simp [argsList, UpdateCheckpoints.argsList])
    simpa [argsList, UpdateCheckpoints.argsList, sysvArgRegs] using h
  let s0 := e.cpu
  have hLive0 : s0.ms = none := hadm.live
  have hRip0 : s0.rip = e.base + BitVec.ofNat 64 0 := by
    change e.cpu.rip = _
    rw [hadm.pc, hentryOff]
  let justPtr := a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET
  let finPtr := a.store + STORE_FINALIZED_CHECKPOINT_OFFSET
  have hJustPtrFit : Fits justPtr 40 := by
    unfold Fits at hStoreFit ⊢; dsimp only [justPtr]; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega
  have hFinPtrFit : Fits finPtr 40 := by
    unfold Fits at hStoreFit ⊢; dsimp only [finPtr]; unfold STORE_FINALIZED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega
  have hJustApartPair : Apart justPtr 40 a.justified 40 := by
    unfold Apart at hApartJust ⊢; dsimp only [justPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hFinApartPair : Apart finPtr 40 a.finalized 40 := by
    unfold Apart at hApartFin ⊢; dsimp only [finPtr]
    unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at *; omega
  have hJustNotCode : ∀ p, Within justPtr 40 p → ¬code e p :=
    fun p hp => hadm.dataApart p (Or.inl hp)
  have hFinNotCode : ∀ p, Within finPtr 40 p → ¬code e p :=
    fun p hp => hadm.dataApart p (Or.inr hp)

  -- Step 0: lea 0x18(%rdi), %rax
  have hFetch0 : e.fetch s0 = some iLeaJust :=
    fetch_at_off e s0 0 iLeaJust hload0 hfetch hRip0 (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step iLeaJust s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rax (addr justPtr)
      rip := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1_raw]; dsimp only [iLeaJust]
    rw [step_lea .q .rax _ hLive0 rfl]
    have hOff : Ea.offset { base := some .rdi, disp := 0x18#64 } s0 (s0.rip + BitVec.ofNat 64 4) = addr justPtr := by
      simp [Ea.offset, s0, hStoreVal]
      exact addr_add_nat a.store 24 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)
    have hRip1 : s0.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 4 := by
      rw [hRip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hOff, hRip1]; simp [Value.writeView]
  have hLive1 : s1.ms = none := by rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1]; exact hload0
  have hRip1 : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hs1]
  have hRax1 : s1.regs.get .rax = addr justPtr := by rw [hs1]; exact regs_set_same s0.regs .rax _
  have hRdi1 : s1.regs.get .rdi = addr a.store := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hStoreVal
  have hRsi1 : s1.regs.get .rsi = addr a.justified := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hJustVal
  have hRdx1 : s1.regs.get .rdx = addr a.finalized := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hFinVal
  have hRsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]

  -- Block 1: RAISE %rax, %rsi at baseOff = 4
  have hblock1 : ∀ k, k < 34 → instrAt (4 + k) = raiseInstrAt .rsi k := by
    intro k hk
    have h2 : 4 ≤ 4 + k ∧ 4 + k < 38 := by omega
    simp [instrAt, h2]
  obtain ⟨s2, t1, hrun_b1, hLive2, hRip2, hdf2, hLoad2, hreg_b1, hUnch_b1, hPost_b1⟩ :=
    eval_raise e s1 .rsi 4 justPtr a.justified hblock1 (by omega)
      (by decide) hLive1 hLoad1 hfetch hRip1 hRax1 hRsi1 hJustPtrFit hJustFit hJustApartPair hJustNotCode hts

  have hRdi2 : s2.regs.get .rdi = addr a.store := by rw [hreg_b1 .rdi (by decide) (by decide) (by decide), hRdi1]
  have hRdx2 : s2.regs.get .rdx = addr a.finalized := by rw [hreg_b1 .rdx (by decide) (by decide) (by decide), hRdx1]
  have hRsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hreg_b1 .rsp (by decide) (by decide) (by decide), hRsp1]

  -- Step: lea 0x40(%rdi), %rax at offset 38
  have hFetch_lea2 : e.fetch s2 = some iLeaFin :=
    fetch_at_off e s2 38 iLeaFin hLoad2 hfetch hRip2 (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step iLeaFin s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rax (addr finPtr)
      rip := e.base + BitVec.ofNat 64 42 } := by
    rw [hs3_raw]; dsimp only [iLeaFin]
    rw [step_lea .q .rax _ hLive2 rfl]
    have hOff : Ea.offset { base := some .rdi, disp := 0x40#64 } s2 (s2.rip + BitVec.ofNat 64 4) = addr finPtr := by
      simp [Ea.offset, hRdi2]
      exact addr_add_nat a.store 64 (by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at hStoreFit; omega)
    have hRip3 : s2.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 42 := by
      rw [hRip2, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hOff, hRip3]; simp [Value.writeView]
  have hLive3 : s3.ms = none := by rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3]; exact hLoad2
  have hRip3 : s3.rip = e.base + BitVec.ofNat 64 42 := by rw [hs3]
  have hRax3 : s3.regs.get .rax = addr finPtr := by rw [hs3]; exact regs_set_same s2.regs .rax _
  have hRdx3 : s3.regs.get .rdx = addr a.finalized := by rw [hs3, Regs.get_set_ne _ _ _ _ (by decide)]; exact hRdx2
  have hRsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, Regs.get_set_ne _ _ _ _ (by decide)]; exact hRsp2
  have hs3_mem : s3.mem = s2.mem := by rw [hs3]

  -- Block 2: RAISE %rax, %rdx at baseOff = 42
  have hblock2 : ∀ k, k < 34 → instrAt (42 + k) = raiseInstrAt .rdx k := by
    intro k hk
    have h4 : 42 ≤ 42 + k ∧ 42 + k < 76 := by omega
    simp [instrAt, show ¬(4 ≤ 42 + k ∧ 42 + k < 38) by omega, show 42 + k ≠ 38 by omega, h4]
  obtain ⟨s4, t2, hrun_b2, hLive4, hRip4, hdf4, hLoad4, hreg_b2, hUnch_b2, hPost_b2⟩ :=
    eval_raise e s3 .rdx 42 finPtr a.finalized hblock2 (by omega)
      (by decide) hLive3 hLoad3 hfetch hRip3 hRax3 hRdx3 hFinPtrFit hFinFit hFinApartPair hFinNotCode hts

  have hRsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by rw [hreg_b2 .rsp (by decide) (by decide) (by decide), hRsp3]

  -- Ret at offset 76
  have hFetch_ret : e.fetch s4 = some iRet :=
    fetch_at_off e s4 76 iRet hLoad4 hfetch hRip4 (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step iRet s4 := ⟨_, rfl⟩
  have hRspNotJust : ∀ j < 8, ¬Within justPtr 40 (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [show e.bound = 8 by rw [hbound]; rfl]
      have hsub : s0.regs.get .rsp + BitVec.ofNat 64 j -
          (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj
    exact (hadm.stackApart _ hst).2.2 (Or.inl hw)
  have hRspNotFin : ∀ j < 8, ¬Within finPtr 40 (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [show e.bound = 8 by rw [hbound]; rfl]
      have hsub : s0.regs.get .rsp + BitVec.ofNat 64 j -
          (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj
    exact (hadm.stackApart _ hst).2.2 (Or.inr hw)
  have hs4_retSlot : s4.mem.readSize .q (s4.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
    rw [hRsp4]
    have hread_eq : ∀ j < 8, s4.mem.read (s0.regs.get .rsp + BitVec.ofNat 64 j) =
        s0.mem.read (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      rw [hUnch_b2 _ (hRspNotFin j hj), hs3_mem, hUnch_b1 _ (hRspNotJust j hj), hs1_mem]
    simpa [Mem.readSize] using readN_eq_of_agree s4.mem s0.mem (s0.regs.get .rsp) 8 (Nat.le_refl 8) 0 (by simpa using hread_eq)
  have hcanon4 : canonical (s4.readMem .q (s4.regs.get .rsp)) = true := by
    change canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true
    rw [hs4_retSlot]
    exact hadm.returnCanonical
  have hs5 : s5 = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
      rip := s0.mem.readSize .q (s0.regs.get .rsp) } := by
    rw [hs5_raw]; dsimp only [iRet]
    rw [step_ret_taken hLive4 hcanon4]
    simp only [Cpu.readMem, hs4_retSlot]

  let trace : List (Val × Instr) := [(s0.rip, iLeaJust)] ++ t1 ++ [(s2.rip, iLeaFin)] ++ t2 ++ [(s4.rip, iRet)]
  have hrun_end : Run e.fetch s4 [(s4.rip, iRet)] s5 := .step hLive4 hFetch_ret (hs5_raw ▸ .nil s5)
  have hrun_t2_end : Run e.fetch s3 (t2 ++ [(s4.rip, iRet)]) s5 := Run.append hrun_b2 hrun_end
  have hrun_lea2 : Run e.fetch s2 ([(s2.rip, iLeaFin)] ++ (t2 ++ [(s4.rip, iRet)])) s5 :=
    .step hLive2 hFetch_lea2 (hs3_raw ▸ hrun_t2_end)
  have hrun_t1 : Run e.fetch s1 (t1 ++ ([(s2.rip, iLeaFin)] ++ (t2 ++ [(s4.rip, iRet)]))) s5 :=
    Run.append hrun_b1 hrun_lea2
  have hrun : Run e.fetch s0 trace s5 := by
    simpa only [trace, List.append_assoc, List.cons_append, List.nil_append] using
      Run.step hLive0 hFetch0 (hs1_raw ▸ hrun_t1)

  -- Memory agreement between s0/s1 and m, and between s3/s2 and s0 on finPtr/finalized
  have hm0 : ∀ p, s1.mem.read p = m p := fun p => by rw [hs1_mem]; exact hadm.memory p
  have huJustOld : u64At s1.mem.read justPtr = u64At m justPtr :=
    readLE_eq_of_bytes s1.mem.read m justPtr 8 0 fun j hj => by simpa using hm0 (addr (justPtr + j))
  have huJustNew : u64At s1.mem.read a.justified = u64At m a.justified :=
    readLE_eq_of_bytes s1.mem.read m a.justified 8 0 fun j hj => by simpa using hm0 (addr (a.justified + j))
  have hFinPtr_unch : ∀ i < 40, s3.mem.read (addr (finPtr + i)) = m (addr (finPtr + i)) := by
    intro i hi
    have hnot : ¬Within justPtr 40 (addr (finPtr + i)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFinPtrFit; omega)]
      dsimp only [justPtr, finPtr]
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
    rw [hs3_mem, hUnch_b1 _ hnot, hm0]
  have hFin_unch : ∀ i < 40, s3.mem.read (addr (a.finalized + i)) = m (addr (a.finalized + i)) := by
    intro i hi
    have hnot : ¬Within justPtr 40 (addr (a.finalized + i)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]
      unfold Apart at hApartFin
      dsimp only [justPtr]
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES at hApartFin
      unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at *; omega
    rw [hs3_mem, hUnch_b1 _ hnot, hm0]
  have huFinOld : u64At s3.mem.read finPtr = u64At m finPtr :=
    readLE_eq_of_bytes s3.mem.read m finPtr 8 0 fun j hj => by simpa using hFinPtr_unch j (by omega)
  have huFinNew : u64At s3.mem.read a.finalized = u64At m a.finalized :=
    readLE_eq_of_bytes s3.mem.read m a.finalized 8 0 fun j hj => by simpa using hFin_unch j (by omega)

  have hcl : closes 0 trace = true := by
    have hret1 : isReturn iLeaJust = false ∧ isCall iLeaJust = false := by simp [isReturn, isCall]
    have hret2 : isReturn iLeaFin = false ∧ isCall iLeaFin = false := by simp [isReturn, isCall]
    have hret_end : closes 0 [(s4.rip, iRet)] = true := by simp [closes, isReturn]
    have hb1_nr : ∀ x ∈ t1, isReturn x.2 = false ∧ isCall x.2 = false := by
      by_cases h : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified
      · simp only [h, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.2.2.1
      · simp only [h, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.2.2.1
    have hb2_nr : ∀ x ∈ t2, isReturn x.2 = false ∧ isCall x.2 = false := by
      by_cases h : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized
      · simp only [h, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.2.2.1
      · simp only [h, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.2.2.1
    have hpre_nr : ∀ x ∈ ([(s0.rip, iLeaJust)] ++ t1 ++ [(s2.rip, iLeaFin)] ++ t2),
        isReturn x.2 = false ∧ isCall x.2 = false := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | hx1) | rfl) | hx2
      · exact hret1
      · exact hb1_nr x hx1
      · exact hret2
      · exact hb2_nr x hx2
    simpa only [trace, List.append_assoc] using closes_append_nonret hpre_nr hret_end

  have hs5_mem : s5.mem = s4.mem := by rw [hs5]; rfl
  have hReturned : Returned e s5 := by
    refine ⟨by rw [hs5], by rw [hs5, Cpu.setReg, Regs.get_set_same, hRsp4]; rfl, ?_, ?_⟩
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        rcases List.mem_cons.mp hg with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        cases h
      have hne_rax : g ≠ .rax := by
        rcases List.mem_cons.mp hg with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        cases h
      have hne_r10 : g ≠ .r10 := by
        rcases List.mem_cons.mp hg with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        cases h
      have hne_r11 : g ≠ .r11 := by
        rcases List.mem_cons.mp hg with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        rcases List.mem_cons.mp h with rfl | h; · decide
        cases h
      rw [hs5, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne_rsp.symm,
        hreg_b2 g hne_rax hne_r10 hne_r11, hs3, Regs.get_set_ne _ _ _ _ hne_rax.symm,
        hreg_b1 g hne_rax hne_r10 hne_r11, hs1, Regs.get_set_ne _ _ _ _ hne_rax.symm]
    · rw [hs5]; change s4.flags.df = false
      rw [hdf4, hs3, hdf2, hs1]; exact hadm.direction

  -- Result proof
  have hResult : spec.result m a (fnProject e s5 trace).status (fnProject e s5 trace).after := by
    change HoldsCheckpoint _ _ (expectedStore m a).justifiedCheckpoint ∧ HoldsCheckpoint _ _ (expectedStore m a).finalizedCheckpoint
    rw [expectedStore_justifiedCheckpoint, expectedStore_finalizedCheckpoint]
    constructor
    · by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj_s : u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          dsimp only [justPtr, finPtr]
          unfold CHECKPOINT_BYTES at hi; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change s5.mem.read (addr (justPtr + i)) = m (addr (a.justified + i))
        rw [hs5_mem, hUnch_b2 _ hnotFin, hs3_mem, hPost_b1.1 i hi, hm0]
      · have hj_s : ¬(u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified) := hj
        simp only [hj_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hj' : ¬(u64At s1.mem.read justPtr < u64At s1.mem.read a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1
        have hnotFin : ¬Within finPtr 40 (addr (justPtr + i)) := by
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hJustPtrFit; unfold CHECKPOINT_BYTES at hi; omega)]
          dsimp only [justPtr, finPtr]
          unfold CHECKPOINT_BYTES at hi; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FINALIZED_CHECKPOINT_OFFSET; omega
        change s5.mem.read (addr (justPtr + i)) = m (addr (justPtr + i))
        rw [hs5_mem, hUnch_b2 _ hnotFin, hs3_mem, hPost_b1.1, hm0]
    · by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf_s : u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2
        change s5.mem.read (addr (finPtr + i)) = m (addr (a.finalized + i))
        rw [hs5_mem, hPost_b2.1 i hi, hFin_unch i hi]
      · have hf_s : ¬(u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized) := hf
        simp only [hf_s, ↓reduceIte]
        rw [holdsCheckpoint_checkpointAt_iff]
        intro i hi
        have hf' : ¬(u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2
        change s5.mem.read (addr (finPtr + i)) = m (addr (finPtr + i))
        rw [hs5_mem, hPost_b2.1, hFinPtr_unch i hi]

  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Lantern.Proofs.X86_64.Contract.stack e p → (fnProject e s5 trace).after p = m p := by
    intro p hnw _ _
    have hnotJ : ¬Within justPtr 40 p := fun h => hnw (Or.inl h)
    have hnotF : ¬Within finPtr 40 p := fun h => hnw (Or.inr h)
    change s5.mem.read p = m p
    rw [hs5_mem, hUnch_b2 p hnotF, hs3_mem, hUnch_b1 p hnotJ, hm0 p]

  -- Observe splitting for reads, writes, calls, stack, steps
  have hobs_full : observe s0 (trace.map Prod.snd) =
      [(s0, iLeaJust)] ++ observe s1 (t1.map Prod.snd) ++ [(s2, iLeaFin)] ++
      observe s3 (t2.map Prod.snd) ++ [(s4, iRet)] := by
    have h1 : observe s1 (t1.map Prod.snd ++ iLeaFin :: (t2.map Prod.snd ++ [iRet])) =
        observe s1 (t1.map Prod.snd) ++ observe s2 (iLeaFin :: (t2.map Prod.snd ++ [iRet])) := by
      have hfold : List.foldl (fun st i => X86.step i st) s1 (t1.map Prod.snd) = s2 :=
        run_foldl_eq hrun_b1
      rw [observe_append, hfold]
    have h2 : observe s3 (t2.map Prod.snd ++ [iRet]) =
        observe s3 (t2.map Prod.snd) ++ [(s4, iRet)] := by
      have hfold : List.foldl (fun st i => X86.step i st) s3 (t2.map Prod.snd) = s4 :=
        run_foldl_eq hrun_b2
      rw [observe_append, hfold]
      simp [observe]
    simp only [trace, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [observe, ← hs1_raw, h1, observe, ← hs3_raw, h2]

  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hRetFilt : fnDataBytes e false [(s4, iRet)] = [] :=
    fnRet_filtered_ok e s4 (by omega) (by omega) hRsp4
  have hRetFiltW : fnDataBytes e true [(s4, iRet)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, iRet]
  have hLea1F : fnDataBytes e false [(s0, iLeaJust)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, iLeaJust]
  have hLea1W : fnDataBytes e true [(s0, iLeaJust)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, iLeaJust]
  have hLea2F : fnDataBytes e false [(s2, iLeaFin)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, iLeaFin]
  have hLea2W : fnDataBytes e true [(s2, iLeaFin)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, iLeaFin]

  have hReadsEq : (fnProject e s5 trace).reads = expectedReads e m a := by
    change fnDataBytes e false (observe s0 (trace.map Prod.snd)) = expectedReads e m a
    rw [hobs_full, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hLea1F, hLea2F, hRetFilt, List.nil_append, List.append_nil, List.append_nil]
    have hr1 : fnDataBytes e false (observe s1 (t1.map Prod.snd)) =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 8).map (fun j => addr (a.justified + j)) ++
          (List.range 8).map (fun j => addr (justPtr + j)) ++
          (List.range 16).map (fun j => addr (a.justified + j)) ++
          (List.range 16).map (fun j => addr (a.justified + 16 + j)) ++
          (List.range 8).map (fun j => addr (a.justified + 32 + j))
        else
          (List.range 8).map (fun j => addr (a.justified + j)) ++
          (List.range 8).map (fun j => addr (justPtr + j))).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte]; exact hPost_b1.2.1
      · have hj' : ¬(u64At s1.mem.read justPtr < u64At s1.mem.read a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte]; exact hPost_b1.2.1
    have hr2 : fnDataBytes e false (observe s3 (t2.map Prod.snd)) =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 8).map (fun j => addr (a.finalized + j)) ++
          (List.range 8).map (fun j => addr (finPtr + j)) ++
          (List.range 16).map (fun j => addr (a.finalized + j)) ++
          (List.range 16).map (fun j => addr (a.finalized + 16 + j)) ++
          (List.range 8).map (fun j => addr (a.finalized + 32 + j))
        else
          (List.range 8).map (fun j => addr (a.finalized + j)) ++
          (List.range 8).map (fun j => addr (finPtr + j))).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte]; exact hPost_b2.2.1
      · have hf' : ¬(u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte]; exact hPost_b2.2.1
    rw [hr1, hr2, ← List.filter_append]
    rfl

  have hWritesEq : (fnProject e s5 trace).writes = expectedWrites e m a := by
    change fnDataBytes e true (observe s0 (trace.map Prod.snd)) = expectedWrites e m a
    rw [hobs_full, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hLea1W, hLea2W, hRetFiltW, List.nil_append, List.append_nil, List.append_nil]
    have hw1 : fnDataBytes e true (observe s1 (t1.map Prod.snd)) =
        (if u64At m justPtr < u64At m a.justified then
          (List.range 16).map (fun j => addr (justPtr + j)) ++
          (List.range 16).map (fun j => addr (justPtr + 16 + j)) ++
          (List.range 8).map (fun j => addr (justPtr + 32 + j))
        else []).filter (pubFilter e) := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte]; exact hPost_b1.2.2.1
      · have hj' : ¬(u64At s1.mem.read justPtr < u64At s1.mem.read a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte, hPost_b1.2.2.1]; rfl
    have hw2 : fnDataBytes e true (observe s3 (t2.map Prod.snd)) =
        (if u64At m finPtr < u64At m a.finalized then
          (List.range 16).map (fun j => addr (finPtr + j)) ++
          (List.range 16).map (fun j => addr (finPtr + 16 + j)) ++
          (List.range 8).map (fun j => addr (finPtr + 32 + j))
        else []).filter (pubFilter e) := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte]; exact hPost_b2.2.2.1
      · have hf' : ¬(u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte, hPost_b2.2.2.1]; rfl
    rw [hw1, hw2, ← List.filter_append]
    rfl

  have hCallsEq : (fnProject e s5 trace).calls = [] := by
    change calls e (observe s0 (trace.map Prod.snd)) = []
    rw [hobs_full, calls_append, calls_append, calls_append, calls_append]
    have hc1 : calls e (observe s1 (t1.map Prod.snd)) = [] := by
      by_cases hj : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified
      · simp only [hj, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.1
      · simp only [hj, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.1
    have hc2 : calls e (observe s3 (t2.map Prod.snd)) = [] := by
      by_cases hf : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized
      · simp only [hf, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.1
      · simp only [hf, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.1
    have hcL1 : calls e [(s0, iLeaJust)] = [] := by simp [calls, callName, iLeaJust]
    have hcL2 : calls e [(s2, iLeaFin)] = [] := by simp [calls, callName, iLeaFin]
    have hcR : calls e [(s4, iRet)] = [] := by simp [calls, callName, iRet]
    rw [hcL1, hc1, hcL2, hc2, hcR]; rfl

  have hStepsEq : (fnProject e s5 trace).steps = expectedSteps m a := by
    change trace.length = expectedSteps m a
    have hl1 : t1.length = if u64At m justPtr < u64At m a.justified then 9 else 3 := by
      by_cases hj : u64At m justPtr < u64At m a.justified
      · have hj' : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte]; exact hPost_b1.2.2.2.2.2.2
      · have hj' : ¬(u64At s1.mem.read justPtr < u64At s1.mem.read a.justified) := by rw [huJustOld, huJustNew]; exact hj
        simp only [hj', ↓reduceIte] at hPost_b1; simp only [hj, ↓reduceIte]; exact hPost_b1.2.2.2.2.2.2
    have hl2 : t2.length = if u64At m finPtr < u64At m a.finalized then 9 else 3 := by
      by_cases hf : u64At m finPtr < u64At m a.finalized
      · have hf' : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte]; exact hPost_b2.2.2.2.2.2.2
      · have hf' : ¬(u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized) := by rw [huFinOld, huFinNew]; exact hf
        simp only [hf', ↓reduceIte] at hPost_b2; simp only [hf, ↓reduceIte]; exact hPost_b2.2.2.2.2.2.2
    dsimp only [justPtr, finPtr] at hl1 hl2
    simp only [trace, List.length_append, List.length_cons, List.length_nil, hl1, hl2, expectedSteps]
    split <;> split <;> omega

  have hStackEq : (fnProject e s5 trace).stack = 8 := by
    change stackUse e (observe s0 (trace.map Prod.snd)) = 8
    have hrsp_all : ∀ x ∈ observe s0 (trace.map Prod.snd), x.1.regs.get .rsp = s0.regs.get .rsp := by
      intro x hx
      rw [hobs_full] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | hx1) | rfl) | hx2) | rfl
      · rfl
      · have hr1 : ∀ y ∈ observe s1 (t1.map Prod.snd), y.1.regs.get .rsp = s1.regs.get .rsp := by
          by_cases hj : u64At s1.mem.read justPtr < u64At s1.mem.read a.justified
          · simp only [hj, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.2.1
          · simp only [hj, ↓reduceIte] at hPost_b1; exact hPost_b1.2.2.2.2.1
        rw [hr1 x hx1, hRsp1]
      · exact hRsp2
      · have hr2 : ∀ y ∈ observe s3 (t2.map Prod.snd), y.1.regs.get .rsp = s3.regs.get .rsp := by
          by_cases hf : u64At s3.mem.read finPtr < u64At s3.mem.read a.finalized
          · simp only [hf, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.2.1
          · simp only [hf, ↓reduceIte] at hPost_b2; exact hPost_b2.2.2.2.2.1
        rw [hr2 x hx2, hRsp3]
      · exact hRsp4
    have hne : (observe s0 (trace.map Prod.snd)).isEmpty = false := by rw [hobs_full]; rfl
    unfold stackUse
    rw [stackUse_foldl_const e hrsp_all 0, hne]
    rfl

  have hReadsPerm : ∀ p ∈ (fnProject e s5 trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    have hmem : p ∈ (expectedReads e m a).filter (fun _ => true) := by simpa using hp
    -- Split without unfolding List.range
    dsimp only [expectedReads] at hp
    have hmem0 := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem0 with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · exact Or.inr (Or.inr (Or.inl (mem_map_range_within hJustFit (off := 0) (len := 8) (by decide) (by simpa using h1))))
              · exact Or.inl (mem_map_range_within hJustPtrFit (off := 0) (len := 8) (by decide) (by simpa using h1))
            · exact Or.inr (Or.inr (Or.inl (mem_map_range_within hJustFit (off := 0) (len := 16) (by decide) (by simpa using h1))))
          · exact Or.inr (Or.inr (Or.inl (mem_map_range_within hJustFit (off := 16) (len := 16) (by decide) h1)))
        · exact Or.inr (Or.inr (Or.inl (mem_map_range_within hJustFit (off := 32) (len := 8) (by decide) h1)))
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (mem_map_range_within hJustFit (off := 0) (len := 8) (by decide) (by simpa using h1))))
        · exact Or.inl (mem_map_range_within hJustPtrFit (off := 0) (len := 8) (by decide) (by simpa using h1))
    · left
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · rcases List.mem_append.mp h2 with h2 | h2
            · rcases List.mem_append.mp h2 with h2 | h2
              · exact Or.inr (Or.inr (Or.inr (mem_map_range_within hFinFit (off := 0) (len := 8) (by decide) (by simpa using h2))))
              · exact Or.inr (Or.inl (mem_map_range_within hFinPtrFit (off := 0) (len := 8) (by decide) (by simpa using h2)))
            · exact Or.inr (Or.inr (Or.inr (mem_map_range_within hFinFit (off := 0) (len := 16) (by decide) (by simpa using h2))))
          · exact Or.inr (Or.inr (Or.inr (mem_map_range_within hFinFit (off := 16) (len := 16) (by decide) h2)))
        · exact Or.inr (Or.inr (Or.inr (mem_map_range_within hFinFit (off := 32) (len := 8) (by decide) h2)))
      · rcases List.mem_append.mp h2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inr (mem_map_range_within hFinFit (off := 0) (len := 8) (by decide) (by simpa using h2))))
        · exact Or.inr (Or.inl (mem_map_range_within hFinPtrFit (off := 0) (len := 8) (by decide) (by simpa using h2)))

  have hWritesPerm : ∀ p ∈ (fnProject e s5 trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    dsimp only [expectedWrites] at hp
    have hmem0 := (List.mem_filter.mp hp).1
    rcases List.mem_append.mp hmem0 with h1 | h2
    · left
      split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact Or.inl (mem_map_range_within hJustPtrFit (off := 0) (len := 16) (by decide) (by simpa using h1))
          · exact Or.inl (mem_map_range_within hJustPtrFit (off := 16) (len := 16) (by decide) h1)
        · exact Or.inl (mem_map_range_within hJustPtrFit (off := 32) (len := 8) (by decide) h1)
      · cases h1
    · left
      split at h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · exact Or.inr (mem_map_range_within hFinPtrFit (off := 0) (len := 16) (by decide) (by simpa using h2))
          · exact Or.inr (mem_map_range_within hFinPtrFit (off := 16) (len := 16) (by decide) h2)
        · exact Or.inr (mem_map_range_within hFinPtrFit (off := 32) (len := 8) (by decide) h2)
      · cases h2

  have hStepsBound : (fnProject e s5 trace).steps ≤ stepBound m a := by
    rw [hStepsEq]
    unfold expectedSteps stepBound
    dsimp only
    split <;> split <;> omega

  refine ⟨s5, trace, hrun, hcl, ⟨hResult, hWritesPerm, hReadsPerm, hUnchanged, ?_, ?_, ?_, ?_, hStepsBound, rfl⟩,
    hReturned, hReadsEq, hWritesEq, hCallsEq, rfl, hStepsEq⟩
  · intro _ p hst; exact False.elim hst
  · intro _; rfl
  · intro c hc; rw [hCallsEq] at hc; cases hc
  · rw [hStackEq]; dsimp only [spec, Spec.stackBound, stackBytes]; exact Nat.le_refl 8

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨himg, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent himg hadm hbound
  refine ⟨⟨f, fnProject e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨trace', hrun', hcl', hproj'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
  rw [hproj']
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨himg1, hadm1, hbound1⟩ ⟨himg2, hadm2, hbound2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', tr1, hr1, hc1, _, _, hR1, hW1, hC1, hE1, hS1⟩ :=
    eval_fn e₁ m₁ a hent1 himg1 hadm1 hbound1
  obtain ⟨f2', tr2, hr2, hc2, _, _, hR2, hW2, hC2, hE2, hS2⟩ :=
    eval_fn e₂ m₂ a hent2 himg2 hadm2 hbound2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1'⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr1 hc1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hr2 hc2 hr2' hc2'
  rw [hp1', hp2', hR1, hR2, hW1, hW2, hC1, hC2, hE1, hE2, hS1, hS2]
  unfold expectedReads expectedWrites expectedSteps
  rw [pubFilter_eq hpub]
  rcases hent1 with ⟨_, hStoreFit, _, hJustFit, _, hFinFit, _, _⟩
  have heq_jold : u64At m₁ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) :=
    readLE_eq_of_bytes m₁ m₂ (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET + j)) :=
        Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega)]; unfold CHECKPOINT_BYTES; omega⟩
      simpa using hnonsec _ hp (fun h => h)
  have heq_jnew : u64At m₁ a.justified = u64At m₂ a.justified :=
    readLE_eq_of_bytes m₁ m₂ a.justified 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.justified + j)) :=
        Or.inr (Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hJustFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  have heq_fold : u64At m₁ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) =
      u64At m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) :=
    readLE_eq_of_bytes m₁ m₂ (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET + j)) :=
        Or.inr (Or.inl ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit; unfold STORE_FINALIZED_CHECKPOINT_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega)]; unfold CHECKPOINT_BYTES; omega⟩)
      simpa using hnonsec _ hp (fun h => h)
  have heq_fnew : u64At m₁ a.finalized = u64At m₂ a.finalized :=
    readLE_eq_of_bytes m₁ m₂ a.finalized 8 0 fun j hj => by
      have hp : spec.readable m₁ a (addr (a.finalized + j)) :=
        Or.inr (Or.inr (Or.inr ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; omega,
          by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits CHECKPOINT_BYTES at hFinFit; omega)]; unfold CHECKPOINT_BYTES; omega⟩))
      simpa using hnonsec _ hp (fun h => h)
  simp only [heq_jold, heq_jnew, heq_fold, heq_fnew, and_self]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x30000, 0x40000⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs := ((default : Regs).set .rsp rsp |>.set .rdi (addr a.store)
    |>.set .rsi (addr a.justified) |>.set .rdx (addr a.finalized))
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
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
  · refine ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
      by decide, by unfold Fits CHECKPOINT_BYTES; decide,
      by decide, by unfold Fits CHECKPOINT_BYTES; decide,
      Or.inl (by unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES; decide),
      Or.inl (by unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp [argsList, UpdateCheckpoints.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => simp [argsList, UpdateCheckpoints.argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := fun p hp => by
          simp only [Lantern.Proofs.X86_64.Contract.stack, stackLow, e, cpu, rsp, regs] at hp
          have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
            change (p - (0x10008#64 + 8 - 8#64)).toNat < 8 at hp
            have hsub : (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 := by decide
            rw [hsub] at hp; bv_omega
          refine ⟨?_, ?_, ?_⟩
          · change ¬((p - base).toNat < bytes0.size)
            rw [bytes0_size]; dsimp only [base]; bv_omega
          · intro h
            rcases h with h | h | h | h <;>
              (unfold Within at h; dsimp only [a] at h;
               try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at h;
               try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at h;
               unfold CHECKPOINT_BYTES at h; omega)
          · intro h
            rcases h with h | h <;>
              (unfold Within at h; dsimp only [a] at h;
               try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at h;
               try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at h;
               unfold CHECKPOINT_BYTES at h; omega)
        dataApart := fun p hp => by
          rcases hp with h | h <;>
            (unfold Within at h; dsimp only [a] at h;
             try unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET at h;
             try unfold STORE_FINALIZED_CHECKPOINT_OFFSET at h;
             unfold CHECKPOINT_BYTES at h;
             change ¬((p - base).toNat < bytes0.size);
             rw [bytes0_size]; dsimp only [base]; bv_omega)
        codePerm := fun _ _ => ⟨rfl, rfl⟩
        stackPerm := fun _ _ => ⟨rfl, rfl⟩
        readPerm := fun _ _ => rfl
        writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.X86_64.lantern_update_checkpoints
