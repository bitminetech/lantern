import LanternReference.E1Hash2
import LanternModels.X86_64.lantern_e1_hash2Image
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import Proofs.X86_64.TraceSafety
import Proofs.X86_64.TraceLength
import Proofs.X86_64.Digest

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence (`equal`),
public-trace non-interference (`publicTrace`), and non-vacuity (`nonVacuity`) proofs for
`lantern_e1_hash2` (`common` object, 100 bytes), composing with
`Lantern.Proofs.X86_64.CryptoCall.sha256_call` (`crypto_sha256`).
-/
namespace Lantern.Proofs.X86_64.lantern_e1_hash2

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_e1_hash2
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.E1Hash2
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.E1Hash2.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  20 + Crypto.X86_64.callSteps 64

private theorem bytes0_size : bytes0.size = 100 := by decide
private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

/-! ## Custom `fnDataAccesses` & `machine` (tracking 16-byte `movdqu`) -/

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
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (Contract.code e p))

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

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

private theorem fnDataBytes_eq_dataBytes_of_scalar (e : Env) (b : Bool) (obs : List (Cpu × Instr))
    (hscalar : ∀ x ∈ obs, Crypto.X86_64.ScalarLeaf x.2) :
    fnDataBytes e b obs = dataBytes e b obs := by
  unfold fnDataBytes dataBytes fnAccessList accessList
  have hmap : obs.flatMap (fun x => fnAccessOf x.2 x.1) = obs.flatMap (fun x => accessOf x.2 x.1) := by
    induction obs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons]
      have hhd : fnAccessOf hd.2 hd.1 = accessOf hd.2 hd.1 := by
        obtain ⟨form, hf⟩ := hscalar hd (by simp)
        unfold fnAccessOf accessOf fnDataAccesses
        cases hop : hd.2.op
        case vload => exfalso; rw [hop] at hf; cases form <;> simp [Crypto.X86_64.ScalarForm.op] at hf
        case vstore => exfalso; rw [hop] at hf; cases form <;> simp [Crypto.X86_64.ScalarForm.op] at hf
        all_goals simp
      rw [hhd, ih (fun x hx => hscalar x (by simp [hx]))]
  rw [hmap]

private theorem fnRet_accesses_filtered (e : Env) (s : Cpu) (i : Instr)
    (hi : i = ⟨.ret, 1⟩) (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, i)] = [] := by
  have h := (ret_accesses_filtered e s i (by simp [hi]) hbound hbound_lt hrsp).1
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataBytes, accessList, accessOf, hi] using h

/-! ## Instructions, Linked Image & Helpers -/

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 104#64), 4⟩
private abbrev i4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx false), 4⟩
private abbrev i8  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 88#64), 9⟩
private abbrev i17 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.imm 24#64), 9⟩
private abbrev i26 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.imm 64#64), 9⟩
private abbrev i35 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i40 : Instr := ⟨.vload .dqu .x0 { base := some .rdi }, 4⟩
private abbrev i44 : Instr := ⟨.vload .dqu .x1 { base := some .rdi, disp := 16#64 }, 5⟩
private abbrev i49 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev i53 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 16#64 } .x1, 5⟩
private abbrev i58 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 64#64 }, 5⟩
private abbrev i63 : Instr := ⟨.vload .dqu .x0 { base := some .rsi }, 4⟩
private abbrev i67 : Instr := ⟨.vload .dqu .x1 { base := some .rsi, disp := 16#64 }, 5⟩
private abbrev i72 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev i76 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 16#64 } .x1, 5⟩
private abbrev i81 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev i86 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp }), 4⟩
private def i90 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i95 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 104#64), 4⟩
private abbrev i99 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 17 => some i17
  | 26 => some i26
  | 35 => some i35
  | 40 => some i40
  | 44 => some i44
  | 49 => some i49
  | 53 => some i53
  | 58 => some i58
  | 63 => some i63
  | 67 => some i67
  | 72 => some i72
  | 76 => some i76
  | 81 => some i81
  | 86 => some i86
  | 90 => some (i90 disp)
  | 95 => some i95
  | 99 => some i99
  | _  => none

/-- Patched caller image bytes with `rel32` displacement `disp` at `+0x5b`. -/
def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 100) fun k : Fin 100 =>
    if k.val = 91 then UInt8.ofNat disp.toNat
    else if k.val = 92 then UInt8.ofNat (disp.toNat >>> 8)
    else if k.val = 93 then UInt8.ofNat (disp.toNat >>> 16)
    else if k.val = 94 then UInt8.ofNat (disp.toNat >>> 24)
    else bytes0[k.val]!)

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 100 :=
  Array.size_ofFn

private theorem bv_add_sub_cancel (a b : Val) : a + (b - a) = b := by bv_omega
private theorem bv_sub_104_8 (x : Val) : x - 104#64 - 8#64 = x - 112#64 := by bv_omega

private theorem byteAt_toBitVec (f : Lantern.Reference.Memory) (p : Nat) :
    (byteAt f p).toBitVec = f (addr p) := rfl

private theorem bytesAt_getElem (m : Lantern.Reference.Memory) (a n i : Nat) (hi : i < n) :
    (bytesAt m a n)[i]'(by rw [bytesAt_size]; exact hi) = byteAt m (a + i) := by
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (a + i)
  simp

private theorem bytesAt_get! (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  exact bytesAt_getElem m a n k hk

private theorem byteListAt_read_idx (f : Lantern.Reference.Memory) (addr0 n idx : Nat)
    (hoff : listOffset f addr0 = 24) (hcnt : listCount f addr0 = n) (hidx : idx < n) :
    f (addr (addr0 + (24 + idx))) = ((byteListAt f addr0).bytes.get! idx).toBitVec := by
  have hbytes : (byteListAt f addr0).bytes = bytesAt f (addr0 + 24) n := by
    unfold byteListAt byteListBytes
    rw [hoff, hcnt]
  rw [hbytes, bytesAt_get! f (addr0 + 24) n idx hidx, byteAt_toBitVec, Nat.add_assoc]

private theorem bv_sub8_add8 (x : Val) : x - 8#64 + 8 = x := by bv_omega
private theorem bv_sub104_add104 (x : Val) : x - 104#64 + 104#64 = x := by bv_omega
private theorem bv_rsp8_sub_rsp (x : Val) : (x + 8 - x).toNat ≤ 624 := by bv_omega
private theorem bv_rsp8_sub_sub104 (x : Val) : (x + 8 - (x - 104#64)).toNat ≤ 624 := by bv_omega
private theorem bv_rsp8_sub_sub112_used (x : Val) (used : Nat) (h : used ≤ 504) :
    (x + 8 - (x - 112#64 - BitVec.ofNat 64 used)).toNat ≤ 624 := by bv_omega
private theorem bv_addr_sub8 (x : Val) (h : 8 ≤ x.toNat) :
    addr (x.toNat - 8) = x - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem observed_scalar {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    ∀ x ∈ observe s (events.map (fun ev => ev.2.1)), Crypto.X86_64.ScalarLeaf x.2 := by
  induction hobs with
  | nil => intro x hx; cases hx
  | @cons s next out i acc tail hfet hexec _ _ ih =>
    have hlive : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e => simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at hexec
    have heq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, hlive, guard, hfet] using hexec
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Crypto.X86_64.fetched_scalar hfet
    · rw [heq] at hx'; exact ih x hx' 

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    100 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 100 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : instrAt disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => instrAt_lt h' h)

def HasImage (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
  ∃ shaBase : Val,
    e.calleeName shaBase = "crypto_sha256" ∧
    e.base.toNat + 100 ≤ shaBase.toNat ∧
    shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize ∧
    (∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true) ∧
    let disp := shaBase - (e.base + 95#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.fetch = fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) e.base) shaBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      Crypto.X86_64.ImageLoaded shaBase mem)

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with exec := fnExec }

/-! ## Address, Stack & Memory Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem stack_low_eq (rsp : Val) (hrsp : 624 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64) :
    (rsp + 8 - 624#64).toNat = rsp.toNat + 8 - 624 := by
  have hrsp_ge : 616 ≤ rsp.toNat := by omega
  have h8 : rsp + 8 - 624#64 = rsp - 616#64 := by bv_omega
  rw [h8, addr_sub_eq rsp 616 hrsp_ge]
  omega

private theorem stack_iff (e : Env) (hb : e.bound = 624)
    (hrsp : 624 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) :
    stack e p ↔
      (e.cpu.regs.get .rsp).toNat + 8 - 624 ≤ p.toNat ∧
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  unfold stack stackLow
  rw [hb]
  let lo := e.cpu.regs.get .rsp + 8 - 624#64
  have hlo : lo.toNat = (e.cpu.regs.get .rsp).toNat + 8 - 624 :=
    stack_low_eq (e.cpu.regs.get .rsp) hrsp
  have hle := lo.isLt
  have hp := p.isLt
  constructor
  · intro h
    by_cases hge : lo.toNat ≤ p.toNat
    · have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h
      omega
    · exfalso
      have hsub : (p - lo).toNat = 2 ^ 64 + p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + p.toNat - lo.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h
      omega
  · intro ⟨h1, h2⟩
    have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

private theorem code_iff (e : Env) (hfit : e.base.toNat + e.textSize ≤ 2 ^ 64) (p : Val) :
    Contract.code e p ↔ e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textSize := by
  unfold Contract.code
  have hb := e.base.isLt
  have hp := p.isLt
  constructor
  · intro h
    by_cases hge : e.base.toNat ≤ p.toNat
    · have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
    · exfalso
      have hsub : (p - e.base).toNat = 2 ^ 64 + p.toNat - e.base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + p.toNat - e.base.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · intro ⟨h1, h2⟩
    have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

private theorem nat_sub_104_512_add_le (n : Nat) (h : 616 ≤ n) : n - 104 - 512 + 512 ≤ n + 8 := by omega

private theorem stack_of_sub_range (e : Env) (hbd : e.bound = 624)
    (hf : 624 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) (hlo : (e.cpu.regs.get .rsp).toNat - 616 ≤ p.toNat)
    (hhi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  rw [stack_iff e hbd hf]; omega

private theorem bytesLoaded_preserved (bytes : ByteArray) (base : Val) (mem mem' : Mem)
    (hload : bytesLoaded bytes base mem)
    (hpres : ∀ p, (p - base).toNat < bytes.size → mem'.read p = mem.read p) :
    bytesLoaded bytes base mem' := by
  refine ⟨hload.1, fun k => ?_⟩
  have h1 := hload.2 k
  have hdelta : ((base + BitVec.ofNat 64 k.val) - base).toNat = k.val := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hload.1; have := k.isLt; omega)]
  exact ⟨h1.1, (hpres _ (by rw [hdelta]; exact k.isLt)).trans h1.2⟩

private theorem imageLoaded_preserved (shaBase : Val) (mem mem' : Mem)
    (hv : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (hload : Crypto.X86_64.ImageLoaded shaBase mem)
    (hpres : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → mem'.read p = mem.read p) :
    Crypto.X86_64.ImageLoaded shaBase mem' := by
  intro i hi
  have hin := Crypto.ARM64.Imported.caller_region_contains_offset (Crypto.X86_64.imageRegion shaBase) hv i hi
  exact (hpres _ hin).trans (hload i hi)

private theorem caller_fetch_of_loaded (disp base shaBase : Val) (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes disp) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt disp off = some i)
    (hfit : off + i.len ≤ 100) :
    fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) base) shaBase s = some i := by
  have hf : fetchAt (linkedBytes disp) (instrAt disp) base s = some i :=
    fetchAt_of_loaded (linkedBytes disp) (instrAt disp) base s off i hload hrip hinstr
      (by rw [linkedBytes_size]; exact hfit) (by have := hload.1; rw [linkedBytes_size] at this; omega)
  simp [fetchWithSha, hf]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi]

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

private theorem writeMem_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p :=
  writeSize_q_unchanged mem a v hfit p hnw

private theorem writeMem_q_inside (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    (mem.writeSize .q (addr a) v).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8) := by
  change (mem.writeN (addr a) v 8).read (addr (a + i)) = _
  exact writeN_read_inside mem v 8 a hfit i hi

private theorem readSize_q_writeSize_q (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeSize .q a v).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 : u64At (mem.writeN (addr a.toNat) v 8).read a.toNat = v.toNat :=
    readLE_write8 mem a.toNat v hfit
  have h3 : (mem.writeSize .q a v).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    change (mem.writeN a v 8).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat)
    rw [ha]
  rw [h3]
  exact h1.trans h2

private theorem addr_add_any (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-! ## Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i0 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rsp) 104#64 = s.regs.get .rsp - 104#64 := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 104#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp - 104#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]

private theorem step_store_rsp_imm (disp : Val) (imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.imm imm), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp + disp) imm := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.imm imm), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) imm).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  dsimp only
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_i4 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i4 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rdx) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rdx)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rsp (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.lea .q dst { base := some .rsp, disp := disp }, len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = s.regs.get .rsp + disp ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.lea .q dst { base := some .rsp, disp := disp }, len⟩ s =
      (s.setReg .q dst (s.regs.get .rsp + disp)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem step_i86 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i86 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsi → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i86 s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i90 (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 5#64 + disp) = true) :
    let s1 := X86.step (i90 disp) s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 + disp ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i90 disp) s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp)) := by
    simp [i90, X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip,
      Cpu.writeMem, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i95 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i95 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp + 104#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .rsp) 104#64 = s.regs.get .rsp + 104#64 := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i95 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 104#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp + 104#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem step_i99 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s1 := X86.step i99 s
    s1.ms = none ∧ s1.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i99 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Bridging `Crypto.X86_64.ObservedExecution` into `Contract` -/

private def toLanternDA (a : Crypto.ARM64.Imported.DataAccess) : Lantern.Models.X86_64.DataAccess :=
  ⟨a.write, a.address, a.bytes⟩

private theorem map_toLanternDA_operandAccess (s : Cpu) (nr : Val) (write : Bool) (sz : Size)
    (o : Operand) :
    (Crypto.X86_64.operandAccess s nr write sz o).map toLanternDA =
      Lantern.Models.X86_64.operandAccess s nr write sz o := by
  cases o <;> rfl

private theorem crypto_dataAccesses_eq (i : Instr) (s : Cpu) (hleaf : Crypto.X86_64.ScalarLeaf i) :
    Lantern.Models.X86_64.dataAccesses i s =
      (Crypto.X86_64.dataAccesses i s).map (List.map toLanternDA) := by
  rcases i with ⟨op, len⟩
  obtain ⟨form, hf⟩ := hleaf
  change op = form.op at hf
  subst op
  cases form
  all_goals try cases ‹Size›
  all_goals try cases ‹BinKind›
  all_goals try cases ‹Bool›
  all_goals simp [Crypto.X86_64.ScalarForm.op, Lantern.Models.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses, toLanternDA, List.map_append,
    map_toLanternDA_operandAccess]

private theorem observed_accessList {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    accessList (observe s (events.map (fun ev => ev.2.1))) =
      events.flatMap (fun ev => ev.2.2.map toLanternDA) := by
  induction hobs with
  | nil => rfl
  | @cons s next out i acc tail hfet hexec hda hrest ih =>
    have hlive : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e => simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at hexec
    have heq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, hlive, guard, hfet] using hexec
    have hleaf : Crypto.X86_64.ScalarLeaf i := Crypto.X86_64.fetched_scalar hfet
    have hacc : accessOf i s = acc.map toLanternDA := by
      unfold accessOf
      rw [crypto_dataAccesses_eq i s hleaf, hda]
      rfl
    simp only [List.map_cons, observe]
    change accessOf i s ++ accessList (observe (X86.step i s) (tail.map (fun ev => ev.2.1))) =
      acc.map toLanternDA ++ tail.flatMap (fun ev => ev.2.2.map toLanternDA)
    rw [hacc, heq, ih]

private theorem observed_to_execution {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    Crypto.X86_64.Execution shaBase s (events.map (fun ev => (ev.1, ev.2.1))) out := by
  induction hobs with
  | nil => exact .nil _
  | @cons s next out i _ _ hfet hexec _ _ ih =>
    exact .cons hfet hexec ih

private theorem execution_unique_of_len {shaBase : Val} {s out1 out2 : Cpu}
    {tr1 tr2 : List (Val × Instr)}
    (h1 : Crypto.X86_64.Execution shaBase s tr1 out1)
    (h2 : Crypto.X86_64.Execution shaBase s tr2 out2)
    (hlen : tr1.length = tr2.length) :
    tr1 = tr2 ∧ out1 = out2 := by
  induction h1 generalizing tr2 out2 with
  | nil =>
    cases h2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons => simp at hlen
  | @cons s next out1 i t1 hfet1 hexec1 _ ih =>
    cases h2 with
    | nil => simp at hlen
    | cons hfet2 hexec2 hrest2 =>
      obtain rfl := Option.some.inj (hfet1.symm.trans hfet2)
      obtain rfl := Option.some.inj (hexec1.symm.trans hexec2)
      obtain ⟨rfl, rfl⟩ := ih hrest2 (by simpa using hlen)
      exact ⟨rfl, rfl⟩

private theorem stackTrace_eq_observe_rsp :
    ∀ (instrs : List Instr) (s : Cpu),
      Crypto.X86_64.stackTrace instrs s = (observe s instrs).map (fun x => x.1.regs.get .rsp)
  | [], _ => rfl
  | i :: rest, s => by
    exact congrArg (s.regs.get .rsp :: ·) (stackTrace_eq_observe_rsp rest (X86.step i s))

private theorem flatMap_filter_dataBytes (e : Env) (write : Bool)
    (events : List Crypto.X86_64.Event) :
    ((((events.flatMap (fun ev => ev.2.2.map toLanternDA)).filter (·.write == write)).flatMap
      DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (Contract.code e p)) =
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == write)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_append]
    rw [ih]
    congr 1
    clear ih
    induction ev.2.2 with
    | nil => rfl
    | cons a as iha =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hweq : (toLanternDA a).write = a.write := rfl
      rw [hweq]
      cases h : (a.write == write)
      · simp only [Bool.false_eq_true, ↓reduceIte, iha]
      · simp only [↓reduceIte, List.flatMap_cons, List.filter_append, iha]

private theorem dataWithin_events_filter_nil (e : Env) (write : Bool)
    (readPred writePred : Val → Prop) (events : List Crypto.X86_64.Event)
    (hdw : Crypto.X86_64.DataWithin readPred writePred events)
    (hsub : ∀ p, (if write then writePred p else readPred p) → stack e p ∨ Contract.code e p) :
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == write)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro ev hev
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  rcases hp with ⟨a, ⟨ha, hw⟩, hp'⟩
  have hp_db : Crypto.X86_64.DataByte a p := by
    simp only [toLanternDA, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hres := hdw ev hev a ha p hp_db
  rw [hw] at hres
  have hor : stack e p ∨ Contract.code e p := hsub p (by cases write <;> simpa using hres)
  rcases hor with hs | hc
  · simp [hs]
  · simp [hc]

private theorem dataWithin_write_mem (e : Env) (readPred writePred : Val → Prop)
    (events : List Crypto.X86_64.Event)
    (hdw : Crypto.X86_64.DataWithin readPred writePred events)
    {p : Val}
    (hp : p ∈ events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == true)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun q => !decide (stack e q) && !decide (Contract.code e q)))) :
    writePred p := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hp with ⟨ev, hev, ⟨a, ⟨ha, hw⟩, haddr⟩, _⟩
  have hp_db : Crypto.X86_64.DataByte a p := by
    simp only [toLanternDA, DataAccess.addresses, List.mem_map, List.mem_range] at haddr
    rcases haddr with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hres := hdw ev hev a ha p hp_db
  simpa [hw] using hres

/-! ## Base-independence of `writeAccesses` in `callEvents` -/

private def writeAccesses (evs : List Crypto.X86_64.Event) :
    List Crypto.ARM64.Imported.DataAccess :=
  evs.flatMap (fun ev => ev.2.2.filter (·.write == true))

private theorem writeAccesses_append (x y : List Crypto.X86_64.Event) :
    writeAccesses (x ++ y) = writeAccesses x ++ writeAccesses y := by
  simp [writeAccesses]

private theorem writeAccesses_frameEvents (sp pc1 pc2 : Val) (code : List Instr) :
    writeAccesses (Crypto.X86_64.frameEvents sp pc1 code) =
      writeAccesses (Crypto.X86_64.frameEvents sp pc2 code) := by
  induction code generalizing pc1 pc2 with
  | nil => rfl
  | cons i rest ih =>
    simp only [Crypto.X86_64.frameEvents, writeAccesses, List.flatMap_cons]
    congr 1
    exact ih (pc1 + BitVec.ofNat 64 i.len) (pc2 + BitVec.ofNat 64 i.len)

private theorem writeAccesses_frameFragment (b1 b2 sp : Val) (off count : Nat) :
    writeAccesses (Crypto.X86_64.frameFragment b1 sp off count) =
      writeAccesses (Crypto.X86_64.frameFragment b2 sp off count) :=
  writeAccesses_frameEvents sp _ _ _

private def safeFrameMove : Crypto.X86_64.FrameMove → Bool
  | .load dst _ _ | .lea dst _ _ | .relative dst _ => decide (dst ≠ .rsp)
  | .store _ _ | .constant _ _ => true

private theorem writeAccesses_moveEvents (code : Crypto.X86_64.FrameCode)
    (hok : code.all (fun p => safeFrameMove p.1) = true)
    (s1 s2 : Cpu) (hrsp : s1.regs.get .rsp = s2.regs.get .rsp) :
    writeAccesses (Crypto.X86_64.moveEvents code s1) =
      writeAccesses (Crypto.X86_64.moveEvents code s2) := by
  induction code generalizing s1 s2 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, len⟩
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases hok with ⟨hm, hrest⟩
    simp only [Crypto.X86_64.moveEvents, writeAccesses, List.flatMap_cons]
    have hhead :
        ((match m with
          | .load _ src disp => ([⟨false, s1.regs.get src + disp, 8⟩] : List Crypto.ARM64.Imported.DataAccess)
          | .store disp _ | .constant disp _ => [⟨true, s1.regs.get .rsp + BitVec.ofNat 64 disp, 8⟩]
          | .lea .. | .relative .. => []).filter (fun x : Crypto.ARM64.Imported.DataAccess => x.write == true)) =
        ((match m with
          | .load _ src disp => ([⟨false, s2.regs.get src + disp, 8⟩] : List Crypto.ARM64.Imported.DataAccess)
          | .store disp _ | .constant disp _ => [⟨true, s2.regs.get .rsp + BitVec.ofNat 64 disp, 8⟩]
          | .lea .. | .relative .. => []).filter (fun x : Crypto.ARM64.Imported.DataAccess => x.write == true)) := by
      cases m <;> simp [hrsp]
    have hrsp_next : (m.eval len s1).regs.get .rsp = (m.eval len s2).regs.get .rsp := by
      cases m with
      | load dst src disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | lea dst src disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | relative dst disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | store _ _ | constant _ _ =>
        simp [Crypto.X86_64.FrameMove.eval, hrsp]
    exact congrArg₂ (· ++ ·) hhead (ih hrest _ _ hrsp_next)

private def safeWordInst : Crypto.X86_64.WordInst → Bool
  | .rr _ dst _ | .ror dst _ | .shr dst _ | .bswap dst | .loadStack dst _ =>
      !(decide (dst = .rsp ∨ dst = .rbp ∨ dst = .rdi ∨ dst = .rbx))
  | .rm _ dst _ =>
      !(decide (dst = .rsp ∨ dst = .rbp ∨ dst = .rdi ∨ dst = .rbx))
  | .store dst _ =>
      decide (dst.base = .rsp)

private theorem safeWordInst_step (i : Crypto.X86_64.WordInst) (len : Nat) (s : Cpu)
    (hl : s.ms = none) (hok : safeWordInst i = true) :
    (X86.step ⟨i.op, len⟩ s).ms = none ∧
    (X86.step ⟨i.op, len⟩ s).regs.get .rsp = s.regs.get .rsp ∧
    (X86.step ⟨i.op, len⟩ s).regs.get .rbx = s.regs.get .rbx := by
  have ⟨hproj, hms, _⟩ := Crypto.X86_64.word_step i s len hl
  refine ⟨hms, ?_, ?_⟩
  · have h : (X86.step ⟨i.op, len⟩ s).regs.get .rsp = (i.eval (Crypto.X86_64.project s)).regs.get .rsp :=
      congrArg (fun d => d.regs.get .rsp) hproj
    rw [h]
    cases i <;> simp [safeWordInst] at hok
    all_goals simp_all [Crypto.X86_64.WordInst.eval, Crypto.X86_64.DataState.put,
      Crypto.X86_64.project, Regs.get_set_ne]
  · have h : (X86.step ⟨i.op, len⟩ s).regs.get .rbx = (i.eval (Crypto.X86_64.project s)).regs.get .rbx :=
      congrArg (fun d => d.regs.get .rbx) hproj
    rw [h]
    cases i <;> simp [safeWordInst] at hok
    all_goals simp_all [Crypto.X86_64.WordInst.eval, Crypto.X86_64.DataState.put,
      Crypto.X86_64.project, Regs.get_set_ne]

private theorem writeAccesses_wordBlock (block : Crypto.X86_64.WordBlock)
    (hok : block.all (fun p => safeWordInst p.1) = true)
    (s1 s2 : Cpu) (hl1 : s1.ms = none) (hl2 : s2.ms = none)
    (hrsp : s1.regs.get .rsp = s2.regs.get .rsp)
    (hrbx : s1.regs.get .rbx = s2.regs.get .rbx) :
    writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions block) s1) =
      writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions block) s2) := by
  induction block generalizing s1 s2 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨i, len⟩
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases hok with ⟨hi, hrest⟩
    simp only [Crypto.X86_64.instructions, List.map_cons, Crypto.X86_64.observeCode,
      writeAccesses, List.flatMap_cons]
    have hhead :
        ((Crypto.X86_64.dataAccesses ⟨i.op, len⟩ s1).getD []).filter (·.write == true) =
        ((Crypto.X86_64.dataAccesses ⟨i.op, len⟩ s2).getD []).filter (·.write == true) := by
      cases i with
      | rr op dst src => cases op <;> simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.WordOp.opcode, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | rm op dst src => cases op <;> simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.WordOp.opcode, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | ror dst _ | shr dst _ | bswap dst =>
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | loadStack dst disp =>
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | store dst src =>
        simp only [safeWordInst, decide_eq_true_eq] at hi
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
          Crypto.X86_64.Indexed.ea, Ea.addr, Ea.offset, Scale.toVal, hi, hrsp, hrbx]
    obtain ⟨hl1', hrsp1', hrbx1'⟩ := safeWordInst_step i len s1 hl1 hi
    obtain ⟨hl2', hrsp2', hrbx2'⟩ := safeWordInst_step i len s2 hl2 hi
    exact congrArg₂ (· ++ ·) hhead (ih hrest _ _ hl1' hl2' (by rw [hrsp1', hrsp2', hrsp]) (by rw [hrbx1', hrbx2', hrbx]))

private theorem safeWordInst_bodies :
    Crypto.X86_64.inputBody.all (fun p => safeWordInst p.1) = true ∧
    Crypto.X86_64.expansionBody.all (fun p => safeWordInst p.1) = true ∧
    Crypto.X86_64.roundBody.all (fun p => safeWordInst p.1) = true := by
  decide +kernel

private theorem writeAccesses_wordLoop_prefix (loop : Crypto.X86_64.WordLoop)
    (b1 b2 sp ptr k1 k2 : Val) (n : Nat) :
    writeAccesses (loop.prefix b1 sp ptr k1 n) =
      writeAccesses (loop.prefix b2 sp ptr k2 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.X86_64.WordLoop.prefix, writeAccesses_append]
    have hlatch : ∀ pc, writeAccesses (Crypto.X86_64.latchEvents pc loop.limit loop.displacement) = [] := by
      intro pc; simp [writeAccesses, Crypto.X86_64.latchEvents]
    have hbody : writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions loop.body)
          (loop.withInputs b1 sp ptr k1 (loop.initialIndex + n))) =
        writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions loop.body)
          (loop.withInputs b2 sp ptr k2 (loop.initialIndex + n))) := by
      apply writeAccesses_wordBlock
      · cases loop
        · exact safeWordInst_bodies.1
        · exact safeWordInst_bodies.2.1
        · exact safeWordInst_bodies.2.2
      · rfl
      · rfl
      · simp [Crypto.X86_64.WordLoop.withInputs, Regs.get_set_same, Regs.get_set_ne]
      · simp [Crypto.X86_64.WordLoop.withInputs, Regs.get_set_same]
    have hiter : writeAccesses (loop.iteration b1 sp ptr k1 (loop.initialIndex + n)) =
        writeAccesses (loop.iteration b2 sp ptr k2 (loop.initialIndex + n)) := by
      simp only [Crypto.X86_64.WordLoop.iteration, writeAccesses_append, hlatch, List.append_nil]
      exact hbody
    exact congrArg₂ (· ++ ·) ih hiter

private theorem safeFrameMove_header :
    Crypto.X86_64.header.all (fun p => safeFrameMove p.1) = true := by decide +kernel

private theorem safeFrameMove_ivPair (i : Fin 4) :
    (Crypto.X86_64.ivPair i).all (fun p => safeFrameMove p.1) = true := by
  revert i; decide +kernel

private theorem writeAccesses_callEvents_indep_base
    (b1 b2 : Val) (s1 s2 : Cpu) (m1 m2 : Crypto.Reference.ByteList)
    (hrsp : s1.regs.get .rsp = s2.regs.get .rsp)
    (hrdi : s1.regs.get .rdi = s2.regs.get .rdi)
    (hrsi : s1.regs.get .rsi = s2.regs.get .rsi)
    (hoff : m1.offset = m2.offset)
    (hsz : m1.bytes.size = m2.bytes.size) :
    writeAccesses (Crypto.X86_64.callEvents b1 s1 m1) =
      writeAccesses (Crypto.X86_64.callEvents b2 s2 m2) := by
  have hfb : Crypto.X86_64.frameBase s1 = Crypto.X86_64.frameBase s2 := by
    simp [Crypto.X86_64.frameBase, hrsp]
  have hpad : Crypto.ARM64.Imported.paddingBlockCount m1.bytes =
      Crypto.ARM64.Imported.paddingBlockCount m2.bytes := by
    simp [Crypto.ARM64.Imported.paddingBlockCount, hsz]
  have hentry :
      writeAccesses (Crypto.X86_64.entryEvents b1 (s2.regs.get .rsp)) =
      writeAccesses (Crypto.X86_64.entryEvents b2 (s2.regs.get .rsp)) := by
    simp [Crypto.X86_64.entryEvents, Crypto.X86_64.pushEvents, writeAccesses]
  have hheader :
      writeAccesses (Crypto.X86_64.headerEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rdi)) =
      writeAccesses (Crypto.X86_64.headerEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rdi)) := by
    simp only [Crypto.X86_64.headerEvents, writeAccesses_append]
    exact congrArg₂ (· ++ ·)
      (writeAccesses_moveEvents _ safeFrameMove_header _ _ (by simp [Regs.get_set_same, Regs.get_set_ne]))
      (by simp [writeAccesses])
  have hiv : ∀ n,
      writeAccesses (Crypto.X86_64.ivPrefixEvents b1 (Crypto.X86_64.frameBase s2) n) =
      writeAccesses (Crypto.X86_64.ivPrefixEvents b2 (Crypto.X86_64.frameBase s2) n) := by
    intro n
    induction n with
    | zero =>
      simp only [Crypto.X86_64.ivPrefixEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    | succ n ih =>
      simp only [Crypto.X86_64.ivPrefixEvents, writeAccesses_append]
      refine congrArg₂ (· ++ ·) ih ?_
      split
      · next h =>
        simp only [Crypto.X86_64.ivPairEvents]
        exact writeAccesses_moveEvents _ (safeFrameMove_ivPair ⟨n, h⟩) _ _
          (by simp [Regs.get_set_same, Regs.get_set_ne])
      · rfl
  have hprepare :
      writeAccesses (Crypto.X86_64.prepareEvents b1 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset) m2.bytes.size) =
      writeAccesses (Crypto.X86_64.prepareEvents b2 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset) m2.bytes.size) := by
    simp only [Crypto.X86_64.prepareEvents, Crypto.X86_64.prepareTailEvents,
      Crypto.X86_64.tailCopyEvents, Crypto.X86_64.suffixEvents,
      Crypto.X86_64.initialHashEvents, writeAccesses_append]
    have hcopy : ∀ r,
        writeAccesses (Crypto.X86_64.copyPrefixEvents b1 (Crypto.X86_64.frameBase s2)
          (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) r) =
        writeAccesses (Crypto.X86_64.copyPrefixEvents b2 (Crypto.X86_64.frameBase s2)
          (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) r) := by
      intro r
      induction r with
      | zero => rfl
      | succ k ih =>
        simp only [Crypto.X86_64.copyPrefixEvents, writeAccesses_append]
        have h1 : writeAccesses (Crypto.X86_64.copyTestEvents b1 (Crypto.X86_64.frameBase s2)) =
            writeAccesses (Crypto.X86_64.copyTestEvents b2 (Crypto.X86_64.frameBase s2)) := by
          simp only [Crypto.X86_64.copyTestEvents]
          exact writeAccesses_frameFragment b1 b2 _ _ _
        have h2 : writeAccesses (Crypto.X86_64.copyBodyEvents b1 (Crypto.X86_64.frameBase s2)
              (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) k) =
            writeAccesses (Crypto.X86_64.copyBodyEvents b2 (Crypto.X86_64.frameBase s2)
              (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) k) := by
          simp [Crypto.X86_64.copyBodyEvents, writeAccesses]
        exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ih h1) h2
    have hchoose :
        writeAccesses (Crypto.X86_64.choosePaddingEvents b1 (Crypto.X86_64.frameBase s2) (m2.bytes.size % 64)) =
        writeAccesses (Crypto.X86_64.choosePaddingEvents b2 (Crypto.X86_64.frameBase s2) (m2.bytes.size % 64)) := by
      simp only [Crypto.X86_64.choosePaddingEvents, writeAccesses_append]
      have h0 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xe8 3
      split
      · rw [h0]
      · have h1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xf3 1
        rw [h0, h1]
    have hcopyTest :
        writeAccesses (Crypto.X86_64.copyTestEvents b1 (Crypto.X86_64.frameBase s2)) =
        writeAccesses (Crypto.X86_64.copyTestEvents b2 (Crypto.X86_64.frameBase s2)) := by
      simp only [Crypto.X86_64.copyTestEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    have hff1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x25 17
    have hff2 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xa7 9
    have hff3 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xf8 4
    have hff4 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 329 2
    rw [hff1, hff2, hcopy, hcopyTest, hchoose, hff3, hiv 4, hff4]
    simp only [writeAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hphase : ∀ n ptr,
      writeAccesses (Crypto.X86_64.phaseEvents b1 (Crypto.X86_64.frameBase s2) (b1 + 0x390) n ptr) =
      writeAccesses (Crypto.X86_64.phaseEvents b2 (Crypto.X86_64.frameBase s2) (b2 + 0x390) n ptr) := by
    intro n
    induction n with
    | zero =>
      intro ptr
      simp only [Crypto.X86_64.phaseEvents, Crypto.X86_64.blockGuardEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    | succ n ih =>
      intro ptr
      simp only [Crypto.X86_64.phaseEvents, writeAccesses_append]
      have hcycle :
          writeAccesses (Crypto.X86_64.cycleEvents b1 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390)) =
          writeAccesses (Crypto.X86_64.cycleEvents b2 (Crypto.X86_64.frameBase s2) ptr (b2 + 0x390)) := by
        simp only [Crypto.X86_64.cycleEvents, Crypto.X86_64.blockGuardEvents,
          Crypto.X86_64.blockEvents, writeAccesses_append]
        have hg := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x15c 2
        have h1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x16b 1
        have hi := writeAccesses_wordLoop_prefix .input b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 16
        have he := writeAccesses_wordLoop_prefix .expansion b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 48
        have h2 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x1c2 9
        have hr := writeAccesses_wordLoop_prefix .round b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 64
        have h3 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x282 8
        have h4 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2c2 3
        rw [hg, h1, hi, he, h2, hr, h3, h4]
      exact congrArg₂ (· ++ ·) hcycle (ih (ptr + 64))
  have hphases :
      writeAccesses (Crypto.X86_64.hashPhasesEvents b1 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset)
        (m2.bytes.size / 64) (Crypto.ARM64.Imported.paddingBlockCount m2.bytes)) =
      writeAccesses (Crypto.X86_64.hashPhasesEvents b2 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset)
        (m2.bytes.size / 64) (Crypto.ARM64.Imported.paddingBlockCount m2.bytes)) := by
    simp only [Crypto.X86_64.hashPhasesEvents, Crypto.X86_64.phaseTestEvents, writeAccesses_append]
    have hpt := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2d3 2
    have hsw := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2de 5
    rw [hphase, hpt, hsw, hphase]
  have hdigest :
      writeAccesses (Crypto.X86_64.digestEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi)) =
      writeAccesses (Crypto.X86_64.digestEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi)) := by
    simp only [Crypto.X86_64.digestEvents, writeAccesses_append]
    have hpref : ∀ k,
        writeAccesses (Crypto.X86_64.digestPrefixEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi) k) =
        writeAccesses (Crypto.X86_64.digestPrefixEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Crypto.X86_64.digestPrefixEvents, writeAccesses_append]
        refine congrArg₂ (· ++ ·) ih ?_
        split
        · simp only [Crypto.X86_64.digestWordEvents, writeAccesses_append]
          rw [writeAccesses_frameFragment b1 b2]
          rfl
        · rfl
    exact congrArg₂ (· ++ ·) (writeAccesses_frameFragment b1 b2 _ _ _) (hpref 8)
  have hret :
      writeAccesses (Crypto.X86_64.returnEvents b1 (Crypto.X86_64.frameBase s2)) =
      writeAccesses (Crypto.X86_64.returnEvents b2 (Crypto.X86_64.frameBase s2)) := by
    simp [Crypto.X86_64.returnEvents, writeAccesses]
  simp only [Crypto.X86_64.callEvents, Crypto.X86_64.bodyEvents,
    Crypto.X86_64.preparedCallEvents, Crypto.X86_64.digestReturnEvents,
    writeAccesses_append, hrsp, hrdi, hrsi, hoff, hsz, hfb, hpad]
  rw [hentry, hheader, hprepare, hphases, hdigest, hret]

attribute [local irreducible] Crypto.X86_64.callEvents

private theorem dataBytes_true_eq_writeAccesses (e : Env) (events : List Crypto.X86_64.Event) :
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == true)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) =
    ((writeAccesses events).flatMap (fun a => (toLanternDA a).addresses)).filter
      fun p => !decide (stack e p) && !decide (Contract.code e p) := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.flatMap_cons, writeAccesses, List.filter_append, List.flatMap_append] at ih ⊢
    rw [ih]

private theorem closes_append_no_ret_call (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))

/-! ## Main Simulation & Proofs -/

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 624) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f tr) ∧
      Returned e f ∧
      (fnProject e f tr).reads =
        (((List.range 16).map (fun j => addr (a.left + j)) ++
          (List.range 16).map (fun j => addr (a.left + 16 + j))) ++
         ((List.range 16).map (fun j => addr (a.right + j)) ++
          (List.range 16).map (fun j => addr (a.right + 16 + j)))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (fnProject e f tr).writes =
        ((writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e.cpu.regs.get .rsp - 96#64)).set .rsi (addr a.out)).set .rsp (e.cpu.regs.get .rsp - 112#64) }
          ⟨88, 24, bytesAt m a.left 32 ++ bytesAt m a.right 32⟩)).flatMap (fun a => (toLanternDA a).addresses)).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (fnProject e f tr).calls = ["crypto_sha256"] ∧
      (fnProject e f tr).effects = [] ∧
      (fnProject e f tr).steps = 20 + Crypto.X86_64.callSteps 64 := by
  rcases hfix with ⟨hentOff, _, hTextFit, shaBase, hCalleeName, hBaseSha, hShaText, hShaCan, hDispEq, hFetchEq, hLoadEq⟩
  have hLeftAlign : a.left % 8 = 0 := hent.1
  have hLeftFit : Fits a.left 32 := hent.2.1
  have hRightAlign : a.right % 8 = 0 := hent.2.2.1
  have hRightFit : Fits a.right 32 := hent.2.2.2.1
  have hOutAlign : a.out % 8 = 0 := hent.2.2.2.2.1
  have hOutFit : Fits a.out 32 := hent.2.2.2.2.2.1
  have hApartLO : Apart a.left 32 a.out 32 := hent.2.2.2.2.2.2.1
  have hApartRO : Apart a.right 32 a.out 32 := hent.2.2.2.2.2.2.2
  have hLeftFitSum : a.left + 32 ≤ 2 ^ 64 := hLeftFit
  have hRightFitSum : a.right + 32 ≤ 2 ^ 64 := hRightFit
  have hOutFitSum : a.out + 32 ≤ 2 ^ 64 := hOutFit
  have hLoadBoth := hadm.loaded
  rw [hLoadEq] at hLoadBoth
  rcases hLoadBoth with ⟨hLoadCaller, hLoadSha⟩
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hStackFits : 624 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hrspGe616 : 616 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0 : (e.cpu.regs.get .rsp).toNat % 16 = 8 := hadm.aligned
  have harg0 : e.cpu.regs.get .rdi = addr a.left := hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.right := hadm.argValues 1 (by simp [argsList])
  have harg2 : e.cpu.regs.get .rdx = addr a.out := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentOff] using hadm.pc
  let disp := shaBase - (e.base + 95#64)
  let s0 := e.cpu
  have hlive0 : s0.ms = none := hadm.live
  have hdf0 : s0.flags.df = false := hadm.direction
  have hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  let rspFrame := e.cpu.regs.get .rsp - 104#64
  have hrspFrame_nat : rspFrame.toNat = (e.cpu.regs.get .rsp).toNat - 104 :=
    addr_sub_eq (e.cpu.regs.get .rsp) 104 (by omega)
  have haddr_rspFrame : addr rspFrame.toNat = rspFrame := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have hframeStack : ∀ j < 112, stack e (addr (rspFrame.toNat + j)) := by
    intro j hj
    rw [stack_iff e hbound hStackFits]
    have hlt : rspFrame.toNat + j < 2 ^ 64 := by rw [hrspFrame_nat]; omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have hframeNotCode : ∀ j < 112, ¬((addr (rspFrame.toNat + j) - e.base).toNat < 100) := by
    intro j hj hcode
    have hs := hframeStack j hj
    have hc : Contract.code e (addr (rspFrame.toNat + j)) := by
      unfold Contract.code; omega
    exact (hadm.stackApart _ hs).1 hc
  have hframeNotSha : ∀ j < 112, ¬(Crypto.X86_64.imageRegion shaBase).Contains (addr (rspFrame.toNat + j)) := by
    intro j hj hsha
    have hs := hframeStack j hj
    have hsub : e.base.toNat ≤ (addr (rspFrame.toNat + j)).toNat ∧
        (addr (rspFrame.toNat + j)).toNat < e.base.toNat + e.textSize := by
      have h1 : shaBase.toNat ≤ (addr (rspFrame.toNat + j)).toNat := hsha.1
      have h2 : (addr (rspFrame.toNat + j)).toNat < shaBase.toNat + Crypto.X86_64.image.size := hsha.2
      omega
    have hc : Contract.code e (addr (rspFrame.toNat + j)) :=
      (code_iff e hTextFit _).2 hsub
    exact (hadm.stackApart _ hs).1 hc
  have hfetch_at : ∀ s (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes disp) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp off = some i →
      off + i.len ≤ 100 →
      e.fetch s = some i := by
    intro s off i hld hrip hi hfit
    rw [hFetchEq]
    exact caller_fetch_of_loaded disp e.base shaBase s off i hld hrip hi hfit
  have hpres_loads : ∀ (lo len : Nat) mem (v : Val),
      lo ≤ rspFrame.toNat + 96 → lo + len ≤ rspFrame.toNat + 96 →
      rspFrame.toNat ≤ lo →
      bytesLoaded (linkedBytes disp) e.base mem →
      Crypto.X86_64.ImageLoaded shaBase mem →
      bytesLoaded (linkedBytes disp) e.base (mem.writeSize .q (addr lo) v) ∧
      Crypto.X86_64.ImageLoaded shaBase (mem.writeSize .q (addr lo) v) := by
    intro lo len mem v _ hhi hlo hld hsha
    have hfit : Fits lo 8 := by unfold Fits; rw [hrspFrame_nat] at *; omega
    refine ⟨?_, ?_⟩
    · apply bytesLoaded_preserved _ _ _ _ hld
      intro p hp
      apply writeMem_q_unchanged _ _ _ hfit
      intro ⟨hw1, hw2⟩
      have hst : stack e p := by
        rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at *; omega
      have hc : Contract.code e p := by
        unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact (hadm.stackApart p hst).1 hc
    · apply imageLoaded_preserved _ _ _ hShaFit hsha
      intro p hp
      apply writeMem_q_unchanged _ _ _ hfit
      intro ⟨hw1, hw2⟩
      have hst : stack e p := by
        rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at *; omega
      have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact (hadm.stackApart p hst).1 hc
  have hstack_write_pres_input : ∀ (off : Nat) (mem : Mem) (v : Val),
      off ≤ 88 →
      (∀ a0, spec.readable m a a0 → (mem.writeSize .q (addr (rspFrame.toNat + off)) v).read a0 = mem.read a0) := by
    intro off mem v hoff a0 hrd
    have hfit : Fits (rspFrame.toNat + off) 8 := by unfold Fits; rw [hrspFrame_nat]; omega
    apply writeMem_q_unchanged _ _ _ hfit
    intro ⟨hw1, hw2⟩
    have hst : stack e a0 := by
      rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at hw1 hw2; omega
    exact (hadm.stackApart a0 hst).2.1 hrd
  have hstack_write_pres_ret : ∀ (off : Nat) (mem : Mem) (v : Val),
      off ≤ 88 →
      (mem.writeSize .q (addr (rspFrame.toNat + off)) v).readSize .q (e.cpu.regs.get .rsp) =
        mem.readSize .q (e.cpu.regs.get .rsp) := by
    intro off mem v hoff
    have hfit : Fits (rspFrame.toNat + off) 8 := by unfold Fits; rw [hrspFrame_nat]; omega
    unfold Mem.readSize Size.bytes
    apply Mem.readN_congr _ _ _ 8
    intro k hk
    apply writeMem_q_unchanged _ _ _ hfit
    intro ⟨hw1, hw2⟩
    have hk_nat : (e.cpu.regs.get .rsp + BitVec.ofNat 64 k).toNat = (e.cpu.regs.get .rsp).toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat + k < 2 ^ 64)]
    rw [hk_nat, hrspFrame_nat] at hw1 hw2
    omega
  have hfitOff : ∀ off, off ≤ 104 → Fits (rspFrame.toNat + off) 8 := by
    intro off hoff; unfold Fits; rw [hrspFrame_nat]; omega
  have haddrOff : ∀ off, off ≤ 104 → rspFrame + BitVec.ofNat 64 off = addr (rspFrame.toNat + off) := by
    intro off hoff
    calc rspFrame + BitVec.ofNat 64 off
        = addr rspFrame.toNat + BitVec.ofNat 64 off := by rw [haddr_rspFrame]
      _ = addr (rspFrame.toNat + off) := addr_add_nat rspFrame.toNat off (by rw [hrspFrame_nat]; omega)

  -- Step 0: i0 (sub $0x68, %rsp)
  have hf0 : e.fetch s0 = some i0 :=
    hfetch_at s0 0 i0 hLoadCaller (by rw [hrip0]; simp) rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrsp1, hrg1, hxmm1, hdf1, hmem1⟩ :=
    hs1 ▸ step_i0 s0 hlive0
  have hrsp1_eq : s1.regs.get .rsp = rspFrame := hrsp1
  have hload1 : bytesLoaded (linkedBytes disp) e.base s1.mem := by rw [hmem1]; exact hLoadCaller
  have hsha1 : Crypto.X86_64.ImageLoaded shaBase s1.mem := by rw [hmem1]; exact hLoadSha

  -- Step 1: i4 (mov %rdx, (%rsp))
  have hf1 : e.fetch s1 = some i4 :=
    hfetch_at s1 4 i4 hload1 (by rw [hrip1, hrip0]) rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have ⟨hlive2, hrip2, hrg2_all, hxmm2, hdf2, hmem2⟩ :=
    hs2 ▸ step_i4 s1 hlive1
  have hmem2' : s2.mem = s0.mem.writeSize .q (addr (rspFrame.toNat + 0)) (addr a.out) := by
    rw [hmem2, hmem1, hrsp1_eq, hrg1 .rdx (by decide), harg2, Nat.add_zero, haddr_rspFrame]
  have ⟨hload2, hsha2⟩ := hmem2' ▸ hpres_loads (rspFrame.toNat + 0) 8 s0.mem (addr a.out)
    (by omega) (by omega) (by omega) hLoadCaller hLoadSha

  -- Step 2: i8 (movq $88, 8(%rsp))
  have hf2 : e.fetch s2 = some i8 :=
    hfetch_at s2 8 i8 hload2 (by rw [hrip2, hrip1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 88#64), 9⟩ s2 := ⟨_, rfl⟩
  have ⟨hlive3, hrip3, hrg3_all, hxmm3, hdf3, hmem3⟩ :=
    hs3 ▸ (step_store_rsp_imm 8#64 88#64 9 s2 hlive2)
  have hrsp2 : s2.regs.get .rsp = rspFrame := by rw [hrg2_all, hrsp1_eq]
  have hmem3' : s3.mem = s2.mem.writeSize .q (addr (rspFrame.toNat + 8)) 88#64 := by
    rw [hmem3, hrsp2, haddrOff 8 (by omega)]
  have ⟨hload3, hsha3⟩ := hmem3' ▸ hpres_loads (rspFrame.toNat + 8) 8 s2.mem 88#64
    (by omega) (by omega) (by omega) hload2 hsha2

  -- Step 3: i17 (movq $24, 16(%rsp))
  have hf3 : e.fetch s3 = some i17 :=
    hfetch_at s3 17 i17 hload3 (by rw [hrip3, hrip2, hrip1, hrip0, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.imm 24#64), 9⟩ s3 := ⟨_, rfl⟩
  have ⟨hlive4, hrip4, hrg4_all, hxmm4, hdf4, hmem4⟩ :=
    hs4 ▸ (step_store_rsp_imm 16#64 24#64 9 s3 hlive3)
  have hrsp3 : s3.regs.get .rsp = rspFrame := by rw [hrg3_all, hrsp2]
  have hmem4' : s4.mem = s3.mem.writeSize .q (addr (rspFrame.toNat + 16)) 24#64 := by
    rw [hmem4, hrsp3, haddrOff 16 (by omega)]
  have ⟨hload4, hsha4⟩ := hmem4' ▸ hpres_loads (rspFrame.toNat + 16) 8 s3.mem 24#64
    (by omega) (by omega) (by omega) hload3 hsha3

  -- Step 4: i26 (movq $64, 24(%rsp))
  have hf4 : e.fetch s4 = some i26 :=
    hfetch_at s4 26 i26 hload4 (by rw [hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.imm 64#64), 9⟩ s4 := ⟨_, rfl⟩
  have ⟨hlive5, hrip5, hrg5_all, hxmm5, hdf5, hmem5⟩ :=
    hs5 ▸ (step_store_rsp_imm 24#64 64#64 9 s4 hlive4)
  have hrsp4 : s4.regs.get .rsp = rspFrame := by rw [hrg4_all, hrsp3]
  have hmem5' : s5.mem = s4.mem.writeSize .q (addr (rspFrame.toNat + 24)) 64#64 := by
    rw [hmem5, hrsp4, haddrOff 24 (by omega)]
  have ⟨hload5, hsha5⟩ := hmem5' ▸ hpres_loads (rspFrame.toNat + 24) 8 s4.mem 64#64
    (by omega) (by omega) (by omega) hload4 hsha4

  -- Step 5: i35 (leaq 32(%rsp), %rax)
  have hf5 : e.fetch s5 = some i35 :=
    hfetch_at s5 35 i35 hload5 (by rw [hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step ⟨.lea .q .rax { base := some .rsp, disp := 32#64 }, 5⟩ s5 := ⟨_, rfl⟩
  have ⟨hlive6, hrip6, hrax6, hrg6, hxmm6, hdf6, hmem6⟩ :=
    hs6 ▸ step_lea_rsp .rax 32#64 5 s5 hlive5
  have hrsp5 : s5.regs.get .rsp = rspFrame := by rw [hrg5_all, hrsp4]
  have hrax6' : s6.regs.get .rax = addr (rspFrame.toNat + 32) := by
    rw [hrax6, hrsp5, haddrOff 32 (by omega)]
  have hload6 : bytesLoaded (linkedBytes disp) e.base s6.mem := by rw [hmem6]; exact hload5
  have hsha6 : Crypto.X86_64.ImageLoaded shaBase s6.mem := by rw [hmem6]; exact hsha5

  -- Input memory still matches s0 on left and right at s6
  have hs5_rd : ∀ a0, spec.readable m a a0 → s5.mem.read a0 = m a0 := by
    intro a0 ha0
    rw [hmem5', hstack_write_pres_input 24 _ _ (by omega) a0 ha0,
        hmem4', hstack_write_pres_input 16 _ _ (by omega) a0 ha0,
        hmem3', hstack_write_pres_input 8 _ _ (by omega) a0 ha0,
        hmem2', hstack_write_pres_input 0 _ _ (by omega) a0 ha0,
        hadm.memory]
  have hs6_rd : ∀ a0, spec.readable m a a0 → s6.mem.read a0 = m a0 := by
    intro a0 ha0; rw [hmem6]; exact hs5_rd a0 ha0

  -- Step 6: i40 (movdqu (%rdi), %xmm0)
  have hrip6' : s6.rip = e.base + 40#64 := by
    rw [hrip6, hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf6 : e.fetch s6 = some i40 :=
    hfetch_at s6 40 i40 hload6 hrip6' rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i40 s6 := ⟨_, rfl⟩
  have hrdi6 : s6.regs.get .rdi = addr a.left := by
    rw [hrg6 .rdi (by decide), hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 .rdi (by decide), harg0]
  have hrsi6 : s6.regs.get .rsi = addr a.right := by
    rw [hrg6 .rsi (by decide), hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 .rsi (by decide), harg1]
  have hrsp6 : s6.regs.get .rsp = rspFrame := by rw [hrg6 .rsp (by decide), hrsp5]
  obtain ⟨lq0, hlq0⟩ : ∃ v, v = s6.mem.readSize .q (addr a.left) := ⟨_, rfl⟩
  obtain ⟨lq1, hlq1⟩ : ∃ v, v = s6.mem.readSize .q (addr (a.left + 8)) := ⟨_, rfl⟩
  obtain ⟨lv0, hlv0⟩ : ∃ v : BitVec 128, v = (lq1.setWidth 128 <<< 64) ||| lq0.setWidth 128 := ⟨_, rfl⟩
  have hs7 : s7 = { s6 with xmm := s6.xmm.set .x0 lv0, rip := e.base + 44#64 } := by
    rw [hs7_raw]
    dsimp only [i40]
    rw [step_vload_dqu .x0 { base := some .rdi } hlive6 rfl]
    have hEa : Ea.addr { base := some .rdi } s6 (s6.rip + 4#64) = addr a.left := by
      simp [Ea.addr, Ea.offset, hrdi6]
    have hadd8 : addr a.left + 8 = addr (a.left + 8) :=
      addr_add_nat a.left 8 (by unfold Fits at hLeftFit; omega)
    have h128 : s6.readMem128 (addr a.left) = lv0 := by
      unfold Cpu.readMem128 Cpu.readMem
      rw [hadd8, ← hlq0, ← hlq1, hlv0]
    have hRip : s6.rip + 4#64 = e.base + 44#64 := by rw [hrip6', BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive7 : s7.ms = none := by rw [hs7]; exact hlive6
  have hload7 : bytesLoaded (linkedBytes disp) e.base s7.mem := by rw [hs7]; exact hload6
  have hsha7 : Crypto.X86_64.ImageLoaded shaBase s7.mem := by rw [hs7]; exact hsha6

  -- Step 7: i44 (movdqu 16(%rdi), %xmm1)
  have hf7 : e.fetch s7 = some i44 :=
    hfetch_at s7 44 i44 hload7 (by rw [hs7]) rfl (by decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i44 s7 := ⟨_, rfl⟩
  obtain ⟨lq2, hlq2⟩ : ∃ v, v = s6.mem.readSize .q (addr (a.left + 16)) := ⟨_, rfl⟩
  obtain ⟨lq3, hlq3⟩ : ∃ v, v = s6.mem.readSize .q (addr (a.left + 24)) := ⟨_, rfl⟩
  obtain ⟨lv1, hlv1⟩ : ∃ v : BitVec 128, v = (lq3.setWidth 128 <<< 64) ||| lq2.setWidth 128 := ⟨_, rfl⟩
  have hs8 : s8 = { s7 with xmm := s7.xmm.set .x1 lv1, rip := e.base + 49#64 } := by
    rw [hs8_raw]
    dsimp only [i44]
    rw [step_vload_dqu .x1 { base := some .rdi, disp := 16#64 } hlive7 rfl]
    have hrdi7 : s7.regs.get .rdi = addr a.left := by rw [hs7]; exact hrdi6
    have hadd16 : addr a.left + 16#64 = addr (a.left + 16) :=
      addr_add_nat a.left 16 (by unfold Fits at hLeftFit; omega)
    have hEa : Ea.addr { base := some .rdi, disp := 16#64 } s7 (s7.rip + 5#64) = addr (a.left + 16) := by
      simp [Ea.addr, Ea.offset, hrdi7, hadd16]
    have hadd24 : addr (a.left + 16) + 8 = addr (a.left + 24) :=
      addr_add_nat (a.left + 16) 8 (by unfold Fits at hLeftFit; omega)
    have h128 : s7.readMem128 (addr (a.left + 16)) = lv1 := by
      have hm7 : s7.mem = s6.mem := by rw [hs7]
      unfold Cpu.readMem128 Cpu.readMem
      rw [hm7, hadd24, ← hlq2, ← hlq3, hlv1]
    have hRip : s7.rip + 5#64 = e.base + 49#64 := by rw [hs7, BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive8 : s8.ms = none := by rw [hs8]; exact hlive7
  have hload8 : bytesLoaded (linkedBytes disp) e.base s8.mem := by rw [hs8]; exact hload7
  have hsha8 : Crypto.X86_64.ImageLoaded shaBase s8.mem := by rw [hs8]; exact hsha7

  -- Step 8: i49 (movdqu %xmm0, (%rax))
  have hf8 : e.fetch s8 = some i49 :=
    hfetch_at s8 49 i49 hload8 (by rw [hs8]) rfl (by decide)
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i49 s8 := ⟨_, rfl⟩
  obtain ⟨memL1, hmemL1⟩ : ∃ m', m' = (s6.mem.writeSize .q (addr (rspFrame.toNat + 32)) lq0).writeSize .q (addr (rspFrame.toNat + 40)) lq1 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with mem := memL1, rip := e.base + 53#64 } := by
    rw [hs9_raw]
    dsimp only [i49]
    rw [step_vstore_dqu { base := some .rax } .x0 hlive8 rfl]
    have hrax8 : s8.regs.get .rax = addr (rspFrame.toNat + 32) := by rw [hs8, hs7]; exact hrax6'
    have hEa : Ea.addr { base := some .rax } s8 (s8.rip + 4#64) = addr (rspFrame.toNat + 32) := by
      simp [Ea.addr, Ea.offset, hrax8]
    have hadd40 : addr (rspFrame.toNat + 32) + 8 = addr (rspFrame.toNat + 40) :=
      addr_add_nat (rspFrame.toNat + 32) 8 (by rw [hrspFrame_nat]; omega)
    have hxmm8_0 : s8.getXmm .x0 = lv0 := by
      change (s8.xmm.get .x0) = lv0
      rw [hs8]; dsimp only
      rw [Xmms.get_set_ne _ .x1 .x0 lv1 (by decide), hs7]; dsimp only
      exact Xmms.get_set_same s6.xmm .x0 lv0
    have hm8 : s8.mem = s6.mem := by rw [hs8, hs7]
    have hRip : s8.rip + 4#64 = e.base + 53#64 := by rw [hs8, BitVec.add_assoc]; rfl
    rw [hEa, hxmm8_0, hRip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm8, hadd40, hlv0, xmm_lo64, xmm_hi64, ← hmemL1]
  have hlive9 : s9.ms = none := by rw [hs9]; exact hlive8
  have ⟨hload9, hsha9⟩ : bytesLoaded (linkedBytes disp) e.base s9.mem ∧ Crypto.X86_64.ImageLoaded shaBase s9.mem := by
    rw [hs9, hmemL1]
    have ⟨hlA, hsA⟩ := hpres_loads (rspFrame.toNat + 32) 8 s6.mem lq0 (by omega) (by omega) (by omega) hload6 hsha6
    exact hpres_loads (rspFrame.toNat + 40) 8 _ lq1 (by omega) (by omega) (by omega) hlA hsA

  -- Step 9: i53 (movdqu %xmm1, 16(%rax))
  have hf9 : e.fetch s9 = some i53 :=
    hfetch_at s9 53 i53 hload9 (by rw [hs9]) rfl (by decide)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i53 s9 := ⟨_, rfl⟩
  obtain ⟨memL2, hmemL2⟩ : ∃ m', m' = (memL1.writeSize .q (addr (rspFrame.toNat + 48)) lq2).writeSize .q (addr (rspFrame.toNat + 56)) lq3 := ⟨_, rfl⟩
  have hs10 : s10 = { s9 with mem := memL2, rip := e.base + 58#64 } := by
    rw [hs10_raw]
    dsimp only [i53]
    rw [step_vstore_dqu { base := some .rax, disp := 16#64 } .x1 hlive9 rfl]
    have hrax9 : s9.regs.get .rax = addr (rspFrame.toNat + 32) := by rw [hs9, hs8, hs7]; exact hrax6'
    have hadd48 : addr (rspFrame.toNat + 32) + 16#64 = addr (rspFrame.toNat + 48) :=
      addr_add_nat (rspFrame.toNat + 32) 16 (by rw [hrspFrame_nat]; omega)
    have hEa : Ea.addr { base := some .rax, disp := 16#64 } s9 (s9.rip + 5#64) = addr (rspFrame.toNat + 48) := by
      simp [Ea.addr, Ea.offset, hrax9, hadd48]
    have hadd56 : addr (rspFrame.toNat + 48) + 8 = addr (rspFrame.toNat + 56) :=
      addr_add_nat (rspFrame.toNat + 48) 8 (by rw [hrspFrame_nat]; omega)
    have hxmm9_1 : s9.getXmm .x1 = lv1 := by
      change s9.xmm.get .x1 = lv1
      rw [hs9, hs8]; dsimp only
      exact Xmms.get_set_same _ .x1 lv1
    have hm9 : s9.mem = memL1 := by rw [hs9]
    have hRip : s9.rip + 5#64 = e.base + 58#64 := by rw [hs9, BitVec.add_assoc]; rfl
    rw [hEa, hxmm9_1, hRip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm9, hadd56, hlv1, xmm_lo64, xmm_hi64, ← hmemL2]
  have hlive10 : s10.ms = none := by rw [hs10]; exact hlive9
  have ⟨hload10, hsha10⟩ : bytesLoaded (linkedBytes disp) e.base s10.mem ∧ Crypto.X86_64.ImageLoaded shaBase s10.mem := by
    rw [hs10, hmemL2]
    have ⟨hlA, hsA⟩ := hpres_loads (rspFrame.toNat + 48) 8 memL1 lq2 (by omega) (by omega) (by omega)
      (by rw [← show s9.mem = memL1 from by rw [hs9]]; exact hload9)
      (by rw [← show s9.mem = memL1 from by rw [hs9]]; exact hsha9)
    exact hpres_loads (rspFrame.toNat + 56) 8 _ lq3 (by omega) (by omega) (by omega) hlA hsA

  -- Step 10: i58 (leaq 64(%rsp), %rax)
  have hf10 : e.fetch s10 = some i58 :=
    hfetch_at s10 58 i58 hload10 (by rw [hs10]) rfl (by decide)
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = X86.step ⟨.lea .q .rax { base := some .rsp, disp := 64#64 }, 5⟩ s10 := ⟨_, rfl⟩
  have ⟨hlive11, hrip11, hrax11, hrg11, hxmm11, hdf11, hmem11⟩ :=
    hs11 ▸ step_lea_rsp .rax 64#64 5 s10 hlive10
  have hrsp10 : s10.regs.get .rsp = rspFrame := by rw [hs10, hs9, hs8, hs7]; exact hrsp6
  have hrax11' : s11.regs.get .rax = addr (rspFrame.toNat + 64) := by
    rw [hrax11, hrsp10, haddrOff 64 (by omega)]
  have hrip11' : s11.rip = e.base + 63#64 := by
    rw [hrip11, hs10, BitVec.add_assoc]; rfl
  have hload11 : bytesLoaded (linkedBytes disp) e.base s11.mem := by rw [hmem11]; exact hload10
  have hsha11 : Crypto.X86_64.ImageLoaded shaBase s11.mem := by rw [hmem11]; exact hsha10

  -- Input memory on right still matches m at s11
  have hs11_rd : ∀ a0, spec.readable m a a0 → s11.mem.read a0 = m a0 := by
    intro a0 ha0
    rw [hmem11, show s10.mem = memL2 from by rw [hs10]]
    rw [hmemL2, hmemL1]
    rw [hstack_write_pres_input 56 _ _ (by omega) a0 ha0,
        hstack_write_pres_input 48 _ _ (by omega) a0 ha0,
        hstack_write_pres_input 40 _ _ (by omega) a0 ha0,
        hstack_write_pres_input 32 _ _ (by omega) a0 ha0]
    exact hs6_rd a0 ha0

  -- Step 11: i63 (movdqu (%rsi), %xmm0)
  have hf11 : e.fetch s11 = some i63 :=
    hfetch_at s11 63 i63 hload11 hrip11' rfl (by decide)
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i63 s11 := ⟨_, rfl⟩
  have hrsi11 : s11.regs.get .rsi = addr a.right := by
    rw [hrg11 .rsi (by decide), hs10, hs9, hs8, hs7]; exact hrsi6
  have hrsp11 : s11.regs.get .rsp = rspFrame := by rw [hrg11 .rsp (by decide), hrsp10]
  obtain ⟨rq0, hrq0⟩ : ∃ v, v = s11.mem.readSize .q (addr a.right) := ⟨_, rfl⟩
  obtain ⟨rq1, hrq1⟩ : ∃ v, v = s11.mem.readSize .q (addr (a.right + 8)) := ⟨_, rfl⟩
  obtain ⟨rv0, hrv0⟩ : ∃ v : BitVec 128, v = (rq1.setWidth 128 <<< 64) ||| rq0.setWidth 128 := ⟨_, rfl⟩
  have hs12 : s12 = { s11 with xmm := s11.xmm.set .x0 rv0, rip := e.base + 67#64 } := by
    rw [hs12_raw]
    dsimp only [i63]
    rw [step_vload_dqu .x0 { base := some .rsi } hlive11 rfl]
    have hEa : Ea.addr { base := some .rsi } s11 (s11.rip + 4#64) = addr a.right := by
      simp [Ea.addr, Ea.offset, hrsi11]
    have hadd8 : addr a.right + 8 = addr (a.right + 8) :=
      addr_add_nat a.right 8 (by unfold Fits at hRightFit; omega)
    have h128 : s11.readMem128 (addr a.right) = rv0 := by
      unfold Cpu.readMem128 Cpu.readMem
      rw [hadd8, ← hrq0, ← hrq1, hrv0]
    have hRip : s11.rip + 4#64 = e.base + 67#64 := by rw [hrip11', BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive12 : s12.ms = none := by rw [hs12]; exact hlive11
  have hload12 : bytesLoaded (linkedBytes disp) e.base s12.mem := by rw [hs12]; exact hload11
  have hsha12 : Crypto.X86_64.ImageLoaded shaBase s12.mem := by rw [hs12]; exact hsha11

  -- Step 12: i67 (movdqu 16(%rsi), %xmm1)
  have hf12 : e.fetch s12 = some i67 :=
    hfetch_at s12 67 i67 hload12 (by rw [hs12]) rfl (by decide)
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i67 s12 := ⟨_, rfl⟩
  obtain ⟨rq2, hrq2⟩ : ∃ v, v = s11.mem.readSize .q (addr (a.right + 16)) := ⟨_, rfl⟩
  obtain ⟨rq3, hrq3⟩ : ∃ v, v = s11.mem.readSize .q (addr (a.right + 24)) := ⟨_, rfl⟩
  obtain ⟨rv1, hrv1⟩ : ∃ v : BitVec 128, v = (rq3.setWidth 128 <<< 64) ||| rq2.setWidth 128 := ⟨_, rfl⟩
  have hs13 : s13 = { s12 with xmm := s12.xmm.set .x1 rv1, rip := e.base + 72#64 } := by
    rw [hs13_raw]
    dsimp only [i67]
    rw [step_vload_dqu .x1 { base := some .rsi, disp := 16#64 } hlive12 rfl]
    have hrsi12 : s12.regs.get .rsi = addr a.right := by rw [hs12]; exact hrsi11
    have hadd16 : addr a.right + 16#64 = addr (a.right + 16) :=
      addr_add_nat a.right 16 (by unfold Fits at hRightFit; omega)
    have hEa : Ea.addr { base := some .rsi, disp := 16#64 } s12 (s12.rip + 5#64) = addr (a.right + 16) := by
      simp [Ea.addr, Ea.offset, hrsi12, hadd16]
    have hadd24 : addr (a.right + 16) + 8 = addr (a.right + 24) :=
      addr_add_nat (a.right + 16) 8 (by unfold Fits at hRightFit; omega)
    have h128 : s12.readMem128 (addr (a.right + 16)) = rv1 := by
      have hm12 : s12.mem = s11.mem := by rw [hs12]
      unfold Cpu.readMem128 Cpu.readMem
      rw [hm12, hadd24, ← hrq2, ← hrq3, hrv1]
    have hRip : s12.rip + 5#64 = e.base + 72#64 := by rw [hs12, BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive13 : s13.ms = none := by rw [hs13]; exact hlive12
  have hload13 : bytesLoaded (linkedBytes disp) e.base s13.mem := by rw [hs13]; exact hload12
  have hsha13 : Crypto.X86_64.ImageLoaded shaBase s13.mem := by rw [hs13]; exact hsha12

  -- Step 13: i72 (movdqu %xmm0, (%rax))
  have hf13 : e.fetch s13 = some i72 :=
    hfetch_at s13 72 i72 hload13 (by rw [hs13]) rfl (by decide)
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i72 s13 := ⟨_, rfl⟩
  obtain ⟨memR1, hmemR1⟩ : ∃ m', m' = (s11.mem.writeSize .q (addr (rspFrame.toNat + 64)) rq0).writeSize .q (addr (rspFrame.toNat + 72)) rq1 := ⟨_, rfl⟩
  have hs14 : s14 = { s13 with mem := memR1, rip := e.base + 76#64 } := by
    rw [hs14_raw]
    dsimp only [i72]
    rw [step_vstore_dqu { base := some .rax } .x0 hlive13 rfl]
    have hrax13 : s13.regs.get .rax = addr (rspFrame.toNat + 64) := by rw [hs13, hs12]; exact hrax11'
    have hEa : Ea.addr { base := some .rax } s13 (s13.rip + 4#64) = addr (rspFrame.toNat + 64) := by
      simp [Ea.addr, Ea.offset, hrax13]
    have hadd72 : addr (rspFrame.toNat + 64) + 8 = addr (rspFrame.toNat + 72) :=
      addr_add_nat (rspFrame.toNat + 64) 8 (by rw [hrspFrame_nat]; omega)
    have hxmm13_0 : s13.getXmm .x0 = rv0 := by
      change s13.xmm.get .x0 = rv0
      rw [hs13]; dsimp only
      rw [Xmms.get_set_ne _ .x1 .x0 rv1 (by decide), hs12]; dsimp only
      exact Xmms.get_set_same s11.xmm .x0 rv0
    have hm13 : s13.mem = s11.mem := by rw [hs13, hs12]
    have hRip : s13.rip + 4#64 = e.base + 76#64 := by rw [hs13, BitVec.add_assoc]; rfl
    rw [hEa, hxmm13_0, hRip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm13, hadd72, hrv0, xmm_lo64, xmm_hi64, ← hmemR1]
  have hlive14 : s14.ms = none := by rw [hs14]; exact hlive13
  have ⟨hload14, hsha14⟩ : bytesLoaded (linkedBytes disp) e.base s14.mem ∧ Crypto.X86_64.ImageLoaded shaBase s14.mem := by
    rw [hs14, hmemR1]
    have ⟨hlA, hsA⟩ := hpres_loads (rspFrame.toNat + 64) 8 s11.mem rq0 (by omega) (by omega) (by omega) hload11 hsha11
    exact hpres_loads (rspFrame.toNat + 72) 8 _ rq1 (by omega) (by omega) (by omega) hlA hsA

  -- Step 14: i76 (movdqu %xmm1, 16(%rax))
  have hf14 : e.fetch s14 = some i76 :=
    hfetch_at s14 76 i76 hload14 (by rw [hs14]) rfl (by decide)
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step i76 s14 := ⟨_, rfl⟩
  obtain ⟨memR2, hmemR2⟩ : ∃ m', m' = (memR1.writeSize .q (addr (rspFrame.toNat + 80)) rq2).writeSize .q (addr (rspFrame.toNat + 88)) rq3 := ⟨_, rfl⟩
  have hs15 : s15 = { s14 with mem := memR2, rip := e.base + 81#64 } := by
    rw [hs15_raw]
    dsimp only [i76]
    rw [step_vstore_dqu { base := some .rax, disp := 16#64 } .x1 hlive14 rfl]
    have hrax14 : s14.regs.get .rax = addr (rspFrame.toNat + 64) := by rw [hs14, hs13, hs12]; exact hrax11'
    have hadd80 : addr (rspFrame.toNat + 64) + 16#64 = addr (rspFrame.toNat + 80) :=
      addr_add_nat (rspFrame.toNat + 64) 16 (by rw [hrspFrame_nat]; omega)
    have hEa : Ea.addr { base := some .rax, disp := 16#64 } s14 (s14.rip + 5#64) = addr (rspFrame.toNat + 80) := by
      simp [Ea.addr, Ea.offset, hrax14, hadd80]
    have hadd88 : addr (rspFrame.toNat + 80) + 8 = addr (rspFrame.toNat + 88) :=
      addr_add_nat (rspFrame.toNat + 80) 8 (by rw [hrspFrame_nat]; omega)
    have hxmm14_1 : s14.getXmm .x1 = rv1 := by
      change s14.xmm.get .x1 = rv1
      rw [hs14, hs13]; dsimp only
      exact Xmms.get_set_same _ .x1 rv1
    have hm14 : s14.mem = memR1 := by rw [hs14]
    have hRip : s14.rip + 5#64 = e.base + 81#64 := by rw [hs14, BitVec.add_assoc]; rfl
    rw [hEa, hxmm14_1, hRip]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm14, hadd88, hrv1, xmm_lo64, xmm_hi64, ← hmemR2]
  have hlive15 : s15.ms = none := by rw [hs15]; exact hlive14
  have ⟨hload15, hsha15⟩ : bytesLoaded (linkedBytes disp) e.base s15.mem ∧ Crypto.X86_64.ImageLoaded shaBase s15.mem := by
    rw [hs15, hmemR2]
    have ⟨hlA, hsA⟩ := hpres_loads (rspFrame.toNat + 80) 8 memR1 rq2 (by omega) (by omega) (by omega)
      (by rw [← show s14.mem = memR1 from by rw [hs14]]; exact hload14)
      (by rw [← show s14.mem = memR1 from by rw [hs14]]; exact hsha14)
    exact hpres_loads (rspFrame.toNat + 88) 8 _ rq3 (by omega) (by omega) (by omega) hlA hsA

  -- Step 15: i81 (leaq 8(%rsp), %rdi)
  have hf15 : e.fetch s15 = some i81 :=
    hfetch_at s15 81 i81 hload15 (by rw [hs15]) rfl (by decide)
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = X86.step ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩ s15 := ⟨_, rfl⟩
  have ⟨hlive16, hrip16, hrdi16, hrg16, hxmm16, hdf16, hmem16⟩ :=
    hs16 ▸ step_lea_rsp .rdi 8#64 5 s15 hlive15
  have hrsp15 : s15.regs.get .rsp = rspFrame := by rw [hs15, hs14, hs13, hs12]; exact hrsp11
  have hrdi16' : s16.regs.get .rdi = addr (rspFrame.toNat + 8) := by
    rw [hrdi16, hrsp15, haddrOff 8 (by omega)]
  have hrip16' : s16.rip = e.base + 86#64 := by rw [hrip16, hs15, BitVec.add_assoc]; rfl
  have hload16 : bytesLoaded (linkedBytes disp) e.base s16.mem := by rw [hmem16]; exact hload15
  have hsha16 : Crypto.X86_64.ImageLoaded shaBase s16.mem := by rw [hmem16]; exact hsha15

  -- Step 16: i86 (movq (%rsp), %rsi)
  have hf16 : e.fetch s16 = some i86 :=
    hfetch_at s16 86 i86 hload16 hrip16' rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = X86.step i86 s16 := ⟨_, rfl⟩
  have ⟨hlive17, hrip17, hrsi17, hrg17, hdf17, hmem17⟩ :=
    hs17 ▸ step_i86 s16 hlive16
  have hrsp16 : s16.regs.get .rsp = rspFrame := by rw [hrg16 .rsp (by decide), hrsp15]
  have hrip17' : s17.rip = e.base + 90#64 := by rw [hrip17, hrip16', BitVec.add_assoc]; rfl
  have hload17 : bytesLoaded (linkedBytes disp) e.base s17.mem := by rw [hmem17]; exact hload16
  have hsha17 : Crypto.X86_64.ImageLoaded shaBase s17.mem := by rw [hmem17]; exact hsha16
  have hrsi17' : s17.regs.get .rsi = addr a.out := by
    have hs16_out : s16.mem.readSize .q rspFrame = addr a.out := by
      have hm16 : s16.mem = memR2 := by rw [hmem16, hs15]
      rw [hm16]
      have hcongr_out : memR2.readSize .q rspFrame = s2.mem.readSize .q rspFrame := by
        unfold Mem.readSize Size.bytes
        apply Mem.readN_congr _ _ _ 8
        intro k hk
        have hknat : (rspFrame + BitVec.ofNat 64 k).toNat = rspFrame.toNat + k := by
          have h1 : rspFrame + BitVec.ofNat 64 k = addr (rspFrame.toNat + k) := haddrOff k (by omega)
          rw [h1, addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + k < 2 ^ 64)]
        have hnot : ∀ off, 8 ≤ off → off ≤ 88 → ¬Within (rspFrame.toNat + off) 8 (rspFrame + BitVec.ofNat 64 k) := by
          intro off h1 h2 ⟨ha, hb⟩; rw [hknat] at ha hb; omega
        rw [hmemR2, hmemR1]
        rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot 88 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot 80 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot 72 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot 64 (by omega) (by omega)),
            hmem11, show s10.mem = memL2 from by rw [hs10]]
        rw [hmemL2, hmemL1]
        rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot 56 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot 48 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot 40 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot 32 (by omega) (by omega)),
            hmem6, hmem5',
            writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hnot 24 (by omega) (by omega)),
            hmem4',
            writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hnot 16 (by omega) (by omega)),
            hmem3',
            writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (by omega) (by omega))]
      rw [hcongr_out, hmem2', Nat.add_zero, haddr_rspFrame]
      exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [hrspFrame_nat]; omega)
    rw [hrsi17, hrsp16, hs16_out]

  -- Step 17: i90 (call crypto_sha256)
  have hcallTarget : s17.rip + 5#64 + disp = shaBase := by
    rw [hrip17']; dsimp [disp]; bv_omega
  have hcallCanon : canonical (s17.rip + 5#64 + disp) = true := by
    rw [hcallTarget]
    apply hShaCan shaBase
    refine ⟨le_refl _, ?_⟩
    change shaBase.toNat < shaBase.toNat + Crypto.X86_64.image.size
    rw [shaImage_size]; omega
  have hf17 : e.fetch s17 = some (i90 disp) :=
    hfetch_at s17 90 (i90 disp) hload17 hrip17' rfl (by simp [i90])
  obtain ⟨sSha, hsSha_raw⟩ : ∃ sSha, sSha = X86.step (i90 disp) s17 := ⟨_, rfl⟩
  have ⟨hliveSha, hripSha, hrspSha, hrgSha, hflSha, hmemSha⟩ :=
    hsSha_raw ▸ step_i90 disp s17 hlive17 hcallCanon
  have hripSha' : sSha.rip = shaBase := by rw [hripSha, hcallTarget]
  have hrsp17 : s17.regs.get .rsp = rspFrame := by rw [hrg17 .rsp (by decide), hrsp16]
  have hrspSha' : sSha.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := by
    rw [hrspSha, hrsp17]; dsimp only [rspFrame]; exact bv_sub_104_8 _
  have hrspSha_nat : sSha.regs.get .rsp = addr (rspFrame.toNat - 8) ∧
      (sSha.regs.get .rsp).toNat = rspFrame.toNat - 8 := by
    have hsub : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega), addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 < 2 ^ 64)]
    have h1 : sSha.regs.get .rsp = rspFrame - 8#64 := by rw [hrspSha, hrsp17]
    exact ⟨h1.trans hsub, by rw [h1, addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega)]⟩
  have hmemSha' : sSha.mem = s16.mem.writeSize .q (addr (rspFrame.toNat - 8)) (e.base + 95#64) := by
    rw [hmemSha, hmem17, hrsp17, hrip17', BitVec.add_assoc]
    have hsub : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega), addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 < 2 ^ 64)]
    rw [hsub]; rfl
  have hretSlotSha : sSha.mem.readSize .q (sSha.regs.get .rsp) = e.base + 95#64 := by
    have hfitRet : Fits (addr (rspFrame.toNat - 8)).toNat 8 := by
      unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega), hrspFrame_nat]; omega
    rw [hmemSha', hrspSha_nat.1, readSize_q_writeSize_q _ _ _ hfitRet]

  -- Establish CallerEntry for crypto_sha256 at sSha
  let bufAddr := rspFrame.toNat + 8
  have hShaRdi : sSha.regs.get .rdi = addr bufAddr := by
    rw [hrgSha .rdi (by decide), hrg17 .rdi (by decide), hrdi16']
  have hShaRsi : sSha.regs.get .rsi = addr a.out := by
    rw [hrgSha .rsi (by decide), hrsi17']
  have hloadSha_pre : bytesLoaded (linkedBytes disp) e.base sSha.mem := by
    rw [hmemSha']
    apply bytesLoaded_preserved _ _ _ _ hload16
    intro p hp
    apply writeMem_q_unchanged _ _ _ (by unfold Fits; rw [hrspFrame_nat]; omega)
    intro ⟨hw1, hw2⟩
    have hst : stack e p := by
      rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at hw1 hw2; omega
    have hc : Contract.code e p := by
      unfold Contract.code; rw [linkedBytes_size] at hp; omega
    exact (hadm.stackApart p hst).1 hc
  have hshaSha_pre : Crypto.X86_64.ImageLoaded shaBase sSha.mem := by
    rw [hmemSha']
    apply imageLoaded_preserved _ _ _ hShaFit hsha16
    intro p hp
    apply writeMem_q_unchanged _ _ _ (by unfold Fits; rw [hrspFrame_nat]; omega)
    intro ⟨hw1, hw2⟩
    have hst : stack e p := by
      rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at hw1 hw2; omega
    have h1 : shaBase.toNat ≤ p.toNat := hp.1
    have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
    have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    exact (hadm.stackApart p hst).1 hc

  -- Verify ByteList at bufAddr in sSha.mem
  have hSha_pres_buf : ∀ p, ¬Within (rspFrame.toNat - 8) 8 p → sSha.mem.read p = s16.mem.read p := by
    intro p hnw; rw [hmemSha']
    exact writeMem_q_unchanged _ _ _ (by unfold Fits; rw [hrspFrame_nat]; omega) p hnw
  have hbuf_hdr :
      listOffset sSha.mem.read bufAddr = 24 ∧
      listCount sSha.mem.read bufAddr = 64 ∧
      u64At sSha.mem.read bufAddr = 88 := by
    have hcongr : ∀ off, off ≤ 16 →
        u64At sSha.mem.read (rspFrame.toNat + 8 + off) = u64At s5.mem.read (rspFrame.toNat + 8 + off) := by
      intro off hoff
      unfold u64At
      suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
          readLE sSha.mem.read (rspFrame.toNat + 8 + off + off0) w =
          readLE s5.mem.read (rspFrame.toNat + 8 + off + off0) w from h 8 (Nat.le_refl 8) 0 (by omega)
      intro w hw off0 hoff0
      induction w generalizing off0 with
      | zero => rfl
      | succ w ih =>
        unfold readLE
        have hbyte : byteAt sSha.mem.read (rspFrame.toNat + 8 + off + off0) =
            byteAt s5.mem.read (rspFrame.toNat + 8 + off + off0) := by
          apply congrArg (fun x => (⟨x⟩ : UInt8))
          have hlt : rspFrame.toNat + 8 + off + off0 < 2 ^ 64 := by rw [hrspFrame_nat]; omega
          have hnot : ∀ lo, (lo ≤ rspFrame.toNat - 8 ∨ rspFrame.toNat + 32 ≤ lo) →
              ¬Within lo 8 (addr (rspFrame.toNat + 8 + off + off0)) := by
            intro lo hlo ⟨ha, hb⟩
            simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
          have hs15m : s15.mem = memR2 := by rw [hs15]
          rw [hSha_pres_buf _ (hnot _ (Or.inl (le_refl _))), hmem16, hs15m]
          rw [hmemR2, hmemR1]
          rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot _ (Or.inr (by omega))),
              hmem11, show s10.mem = memL2 from by rw [hs10]]
          rw [hmemL2, hmemL1]
          rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot _ (Or.inr (by omega))),
              writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot _ (Or.inr (by omega))),
              hmem6]
        have ih' := ih (by omega) (off0 + 1) (by omega)
        simp only [Nat.add_assoc] at ih' hbyte ⊢
        rw [hbyte, ih']
    have hsz88 : u64At s5.mem.read (rspFrame.toNat + 8) = 88 := by
      have hcongr2 : u64At s5.mem.read (rspFrame.toNat + 8) = u64At s3.mem.read (rspFrame.toNat + 8) := by
        unfold u64At
        suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
            readLE s5.mem.read (rspFrame.toNat + 8 + off0) w =
            readLE s3.mem.read (rspFrame.toNat + 8 + off0) w from h 8 (Nat.le_refl 8) 0 (by omega)
        intro w hw off0 hoff0
        induction w generalizing off0 with
        | zero => rfl
        | succ w ih =>
          unfold readLE
          have hbyte : byteAt s5.mem.read (rspFrame.toNat + 8 + off0) =
              byteAt s3.mem.read (rspFrame.toNat + 8 + off0) := by
            apply congrArg (fun x => (⟨x⟩ : UInt8))
            have hlt : rspFrame.toNat + 8 + off0 < 2 ^ 64 := by rw [hrspFrame_nat]; omega
            have hnot : ∀ lo, rspFrame.toNat + 16 ≤ lo → ¬Within lo 8 (addr (rspFrame.toNat + 8 + off0)) := by
              intro lo hlo ⟨ha, hb⟩
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
            rw [hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hnot _ (by omega)),
                hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hnot _ (by omega))]
          have ih' := ih (by omega) (off0 + 1) (by omega)
          simp only [Nat.add_assoc] at ih' hbyte ⊢
          rw [hbyte, ih']
      rw [hcongr2, hmem3']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s2.mem (rspFrame.toNat + 8) 88#64 (hfitOff 8 (by omega))
    have hoff24 : u64At s5.mem.read (rspFrame.toNat + 16) = 24 := by
      have hcongr2 : u64At s5.mem.read (rspFrame.toNat + 16) = u64At s4.mem.read (rspFrame.toNat + 16) := by
        unfold u64At
        suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
            readLE s5.mem.read (rspFrame.toNat + 16 + off0) w =
            readLE s4.mem.read (rspFrame.toNat + 16 + off0) w from h 8 (Nat.le_refl 8) 0 (by omega)
        intro w hw off0 hoff0
        induction w generalizing off0 with
        | zero => rfl
        | succ w ih =>
          unfold readLE
          have hbyte : byteAt s5.mem.read (rspFrame.toNat + 16 + off0) =
              byteAt s4.mem.read (rspFrame.toNat + 16 + off0) := by
            apply congrArg (fun x => (⟨x⟩ : UInt8))
            have hlt : rspFrame.toNat + 16 + off0 < 2 ^ 64 := by rw [hrspFrame_nat]; omega
            have hnot : ¬Within (rspFrame.toNat + 24) 8 (addr (rspFrame.toNat + 16 + off0)) := by
              intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
            rw [hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ hnot]
          have ih' := ih (by omega) (off0 + 1) (by omega)
          simp only [Nat.add_assoc] at ih' hbyte ⊢
          rw [hbyte, ih']
      rw [hcongr2, hmem4']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s3.mem (rspFrame.toNat + 16) 24#64 (hfitOff 16 (by omega))
    have hcnt64 : u64At s5.mem.read (rspFrame.toNat + 24) = 64 := by
      rw [hmem5']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s4.mem (rspFrame.toNat + 24) 64#64 (hfitOff 24 (by omega))
    refine ⟨?_, ?_, ?_⟩
    · unfold listOffset; simpa using (hcongr 8 (by omega)).trans hoff24
    · unfold listCount; simpa using (hcongr 16 (by omega)).trans hcnt64
    · simpa using (hcongr 0 (by omega)).trans hsz88

  have hbuf_left : ∀ i, i < 32 → sSha.mem.read (addr (bufAddr + 24 + i)) = m (addr (a.left + i)) := by
    intro i hi
    have hlt : rspFrame.toNat + 32 + i < 2 ^ 64 := by rw [hrspFrame_nat]; omega
    have hnot : ∀ lo, (lo ≤ rspFrame.toNat - 8 ∨ rspFrame.toNat + 64 ≤ lo) →
        ¬Within lo 8 (addr (rspFrame.toNat + 32 + i)) := by
      intro lo hlo ⟨ha, hb⟩
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
    have hstep1 : sSha.mem.read (addr (bufAddr + 24 + i)) = memL2.read (addr (rspFrame.toNat + 32 + i)) := by
      have hbi : bufAddr + 24 + i = rspFrame.toNat + 32 + i := rfl
      rw [hbi]
      have hs15m : s15.mem = memR2 := by rw [hs15]
      rw [hSha_pres_buf _ (hnot _ (Or.inl (le_refl _))), hmem16, hs15m]
      rw [hmemR2, hmemR1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot _ (Or.inr (by omega))),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot _ (Or.inr (by omega))),
          writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot _ (Or.inr (by omega))),
          writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot _ (Or.inr (by omega))),
          hmem11, show s10.mem = memL2 from by rw [hs10]]
    rw [hstep1]

    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with hq | hq | hq | hq
    · have hnot1 : ∀ off, 40 ≤ off → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 32 + i)) := by
        intro off hoff ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
      rw [hmemL2, hmemL1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot1 56 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot1 48 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot1 40 (by omega)),
          writeMem_q_inside _ _ _ (hfitOff 32 (by omega)) i hq]
      rw [hlq0]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem a.left (by unfold Fits at hLeftFit; unfold Fits; omega) i hq]
      apply hs6_rd; change Within a.left 32 (addr (a.left + i)) ∨ Within a.right 32 (addr (a.left + i))
      rw [← addr_add_nat a.left i (by unfold Fits at hLeftFit; omega)]
      exact Or.inl (within_of_add hLeftFit hi)
    · have hnot1 : ∀ off, off = 48 ∨ off = 56 → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 32 + i)) := by
        intro off hoff ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; rcases hoff with rfl | rfl <;> omega
      rw [hmemL2, hmemL1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot1 56 (Or.inr rfl)),
          writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot1 48 (Or.inl rfl)),
          show rspFrame.toNat + 32 + i = rspFrame.toNat + 40 + (i - 8) by omega,
          writeMem_q_inside _ _ _ (hfitOff 40 (by omega)) (i - 8) (by omega)]
      rw [hlq1]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (a.left + 8) (by unfold Fits at hLeftFit; unfold Fits; omega) (i - 8) (by omega),
          show a.left + 8 + (i - 8) = a.left + i by omega]
      apply hs6_rd; change Within a.left 32 (addr (a.left + i)) ∨ Within a.right 32 (addr (a.left + i))
      rw [← addr_add_nat a.left i (by unfold Fits at hLeftFit; omega)]
      exact Or.inl (within_of_add hLeftFit hi)
    · have hnot1 : ¬Within (rspFrame.toNat + 56) 8 (addr (rspFrame.toNat + 32 + i)) := by
        intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
      rw [hmemL2]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ hnot1,
          show rspFrame.toNat + 32 + i = rspFrame.toNat + 48 + (i - 16) by omega,
          writeMem_q_inside _ _ _ (hfitOff 48 (by omega)) (i - 16) (by omega)]
      rw [hlq2]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (a.left + 16) (by unfold Fits at hLeftFit; unfold Fits; omega) (i - 16) (by omega),
          show a.left + 16 + (i - 16) = a.left + i by omega]
      apply hs6_rd; change Within a.left 32 (addr (a.left + i)) ∨ Within a.right 32 (addr (a.left + i))
      rw [← addr_add_nat a.left i (by unfold Fits at hLeftFit; omega)]
      exact Or.inl (within_of_add hLeftFit hi)
    · rw [hmemL2]
      rw [show rspFrame.toNat + 32 + i = rspFrame.toNat + 56 + (i - 24) by omega,
          writeMem_q_inside _ _ _ (hfitOff 56 (by omega)) (i - 24) (by omega)]
      rw [hlq3]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (a.left + 24) (by unfold Fits at hLeftFit; unfold Fits; omega) (i - 24) (by omega),
          show a.left + 24 + (i - 24) = a.left + i by omega]
      apply hs6_rd; change Within a.left 32 (addr (a.left + i)) ∨ Within a.right 32 (addr (a.left + i))
      rw [← addr_add_nat a.left i (by unfold Fits at hLeftFit; omega)]
      exact Or.inl (within_of_add hLeftFit hi)

  have hbuf_right : ∀ i, i < 32 → sSha.mem.read (addr (bufAddr + 24 + 32 + i)) = m (addr (a.right + i)) := by
    intro i hi
    have hlt : rspFrame.toNat + 64 + i < 2 ^ 64 := by rw [hrspFrame_nat]; omega
    have hnot : ¬Within (rspFrame.toNat - 8) 8 (addr (rspFrame.toNat + 64 + i)) := by
      intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
    have hstep1 : sSha.mem.read (addr (bufAddr + 24 + 32 + i)) = memR2.read (addr (rspFrame.toNat + 64 + i)) := by
      have hbi : bufAddr + 24 + 32 + i = rspFrame.toNat + 64 + i := rfl
      rw [hbi]
      have hs15m : s15.mem = memR2 := by rw [hs15]
      rw [hSha_pres_buf _ hnot, hmem16, hs15m]
    rw [hstep1]
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with hq | hq | hq | hq
    · have hnot1 : ∀ off, 72 ≤ off → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 64 + i)) := by
        intro off hoff ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
      rw [hmemR2, hmemR1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot1 88 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot1 80 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot1 72 (by omega)),
          writeMem_q_inside _ _ _ (hfitOff 64 (by omega)) i hq]
      rw [hrq0]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem a.right (by unfold Fits at hRightFit; unfold Fits; omega) i hq]
      apply hs11_rd; change Within a.left 32 (addr (a.right + i)) ∨ Within a.right 32 (addr (a.right + i))
      rw [← addr_add_nat a.right i (by unfold Fits at hRightFit; omega)]
      exact Or.inr (within_of_add hRightFit hi)
    · have hnot1 : ∀ off, off = 80 ∨ off = 88 → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 64 + i)) := by
        intro off hoff ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; rcases hoff with rfl | rfl <;> omega
      rw [hmemR2, hmemR1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot1 88 (Or.inr rfl)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot1 80 (Or.inl rfl)),
          show rspFrame.toNat + 64 + i = rspFrame.toNat + 72 + (i - 8) by omega,
          writeMem_q_inside _ _ _ (hfitOff 72 (by omega)) (i - 8) (by omega)]
      rw [hrq1]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (a.right + 8) (by unfold Fits at hRightFit; unfold Fits; omega) (i - 8) (by omega),
          show a.right + 8 + (i - 8) = a.right + i by omega]
      apply hs11_rd; change Within a.left 32 (addr (a.right + i)) ∨ Within a.right 32 (addr (a.right + i))
      rw [← addr_add_nat a.right i (by unfold Fits at hRightFit; omega)]
      exact Or.inr (within_of_add hRightFit hi)
    · have hnot1 : ¬Within (rspFrame.toNat + 88) 8 (addr (rspFrame.toNat + 64 + i)) := by
        intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
      rw [hmemR2]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ hnot1,
          show rspFrame.toNat + 64 + i = rspFrame.toNat + 80 + (i - 16) by omega,
          writeMem_q_inside _ _ _ (hfitOff 80 (by omega)) (i - 16) (by omega)]
      rw [hrq2]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (a.right + 16) (by unfold Fits at hRightFit; unfold Fits; omega) (i - 16) (by omega),
          show a.right + 16 + (i - 16) = a.right + i by omega]
      apply hs11_rd; change Within a.left 32 (addr (a.right + i)) ∨ Within a.right 32 (addr (a.right + i))
      rw [← addr_add_nat a.right i (by unfold Fits at hRightFit; omega)]
      exact Or.inr (within_of_add hRightFit hi)
    · rw [hmemR2]
      rw [show rspFrame.toNat + 64 + i = rspFrame.toNat + 88 + (i - 24) by omega,
          writeMem_q_inside _ _ _ (hfitOff 88 (by omega)) (i - 24) (by omega)]
      rw [hrq3]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (a.right + 24) (by unfold Fits at hRightFit; unfold Fits; omega) (i - 24) (by omega),
          show a.right + 24 + (i - 24) = a.right + i by omega]
      apply hs11_rd; change Within a.left 32 (addr (a.right + i)) ∨ Within a.right 32 (addr (a.right + i))
      rw [← addr_add_nat a.right i (by unfold Fits at hRightFit; omega)]
      exact Or.inr (within_of_add hRightFit hi)

  have hblBytes : byteListBytes sSha.mem.read bufAddr = bytesAt m a.left 32 ++ bytesAt m a.right 32 :=
    byteListBytes_eq_concat m sSha.mem.read bufAddr a.left a.right
      hbuf_hdr.1 hbuf_hdr.2.1 hbuf_left hbuf_right
  let msg := byteListAt sSha.mem.read bufAddr
  have hmsgOff : msg.offset = 24 := hbuf_hdr.1
  have hmsgBytesSz : msg.bytes.size = 64 := by
    rw [byteListAt_bytes, hblBytes]
    simp only [ByteArray.size_append, bytesAt_size]
  have hmsgSz : msg.size = 88 := by
    dsimp [msg, byteListAt]; exact hbuf_hdr.2.2
  have hblHeader : ByteListHeader sSha.mem.read bufAddr := by
    have hlo : u64At sSha.mem.read (bufAddr + 8) = 24 := by simpa [listOffset] using hbuf_hdr.1
    have hlc : u64At sSha.mem.read (bufAddr + 16) = 64 := by simpa [listCount] using hbuf_hdr.2.1
    refine ⟨by dsimp [bufAddr]; rw [hrspFrame_nat]; omega, by omega, by unfold listOffset; rw [hlo],
      by unfold listOffset listCount listSize; rw [hlo, hlc, hbuf_hdr.2.2], ?_⟩
    unfold Fits listSize; rw [hbuf_hdr.2.2]; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
  have hmsgWf : msg.WellFormed := byteListAt_wellFormed sSha.mem.read bufAddr hblHeader
  have hEntry : Crypto.X86_64.CallerEntry shaBase sSha msg 88 := by
    have hbl_eq : bufAddr = (sSha.regs.get .rdi).toNat := by
      rw [hShaRdi, addr, BitVec.toNat_ofNat]; dsimp [bufAddr]
      rw [Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega)]
    have hrsp_mod : (sSha.regs.get .rsp).toNat % 16 = 8 := by
      rw [hrspSha_nat.2, hrspFrame_nat]; omega
    have hsp_ge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by
      rw [hrspSha_nat.2, hrspFrame_nat]; omega
    have hinValid : (Crypto.X86_64.inputRegion sSha 88).Valid := by
      change (sSha.regs.get .rdi).toNat + 88 ≤ 2 ^ 64
      rw [← hbl_eq]; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
    have houtValid : (Crypto.X86_64.outputRegion sSha).Valid := by
      change (sSha.regs.get .rsi).toNat + 32 ≤ 2 ^ 64
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega
    have hstkValid : (Crypto.X86_64.stackRegion sSha).Valid := by
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Valid; dsimp only
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 ≤ 2 ^ 64
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat.2, hrspFrame_nat]; have := hStackFits.2; omega
    have himgValid : (Crypto.X86_64.imageRegion shaBase).Valid := hShaFit
    have hretCanon : canonical (sSha.mem.readSize .q (sSha.regs.get .rsp)) = true := by
      rw [hretSlotSha]
      exact bytesLoaded_canonical_at hLoadCaller 95 (by rw [linkedBytes_size]; decide)
    refine
      { live := hliveSha
        pc := hripSha'
        loaded := hshaSha_pre
        layout := hmsgWf
        size64 := by rw [hmsgSz]; omega
        accessible := by rw [hmsgSz]
        bound := by rw [hmsgBytesSz]; omega
        stackAligned := hrsp_mod
        inputAligned := by rw [← hbl_eq]; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
        inputValid := hinValid
        outputValid := houtValid
        stackValid := hstkValid
        imageValid := himgValid
        inputStack := ?_
        imageStack := ?_
        stackOutput := ?_
        imageOutput := ?_
        inputOutput := ?_
        imageCanonical := hShaCan
        returnCanonical := hretCanon
        sizeWord := ?_
        offsetWord := ?_
        countWord := ?_
        bytes := ?_ }
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at h1
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h2
      rw [← hbl_eq] at h1
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat.2] at h2
      dsimp [bufAddr] at h1; omega
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h2
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat.2, hrspFrame_nat] at h2
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [shaImage_size] at h2'
      have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact (hadm.stackApart p hst).1 hc
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h1
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat.2, hrspFrame_nat] at h1
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h2
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      exact (hadm.stackApart p hst).2.2 h2
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h2
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [shaImage_size] at h2'
      have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hadm.dataApart p h2 hc
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at h1
      change (sSha.regs.get .rsi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsi).toNat + 32 at h2
      rw [← hbl_eq] at h1
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h2
      dsimp [bufAddr] at h1
      rw [hrspFrame_nat] at h1
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      exact (hadm.stackApart p hst).2.2 h2
    · rw [hShaRdi]
      apply BitVec.eq_of_toNat_eq
      have hfit0 : Fits bufAddr 8 := by unfold Fits; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
      have h1 := readSize_q_u64At sSha.mem sSha.mem.read bufAddr (fun _ => rfl) hfit0
      rw [h1, hbuf_hdr.2.2, hmsgSz]; rfl
    · change sSha.mem.readSize .q (sSha.regs.get .rdi + 8#64) = BitVec.ofNat 64 msg.offset
      rw [hShaRdi, addr_add_nat bufAddr 8 (by dsimp [bufAddr]; rw [hrspFrame_nat]; omega)]
      apply BitVec.eq_of_toNat_eq
      have hfit8 : Fits (bufAddr + 8) 8 := by unfold Fits; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
      have h1 := readSize_q_u64At sSha.mem sSha.mem.read (bufAddr + 8) (fun _ => rfl) hfit8
      have hlo : u64At sSha.mem.read (bufAddr + 8) = 24 := by simpa [listOffset] using hbuf_hdr.1
      rw [h1, hlo, hmsgOff]; rfl
    · change (sSha.mem.readSize .q (sSha.regs.get .rdi + 16#64)).toNat = msg.bytes.size
      rw [hShaRdi, addr_add_nat bufAddr 16 (by dsimp [bufAddr]; rw [hrspFrame_nat]; omega)]
      have hfit16 : Fits (bufAddr + 16) 8 := by unfold Fits; dsimp [bufAddr]; rw [hrspFrame_nat]; omega
      have h1 := readSize_q_u64At sSha.mem sSha.mem.read (bufAddr + 16) (fun _ => rfl) hfit16
      have hlc : u64At sSha.mem.read (bufAddr + 16) = 64 := by simpa [listCount] using hbuf_hdr.2.1
      rw [h1, hlc, hmsgBytesSz]
    · intro idx
      have hidx64 : idx.val < 64 := hmsgBytesSz ▸ idx.isLt
      rw [hShaRdi, hmsgOff, addr_add_nat _ (24 + idx.val) (by dsimp [bufAddr]; rw [hrspFrame_nat]; omega)]
      exact byteListAt_read_idx sSha.mem.read bufAddr 64 idx.val hbuf_hdr.1 hbuf_hdr.2.1 hidx64

  -- Run crypto_sha256 via CryptoCall.sha256_call
  have hfetchSha : ∀ u i, Crypto.X86_64.fetch shaBase u = some i → e.fetch u = some i := by
    intro u i hi
    rw [hFetchEq]
    exact fetchWithSha_sha (fetchAt_localOnly disp e.base) (by omega) hShaFit (Or.inl hBaseSha) hi
  have hShaBound : (byteListBytes sSha.mem.read bufAddr).size < 2 ^ 61 := by
    rw [hblBytes]; simp only [ByteArray.size_append, bytesAt_size]; decide
  obtain ⟨outSha, trSha, resSha⟩ := sha256_call hfetchSha hShaRsi hShaBound hEntry
  obtain ⟨outObs, _, _, hObs⟩ := Crypto.X86_64.sha256_observed shaBase sSha msg 88 hEntry
  obtain ⟨outSc, trSc, _obsSc, hSc⟩ := Crypto.X86_64.sha256_serial_contract hEntry
  have hclSc : closes 0 trSc = true := closes_sha hSc.last hSc.beforeReturn hSc.scalar
  have hrunScL : Run e.fetch sSha trSc outSc := lift_sha hfetchSha hSc.executed
  obtain ⟨htr_eq_sc, _hout_eq_sc⟩ := closes_unique resSha.run resSha.closes hrunScL hclSc
  have hexecObs := observed_to_execution hObs
  have hlenObs : (Crypto.X86_64.callEvents shaBase sSha msg).length = Crypto.X86_64.callSteps msg.bytes.size :=
    Crypto.X86_64.callEvents_length shaBase sSha msg
  have hlenEq : ((Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1))).length = trSc.length := by
    rw [List.length_map, hlenObs, hSc.count]
  obtain ⟨htr_obs_sc, _hout_obs_sc⟩ := execution_unique_of_len hexecObs hSc.executed hlenEq
  have htrSha_eq : trSha = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1)) :=
    htr_eq_sc.trans htr_obs_sc.symm
  have houtLive : outSha.ms = none := resSha.live
  have houtRip : outSha.rip = e.base + 95#64 := resSha.pc.trans hretSlotSha
  have houtRsp : outSha.regs.get .rsp = rspFrame := by
    rw [resSha.rsp, hrspSha_nat.1, bv_addr_sub8 rspFrame (by rw [hrspFrame_nat]; omega), bv_sub8_add8]
  have houtDf : outSha.flags.df = false := by
    rw [resSha.df, hflSha, hdf17, hdf16, hs15, hs14, hs13, hs12, hdf11, hs10, hs9, hs8, hs7,
      hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  have houtPres_outside : ∀ p, ¬Within a.out 32 p → ¬Within (rspFrame.toNat - 512) 512 p →
      outSha.mem.read p = sSha.mem.read p := by
    intro p hnw hns
    apply resSha.frame p
    · intro h
      apply hnw
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h
      dsimp only at h
      rw [hShaRsi] at h
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at h
      exact h
    · intro h
      apply hns
      unfold Crypto.X86_64.stackRegion Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at h
      dsimp only at h
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 512 at h
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat.2, hrspFrame_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat.2] at h
      exact ⟨by omega, by omega⟩
  have houtLoad : bytesLoaded (linkedBytes disp) e.base outSha.mem := by
    apply bytesLoaded_preserved _ _ _ _ hloadSha_pre
    intro p hp
    apply houtPres_outside p
    · intro hw; exact hadm.dataApart p hw (by unfold Contract.code; rw [linkedBytes_size] at hp; omega)
    · intro ⟨h1, h2⟩
      rw [hrspFrame_nat] at h1 h2
      have hlo : (e.cpu.regs.get .rsp).toNat - 616 ≤ p.toNat :=
        Nat.le_trans (by show (e.cpu.regs.get .rsp).toNat - 616 ≤ (e.cpu.regs.get .rsp).toNat - 104 - 512; exact Nat.le_of_eq (by rw [Nat.sub_sub])) h1
      have hhi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8 :=
        Nat.lt_of_lt_of_le h2 (nat_sub_104_512_add_le _ hrspGe616)
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p hlo hhi
      have hc : Contract.code e p := by unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact (hadm.stackApart p hst).1 hc

  -- Step 18: i95 (addq $0x68, %rsp)
  have hf18 : e.fetch outSha = some i95 :=
    hfetch_at outSha 95 i95 houtLoad houtRip rfl (by decide)
  obtain ⟨s19, hs19⟩ : ∃ s19, s19 = X86.step i95 outSha := ⟨_, rfl⟩
  have ⟨hlive19, hrip19, hrsp19, hrg19, hdf19, hmem19⟩ :=
    hs19 ▸ step_i95 outSha houtLive
  have hrsp19' : s19.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrsp19, houtRsp]; dsimp only [rspFrame]; exact bv_sub104_add104 _
  have hrip19' : s19.rip = e.base + 99#64 := by rw [hrip19, houtRip, BitVec.add_assoc]; rfl
  have hload19 : bytesLoaded (linkedBytes disp) e.base s19.mem := by rw [hmem19]; exact houtLoad

  -- Step 19: i99 (retq)
  have hretSlot_pres : outSha.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    unfold Mem.readSize Size.bytes
    apply Mem.readN_congr _ _ _ 8
    intro k hk
    have hknat : (e.cpu.regs.get .rsp + BitVec.ofNat 64 k).toNat = (e.cpu.regs.get .rsp).toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat + k < 2 ^ 64)]
    have hnot_out : ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
      intro hw
      have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) :=
        stack_of_sub_range e hbound hStackFits _ (by rw [hknat]; omega) (by rw [hknat]; omega)
      exact (hadm.stackApart _ hst).2.2 hw
    have hnot_sha : ¬Within (rspFrame.toNat - 512) 512 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
      intro ⟨h1, h2⟩; rw [hknat, hrspFrame_nat] at h1 h2; omega
    have hnot_ret : ¬Within (rspFrame.toNat - 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
      intro ⟨h1, h2⟩; rw [hknat, hrspFrame_nat] at h1 h2; omega
    have hnot_st : ∀ off, off ≤ 88 → ¬Within (rspFrame.toNat + off) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
      intro off hoff ⟨h1, h2⟩; rw [hknat, hrspFrame_nat] at h1 h2; omega
    rw [houtPres_outside _ hnot_out hnot_sha, hSha_pres_buf _ hnot_ret, hmem16, show s15.mem = memR2 from by rw [hs15]]
    rw [hmemR2, hmemR1]
    rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot_st 88 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot_st 80 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot_st 72 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot_st 64 (by omega)),
        hmem11, show s10.mem = memL2 from by rw [hs10]]
    rw [hmemL2, hmemL1]
    rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot_st 56 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot_st 48 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot_st 40 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot_st 32 (by omega)),
        hmem6, hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hnot_st 24 (by omega)),
        hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hnot_st 16 (by omega)),
        hmem3', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot_st 8 (by omega)),
        hmem2', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot_st 0 (by omega))]
  have hs19_canon : canonical (s19.mem.readSize .q (s19.regs.get .rsp)) = true := by
    rw [hmem19, hrsp19', hretSlot_pres]
    exact hadm.returnCanonical
  have hf19 : e.fetch s19 = some i99 :=
    hfetch_at s19 99 i99 hload19 hrip19' rfl (by decide)
  obtain ⟨f, hsf⟩ : ∃ f, f = X86.step i99 s19 := ⟨_, rfl⟩
  have ⟨hlivef, hripf, hrspf, hrgf, hflf, hmemf⟩ :=
    hsf ▸ step_i99 s19 hlive19 hs19_canon

  -- Full trace assembly
  let trPre : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i17), (s4.rip, i26), (s5.rip, i35),
     (s6.rip, i40), (s7.rip, i44), (s8.rip, i49), (s9.rip, i53), (s10.rip, i58), (s11.rip, i63),
     (s12.rip, i67), (s13.rip, i72), (s14.rip, i76), (s15.rip, i81), (s16.rip, i86)]
  let trPost : List (Val × Instr) := [(outSha.rip, i95), (s19.rip, i99)]
  let trFull : List (Val × Instr) := trPre ++ (s17.rip, i90 disp) :: trSha ++ trPost

  have hrunPost : Run e.fetch outSha trPost f :=
    .step houtLive hf18 (hs19 ▸ .step hlive19 hf19 (hsf ▸ .nil f))
  have hclPost : closes 0 trPost = true := by
    simp [trPost, closes, isReturn, isCall]
  have hrunCall : Run e.fetch s17 ((s17.rip, i90 disp) :: (trSha ++ trPost)) f :=
    .step hlive17 hf17 (hsSha_raw ▸ Run.append resSha.run hrunPost)
  have hclCall : closes 0 ((s17.rip, i90 disp) :: (trSha ++ trPost)) = true := by
    simp only [closes, isReturn, isCall]
    exact (resSha.closesAppend 0 trPost).trans hclPost
  have hrunPre : Run e.fetch s0 (trPre ++ (s17.rip, i90 disp) :: (trSha ++ trPost)) f :=
    .step hlive0 hf0 (hs1 ▸
    .step hlive1 hf1 (hs2 ▸
    .step hlive2 hf2 (hs3 ▸
    .step hlive3 hf3 (hs4 ▸
    .step hlive4 hf4 (hs5 ▸
    .step hlive5 hf5 (hs6 ▸
    .step hlive6 hf6 (hs7_raw ▸
    .step hlive7 hf7 (hs8_raw ▸
    .step hlive8 hf8 (hs9_raw ▸
    .step hlive9 hf9 (hs10_raw ▸
    .step hlive10 hf10 (hs11 ▸
    .step hlive11 hf11 (hs12_raw ▸
    .step hlive12 hf12 (hs13_raw ▸
    .step hlive13 hf13 (hs14_raw ▸
    .step hlive14 hf14 (hs15_raw ▸
    .step hlive15 hf15 (hs16 ▸
    .step hlive16 hf16 (hs17 ▸ hrunCall)))))))))))))))))
  have hrunFull : Run e.fetch s0 trFull f := by
    simpa only [trFull, List.append_assoc, List.cons_append] using hrunPre
  have hclPre : ∀ p ∈ trPre, isReturn p.2 = false ∧ isCall p.2 = false := by
    intro p hp
    simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
  have hclFull : closes 0 trFull = true := by
    have h1 := closes_append_no_ret_call trPre ((s17.rip, i90 disp) :: (trSha ++ trPost)) hclPre hclCall
    simpa only [trFull, List.append_assoc, List.cons_append] using h1

  -- Observe splitting
  let obs := observe s0 (trFull.map Prod.snd)
  have hobsPre_eq : observe s0 (trPre.map Prod.snd) =
      [(s0, i0), (s1, i4), (s2, i8), (s3, i17), (s4, i26), (s5, i35),
       (s6, i40), (s7, i44), (s8, i49), (s9, i53), (s10, i58), (s11, i63),
       (s12, i67), (s13, i72), (s14, i76), (s15, i81), (s16, i86)] := by
    simp only [trPre, List.map_cons, List.map_nil, observe, hs1, hs2, hs3, hs4, hs5, hs6,
      hs7_raw, hs8_raw, hs9_raw, hs10_raw, hs11, hs12_raw, hs13_raw, hs14_raw, hs15_raw, hs16]
  have hobs_s17 : observe s0 (trPre.map Prod.snd) ++ [(s17, i90 disp)] ++
      observe sSha (trSha.map Prod.snd) ++ [(outSha, i95), (s19, i99)] = obs := by
    have hsplit : trFull = trPre ++ ((s17.rip, i90 disp) :: (trSha ++ trPost)) := by
      simp [trFull, List.append_assoc]
    have hsPre : List.foldl (fun u i => step i u) s0 (trPre.map Prod.snd) = s17 := by
      simp [trPre, hs1, hs2, hs3, hs4, hs5, hs6, hs7_raw, hs8_raw, hs9_raw, hs10_raw,
        hs11, hs12_raw, hs13_raw, hs14_raw, hs15_raw, hs16, hs17]
    have hsSha_end : List.foldl (fun u i => step i u) sSha (trSha.map Prod.snd) = outSha :=
      run_foldl_eq resSha.run
    have hobs_tail : observe s17 (((s17.rip, i90 disp) :: (trSha ++ trPost)).map Prod.snd) =
        [(s17, i90 disp)] ++ observe sSha (trSha.map Prod.snd) ++ [(outSha, i95), (s19, i99)] := by
      rw [List.map_cons, observe]; dsimp only
      rw [← hsSha_raw, List.map_append, observe_append, hsSha_end]
      simp [trPost, observe, hs19]
    dsimp [obs]
    rw [hsplit, List.map_append, observe_append, hsPre, hobs_tail]
    simp only [List.append_assoc]

  -- Reads and writes of pre, call, sha, post
  have hreads_pre : fnDataBytes e false (observe s0 (trPre.map Prod.snd)) =
      (((List.range 16).map (fun j => addr (a.left + j)) ++
        (List.range 16).map (fun j => addr (a.left + 16 + j))) ++
       ((List.range 16).map (fun j => addr (a.right + j)) ++
        (List.range 16).map (fun j => addr (a.right + 16 + j)))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobsPre_eq]
    have hstack16 : ∀ off, off ≤ 88 → ∀ k < 16, stack e (addr (rspFrame.toNat + off) + BitVec.ofNat 64 k) := by
      intro off hoff k hk
      rw [addr_add_nat _ k (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
      exact hframeStack (off + k) (by omega)
    have hacc_i40 : fnAccessOf i40 s6 = [⟨false, addr a.left, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdi6]
    have hacc_i44 : fnAccessOf i44 s7 = [⟨false, addr (a.left + 16), 16⟩] := by
      have hrdi7 : s7.regs.get .rdi = addr a.left := by rw [hs7]; exact hrdi6
      have hadd16 : addr a.left + 16#64 = addr (a.left + 16) :=
        addr_add_nat a.left 16 (by unfold Fits at hLeftFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdi7, hadd16]
    have hacc_i63 : fnAccessOf i63 s11 = [⟨false, addr a.right, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsi11]
    have hacc_i67 : fnAccessOf i67 s12 = [⟨false, addr (a.right + 16), 16⟩] := by
      have hrsi12 : s12.regs.get .rsi = addr a.right := by rw [hs12]; exact hrsi11
      have hadd16 : addr a.right + 16#64 = addr (a.right + 16) :=
        addr_add_nat a.right 16 (by unfold Fits at hRightFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsi12, hadd16]
    have hacc_i86 : fnAccessOf i86 s16 = [⟨false, addr (rspFrame.toNat + 0), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset,
        hrsp16, haddr_rspFrame]
    have hmapL0 : (List.range 16).map (fun j => addr a.left + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.left + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat a.left j (by unfold Fits at hLeftFit; have := List.mem_range.mp hj; omega)
    have hmapL1 : (List.range 16).map (fun j => addr (a.left + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.left + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (a.left + 16) j (by unfold Fits at hLeftFit; have := List.mem_range.mp hj; omega)
    have hmapR0 : (List.range 16).map (fun j => addr a.right + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.right + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat a.right j (by unfold Fits at hRightFit; have := List.mem_range.mp hj; omega)
    have hmapR1 : (List.range 16).map (fun j => addr (a.right + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (a.right + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (a.right + 16) j (by unfold Fits at hRightFit; have := List.mem_range.mp hj; omega)
    have hfilt86 : ((DataAccess.addresses ⟨false, addr (rspFrame.toNat + 0), 8⟩).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      have hst : stack e (addr (rspFrame.toNat + 0) + BitVec.ofNat 64 k) :=
        hstack16 0 (by omega) k (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not]
      intro hns; exact absurd hst hns
    have hnil_step : ∀ (u : Cpu) (ins : Instr),
        ins ∈ [i0, i4, i8, i17, i26, i35, i49, i53, i58, i72, i76, i81] →
        ((fnAccessOf ins u).filter (·.write == false)) = [] := by
      intro u ins hins
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
    have h1 : (fnAccessOf i40 s6).filter (·.write == false) = [⟨false, addr a.left, 16⟩] := by
      rw [hacc_i40]; rfl
    have h2 : (fnAccessOf i44 s7).filter (·.write == false) = [⟨false, addr (a.left + 16), 16⟩] := by
      rw [hacc_i44]; rfl
    have h3 : (fnAccessOf i63 s11).filter (·.write == false) = [⟨false, addr a.right, 16⟩] := by
      rw [hacc_i63]; rfl
    have h4 : (fnAccessOf i67 s12).filter (·.write == false) = [⟨false, addr (a.right + 16), 16⟩] := by
      rw [hacc_i67]; rfl
    have h5 : (fnAccessOf i86 s16).filter (·.write == false) = [⟨false, addr (rspFrame.toNat + 0), 8⟩] := by
      rw [hacc_i86]; rfl
    unfold fnDataBytes fnAccessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hnil_step s0 i0 (by simp), hnil_step s1 i4 (by simp), hnil_step s2 i8 (by simp),
        hnil_step s3 i17 (by simp), hnil_step s4 i26 (by simp), hnil_step s5 i35 (by simp),
        h1, h2, hnil_step s8 i49 (by simp), hnil_step s9 i53 (by simp), hnil_step s10 i58 (by simp),
        h3, h4, hnil_step s13 i72 (by simp), hnil_step s14 i76 (by simp), hnil_step s15 i81 (by simp), h5]
    simp only [List.nil_append, List.append_nil, List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hfilt86, List.append_nil]
    simp only [DataAccess.addresses, hmapL0, hmapL1, hmapR0, hmapR1, List.append_assoc]

  have hwrites_pre : fnDataBytes e true (observe s0 (trPre.map Prod.snd)) = [] := by
    rw [hobsPre_eq]
    unfold fnDataBytes fnAccessList
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
    rcases hp with ⟨da, ⟨⟨x, hx, hda⟩, hw⟩, hp'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hstk : stack e p := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp1_eq] at hda
        subst hda; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [← haddr_rspFrame, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
        exact hframeStack j (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp2] at hda
        subst hda; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [haddrOff 8 (by omega), addr_add_nat _ j (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
        exact hframeStack (8 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp3] at hda
        subst hda; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [haddrOff 16 (by omega), addr_add_nat _ j (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
        exact hframeStack (16 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp4] at hda
        subst hda; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [haddrOff 24 (by omega), addr_add_nat _ j (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
        exact hframeStack (24 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hw
      · simp [fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hw
      · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
        have hrax8 : s8.regs.get .rax = addr (rspFrame.toNat + 32) := by rw [hs8, hs7]; exact hrax6'
        rw [hrax8] at hp'
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [addr_add_nat _ j (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
        exact hframeStack (32 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
        have hrax9 : s9.regs.get .rax = addr (rspFrame.toNat + 32) := by rw [hs9, hs8, hs7]; exact hrax6'
        rw [hrax9, addr_add_nat (rspFrame.toNat + 32) 16 (by rw [hrspFrame_nat]; omega)] at hp'
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [addr_add_nat _ j (by rw [hrspFrame_nat]; omega), show rspFrame.toNat + 32 + 16 + j = rspFrame.toNat + (48 + j) from by omega]
        exact hframeStack (48 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hw
      · simp [fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hw
      · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
        have hrax13 : s13.regs.get .rax = addr (rspFrame.toNat + 64) := by rw [hs13, hs12]; exact hrax11'
        rw [hrax13] at hp'
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [addr_add_nat _ j (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
        exact hframeStack (64 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
        have hrax14 : s14.regs.get .rax = addr (rspFrame.toNat + 64) := by rw [hs14, hs13, hs12]; exact hrax11'
        rw [hrax14, addr_add_nat (rspFrame.toNat + 64) 16 (by rw [hrspFrame_nat]; omega)] at hp'
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩; rw [addr_add_nat _ j (by rw [hrspFrame_nat]; omega), show rspFrame.toNat + 64 + 16 + j = rspFrame.toNat + (80 + j) from by omega]
        exact hframeStack (80 + j) (by omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda; simp at hw
    simp [hstk]

  have hreads_call : fnDataBytes e false [(s17, i90 disp)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i90]
  have hwrites_call : fnDataBytes e true [(s17, i90 disp)] = [] := by
    unfold fnDataBytes fnAccessList
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨da, ⟨⟨x, rfl, hda⟩, _⟩, hp'⟩
    simp [fnAccessOf, fnDataAccesses, dataAccesses, i90] at hda
    subst hda
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    rw [hrsp17]
    have hsub : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega), addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 < 2 ^ 64)]
    rw [hsub, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
    have hst : stack e (addr (rspFrame.toNat - 8 + j)) :=
      stack_of_sub_range e hbound hStackFits _
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 + j < 2 ^ 64), hrspFrame_nat]; omega)
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 + j < 2 ^ 64), hrspFrame_nat]; omega)
    simp [hst]

  have hreads_post : fnDataBytes e false [(outSha, i95), (s19, i99)] = [] := by
    have hsp : [(outSha, i95), (s19, i99)] = [(outSha, i95)] ++ [(s19, i99)] := rfl
    rw [hsp, fnDataBytes_append]
    have h1 : fnDataBytes e false [(outSha, i95)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
    have h2 : fnDataBytes e false [(s19, i99)] = [] :=
      fnRet_accesses_filtered e s19 i99 rfl (by rw [hbound]; decide) (by omega) hrsp19'
    rw [h1, h2]; rfl
  have hwrites_post : fnDataBytes e true [(outSha, i95), (s19, i99)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]

  have hScalarSha : ∀ x ∈ observe sSha (trSha.map Prod.snd), Crypto.X86_64.ScalarLeaf x.2 := by
    intro x hx
    rw [htrSha_eq, List.map_map] at hx
    exact observed_scalar hObs x hx
  have hdwSha : Crypto.X86_64.DataWithin (Crypto.X86_64.callRead shaBase sSha msg 88)
      (Crypto.X86_64.callBorrow shaBase sSha 88).exclusive
      (Crypto.X86_64.callEvents shaBase sSha msg) :=
    Crypto.X86_64.sha256_data_within hEntry
  have hsha_reads_nil : fnDataBytes e false (observe sSha (trSha.map Prod.snd)) = [] := by
    rw [fnDataBytes_eq_dataBytes_of_scalar e false _ hScalarSha]
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes]
    apply dataWithin_events_filter_nil e false _ _ _ hdwSha
    intro p hp
    rcases hp with ⟨hinput, _⟩ | himg | hret | hstk
    · left
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hinput; dsimp only at hinput
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at hinput
      rw [hShaRdi, addr, BitVec.toNat_ofNat] at hinput
      dsimp [bufAddr] at hinput
      rw [Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega)] at hinput
      rw [hrspFrame_nat] at hinput
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
    · right
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at himg; dsimp only at himg
      rw [code_iff e hTextFit]
      exact ⟨by omega, by omega⟩
    · left
      unfold Crypto.Baseline.Region.Contains at hret; dsimp only at hret
      change (sSha.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp).toNat + 8 at hret
      rw [hrspSha_nat.2, hrspFrame_nat] at hret
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
    · left
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 504 at hstk
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat.2, hrspFrame_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat.2, hrspFrame_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)

  have hsha_writes_eq : fnDataBytes e true (observe sSha (trSha.map Prod.snd)) =
      ((writeAccesses (Crypto.X86_64.callEvents shaBase sSha msg)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p) := by
    rw [fnDataBytes_eq_dataBytes_of_scalar e true _ hScalarSha]
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes, dataBytes_true_eq_writeAccesses]

  have hsha_writes_mem : ∀ p ∈ fnDataBytes e true (observe sSha (trSha.map Prod.snd)), spec.writable m a p := by
    intro p hp
    rw [fnDataBytes_eq_dataBytes_of_scalar e true _ hScalarSha] at hp
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap] at hp
    unfold dataBytes at hp
    rw [observed_accessList hObs, flatMap_filter_dataBytes] at hp
    have hexcl := dataWithin_write_mem e _ _ _ hdwSha hp
    rcases hexcl with hout | hstk
    · unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hout; dsimp only at hout
      rw [hShaRsi] at hout
      change Within a.out 32 p
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)] at hout
      exact hout
    · exfalso
      have hp' := hp
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp'
      rcases hp' with ⟨_, _, _, hnstk, _⟩
      apply hnstk
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 504 at hstk
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat.2, hrspFrame_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat.2, hrspFrame_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)

  have hAllReads : fnDataBytes e false obs =
      (((List.range 16).map (fun j => addr (a.left + j)) ++
        (List.range 16).map (fun j => addr (a.left + 16 + j))) ++
       ((List.range 16).map (fun j => addr (a.right + j)) ++
        (List.range 16).map (fun j => addr (a.right + 16 + j)))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hreads_pre, hreads_call, hsha_reads_nil, hreads_post]
    simp

  let refCpu : Cpu := { (default : Cpu) with
    regs := ((Regs.set default .rdi (e.cpu.regs.get .rsp - 96#64)).set .rsi (addr a.out)).set .rsp (e.cpu.regs.get .rsp - 112#64) }
  have hAllWrites : fnDataBytes e true obs =
      ((writeAccesses (Crypto.X86_64.callEvents 0#64 refCpu ⟨88, 24, bytesAt m a.left 32 ++ bytesAt m a.right 32⟩)).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hwrites_pre, hwrites_call, hsha_writes_eq, hwrites_post]
    simp only [List.nil_append, List.append_nil]
    have hrdi_eq : sSha.regs.get .rdi = refCpu.regs.get .rdi := by
      rw [hShaRdi]
      have hsub : e.cpu.regs.get .rsp - 96#64 = addr bufAddr := by
        dsimp [bufAddr]; apply BitVec.eq_of_toNat_eq
        rw [addr_sub_eq _ 96 (by omega), addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega), hrspFrame_nat]; omega
      simp [refCpu, hsub]
    have hwa := writeAccesses_callEvents_indep_base shaBase 0#64 sSha refCpu msg
      ⟨88, 24, bytesAt m a.left 32 ++ bytesAt m a.right 32⟩
      (by rw [hrspSha']; simp [refCpu]) hrdi_eq
      (by rw [hShaRsi]; simp [refCpu]) hmsgOff (by rw [hmsgBytesSz]; simp only [ByteArray.size_append, bytesAt_size])
    rw [hwa]

  -- Calls
  have hcalls_pre : calls e (observe s0 (trPre.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    rw [hobsPre_eq] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hcalls_call : calls e [(s17, i90 disp)] = ["crypto_sha256"] := by
    have hcallName : callName e s17 (i90 disp) = some "crypto_sha256" := by
      unfold callName; dsimp [i90]
      rw [show s17.rip + BitVec.ofNat 64 5 + disp = shaBase from hcallTarget, hCalleeName]
    simp [calls, hcallName]
  have hcalls_sha : calls e (observe sSha (trSha.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hsnd := observe_mem_snd hx
    rw [List.mem_map] at hsnd
    rcases hsnd with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact resSha.noCalls p hp
  have hcalls_post : calls e [(outSha, i95), (s19, i99)] = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hAllCalls : calls e obs = ["crypto_sha256"] := by
    rw [← hobs_s17, calls_append, calls_append, calls_append, hcalls_pre, hcalls_call, hcalls_sha, hcalls_post]
    simp

  -- Stack bound
  have hstack_pre : ∀ x ∈ observe s0 (trPre.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 624 := by
    intro x hx
    rw [hobsPre_eq] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hs0_rsp]; exact bv_rsp8_sub_rsp _
    · rw [hrsp1_eq, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp2, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp3, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp4, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp5, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp6, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s7.regs.get .rsp = rspFrame from by rw [hs7]; exact hrsp6, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s8.regs.get .rsp = rspFrame from by rw [hs8, hs7]; exact hrsp6, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s9.regs.get .rsp = rspFrame from by rw [hs9, hs8, hs7]; exact hrsp6, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp10, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp11, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s12.regs.get .rsp = rspFrame from by rw [hs12]; exact hrsp11, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s13.regs.get .rsp = rspFrame from by rw [hs13, hs12]; exact hrsp11, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [show s14.regs.get .rsp = rspFrame from by rw [hs14, hs13, hs12]; exact hrsp11, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp15, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
    · rw [hrsp16, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
  have hstack_sha : ∀ x ∈ observe sSha (trSha.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 624 := by
    intro x hx
    have hmem_sp : x.1.regs.get .rsp ∈ Crypto.X86_64.stackTrace (trSha.map Prod.snd) sSha := by
      rw [stackTrace_eq_observe_rsp]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [htr_eq_sc] at hmem_sp
    obtain ⟨used, hused, heq⟩ := hSc.stackBound _ hmem_sp
    rw [heq, hrspSha', hs0_rsp]
    exact bv_rsp8_sub_sub112_used _ used hused
  have hAllStack : stackUse e obs ≤ 624 := by
    apply stackUse_le_of_all
    intro x hx
    rw [← hobs_s17] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hstack_pre x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx, hrsp17, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
      · exact hstack_sha x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [houtRsp, hs0_rsp]; dsimp only [rspFrame]; exact bv_rsp8_sub_sub104 _
      · rw [hrsp19', hs0_rsp]; exact bv_rsp8_sub_rsp _

  -- Steps
  have hAllSteps : trFull.length = 20 + Crypto.X86_64.callSteps 64 := by
    simp only [trFull, trPre, trPost, List.length_append, List.length_cons, List.length_nil]
    rw [resSha.steps, hblBytes]
    simp only [ByteArray.size_append, bytesAt_size]
    rw [show (32 + 32 : Nat) = 64 from rfl]
    omega

  -- Guarantees
  refine ⟨trFull, f, hrunFull, hclFull, ?_, ?_, hAllReads, hAllWrites, hAllCalls, rfl, hAllSteps⟩
  · have hrax_f : f.regs.get .rax = 0 := by
      rw [hrgf .rax (by decide), hrg19 .rax (by decide), resSha.status]
    refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := fun h _ _ => absurd (by simp [fnProject, hrax_f]) h
        noFailedEffects := fun h => absurd (by simp [fnProject, hrax_f]) h
        calls := ?_
        stack := ?_
        steps := ?_
        effects := rfl }
    · refine ⟨by simp [fnProject, hrax_f]; rfl, ?_⟩
      change HoldsBytes f.mem.read a.out (hashPairDigest m a)
      rw [hashPairDigest_eq_sha256, hmemf, hmem19]
      have hd := resSha.digest
      rwa [hblBytes] at hd
    · intro p hp
      dsimp only [fnProject] at hp
      change p ∈ fnDataBytes e true obs at hp
      rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
        hwrites_pre, hwrites_call, hwrites_post] at hp
      simp only [List.nil_append, List.append_nil] at hp
      exact Or.inl (hsha_writes_mem p hp)
    · intro p hp
      dsimp only [fnProject] at hp
      change p ∈ fnDataBytes e false obs at hp
      rw [hAllReads, List.mem_filter] at hp
      rcases hp with ⟨hp, _⟩
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · rw [← addr_add_any a.left j]
        exact Or.inl (Or.inl (within_of_add hLeftFit (by omega)))
      · rw [show a.left + 16 + j = a.left + (16 + j) by omega, ← addr_add_any a.left (16 + j)]
        exact Or.inl (Or.inl (within_of_add hLeftFit (by omega)))
      · rw [← addr_add_any a.right j]
        exact Or.inl (Or.inr (within_of_add hRightFit (by omega)))
      · rw [show a.right + 16 + j = a.right + (16 + j) by omega, ← addr_add_any a.right (16 + j)]
        exact Or.inl (Or.inr (within_of_add hRightFit (by omega)))
    · intro p hnw _ hns
      change f.mem.read p = m p
      have hnot_sub : ∀ (lo len : Nat), (e.cpu.regs.get .rsp).toNat - 616 ≤ lo →
          lo + len ≤ (e.cpu.regs.get .rsp).toNat + 8 → ¬Within lo len p := by
        intro lo len hlo hhi ⟨h1, h2⟩
        exact hns (stack_of_sub_range e hbound hStackFits p (by omega) (by omega))
      have hn_out : ¬Within a.out 32 p := hnw
      have hn_shaStack : ¬Within (rspFrame.toNat - 512) 512 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn_ret : ¬Within (rspFrame.toNat - 8) 8 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn_st : ∀ off, off ≤ 88 → ¬Within (rspFrame.toNat + off) 8 p := fun off hoff =>
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      rw [hmemf, hmem19, houtPres_outside p hn_out hn_shaStack, hSha_pres_buf p hn_ret,
        hmem16, show s15.mem = memR2 from by rw [hs15]]
      rw [hmemR2, hmemR1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hn_st 88 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hn_st 80 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hn_st 72 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hn_st 64 (by omega)),
          hmem11, show s10.mem = memL2 from by rw [hs10]]
      rw [hmemL2, hmemL1]
      rw [writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hn_st 56 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hn_st 48 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hn_st 40 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hn_st 32 (by omega)),
          hmem6, hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hn_st 24 (by omega)),
          hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hn_st 16 (by omega)),
          hmem3', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hn_st 8 (by omega)),
          hmem2', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hn_st 0 (by omega)),
          hadm.memory]
    · intro c hc
      dsimp only [fnProject] at hc
      change c ∈ calls e obs at hc
      rw [hAllCalls] at hc
      simpa [spec, E1Hash2.spec] using hc
    · dsimp only [fnProject, spec]; exact hAllStack
    · dsimp only [fnProject, stepBound]; exact Nat.le_of_eq hAllSteps
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripf, hmem19, hrsp19', hretSlot_pres]
    · rw [hrspf, hrsp19']; rfl
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rsi : g ≠ .rsi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rdi : g ≠ .rdi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hrgf g hne_rsp, hrg19 g hne_rsp, resSha.calleeSaved g hg,
        hrgSha g hne_rsp, hrg17 g hne_rsi, hrg16 g hne_rdi,
        show s15.regs.get g = s11.regs.get g from by rw [hs15, hs14, hs13, hs12],
        hrg11 g hne_rax,
        show s10.regs.get g = s6.regs.get g from by rw [hs10, hs9, hs8, hs7],
        hrg6 g hne_rax, hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 g hne_rsp]
    · exact (congrArg Flags.df hflf).trans (hdf19.trans houtDf)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨tr, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, fnProject e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (Contract.code e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub _ hex1 hex2
  obtain ⟨tr1', f1', hr1', hcl1', _, _, hreads1, hwrites1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2', f2', hr2', hcl2', _, _, hreads2, hwrites2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1, hr1, hc1, hp1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hr2' hcl2' hr2 hc2
  rw [hp1, hp2]
  have hpf := pubFilter_eq hpub
  have hrsp := hpub.2.2.2.2.2.1
  refine ⟨?_, ?_, hcalls1.trans hcalls2.symm, heff1.trans heff2.symm, hsteps1.trans hsteps2.symm⟩
  · rw [hreads1, hreads2]
    change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
    rw [hpf]
  · rw [hwrites1, hwrites2]
    have hwa :
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e₁.cpu.regs.get .rsp - 96#64)).set .rsi (addr a.out)).set .rsp (e₁.cpu.regs.get .rsp - 112#64) }
          ⟨88, 24, bytesAt m₁ a.left 32 ++ bytesAt m₁ a.right 32⟩) =
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e₂.cpu.regs.get .rsp - 96#64)).set .rsi (addr a.out)).set .rsp (e₂.cpu.regs.get .rsp - 112#64) }
          ⟨88, 24, bytesAt m₂ a.left 32 ++ bytesAt m₂ a.right 32⟩) :=
      writeAccesses_callEvents_indep_base 0#64 0#64 _ _ _ _
        (by simp [Regs.get_set_same, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne])
        rfl (by simp only [ByteArray.size_append, bytesAt_size])
    rw [hwa]
    change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
    rw [hpf]

section Witness

private def wBase : Val := 0x100000#64
private def wShaBase : Val := 0x101000#64
private def wDisp : Val := wShaBase - (wBase + 95#64)
private def wTextSize : Nat := 0x1000 + 1200
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200080, 0x200100⟩
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200
  exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) = Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) :=
  rfl

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  simp [canonical, hsh]

private def mkDualCodeMem (b1 : Val) (c1 : ByteArray) (b2 : Val) (c2 : ByteArray) : Mem :=
  { bytes :=
      (List.finRange c1.size).map (fun j => (b1 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c1[j.val].toNat)) ++
      (List.finRange c2.size).map (fun j => (b2 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c2[j.val].toNat)) }

private theorem find?_finRange_bytes_mem {c : ByteArray} {b : Val}
    (hfit : b.toNat + c.size ≤ 2 ^ 64)
    (l : List (Fin c.size)) (k : Fin c.size) (hk : k ∈ l) :
    (l.map fun i => (b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 c[i.val].toNat)).find?
      (fun p => p.1 == b + BitVec.ofNat 64 k.val) =
      some (b + BitVec.ofNat 64 k.val, BitVec.ofNat 8 c[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (b + BitVec.ofNat 64 a.val == b + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro haddr
        apply heq; apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at ht
        exact ht
      rw [hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem mkDualCodeMem_bytesLoaded :
    bytesLoaded (linkedBytes wDisp) wBase
      ((mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes wDisp).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes wDisp) wBase
      (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes) := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 100 := by simpa [linkedBytes_size] using k.isLt
      have hk64 : k.val < 2 ^ 64 := by omega
      apply canon_lt47
      have h0 : (0x100000#64 : Val).toNat = 0x100000 := rfl
      change (0x100000#64 + BitVec.ofNat 64 k.val).toNat < 2 ^ 47
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkDualCodeMem, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]
      simp
  apply bytesLoaded_preserved _ _ _ _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wBase).toNat < 100 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 100 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkDualCodeMem_imageLoaded :
    Crypto.X86_64.ImageLoaded wShaBase
      ((mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes wDisp).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit2 : wShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    have hs0 : wShaBase.toNat = 0x101000 := rfl
    rw [hs0, wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wShaBase
      (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes) := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, mkDualCodeMem, List.find?_append]
    have hnone : ((List.finRange (linkedBytes wDisp).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes wDisp)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq
      rw [ha] at hbeq
      have hj100 : j.val < 100 := by simpa [linkedBytes_size] using j.isLt
      have hj64 : j.val < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hb0 : (wBase : Val).toNat = 0x100000 := rfl
      have hs0 : (wShaBase : Val).toNat = 0x101000 := rfl
      have heq := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hs0,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [hnone]
    rw [find?_finRange_bytes_mem hfit2 (List.finRange wShaBytes.size) k (List.mem_finRange k)]
    have helem : (wShaBytes[k.val]).toNat = (Crypto.X86_64.image[i]!).toNat := by
      rw [getElem!_pos Crypto.X86_64.image i hi]
      exact congrArg UInt8.toNat (wShaBytes_getElem i hi1200)
    simp [helem]
  apply imageLoaded_preserved _ _ _ (by rw [shaImage_size]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hs0 : wShaBase.toNat = 0x101000 := rfl
  have hr0 : (0x300008#64 : Val).toNat = 0x300008 := rfl
  have hlt1 : 0x101000 ≤ p.toNat := by rw [← hs0]; exact hp.1
  have hlt2 : p.toNat < 0x101000 + 1200 := by
    have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
  have h1' : 0x300008 ≤ p.toNat := by rw [← hr0]; exact h1
  have h2' : p.toNat < 0x300008 + 8 := by rw [← hr0]; exact h2
  omega

private def wMem : Mem :=
  (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet

private def wCpu : Cpu :=
  { rip := wBase
    regs := (((Regs.set default .rsp wRsp).set .rdi (addr wArgs.left)).set .rsi (addr wArgs.right)).set .rdx (addr wArgs.out)
    mem := wMem
    flags := { df := false }
    ms := none }

private def wFetch : Cpu → Option Instr :=
  fetchWithSha (fetchAt (linkedBytes wDisp) (instrAt wDisp) wBase) wShaBase

private def wEnv : Env :=
  { base := wBase
    textSize := wTextSize
    fetch := wFetch
    loaded := fun mem => bytesLoaded (linkedBytes wDisp) wBase mem ∧ Crypto.X86_64.ImageLoaded wShaBase mem
    valid := True
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    cpu := wCpu
    authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
    bound := 624
    entryOffset := 0 }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read p

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, by decide, wShaBase, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · dsimp only [wEnv]
        have h2 : wBase.toNat = 0x100000 := rfl
        have h3 : wShaBase.toNat = 0x101000 := rfl
        omega
      · dsimp only [wEnv]
        have h3 : wBase.toNat = 0x100000 := rfl
        have h4 : wShaBase.toNat = 0x101000 := rfl
        have h5 : wTextSize = 0x1000 + 1200 := rfl
        rw [shaImage_size]; omega
      · intro p hp
        apply canon_lt47
        have hs0 : wShaBase.toNat = 0x101000 := rfl
        have h1 : 0x101000 ≤ p.toNat := by rw [← hs0]; exact hp.1
        have h2 : p.toNat < 0x101000 + 1200 := by
          have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
        omega
    · refine
        { valid := trivial
          loaded := ⟨mkDualCodeMem_bytesLoaded, mkDualCodeMem_imageLoaded⟩
          live := rfl
          pc := by change wBase = wBase + 0#64; simp
          memory := fun _ => rfl
          argCount := by simp [argsList]
          argFit := by simp [argsList, wArgs]
          argValues := ?_
          direction := rfl
          aligned := by decide
          stackFits := by decide
          returnCanonical := ?_
          stackApart := ?_
          dataApart := ?_
          codePerm := fun _ _ => ⟨trivial, trivial⟩
          stackPerm := fun _ _ => ⟨trivial, trivial⟩
          readPerm := fun _ _ => trivial
          writePerm := fun _ _ => ⟨trivial, trivial⟩ }
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [wEnv, wCpu, sysvArgRegs, argsList, Regs.get, Regs.set]
      · have hret_read : wMem.readSize .q wRsp = wRet := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (wMem.readSize .q (addr wRsp.toNat)).toNat = u64At wMem.read wRsp.toNat :=
            readSize_q_u64At wMem wMem.read wRsp.toNat (fun _ => rfl) (by unfold Fits; decide)
          have h2 : u64At wMem.read wRsp.toNat = wRet.toNat := by
            unfold u64At wMem Mem.writeSize Size.bytes
            exact readLE_write8 _ wRsp.toNat wRet (by unfold Fits; decide)
          change (wMem.readSize .q (addr wRsp.toNat)).toNat = wRet.toNat
          exact h1.trans h2
        change canonical (wMem.readSize .q wRsp) = true
        rw [hret_read]
        decide
      · intro p hstk
        change (p - (wRsp + 8#64 - 624#64)).toNat < 624 at hstk
        have hp_range : 0x2ffda0 ≤ p.toNat ∧ p.toNat < 0x300010 := by
          change (p - (0x300008#64 + 8#64 - 624#64)).toNat < 624 at hstk
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · intro hcd
          change (p - wBase).toNat < wTextSize at hcd
          change (p - 0x100000#64).toNat < 0x1000 + 1200 at hcd
          bv_omega
        · change ¬(Within wArgs.left 32 p ∨ Within wArgs.right 32 p)
          unfold Within wArgs; dsimp only; omega
        · change ¬Within wArgs.out 32 p
          unfold Within wArgs; dsimp only; omega
      · intro p hw hcd
        change Within wArgs.out 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw
        change (p - wBase).toNat < wTextSize at hcd
        change (p - 0x100000#64).toNat < 0x1000 + 1200 at hcd
        bv_omega
    · rfl

end Lantern.Proofs.X86_64.lantern_e1_hash2

namespace Lantern.X86_64.lantern_e1_hash2

abbrev machine : Lantern.Contract.Machine Lantern.Reference.E1Hash2.Args :=
  Lantern.Proofs.X86_64.lantern_e1_hash2.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.E1Hash2.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_e1_hash2.stepBound

abbrev equal :
    Lantern.Reference.E1Hash2.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_e1_hash2.equal

abbrev publicTrace :
    Lantern.Reference.E1Hash2.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_e1_hash2.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.E1Hash2.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_e1_hash2.nonVacuity

end Lantern.X86_64.lantern_e1_hash2

