import LanternReference.KzgCommitmentToVersionedHash
import LanternModels.X86_64.lantern_kzg_commitment_to_versioned_hashImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import LanternProofs.X86_64.lantern_sha256_short.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence (`equal`),
public-trace non-interference (`publicTrace`), and non-vacuity (`nonVacuity`) proofs for
`lantern_kzg_commitment_to_versioned_hash` (`deneb..gloas` × `mainnet`/`minimal`, 35 bytes),
composing with `Lantern.X86_64.lantern_sha256_short` at `+0x10`.
-/
namespace Lantern.X86_64.lantern_kzg_commitment_to_versioned_hash

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_kzg_commitment_to_versioned_hash
open Lantern.Reference
open Lantern.Reference.KzgCommitmentToVersionedHash
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.KzgCommitmentToVersionedHash.spec

private abbrev ShaShortArgs := Lantern.Reference.Sha256Short.Args
private abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec
private abbrev shaShortBytes := Lantern.Proofs.X86_64.lantern_sha256_short.linkedBytes
private abbrev shaShortInstrAt := Lantern.Proofs.X86_64.lantern_sha256_short.instrAt

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 + Lantern.X86_64.lantern_sha256_short.stepBound m ⟨a.kzg_commitment, 48, a.out⟩

private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev i4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
private abbrev i8  : Instr := ⟨.mov .q (.reg .rdx false) (.reg .rsi false), 3⟩
private abbrev i11 : Instr := ⟨.mov .d (.reg .rsi false) (.imm 48#64), 5⟩
private def i16 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp }), 4⟩
private abbrev i25 : Instr := ⟨.mov .b (.mem { base := some .rsi }) (.imm 1#64), 3⟩
private abbrev i28 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i30 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev i34 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 11 => some i11
  | 16 => some (i16 disp)
  | 21 => some i21
  | 25 => some i25
  | 28 => some i28
  | 30 => some i30
  | 34 => some i34
  | _  => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x34, 0x24, 0x48, 0x89, 0xf2,
    0xbe, 0x30, 0x00, 0x00, 0x00, 0xe8] ++
  ByteArray.mk #[UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0x8b, 0x34, 0x24, 0xc6, 0x06, 0x01, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x18, 0xc3]

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 35 := by
  dsimp only [linkedBytes, ByteArray.size]; simp

private theorem shaShortLinkedBytes_size (disp : Val) : (shaShortBytes disp).size = 66 := by
  dsimp only [Lantern.Proofs.X86_64.lantern_sha256_short.linkedBytes, ByteArray.size]; simp

def dispSha : Val := 27#64
def dispCrypto : Val := 24#64

def combinedFetch (callerBase : Val) (s : Cpu) : Option Instr :=
  let shaShortBase := callerBase + 48#64
  let cryptoShaBase := callerBase + 128#64
  match fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) shaShortBase)
      cryptoShaBase s with
  | some i => some i
  | none => fetchAt (linkedBytes dispSha) (instrAt dispSha) callerBase s

def HasImage (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.textSize = 128 + 1200 ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
  let shaShortBase := e.base + 48#64
  let cryptoShaBase := e.base + 128#64
  e.calleeName shaShortBase = "lantern_sha256_short" ∧
  e.calleeName cryptoShaBase = "crypto_sha256" ∧
  (∀ p, (Crypto.X86_64.imageRegion cryptoShaBase).Contains p → canonical p = true) ∧
  e.fetch = combinedFetch e.base ∧
  e.loaded = (fun mem =>
    bytesLoaded (linkedBytes dispSha) e.base mem ∧
    bytesLoaded (shaShortBytes dispCrypto) shaShortBase mem ∧
    Crypto.X86_64.ImageLoaded cryptoShaBase mem)

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

/-! ## Address, Fetch, Run & Trace Helpers -/

private theorem shaInstrAt_lt {disp : Val} {n : Nat} {i : Instr}
    (h : shaShortInstrAt disp n = some i) : 66 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem fetchAt_sha_none_of_caller (callerBase : Val)
    (s : Cpu) (off : Nat) (hoff : off < 48)
    (hcb : callerBase.toNat + 1328 ≤ 2 ^ 64)
    (hrip : s.rip = callerBase + BitVec.ofNat 64 off) :
    fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (callerBase + 48#64) s = none := by
  unfold fetchAt
  dsimp only
  cases hi : shaShortInstrAt dispCrypto (s.rip - (callerBase + 48#64)).toNat with
  | none => rfl
  | some _ =>
    exfalso
    apply shaInstrAt_lt hi
    rw [hrip]
    have hsub : (callerBase + BitVec.ofNat 64 off - (callerBase + 48#64)).toNat =
        2 ^ 64 - (48 - off) := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, show (48 : Nat) % 2 ^ 64 = 48 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsub]
    omega

private theorem fetchWithSha_none_of_caller (callerBase : Val)
    (s : Cpu) (off : Nat) (hoff : off < 48)
    (hcb : callerBase.toNat + 1328 ≤ 2 ^ 64)
    (hrip : s.rip = callerBase + BitVec.ofNat 64 off) :
    fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (callerBase + 48#64))
      (callerBase + 128#64) s = none := by
  have h1 := fetchAt_sha_none_of_caller callerBase s off hoff hcb hrip
  unfold fetchWithSha
  rw [h1]
  dsimp only [Option.or]
  cases hsome : Crypto.X86_64.fetch (callerBase + 128#64) s with
  | none => rfl
  | some ins =>
    exfalso
    have hidx : (s.rip - (callerBase + 128#64)).toNat < Crypto.X86_64.codeEnd := by
      by_cases hlt : (s.rip - (callerBase + 128#64)).toNat < Crypto.X86_64.codeEnd
      · exact hlt
      · exfalso
        unfold Crypto.X86_64.fetch at hsome
        dsimp only [guard] at hsome
        split at hsome
        · exact absurd ‹_› hlt
        · cases hsome
    have hce : Crypto.X86_64.codeEnd ≤ 1200 := by decide
    rw [hrip] at hidx
    have hsub : (callerBase + BitVec.ofNat 64 off - (callerBase + 128#64)).toNat =
        2 ^ 64 - (128 - off) := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, show (128 : Nat) % 2 ^ 64 = 128 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsub] at hidx
    omega

private theorem caller_fetch_of_loaded (callerBase : Val)
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes dispSha) callerBase s.mem)
    (hcb : callerBase.toNat + 1328 ≤ 2 ^ 64)
    (hrip : s.rip = callerBase + BitVec.ofNat 64 off)
    (hinstr : instrAt dispSha off = some i)
    (hfit : off + i.len ≤ 35) :
    combinedFetch callerBase s = some i := by
  have hoff : off < 48 := by
    have : off ≤ 35 := by omega
    omega
  have hf_none := fetchWithSha_none_of_caller callerBase s off hoff hcb hrip
  have hf_caller : fetchAt (linkedBytes dispSha) (instrAt dispSha) callerBase s = some i :=
    fetchAt_of_loaded (linkedBytes dispSha) (instrAt dispSha) callerBase s off i hload hrip hinstr
      (by rw [linkedBytes_size]; exact hfit) (by omega)
  simp [combinedFetch, hf_none, hf_caller]

private theorem Run.lift_combined (callerBase : Val)
    {s f : Cpu} {tr : List (Val × Instr)}
    (h : Run (fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (callerBase + 48#64)) (callerBase + 128#64)) s tr f) :
    Run (combinedFetch callerBase) s tr f := by
  induction h with
  | nil s => exact .nil s
  | step live fetched _ ih =>
    exact .step live (by simp [combinedFetch, fetched]) ih

private theorem fetchWithSha_rip_ne (callerBase : Val)
    (hcb : callerBase.toNat + 1328 ≤ 2 ^ 64)
    {s : Cpu} {i : Instr}
    (hf : fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (callerBase + 48#64)) (callerBase + 128#64) s = some i) :
    s.rip ≠ callerBase + 21#64 := by
  intro heq
  have hnone := fetchWithSha_none_of_caller callerBase s 21 (by omega) hcb heq
  rw [hnone] at hf
  cases hf

private theorem Run.closes_live_of_rip_ne (callerBase : Val)
    (hcb : callerBase.toNat + 1328 ≤ 2 ^ 64)
    {s f : Cpu} {tr : List (Val × Instr)} {d : Nat}
    (hrun : Run (fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (callerBase + 48#64)) (callerBase + 128#64)) s tr f)
    (hcl : closes d tr = true)
    (hret : f.rip = callerBase + 21#64) : f.ms = none := by
  induction hrun generalizing d with
  | nil _ => simp [closes] at hcl
  | @step s i rest out live fetched hrest ih =>
    by_cases hr : isReturn i = true
    · cases d with
      | zero =>
        simp only [closes, hr, ↓reduceIte, List.isEmpty_iff] at hcl
        subst hcl
        cases hrest
        have hi : i.op = .ret := by
          unfold isReturn at hr
          cases hop : i.op <;> simp [hop] at hr
          rfl
        have hstop : s.stopped = false := by simp [Cpu.stopped, live]
        by_cases hcan : canonical (s.readMem Size.q (s.regs.get GPR.rsp)) = true
        · simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.setReg, live]
        · exfalso
          have hrip_stay : (X86.step i s).rip = s.rip := by
            simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.halt, live]
          rw [hrip_stay] at hret
          exact fetchWithSha_rip_ne callerBase hcb fetched hret
      | succ d' =>
        simp only [closes, hr, ↓reduceIte] at hcl
        exact ih hcl hret
    · have hrf : isReturn i = false := Bool.eq_false_iff.mpr hr
      by_cases hc : isCall i = true
      · simp only [closes, hrf, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret
      · have hcf : isCall i = false := Bool.eq_false_iff.mpr hc
        simp only [closes, hrf, Bool.false_eq_true, ↓reduceIte, hcf] at hcl
        exact ih hcl hret

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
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
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

/-! ## Preserved Memory & Address Arithmetic Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bytesLoaded_preserved {bytes : ByteArray} {base : Val} {m1 m2 : Mem}
    (hpres : ∀ p, (p - base).toNat < bytes.size → m2.read p = m1.read p)
    (hload : bytesLoaded bytes base m1) : bytesLoaded bytes base m2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hdelta : ((base + BitVec.ofNat 64 k.val) - base).toNat < bytes.size := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hload.1; omega)]
    exact k.isLt
  exact (hpres _ hdelta).trans (hload.2 k).2

private theorem imageLoaded_preserved {shaBase : Val} {m1 m2 : Mem}
    (hv : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (hload : Crypto.X86_64.ImageLoaded shaBase m1)
    (hpres : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → m2.read p = m1.read p) :
    Crypto.X86_64.ImageLoaded shaBase m2 := by
  intro i hi
  have hin := Crypto.ARM64.Imported.caller_region_contains_offset (Crypto.X86_64.imageRegion shaBase) hv i hi
  exact (hpres _ hin).trans (hload i hi)

private theorem readSize_q_writeN_self (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeN a v 8).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 : u64At (mem.writeN (addr a.toNat) v 8).read a.toNat = v.toNat :=
    readLE_write8 mem a.toNat v hfit
  have h3 : (mem.writeN a v 8).readSize .q a =
      (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    rw [ha]
  rw [h3]
  exact h1.trans h2

private theorem readSize_q_congr {m1 m2 : Mem} {a : Val} (hfit : Fits a.toNat 8)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have hr1 := readSize_q_u64At m1 m1.read a.toNat (fun _ => rfl) hfit
  have hr2 := readSize_q_u64At m2 m2.read a.toNat (fun _ => rfl) hfit
  have h1' : m1.readSize .q a = m1.readSize .q (addr a.toNat) := by rw [ha]
  have h2' : m2.readSize .q a = m2.readSize .q (addr a.toNat) := by rw [ha]
  rw [h1', h2', hr1, hr2]
  have hread (off k : Nat) (hk : off + k ≤ 8)
      (hstep : ∀ j < k, m1.read (addr (a.toNat + off + j)) = m2.read (addr (a.toNat + off + j))) :
      readLE m1.read (a.toNat + off) k = readLE m2.read (a.toNat + off) k := by
    induction k generalizing off with
    | zero => rfl
    | succ k ih =>
      unfold readLE
      have hb : byteAt m1.read (a.toNat + off) = byteAt m2.read (a.toNat + off) := by
        unfold byteAt
        exact congrArg UInt8.ofBitVec (by simpa using hstep 0 (by omega))
      have htail : readLE m1.read (a.toNat + off + 1) k = readLE m2.read (a.toNat + off + 1) k := by
        apply ih (off + 1) (by omega)
        intro j hj
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
        exact hstep (j + 1) (by omega)
      rw [hb, htail]
  apply hread 0 8 (by omega)
  intro j hj
  rw [Nat.add_zero]
  have hj_addr : addr (a.toNat + j) = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    rw [addr, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hj_addr]
  exact h j hj

private theorem writeN_read_at_of_within {mem : Mem} {a v : Val} {n : Nat} {p : Val}
    (hfit : Fits a.toNat n) (_hn : n ≤ 8) (hp : ¬Within a.toNat n p) :
    (mem.writeN a v n).read p = mem.read p := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]
  apply writeN_read_outside_within mem v n a.toNat hfit p
  exact hp

/-! ## Step Lemmas for Caller Instructions -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 24#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rsp) 24#64 = s.regs.get .rsp - 24#64 := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 24#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp - 24#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i4 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4 s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get .rsi) 8 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rsi)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsi ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.setReg .q .rdx (s.regs.get .rsi)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i11 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = 48#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d 48#64 = 48#64 := rfl
  have heq : X86.step i11 s =
      (s.setReg .d .rsi 48#64).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; simp [Cpu.setReg, Value.writeView, htr]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]

private theorem step_i16 (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i16 disp) s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i16 disp) s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp)) := by
    simp [i16, X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip,
      Cpu.writeMem, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i21 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get .rsi) 1#64 1 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .b 1#64 = 1#64 := by decide
  have heq : X86.step i25 s =
      (s.writeMem .b (s.regs.get .rsi) 1#64).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i28 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i28 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hxor : s.getReg .d .rax ^^^ s.getReg .d .rax = 0#64 := by simp
  have htr : Value.trunc .d 0#64 = 0#64 := rfl
  have heq : X86.step i28 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags)).setReg
        .d .rax 0#64).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hxor, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.logic, Flags.fromResult]
  · rw [Cpu.setRip_regs]; simp [Cpu.setReg, Value.writeView, htr]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]

private theorem step_i30 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i30 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 24#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .rsp) 24#64 = s.regs.get .rsp + 24#64 := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i30 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 24#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp + 24#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i34 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i34 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i34 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Core Symbolic Execution & Composition -/

private theorem bv_add_off (b : Val) (x y z : Nat) (h : x + y = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv_rsp_sub_24_8 (r : Val) : r - 24#64 - 8#64 = r - 32#64 := by bv_omega
private theorem bv_rsp_sub_32_add_8 (r : Val) : r - 32#64 + 8#64 = r - 24#64 := by bv_omega
private theorem bv_rsp_sub_24_add_24 (r : Val) : r - 24#64 + 24#64 = r := by bv_omega
private theorem bv_rsp_stackLow_688 (r : Val) : r + 8 - BitVec.ofNat 64 688 = r - 680#64 := by bv_omega
private theorem bv_rsp_stackLow_656 (r : Val) :
    r - 32#64 + 8 - BitVec.ofNat 64 656 = r + 8 - BitVec.ofNat 64 688 := by bv_omega
private theorem bv_rsp_stackLow_656_680 (r : Val) :
    r - 32#64 + 8 - BitVec.ofNat 64 656 = r - 680#64 := by bv_omega
private theorem bv_rsp_24_j_680 (r : Val) (j : Nat) :
    (r - 24#64 + BitVec.ofNat 64 j) - (r - 680#64) = 656#64 + BitVec.ofNat 64 j := by bv_omega
private theorem bv_rsp_add_8_sub_self (r : Val) : r + 8 - r = 8#64 := by bv_omega
private theorem bv_rsp_add_8_sub_24 (r : Val) : r + 8 - (r - 24#64) = 32#64 := by bv_omega
private theorem bv_sub_add_48 (p b : Val) : p - b = 48#64 + (p - (b + 48#64)) := by bv_omega
private theorem bv_disp_sha (b : Val) : b + 128#64 - (b + 48#64 + 56#64) = 24#64 := by bv_omega
private theorem bv_disp_call (b : Val) : b + BitVec.ofNat 64 16 + 5#64 + 27#64 = b + 48#64 := by bv_omega
private theorem bv_ret_16_5_21 (b : Val) : b + BitVec.ofNat 64 16 + 5#64 = b + 21#64 := by bv_omega
private theorem bv_pc_21_4 (b : Val) : b + 21#64 + 4#64 = b + BitVec.ofNat 64 25 := by bv_omega
private theorem bv_stk_diff (r x : Val) : r + 8 - x = 32#64 + (r - 32#64 + 8 - x) := by bv_omega
private theorem bv_rsp_j_not_stackSha (r : Val) (j : Nat) (hj : j < 8) :
    ¬((r + BitVec.ofNat 64 j - (r - 32#64 + 8 - BitVec.ofNat 64 656)).toNat < 656) := by bv_omega

private theorem filter_stack_range_eq_nil (e : Env) (b : Val) (n : Nat)
    (h : ∀ j < n, stack e (b + BitVec.ofNat 64 j)) :
    ((List.range n).map (fun j => b + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  simp [h j hj]


private def mkShaEnv (e : Env) (s5 : Cpu) : Env :=
  { base := e.base + 48#64
    textSize := 80 + 1200
    fetch := fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (e.base + 48#64))
      (e.base + 128#64)
    loaded := fun mem =>
      bytesLoaded (shaShortBytes dispCrypto) (e.base + 48#64) mem ∧
      Crypto.X86_64.ImageLoaded (e.base + 128#64) mem
    valid := True
    calleeName := e.calleeName
    cpu := s5
    authority := e.authority
    bound := 656
    entryOffset := 0 }

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 688) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f ∧
      ∃ s5 : Cpu, ∃ fSha : Cpu, ∃ trSha : List (Val × Instr),
        let eSha := mkShaEnv e s5
        Lantern.X86_64.lantern_sha256_short.machine.admissible eSha s5.mem.read ⟨a.kzg_commitment, 48, a.out⟩ ∧
        shaShortSpec.entry s5.mem.read ⟨a.kzg_commitment, 48, a.out⟩ ∧
        Run eSha.fetch eSha.cpu trSha fSha ∧
        closes 0 trSha = true ∧
        s5.rip = e.base + 48#64 ∧
        s5.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 ∧
        s5.flags.df = false ∧
        (∀ g ∈ sysvArgRegs,
          s5.regs.get g =
            if g = .rdi then BitVec.ofNat 64 a.kzg_commitment
            else if g = .rsi then 48#64
            else if g = .rdx then BitVec.ofNat 64 a.out
            else e.cpu.regs.get g) ∧
        (∀ p, shaShortSpec.readable s5.mem.read ⟨a.kzg_commitment, 48, a.out⟩ p → s5.mem.read p = m p) ∧
        (project e f tr).reads =
          (project eSha fSha trSha).reads.filter (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) ∧
        (project e f tr).writes =
          (project eSha fSha trSha).writes.filter (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) ++
          [addr a.out] ∧
        (project e f tr).calls = "lantern_sha256_short" :: (project eSha fSha trSha).calls ∧
        (project e f tr).effects = [] ∧
        (project e f tr).steps = 10 + (project eSha fSha trSha).steps := by
  rcases hfix with ⟨heo, _, htextEq, htextTop, hcn1, hcn2, hcanonC, hfetch_eq, hload_eq⟩
  let shaShortBase := e.base + 48#64
  let cryptoShaBase := e.base + 128#64
  have hload0 := hadm.loaded
  rw [hload_eq] at hload0
  rcases hload0 with ⟨hloadCaller, hloadSha, hloadCrypto⟩
  have hcb : e.base.toNat + 1328 ≤ 2 ^ 64 := by omega
  have hsha_nat : shaShortBase.toNat = e.base.toNat + 48 := by
    dsimp only [shaShortBase]
    rw [BitVec.toNat_add, show (48#64 : Val).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hcry_nat : cryptoShaBase.toNat = e.base.toNat + 128 := by
    dsimp only [cryptoShaBase]
    rw [BitVec.toNat_add, show (128#64 : Val).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hfitCrypto : cryptoShaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by
    rw [shaImage_size]; omega

  have hfetch_step (s : Cpu) (off : Nat) (i : Instr)
      (hload : bytesLoaded (linkedBytes dispSha) e.base s.mem)
      (hrip : s.rip = e.base + BitVec.ofNat 64 off)
      (hinstr : instrAt dispSha off = some i)
      (hfit : off + i.len ≤ 35) :
      e.fetch s = some i := by
    rw [hfetch_eq]
    exact caller_fetch_of_loaded e.base s off i hload hcb hrip hinstr hfit

  -- Initial register & stack geometry
  have hrsp_al := hadm.aligned
  have hrsp_fits := hadm.stackFits
  rw [hbound] at hrsp_fits
  have hrsp_ge : 680 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hrsp_fits.2
  have harg_kzg : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.kzg_commitment :=
    hadm.argValues 0 (by simp [argsList])
  have harg_out : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.out :=
    hadm.argValues 1 (by simp [argsList])
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, heo]

  have hstk_low_nat : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat + 8 - 688 := by
    unfold stackLow
    rw [hbound]
    have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 688 = e.cpu.regs.get .rsp - 680#64 := bv_rsp_stackLow_688 _
    rw [hsub, addr_sub_eq _ 680 hrsp_ge]
    omega

  have hstk_in (p : Val) (h1 : (e.cpu.regs.get .rsp).toNat - 680 ≤ p.toNat)
      (h2 : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
    unfold stack
    rw [hbound, BitVec.toNat_sub, hstk_low_nat]
    have hp_lt := p.isLt
    have hsub_lt : 2 ^ 64 - ((e.cpu.regs.get .rsp).toNat + 8 - 688) + p.toNat =
        2 ^ 64 + (p.toNat - ((e.cpu.regs.get .rsp).toNat + 8 - 688)) := by omega
    rw [hsub_lt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

  have hcode_in_caller (p : Val) (hp : (p - e.base).toNat < 35) :
      Lantern.Proofs.X86_64.Contract.code e p := by
    unfold Lantern.Proofs.X86_64.Contract.code; omega
  have hcode_in_sha (p : Val) (hp : (p - shaShortBase).toNat < 66) :
      Lantern.Proofs.X86_64.Contract.code e p := by
    unfold Lantern.Proofs.X86_64.Contract.code
    have hpe : p - e.base = 48#64 + (p - shaShortBase) := bv_sub_add_48 p e.base
    have hadd_nat : (48#64 + (p - shaShortBase)).toNat = 48 + (p - shaShortBase).toNat := by
      rw [BitVec.toNat_add, show (48#64 : Val).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [hpe, hadd_nat]; omega
  have hcode_in_crypto (p : Val) (hp : (Crypto.X86_64.imageRegion cryptoShaBase).Contains p) :
      Lantern.Proofs.X86_64.Contract.code e p := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rcases hp with ⟨hp1, hp2⟩
    dsimp only [Crypto.X86_64.imageRegion] at hp1 hp2
    rw [hcry_nat] at hp1 hp2
    rw [shaImage_size] at hp2
    have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
      rw [BitVec.toNat_sub]
      have hlt : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by
        have := p.isLt; omega
      rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
    rw [hsub]; omega

  -- Pre-call steps: i0, i4, i8, i11, i16 (using opaque states to avoid whnf blowup)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hrg1⟩ := step_i0 e.cpu hadm.live
  rw [← hs1_def] at hlive1 hmem1 hrip1 hdf1 hrsp1 hrg1
  have hf0 : e.fetch e.cpu = some i0 := hfetch_step e.cpu 0 i0 hloadCaller hpc0 rfl (by decide)
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hrip1, hpc0]; exact bv_add_off _ 0 4 4 rfl

  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hrg2⟩ := step_i4 s1 hlive1
  rw [← hs2_def] at hlive2 hmem2 hrip2 hdf2 hrg2
  have hf1 : e.fetch s1 = some i4 := hfetch_step s1 4 i4 (hmem1 ▸ hloadCaller) hpc1 rfl (by decide)
  have hpc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hrip2, hpc1]; exact bv_add_off _ 4 4 8 rfl
  have hfit_s1rsp : Fits (s1.regs.get .rsp).toNat 8 := by
    rw [hrsp1, addr_sub_eq _ 24 (by omega)]; unfold Fits; omega
  have hs2_outside_stack (p : Val) (hp : ¬stack e p) : s2.mem.read p = e.cpu.mem.read p := by
    rw [hmem2, hmem1]
    apply writeN_read_at_of_within hfit_s1rsp (le_refl 8)
    intro hwin
    apply hp
    apply hstk_in
    · unfold Within at hwin; rw [hrsp1, addr_sub_eq _ 24 (by omega)] at hwin; omega
    · unfold Within at hwin; rw [hrsp1, addr_sub_eq _ 24 (by omega)] at hwin; omega
  have hloadCaller2 : bytesLoaded (linkedBytes dispSha) e.base s2.mem :=
    bytesLoaded_preserved (fun p hp => hs2_outside_stack p (fun hst =>
      (hadm.stackApart p hst).1 (hcode_in_caller p (by rw [linkedBytes_size] at hp; exact hp))))
      hloadCaller

  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hrdx3, hrg3⟩ := step_i8 s2 hlive2
  rw [← hs3_def] at hlive3 hmem3 hrip3 hdf3 hrdx3 hrg3
  have hf2 : e.fetch s2 = some i8 := hfetch_step s2 8 i8 hloadCaller2 hpc2 rfl (by decide)
  have hpc3 : s3.rip = e.base + BitVec.ofNat 64 11 := by rw [hrip3, hpc2]; exact bv_add_off _ 8 3 11 rfl

  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i11 s3 := ⟨_, rfl⟩
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsi4, hrg4⟩ := step_i11 s3 hlive3
  rw [← hs4_def] at hlive4 hmem4 hrip4 hdf4 hrsi4 hrg4
  have hf3 : e.fetch s3 = some i11 := hfetch_step s3 11 i11 (hmem3 ▸ hloadCaller2) hpc3 rfl (by decide)
  have hpc4 : s4.rip = e.base + BitVec.ofNat 64 16 := by rw [hrip4, hpc3]; exact bv_add_off _ 11 5 16 rfl

  have hcan_call : canonical (s4.rip + 5#64 + dispSha) = true := by
    rw [hpc4]
    have htarget : e.base + BitVec.ofNat 64 16 + 5#64 + dispSha = shaShortBase := by
      dsimp only [shaShortBase, dispSha]; exact bv_disp_call _
    rw [htarget]
    simpa [BitVec.add_zero] using bytesLoaded_canonical_at hloadSha 0 (by rw [shaShortLinkedBytes_size]; decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step (i16 dispSha) s4 := ⟨_, rfl⟩
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrsp5, hrg5⟩ := step_i16 dispSha s4 hlive4 hcan_call
  rw [← hs5_def] at hlive5 hmem5 hrip5 hdf5 hrsp5 hrg5
  have hf4 : e.fetch s4 = some (i16 dispSha) :=
    hfetch_step s4 16 (i16 dispSha) (hmem4 ▸ hmem3 ▸ hloadCaller2) hpc4 rfl (by decide)
  have hpc5 : s5.rip = shaShortBase := by
    rw [hrip5, hpc4]; dsimp only [shaShortBase, dispSha]; exact bv_disp_call _

  have hrsp4_eq : s4.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    rw [hrg4 _ (by decide), hrg3 _ (by decide), hrg2, hrsp1]
  have hrsp5_eq : s5.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 := by
    rw [hrsp5, hrsp4_eq]; exact bv_rsp_sub_24_8 _
  have hdf5_eq : s5.flags.df = false := by
    rw [hdf5, hdf4, hdf3, hdf2, hdf1, hadm.direction]
  have hs5_args : ∀ g ∈ sysvArgRegs,
      s5.regs.get g =
        if g = .rdi then BitVec.ofNat 64 a.kzg_commitment
        else if g = .rsi then 48#64
        else if g = .rdx then BitVec.ofNat 64 a.out
        else e.cpu.regs.get g := by
    intro g hg
    simp only [sysvArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]
      rw [hrg5 _ (by decide), hrg4 _ (by decide), hrg3 _ (by decide), hrg2, hrg1 _ (by decide), harg_kzg]
    · simp only [show (.rsi : GPR) ≠ .rdi by decide, ↓reduceIte]
      rw [hrg5 _ (by decide), hrsi4]
    · simp only [show (.rdx : GPR) ≠ .rdi by decide, show (.rdx : GPR) ≠ .rsi by decide, ↓reduceIte]
      rw [hrg5 _ (by decide), hrg4 _ (by decide), hrdx3, hrg2, hrg1 _ (by decide), harg_out]
    · simp only [show (.rcx : GPR) ≠ .rdi by decide, show (.rcx : GPR) ≠ .rsi by decide,
        show (.rcx : GPR) ≠ .rdx by decide, ↓reduceIte]
      rw [hrg5 _ (by decide), hrg4 _ (by decide), hrg3 _ (by decide), hrg2, hrg1 _ (by decide)]
    · simp only [show (.r8 : GPR) ≠ .rdi by decide, show (.r8 : GPR) ≠ .rsi by decide,
        show (.r8 : GPR) ≠ .rdx by decide, ↓reduceIte]
      rw [hrg5 _ (by decide), hrg4 _ (by decide), hrg3 _ (by decide), hrg2, hrg1 _ (by decide)]
    · simp only [show (.r9 : GPR) ≠ .rdi by decide, show (.r9 : GPR) ≠ .rsi by decide,
        show (.r9 : GPR) ≠ .rdx by decide, ↓reduceIte]
      rw [hrg5 _ (by decide), hrg4 _ (by decide), hrg3 _ (by decide), hrg2, hrg1 _ (by decide)]

  have hfit_s5rsp : Fits (s5.regs.get .rsp).toNat 8 := by
    rw [hrsp5_eq, addr_sub_eq _ 32 (by omega)]; unfold Fits; omega
  have hs5_outside_stack (p : Val) (hp : ¬stack e p) : s5.mem.read p = e.cpu.mem.read p := by
    rw [hmem5]
    have hnw : ¬Within (s4.regs.get .rsp - 8#64).toNat 8 p := by
      intro hwin; apply hp; apply hstk_in
      · unfold Within at hwin
        rw [show s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 32#64 from by rw [hrsp4_eq]; exact bv_rsp_sub_24_8 _,
          addr_sub_eq _ 32 (by omega)] at hwin
        omega
      · unfold Within at hwin
        rw [show s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 32#64 from by rw [hrsp4_eq]; exact bv_rsp_sub_24_8 _,
          addr_sub_eq _ 32 (by omega)] at hwin
        omega
    have hfit_s4rsp8 : Fits (s4.regs.get .rsp - 8#64).toNat 8 := by
      rw [← hrsp5]; exact hfit_s5rsp
    have h1 : (s4.mem.writeN (s4.regs.get .rsp - 8#64) (s4.rip + 5#64) 8).read p = s4.mem.read p :=
      writeN_read_at_of_within hfit_s4rsp8 (le_refl 8) hnw
    rw [h1, hmem4, hmem3]
    exact hs2_outside_stack p hp
  have hloadCaller5 : bytesLoaded (linkedBytes dispSha) e.base s5.mem :=
    bytesLoaded_preserved (fun p hp => hs5_outside_stack p (fun hst =>
      (hadm.stackApart p hst).1 (hcode_in_caller p (by rw [linkedBytes_size] at hp; exact hp))))
      hloadCaller
  have hloadSha5 : bytesLoaded (shaShortBytes dispCrypto) shaShortBase s5.mem :=
    bytesLoaded_preserved (fun p hp => hs5_outside_stack p (fun hst =>
      (hadm.stackApart p hst).1 (hcode_in_sha p (by rw [shaShortLinkedBytes_size] at hp; exact hp)))) hloadSha
  have hloadCrypto5 : Crypto.X86_64.ImageLoaded cryptoShaBase s5.mem :=
    imageLoaded_preserved hfitCrypto hloadCrypto
      (fun p hp => hs5_outside_stack p (fun hst => (hadm.stackApart p hst).1 (hcode_in_crypto p hp)))

  -- Construct Env for callee `lantern_sha256_short`
  let shaArgs : ShaShortArgs := ⟨a.kzg_commitment, 48, a.out⟩
  let eSha := mkShaEnv e s5

  have heSha_top : eSha.base.toNat + eSha.textSize ≤ 2 ^ 64 := by
    change shaShortBase.toNat + (80 + 1200) ≤ 2 ^ 64; omega
  have heSha_base : eSha.base = shaShortBase := rfl
  have heSha_ts : eSha.textSize = 80 + 1200 := rfl
  have hSha_fix : Lantern.Proofs.X86_64.lantern_sha256_short.fixEnv eSha := by
    have hdisp_eq : cryptoShaBase - (shaShortBase + 56#64) = dispCrypto := by
      dsimp only [cryptoShaBase, shaShortBase, dispCrypto]; exact bv_disp_sha _
    have hfetch_sha : eSha.fetch = fetchWithSha
        (fetchAt (shaShortBytes (cryptoShaBase - (eSha.base + 56#64)))
          (shaShortInstrAt (cryptoShaBase - (eSha.base + 56#64))) eSha.base) cryptoShaBase := by
      dsimp only [eSha, mkShaEnv]; rw [← hdisp_eq]
    have hload_sha : eSha.loaded = (fun mem =>
        bytesLoaded (shaShortBytes (cryptoShaBase - (eSha.base + 56#64))) eSha.base mem ∧
        Crypto.X86_64.ImageLoaded cryptoShaBase mem) := by
      dsimp only [eSha, mkShaEnv]; rw [← hdisp_eq]
    refine ⟨rfl, rfl, heSha_top, cryptoShaBase, hcn2, ?_, ?_, hcanonC, ?_, hfetch_sha, hload_sha⟩
    · rw [heSha_base]; omega
    · rw [heSha_base, heSha_ts, shaImage_size]; omega
    · rw [heSha_base, hdisp_eq]; decide
  have hcodeSha_sub : ∀ p, Lantern.Proofs.X86_64.Contract.code eSha p →
      Lantern.Proofs.X86_64.Contract.code e p := by
    intro p hp
    unfold Lantern.Proofs.X86_64.Contract.code at hp ⊢
    change (p - shaShortBase).toNat < 80 + 1200 at hp
    have hpe : p - e.base = 48#64 + (p - shaShortBase) := bv_sub_add_48 p e.base
    have hadd_nat : (48#64 + (p - shaShortBase)).toNat = 48 + (p - shaShortBase).toNat := by
      rw [BitVec.toNat_add, show (48#64 : Val).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [hpe, hadd_nat]; omega
  have hlow_sha_eq : stackLow eSha = stackLow e := by
    unfold stackLow
    dsimp only [eSha, mkShaEnv]
    rw [hrsp5_eq, hbound]
    exact bv_rsp_stackLow_656 _
  have hstkSha_sub : ∀ p, stack eSha p → stack e p := by
    intro p hp
    unfold stack at hp ⊢
    rw [hlow_sha_eq] at hp
    change (p - stackLow e).toNat < 656 at hp
    rw [hbound]
    omega
  have hs5_ret : s5.mem.readSize .q (s5.regs.get .rsp) = e.base + 21#64 := by
    rw [hmem5, show s4.regs.get .rsp - 8#64 = s5.regs.get .rsp from by rw [hrsp5]]
    rw [readSize_q_writeN_self _ _ _ hfit_s5rsp, hpc4]
    exact bv_ret_16_5_21 _
  have hs5_out_slot : s5.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = BitVec.ofNat 64 a.out := by
    have hfit24 : Fits (e.cpu.regs.get .rsp - 24#64).toNat 8 := by
      rw [addr_sub_eq _ 24 (by omega)]; unfold Fits; omega
    have hs5_24 : ∀ j < 8, s5.mem.read ((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j) =
        s2.mem.read ((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j) := by
      intro j hj
      rw [hmem5, hmem4, hmem3]
      have hfit_s4rsp8 : Fits (s4.regs.get .rsp - 8#64).toNat 8 := by
        rw [← hrsp5]; exact hfit_s5rsp
      apply writeN_read_at_of_within hfit_s4rsp8 (le_refl 8)
      unfold Within
      rw [show (s4.regs.get .rsp - 8#64).toNat = (e.cpu.regs.get .rsp).toNat - 32 from by
        rw [hrsp4_eq, bv_rsp_sub_24_8]
        exact addr_sub_eq _ 32 (by omega)]
      have hj_nat : ((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j).toNat =
          (e.cpu.regs.get .rsp).toNat - 24 + j := by
        rw [BitVec.toNat_add, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hj_nat]; omega
    rw [readSize_q_congr hfit24 hs5_24, hmem2, hrsp1, readSize_q_writeN_self _ _ _ (by
      rw [hrsp1] at hfit_s1rsp; exact hfit_s1rsp)]
    rw [hrg1 _ (by decide), harg_out]
  have hShaEnt : shaShortSpec.entry s5.mem.read shaArgs := sha256Short_entry s5.mem.read a hent
  have hShaAdm : Lantern.X86_64.lantern_sha256_short.machine.admissible eSha s5.mem.read shaArgs := by
    refine ⟨hSha_fix, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := ⟨hloadSha5, hloadCrypto5⟩
        live := hlive5
        pc := by simpa [eSha, mkShaEnv, shaShortBase] using hpc5
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.Sha256Short.argsList]
        argFit := fun x hx => by
          simp only [Lantern.Reference.Sha256Short.argsList, shaArgs, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · have hf := hent.1; unfold Fits at hf; omega
          · decide
          · have hf := hent.2.2.1; unfold Fits at hf; omega
        argValues := fun i hi => by
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            simp only [Lantern.Reference.Sha256Short.argsList, List.length_cons, List.length_nil] at hi
            omega
          rcases hi3 with rfl | rfl | rfl
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList, sysvArgRegs] using
              hs5_args .rdi (by simp [sysvArgRegs])
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList, sysvArgRegs] using
              hs5_args .rsi (by simp [sysvArgRegs])
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList, sysvArgRegs] using
              hs5_args .rdx (by simp [sysvArgRegs])
        direction := hdf5_eq
        aligned := by
          change (s5.regs.get .rsp).toNat % 16 = 8
          rw [hrsp5_eq, addr_sub_eq _ 32 (by omega)]
          omega
        stackFits := by
          change 656 ≤ (s5.regs.get .rsp).toNat + 8 ∧ (s5.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
          rw [hrsp5_eq, addr_sub_eq _ 32 (by omega)]
          omega
        returnCanonical := by
          change canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true
          rw [hs5_ret]
          exact bytesLoaded_canonical_at hloadCaller 21 (by decide)
        stackApart := fun p hp =>
          ⟨fun hc => (hadm.stackApart p (hstkSha_sub p hp)).1 (hcodeSha_sub p hc),
           (hadm.stackApart p (hstkSha_sub p hp)).2.1,
           (hadm.stackApart p (hstkSha_sub p hp)).2.2⟩
        dataApart := fun p hw hc => hadm.dataApart p hw (hcodeSha_sub p hc)
        codePerm := fun p hc => hadm.codePerm p (hcodeSha_sub p hc)
        stackPerm := fun p hp => hadm.stackPerm p (hstkSha_sub p hp)
        readPerm := fun p hr => hadm.readPerm p hr
        writePerm := fun p hw => hadm.writePerm p hw }

  -- Invoke `lantern_sha256_short.equal`
  obtain ⟨⟨fSha, runSha, trSha, hrunSha, hclSha, rfl⟩, hAllSha⟩ :=
    Lantern.X86_64.lantern_sha256_short.equal eSha s5.mem.read shaArgs hShaEnt hShaAdm
  obtain ⟨hGuarSha, hRetSha⟩ := hAllSha fSha (project eSha fSha trSha) ⟨trSha, hrunSha, hclSha, rfl⟩

  have hpc_sha : fSha.rip = e.base + 21#64 := by
    have := hRetSha.1; dsimp only [eSha, mkShaEnv] at this; rw [this, hs5_ret]
  have hlive_sha : fSha.ms = none := Run.closes_live_of_rip_ne e.base hcb hrunSha hclSha hpc_sha
  have hrsp_sha : fSha.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    have := hRetSha.2.1; dsimp only [eSha, mkShaEnv] at this; rw [this, hrsp5_eq]; exact bv_rsp_sub_32_add_8 _
  have hdf_sha : fSha.flags.df = false := hRetSha.2.2.2

  have hsha_out_pres : ∀ p, ¬Within a.out 32 p → ¬stack eSha p → fSha.mem.read p = s5.mem.read p :=
    fun p hnw hns => hGuarSha.unchanged p hnw (fun h => h) hns
  have hfsha_outside_stack_out (p : Val) (hnw : ¬Within a.out 32 p) (hns : ¬stack e p) :
      fSha.mem.read p = e.cpu.mem.read p :=
    (hsha_out_pres p hnw (fun hs => hns (hstkSha_sub p hs))).trans (hs5_outside_stack p hns)
  have hloadCaller_sha : bytesLoaded (linkedBytes dispSha) e.base fSha.mem :=
    bytesLoaded_preserved (fun p hp => hfsha_outside_stack_out p
      (fun hw => hadm.dataApart p hw (hcode_in_caller p (by rw [linkedBytes_size] at hp; exact hp)))
      (fun hs => (hadm.stackApart p hs).1 (hcode_in_caller p (by rw [linkedBytes_size] at hp; exact hp))))
      hloadCaller
  have hfsha_read_kzg : ∀ p, shaShortSpec.readable s5.mem.read shaArgs p → s5.mem.read p = m p := by
    intro p hp
    have hns : ¬stack e p := fun hs => (hadm.stackApart p hs).2.1 hp
    rw [hs5_outside_stack p hns, hadm.memory p]

  -- Post-call steps: i21, i25, i28, i30, i34 (opaque states)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step i21 fSha := ⟨_, rfl⟩
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrsi7, hrg7⟩ := step_i21 fSha hlive_sha
  rw [← hs7_def] at hlive7 hmem7 hrip7 hdf7 hrsi7 hrg7
  have hf21 : e.fetch fSha = some i21 := hfetch_step fSha 21 i21 hloadCaller_sha hpc_sha rfl (by decide)
  have hpc7 : s7.rip = e.base + BitVec.ofNat 64 25 := by rw [hrip7, hpc_sha]; exact bv_pc_21_4 _
  have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 a.out := by
    rw [hrsi7, hrsp_sha]
    have hfit24 : Fits (e.cpu.regs.get .rsp - 24#64).toNat 8 := by
      rw [addr_sub_eq _ 24 (by omega)]; unfold Fits; omega
    have hmem_eq : ∀ j < 8, fSha.mem.read ((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j) =
        s5.mem.read ((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j) := by
      intro j hj
      apply hsha_out_pres
      · intro hw; apply (hadm.stackApart _ _).2.2 hw
        apply hstk_in
        · rw [BitVec.toNat_add, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [BitVec.toNat_add, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · intro hst
        unfold stack stackLow at hst
        change (_ - (s5.regs.get .rsp + 8 - BitVec.ofNat 64 656)).toNat < 656 at hst
        rw [show s5.regs.get .rsp + 8 - BitVec.ofNat 64 656 = e.cpu.regs.get .rsp - 680#64 from by
          rw [hrsp5_eq]; exact bv_rsp_stackLow_656_680 _] at hst
        have hsub : (((e.cpu.regs.get .rsp - 24#64) + BitVec.ofNat 64 j) -
            (e.cpu.regs.get .rsp - 680#64)).toNat = 656 + j := by
          rw [bv_rsp_24_j_680, BitVec.toNat_add, show (656#64 : Val).toNat = 656 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hst; omega
    rw [readSize_q_congr hfit24 hmem_eq, hs5_out_slot]

  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step i25 s7 := ⟨_, rfl⟩
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hrg8⟩ := step_i25 s7 hlive7
  rw [← hs8_def] at hlive8 hmem8 hrip8 hdf8 hrg8
  have hf25 : e.fetch s7 = some i25 := hfetch_step s7 25 i25 (hmem7 ▸ hloadCaller_sha) hpc7 rfl (by decide)
  have hpc8 : s8.rip = e.base + BitVec.ofNat 64 28 := by rw [hrip8, hpc7]; exact bv_add_off _ 25 3 28 rfl
  have hfit_out1 : Fits (BitVec.ofNat 64 a.out : Val).toNat 1 := by
    have := hent.2.2.1; unfold Fits at *; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hloadCaller8 : bytesLoaded (linkedBytes dispSha) e.base s8.mem := by
    refine bytesLoaded_preserved (fun p hp => ?_) hloadCaller_sha
    rw [hmem8, hmem7, hs7_rsi]
    apply writeN_read_at_of_within hfit_out1 (by omega)
    intro hw
    have hw' : Within a.out 32 p := by
      unfold Within at hw ⊢
      have ha : (BitVec.ofNat 64 a.out : Val).toNat = a.out := by
        have := hent.2.2.1; unfold Fits at *; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ha] at hw; omega
    exact hadm.dataApart p hw' (hcode_in_caller p (by rw [linkedBytes_size] at hp; exact hp))

  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = X86.step i28 s8 := ⟨_, rfl⟩
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hrax9, hrg9⟩ := step_i28 s8 hlive8
  rw [← hs9_def] at hlive9 hmem9 hrip9 hdf9 hrax9 hrg9
  have hf28 : e.fetch s8 = some i28 := hfetch_step s8 28 i28 hloadCaller8 hpc8 rfl (by decide)
  have hpc9 : s9.rip = e.base + BitVec.ofNat 64 30 := by rw [hrip9, hpc8]; exact bv_add_off _ 28 2 30 rfl

  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step i30 s9 := ⟨_, rfl⟩
  obtain ⟨hlive10, hmem10, hrip10, hdf10, hrsp10, hrg10⟩ := step_i30 s9 hlive9
  rw [← hs10_def] at hlive10 hmem10 hrip10 hdf10 hrsp10 hrg10
  have hf30 : e.fetch s9 = some i30 := hfetch_step s9 30 i30 (hmem9 ▸ hloadCaller8) hpc9 rfl (by decide)
  have hpc10 : s10.rip = e.base + BitVec.ofNat 64 34 := by rw [hrip10, hpc9]; exact bv_add_off _ 30 4 34 rfl

  have hrsp10_eq : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrsp10, hrg9 _ (by decide), hrg8, hrg7 _ (by decide), hrsp_sha]; exact bv_rsp_sub_24_add_24 _
  have hs10_mem_out_eq : ∀ p, ¬Within a.out 32 p → ¬stack e p → s10.mem.read p = e.cpu.mem.read p := by
    intro p hnw hns
    rw [hmem10, hmem9, hmem8, hmem7, hs7_rsi]
    have h1 : (fSha.mem.writeN (addr a.out) 1#64 1).read p = fSha.mem.read p :=
      writeN_read_outside_within fSha.mem 1#64 1 a.out
        (by have := hent.2.2.1; unfold Fits at *; omega) p
        (fun hw => hnw (by unfold Within at hw ⊢; omega))
    exact h1.trans (hfsha_outside_stack_out p hnw hns)
  have hs10_ret_eq : s10.mem.readSize .q (s10.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp10_eq]
    have hfit0 : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
    apply readSize_q_congr hfit0
    intro j hj
    let pj : Val := e.cpu.regs.get .rsp + BitVec.ofNat 64 j
    have hpj_nat : pj.toNat = (e.cpu.regs.get .rsp).toNat + j := by
      dsimp only [pj]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hpj_stk : stack e pj := hstk_in pj (by omega) (by omega)
    have hnw_pj : ¬Within a.out 32 pj := fun hw => (hadm.stackApart pj hpj_stk).2.2 hw
    have hns_sha_pj : ¬stack eSha pj := by
      intro hst
      unfold stack stackLow at hst
      dsimp only [eSha, mkShaEnv] at hst
      rw [hrsp5_eq] at hst
      exact bv_rsp_j_not_stackSha (e.cpu.regs.get .rsp) j hj hst
    have h1 : s10.mem.read pj = fSha.mem.read pj := by
      rw [hmem10, hmem9, hmem8, hmem7, hs7_rsi]
      exact writeN_read_outside_within fSha.mem 1#64 1 a.out
        (by have := hent.2.2.1; unfold Fits at *; omega) pj
        (fun hw => hnw_pj (by unfold Within at hw ⊢; omega))
    have h2 : fSha.mem.read pj = s5.mem.read pj := hsha_out_pres pj hnw_pj hns_sha_pj
    have h3 : s5.mem.read pj = s2.mem.read pj := by
      rw [hmem5, hmem4, hmem3]
      have hfit_s4rsp8 : Fits (s4.regs.get .rsp - 8#64).toNat 8 := by rw [← hrsp5]; exact hfit_s5rsp
      apply writeN_read_at_of_within hfit_s4rsp8 (le_refl 8)
      unfold Within
      rw [show (s4.regs.get .rsp - 8#64).toNat = (e.cpu.regs.get .rsp).toNat - 32 from by
        rw [hrsp4_eq, bv_rsp_sub_24_8]; exact addr_sub_eq _ 32 (by omega)]
      omega
    have h4 : s2.mem.read pj = e.cpu.mem.read pj := by
      rw [hmem2, ← hmem1]
      apply writeN_read_at_of_within hfit_s1rsp (le_refl 8)
      unfold Within
      rw [hrsp1, addr_sub_eq _ 24 (by omega)]
      omega
    exact h1.trans (h2.trans (h3.trans h4))
  have hcan_ret : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
    rw [hs10_ret_eq]; exact hadm.returnCanonical

  obtain ⟨f, hf_def⟩ : ∃ f, f = X86.step i34 s10 := ⟨_, rfl⟩
  obtain ⟨hlivef, hmemf, hripf, hdff, hrspf, hrgf⟩ := step_i34 s10 hlive10 hcan_ret
  rw [← hf_def] at hlivef hmemf hripf hdff hrspf hrgf
  have hf34 : e.fetch s10 = some i34 := hfetch_step s10 34 i34 (hmem10 ▸ hmem9 ▸ hloadCaller8) hpc10 rfl (by decide)

  -- Assemble full `Run` and `closes`
  let preTr : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i11), (s4.rip, i16 dispSha)]
  let postTr : List (Val × Instr) :=
    [(fSha.rip, i21), (s7.rip, i25), (s8.rip, i28), (s9.rip, i30), (s10.rip, i34)]
  let tr : List (Val × Instr) := preTr ++ (trSha ++ postTr)
  have hrun_sha_lifted : Run e.fetch s5 trSha fSha := by
    rw [hfetch_eq]; exact Run.lift_combined e.base hrunSha
  have hrun_post : Run e.fetch fSha postTr f :=
    .step hlive_sha hf21 (hs7_def ▸ .step hlive7 hf25 (hs8_def ▸ .step hlive8 hf28
      (hs9_def ▸ .step hlive9 hf30 (hs10_def ▸ .step hlive10 hf34 (hf_def ▸ .nil f)))))
  have hrun_pre : Run e.fetch e.cpu preTr s5 :=
    .step hadm.live hf0 (hs1_def ▸ .step hlive1 hf1 (hs2_def ▸ .step hlive2 hf2
      (hs3_def ▸ .step hlive3 hf3 (hs4_def ▸ .step hlive4 hf4 (hs5_def ▸ .nil s5)))))
  have hrun_all : Run e.fetch e.cpu tr f :=
    Run.append hrun_pre (Run.append hrun_sha_lifted hrun_post)
  have hcl_post : closes 0 postTr = true := by
    dsimp only [postTr, closes, isReturn, isCall, i21, i25, i28, i30, i34]; rfl
  have hcl_all : closes 0 tr = true := by
    dsimp only [tr, preTr]
    simp only [List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) hclSha hcl_post

  -- Result proof (`LANTERN_OK` and `HoldsBytes ... versionedHashBytes`)
  have hf_rax : f.regs.get .rax = 0#64 := by
    rw [hrgf _ (by decide), hrg10 _ (by decide), hrax9]
  have hf_mem_byte0 : f.mem.read (addr a.out) = 0x01#8 := by
    rw [hmemf, hmem10, hmem9, hmem8, hmem7, hs7_rsi]
    change (fSha.mem.writeN (addr a.out) 1#64 1).read (addr (a.out + 0)) = 0x01#8
    rw [writeN_read_inside fSha.mem 1#64 1 a.out
      (by have := hent.2.2.1; unfold Fits at *; omega) 0 (by omega)]
    rfl
  have hf_mem_rest : ∀ i, 1 ≤ i → i < 32 → f.mem.read (addr (a.out + i)) = fSha.mem.read (addr (a.out + i)) := by
    intro i hi1 hi2
    rw [hmemf, hmem10, hmem9, hmem8, hmem7, hs7_rsi]
    apply writeN_read_at_of_within hfit_out1 (by omega)
    unfold Within
    have ha : (BitVec.ofNat 64 a.out : Val).toNat = a.out := by
      have := hent.2.2.1; unfold Fits at *; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hai : (addr (a.out + i)).toNat = a.out + i := by
      have := hent.2.2.1; unfold Fits at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ha, hai]; omega
  have hsha_digest_eq : Sha256Short.sha256Digest s5.mem.read shaArgs =
      Sha256Short.sha256Digest m ⟨a.kzg_commitment, 48, a.out⟩ := by
    unfold Sha256Short.sha256Digest
    congr 2
    unfold bytesAt
    apply congrArg ByteArray.mk; apply congrArg List.toArray; apply List.ext_getElem
    · dsimp only [shaArgs]; simp [List.length_map, List.length_range]
    · intro i hi1 _
      have hi48 : i < 48 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      unfold byteAt
      apply UInt8.eq_of_toBitVec_eq
      exact hfsha_read_kzg _ (by
        change Within a.kzg_commitment 48 (addr (a.kzg_commitment + i))
        unfold Within
        have := hent.1; unfold Fits at *
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hvh_holds : HoldsBytes f.mem.read a.out (versionedHashBytes m a) := by
    apply holdsBytes_versionedHash_of_sha256_patch m fSha.mem.read f.mem.read a
    · rw [← hsha_digest_eq]; exact hGuarSha.result.2
    · exact hf_mem_byte0
    · exact hf_mem_rest

  -- Trace decomposition (`observe_append`)
  let obsPre := observe e.cpu (preTr.map Prod.snd)
  let obsSha := observe s5 (trSha.map Prod.snd)
  let obsPost := observe fSha (postTr.map Prod.snd)
  have hrun_sha_mid : s5 = List.foldl (fun acc x => X86.step x acc) e.cpu (preTr.map Prod.snd) := by
    simp [preTr, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  have hrun_fsha_mid : fSha = List.foldl (fun acc x => X86.step x acc) s5 (trSha.map Prod.snd) :=
    (run_foldl_eq hrunSha).symm
  have hobs_all : observe e.cpu (tr.map Prod.snd) = obsPre ++ obsSha ++ obsPost := by
    dsimp only [tr, obsPre, obsSha, obsPost]
    rw [List.map_append, List.map_append, observe_append, observe_append,
      ← hrun_sha_mid, ← hrun_fsha_mid, List.append_assoc]

  have hobsPre_eq : obsPre =
      [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i11), (s4, i16 dispSha)] := by
    simp only [obsPre, preTr, observe, List.map_cons, List.map_nil, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def]
  have hobsPost_eq : obsPost =
      [(fSha, i21), (s7, i25), (s8, i28), (s9, i30), (s10, i34)] := by
    simp only [obsPost, postTr, observe, List.map_cons, List.map_nil, ← hs7_def, ← hs8_def, ← hs9_def, ← hs10_def]
    rfl
  have hrd_pre : dataBytes e false obsPre = [] := by
    rw [hobsPre_eq]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i4, i8, i11, i16]
  have hwr_pre : dataBytes e true obsPre = [] := by
    have hstk_s1 : ∀ j < 8, stack e (s1.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; apply hstk_in
      · rw [BitVec.toNat_add, hrsp1, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, hrsp1, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hstk_s4 : ∀ j < 8, stack e (s4.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
      intro j hj; apply hstk_in
      · rw [BitVec.toNat_add, show s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 32#64 from by
          rw [hrsp4_eq]; exact bv_rsp_sub_24_8 _, addr_sub_eq _ 32 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, show s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 32#64 from by
          rw [hrsp4_eq]; exact bv_rsp_sub_24_8 _, addr_sub_eq _ 32 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hobsPre_eq]
    have ha1 : dataBytes e true [(e.cpu, i0)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0]
    have ha2 : dataBytes e true [(s1, i4)] = [] := by
      have h_acc : accessOf i4 s1 = [⟨true, s1.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      dsimp only [dataBytes, accessList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h_acc, List.filter_cons,
        List.filter_nil, beq_self_eq_true]
      exact filter_stack_range_eq_nil e (s1.regs.get .rsp) 8 hstk_s1
    have ha3 : dataBytes e true [(s2, i8)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i8]
    have ha4 : dataBytes e true [(s3, i11)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i11]
    have ha5 : dataBytes e true [(s4, i16 dispSha)] = [] := by
      dsimp only [dataBytes, accessList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf, dataAccesses,
        i16, Option.getD_some, List.filter_cons, List.filter_nil, beq_self_eq_true]
      exact filter_stack_range_eq_nil e (s4.regs.get .rsp - 8#64) 8 hstk_s4
    change dataBytes e true ([(e.cpu, i0)] ++ [(s1, i4)] ++ [(s2, i8)] ++ [(s3, i11)] ++ [(s4, i16 dispSha)]) = []
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, ha1, ha2, ha3, ha4, ha5]
    rfl

  have hrd_post : dataBytes e false obsPost = [] := by
    have hstk_fsha : ∀ j < 8, stack e (fSha.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; apply hstk_in
      · rw [BitVec.toNat_add, hrsp_sha, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, hrsp_sha, addr_sub_eq _ 24 (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hstk_s10 : ∀ j < 8, stack e (s10.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; apply hstk_in
      · rw [BitVec.toNat_add, hrsp10_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, hrsp10_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hobsPost_eq]
    have hb1 : dataBytes e false [(fSha, i21)] = [] := by
      have h_acc : accessOf i21 fSha = [⟨false, fSha.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      dsimp only [dataBytes, accessList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h_acc, List.filter_cons,
        List.filter_nil, beq_self_eq_true]
      exact filter_stack_range_eq_nil e (fSha.regs.get .rsp) 8 hstk_fsha
    have hb2 : dataBytes e false [(s7, i25)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i25]
    have hb3 : dataBytes e false [(s8, i28)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i28]
    have hb4 : dataBytes e false [(s9, i30)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i30]
    have hb5 : dataBytes e false [(s10, i34)] = [] := by
      dsimp only [dataBytes, accessList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf, dataAccesses,
        i34, Option.getD_some, List.filter_cons, List.filter_nil, beq_self_eq_true]
      exact filter_stack_range_eq_nil e (s10.regs.get .rsp) 8 hstk_s10
    change dataBytes e false (([(fSha, i21)] : List (Cpu × Instr)) ++ [(s7, i25)] ++ [(s8, i28)] ++ [(s9, i30)] ++ [(s10, i34)]) = []
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, hb1, hb2, hb3, hb4, hb5]
    rfl
  have hwr_post : dataBytes e true obsPost = [addr a.out] := by
    have hns_out : ¬stack e (addr a.out) := fun hs => (hadm.stackApart _ hs).2.2 (by
      change Within a.out 32 (addr a.out)
      unfold Within; have := hent.2.2.1; unfold Fits at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hnc_out : ¬Lantern.Proofs.X86_64.Contract.code e (addr a.out) := hadm.dataApart _ (by
      change Within a.out 32 (addr a.out)
      unfold Within; have := hent.2.2.1; unfold Fits at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have h_acc25 : accessOf i25 s7 = [⟨true, addr a.out, 1⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs7_rsi]
    have hc1 : dataBytes e true [(fSha, i21)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    have hc2 : dataBytes e true [(s7, i25)] = [addr a.out] := by
      dsimp only [dataBytes, accessList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h_acc25,
        List.filter_cons, List.filter_nil, beq_self_eq_true]
      simp [DataAccess.addresses, hns_out, hnc_out]
    have hc3 : dataBytes e true [(s8, i28)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    have hc4 : dataBytes e true [(s9, i30)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    have hc5 : dataBytes e true [(s10, i34)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses]
    have hsplit : obsPost = ([(fSha, i21)] : List (Cpu × Instr)) ++ [(s7, i25)] ++ [(s8, i28)] ++ [(s9, i30)] ++ [(s10, i34)] := by
      rw [hobsPost_eq]; rfl
    rw [hsplit, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, hc1, hc2, hc3, hc4, hc5]
    rfl

  have hfilter_sha (b : Bool) :
      dataBytes e b obsSha =
        (dataBytes eSha b obsSha).filter
          (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) := by
    dsimp only [dataBytes]
    rw [List.filter_filter]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hse : stack e p <;> by_cases hce : Lantern.Proofs.X86_64.Contract.code e p
    · simp [hse, hce]
    · simp [hse, hce]
    · simp [hse, hce]
    · simp [hse, hce, mt (hstkSha_sub p) hse, mt (hcodeSha_sub p) hce]

  have hreads_eq : (project e f tr).reads =
      (project eSha fSha trSha).reads.filter
        (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) := by
    dsimp only [project]
    rw [hobs_all, dataBytes_append, dataBytes_append, hrd_pre, hrd_post, List.nil_append, List.append_nil]
    exact hfilter_sha false
  have hwrites_eq : (project e f tr).writes =
      (project eSha fSha trSha).writes.filter
        (fun p => !decide (stack e p) && !decide (Lantern.Proofs.X86_64.Contract.code e p)) ++
      [addr a.out] := by
    dsimp only [project]
    rw [hobs_all, dataBytes_append, dataBytes_append, hwr_pre, List.nil_append, hwr_post]
    rw [hfilter_sha true]
    rfl

  have hcalls_pre : calls e obsPre = ["lantern_sha256_short"] := by
    rw [hobsPre_eq]
    have htarget : s4.rip + BitVec.ofNat 64 5 + dispSha = e.base + 48#64 := by
      rw [hpc4]; dsimp only [dispSha]; exact bv_disp_call _
    simp only [calls, List.filterMap_cons, List.filterMap_nil, callName, i0, i4, i8, i11, i16]
    rw [htarget, hcn1]
  have hcalls_post : calls e obsPost = [] := by
    rw [hobsPost_eq]
    dsimp only [calls, List.filterMap, callName, i21, i25, i28, i30, i34]
  have hcalls_sha : calls e obsSha = calls eSha obsSha := rfl
  have hcalls_eq : (project e f tr).calls = "lantern_sha256_short" :: (project eSha fSha trSha).calls := by
    dsimp only [project]
    rw [hobs_all, calls_append, calls_append, hcalls_pre, hcalls_post, List.append_nil, hcalls_sha]
    rfl

  have hsteps_eq : (project e f tr).steps = 10 + (project eSha fSha trSha).steps := by
    dsimp only [project, tr, preTr, postTr]
    simp [List.length_append]
    omega

  have hstack_le : (project e f tr).stack ≤ 688 := by
    dsimp only [project]
    rw [hobs_all]
    apply stackUse_le_of_all
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [obsPre, preTr, observe, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 688
        rw [bv_rsp_add_8_sub_self]; decide
      · rw [← hs1_def]
        change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 688
        rw [hrsp1, bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs1_def, ← hs2_def]
        change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 688
        rw [hrg2, hrsp1, bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs1_def, ← hs2_def, ← hs3_def]
        change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 688
        rw [hrg3 _ (by decide), hrg2, hrsp1,
          bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def]
        change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 688
        rw [hrsp4_eq, bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
    · have hsha_stk : (s5.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
        have h1 := hGuarSha.stack
        dsimp only [project, stackUse, shaShortSpec] at h1
        have hmem_fold : ∀ (l : List (Cpu × Instr)) (init : Nat),
            x ∈ l → (s5.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤
              l.foldl (fun acc y => max acc (eSha.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat) init := by
          intro l init hxl
          induction l generalizing init with
          | nil => cases hxl
          | cons hd tl ih =>
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hxl with rfl | htl
            · have hge : ∀ (ys : List (Cpu × Instr)) (a0 : Nat), a0 ≤ ys.foldl (fun acc y => max acc (eSha.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat) a0 := by
                intro ys
                induction ys with
                | nil => intro a0; exact le_refl a0
                | cons _ _ ihy => intro a0; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihy _)
              exact le_trans (le_max_right _ _) (hge tl _)
            · exact ih _ htl
        exact le_trans (hmem_fold obsSha 0 hx) h1
      have hdiff : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp) =
          32#64 + (s5.regs.get .rsp + 8 - x.1.regs.get .rsp) := by
        rw [hrsp5_eq]; exact bv_stk_diff (e.cpu.regs.get .rsp) (x.1.regs.get .rsp)
      rw [hdiff, BitVec.toNat_add, show (32#64 : Val).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [obsPost, postTr, observe, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - fSha.regs.get .rsp).toNat ≤ 688
        rw [hrsp_sha, bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs7_def]
        change (e.cpu.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 688
        rw [hrg7 _ (by decide), hrsp_sha,
          bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs7_def, ← hs8_def]
        change (e.cpu.regs.get .rsp + 8 - s8.regs.get .rsp).toNat ≤ 688
        rw [hrg8, hrg7 _ (by decide), hrsp_sha,
          bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs7_def, ← hs8_def, ← hs9_def]
        change (e.cpu.regs.get .rsp + 8 - s9.regs.get .rsp).toNat ≤ 688
        rw [hrg9 _ (by decide), hrg8, hrg7 _ (by decide), hrsp_sha,
          bv_rsp_add_8_sub_24 (e.cpu.regs.get .rsp)]; decide
      · rw [← hs7_def, ← hs8_def, ← hs9_def, ← hs10_def]
        change (e.cpu.regs.get .rsp + 8 - s10.regs.get .rsp).toNat ≤ 688
        rw [hrsp10_eq, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 from by bv_omega]; decide

  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
    { result := ⟨by dsimp only [project]; rw [hf_rax]; rfl, hvh_holds⟩
      writes := fun p hp => by
        rw [hwrites_eq, List.mem_append, List.mem_filter, List.mem_singleton] at hp
        rcases hp with ⟨hp, _⟩ | rfl
        · exact Or.inl (by rcases hGuarSha.writes p hp with hw | hrf; exact hw; cases hrf)
        · exact Or.inl (by
            change Within a.out 32 (addr a.out)
            unfold Within; have := hent.2.2.1; unfold Fits at *
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      reads := fun p hp => by
        rw [hreads_eq, List.mem_filter] at hp
        rcases hGuarSha.reads p hp.1 with hr | hw | hrf
        · exact Or.inl hr
        · exact Or.inr (Or.inl hw)
        · cases hrf
      unchanged := fun p hnw _ hns => by
        change f.mem.read p = m p
        rw [hmemf, hs10_mem_out_eq p hnw hns, hadm.memory p]
      rollback := fun _ p hp => by cases hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        rw [hcalls_eq, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · decide
        · have hc_sha := hGuarSha.calls c hc'
          dsimp only [shaShortSpec, Lantern.Reference.Sha256Short.spec] at hc_sha
          rcases List.mem_singleton.mp hc_sha with rfl
          decide
      stack := hstack_le
      steps := by
        rw [hsteps_eq]
        have hstep_sha : (project eSha fSha trSha).steps ≤
            Lantern.X86_64.lantern_sha256_short.stepBound m ⟨a.kzg_commitment, 48, a.out⟩ := hGuarSha.steps
        unfold stepBound; omega
      effects := rfl }

  have hret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripf, hs10_ret_eq]
    · rw [hrspf, hrsp10_eq]; rfl
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rsi : g ≠ .rsi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rdx : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hrgf g hne_rsp, hrg10 g hne_rsp, hrg9 g hne_rax, hrg8, hrg7 g hne_rsi]
      have hsha_g := hRetSha.2.2.1 g hg
      change fSha.regs.get g = s5.regs.get g at hsha_g
      rw [hsha_g, hrg5 g hne_rsp, hrg4 g hne_rsi, hrg3 g hne_rdx, hrg2, hrg1 g hne_rsp]
    · rw [hdff, hdf10, hdf9, hdf8, hdf7, hdf_sha]

  exact ⟨tr, f, hrun_all, hcl_all, hguar, hret,
    s5, fSha, trSha, hShaAdm, hShaEnt, hrunSha, hclSha,
    hpc5, hrsp5_eq, hdf5_eq, hs5_args, hfsha_read_kzg,
    hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨tr, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hpubMem hex1 hex2
  change Env at e1 e2
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, s5_1, fSha1, trSha1,
      hShaAdm1, hShaEnt1, hrunSha1, hclSha1, hpc1, hrsp1, hdf1, hargs1, hread1,
      hrd1, hwr1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e1 m1 a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, s5_2, fSha2, trSha2,
      hShaAdm2, hShaEnt2, hrunSha2, hclSha2, hpc2, hrsp2, hdf2, hargs2, hread2,
      hrd2, hwr2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e2 m2 a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, hargs⟩
  have hSameSha : Lantern.X86_64.lantern_sha256_short.machine.samePublic
      (mkShaEnv e1 s5_1) (mkShaEnv e2 s5_2) := by
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only [mkShaEnv]; rw [hbase]
    · dsimp only [mkShaEnv]; rw [hpc1, hpc2, hbase]
    · dsimp only [mkShaEnv]; rw [hrsp1, hrsp2, hrsp]
    · dsimp only [mkShaEnv]; rw [hdf1, hdf2]
    · intro g hg
      dsimp only [mkShaEnv]
      rw [hargs1 g hg, hargs2 g hg]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact hargs g hg
  have hMemSha : ∀ p, shaShortSpec.readable s5_1.mem.read ⟨a.kzg_commitment, 48, a.out⟩ p →
      ¬shaShortSpec.secret s5_1.mem.read ⟨a.kzg_commitment, 48, a.out⟩ p →
      s5_1.mem.read p = s5_2.mem.read p := by
    intro p hp hns
    rw [hread1 p hp, hread2 p hp]
    exact hpubMem p hp hns
  obtain ⟨hShaRd, hShaWr, hShaCalls, _, hShaSteps⟩ :=
    Lantern.X86_64.lantern_sha256_short.publicTrace
      (mkShaEnv e1 s5_1) (mkShaEnv e2 s5_2) s5_1.mem.read s5_2.mem.read
      ⟨a.kzg_commitment, 48, a.out⟩ fSha1 fSha2
      (project (mkShaEnv e1 s5_1) fSha1 trSha1)
      (project (mkShaEnv e2 s5_2) fSha2 trSha2)
      hShaEnt1 hShaEnt2 hShaAdm1 hShaAdm2 hSameSha hMemSha
      ⟨trSha1, hrunSha1, hclSha1, rfl⟩ ⟨trSha2, hrunSha2, hclSha2, rfl⟩
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e1 p) && !decide (Lantern.Proofs.X86_64.Contract.code e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (Lantern.Proofs.X86_64.Contract.code e2 p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (Lantern.Proofs.X86_64.Contract.code e1 p) =
        decide (Lantern.Proofs.X86_64.Contract.code e2 p) := by
      rw [decide_eq_decide]; simp [Lantern.Proofs.X86_64.Contract.code, hbase, htext]
    rw [hs, hc]
  rw [hp1, hp2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd1, hrd2, hShaRd]; exact hfilt_eq _
  · rw [hwr1, hwr2, hShaWr, hfilt_eq _]
  · rw [hcalls1, hcalls2, hShaCalls]
  · rw [heff1, heff2]
  · rw [hsteps1, hsteps2, hShaSteps]

section Witness

private def wBase : Val := 0x100000#64
private def wShaShortBase : Val := wBase + 48#64
private def wCryptoShaBase : Val := wBase + 128#64
private def wArgs : Args := ⟨0x200000, 0x210000⟩
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200
  exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) =
      Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) := rfl

private def mkTriCodeMem : Mem :=
  { bytes :=
      (List.finRange (linkedBytes dispSha).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes dispSha)[j.val].toNat)) ++
      (List.finRange (shaShortBytes dispCrypto).size).map
        (fun j => (wShaShortBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (shaShortBytes dispCrypto)[j.val].toNat)) ++
      (List.finRange wShaBytes.size).map
        (fun j => (wCryptoShaBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wShaBytes[j.val].toNat)) }

private def wMem : Mem :=
  mkTriCodeMem.writeSize .q wRsp wRet

private theorem find?_finRange_bytes_mem {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (ks : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ ks) :
    (ks.map (fun j => (base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 bytes[j.val].toNat))).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction ks with
  | nil => cases hk
  | cons a tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 a.val == base + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro ht
        apply heq; apply Fin.ext
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp ht)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at h1
        exact h1
      rw [hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  simp [canonical, hsh]

private theorem wMem_callerLoaded :
    bytesLoaded (linkedBytes dispSha) wBase wMem := by
  have hfit1 : wBase.toNat + (linkedBytes dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes dispSha) wBase mkTriCodeMem := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 35 := by simpa [linkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : (wBase : Val).toNat = 0x100000 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkTriCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]
      simp
  apply bytesLoaded_preserved _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wBase).toNat < 35 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 35 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem wMem_shaShortLoaded :
    bytesLoaded (shaShortBytes dispCrypto) wShaShortBase wMem := by
  have hfit2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ 2 ^ 64 := by
    rw [shaShortLinkedBytes_size]; decide
  have hload0 : bytesLoaded (shaShortBytes dispCrypto) wShaShortBase mkTriCodeMem := by
    refine ⟨hfit2, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 66 := by simpa [shaShortLinkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : (wShaShortBase : Val).toNat = 0x100030 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkTriCodeMem, List.append_assoc, List.find?_append]
      have hnone1 : ((List.finRange (linkedBytes dispSha).size).map
          (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes dispSha)[j.val].toNat))).find?
          (fun p => p.1 == wShaShortBase + BitVec.ofNat 64 k.val) = none := by
        rw [List.find?_eq_none]
        rintro ⟨a, v⟩ hm hbeq
        simp only [List.mem_map, List.mem_finRange, true_and] at hm
        rcases hm with ⟨j, hj⟩
        have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
        rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
        have hj35 : j.val < 35 := by simpa [linkedBytes_size] using j.isLt
        have hk66 : k.val < 66 := by simpa [shaShortLinkedBytes_size] using k.isLt
        have hb0 : (wBase : Val).toNat = 0x100000 := rfl
        have hs0 : (wShaShortBase : Val).toNat = 0x100030 := rfl
        have heq := congrArg BitVec.toNat hbeq
        rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hs0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
      rw [hnone1, find?_finRange_bytes_mem hfit2 _ k (List.mem_finRange k)]
      simp
  apply bytesLoaded_preserved _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wShaShortBase).toNat < 66 := by simpa [shaShortLinkedBytes_size] using hp
  change (p - (0x100000#64 + 48#64)).toNat < 66 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem wMem_cryptoLoaded :
    Crypto.X86_64.ImageLoaded wCryptoShaBase wMem := by
  have hfit3 : wCryptoShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    rw [wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wCryptoShaBase mkTriCodeMem := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, mkTriCodeMem, List.find?_append]
    have hnone1 : ((List.finRange (linkedBytes dispSha).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes dispSha)[j.val].toNat))).find?
        (fun p => p.1 == wCryptoShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
      have hj35 : j.val < 35 := by simpa [linkedBytes_size] using j.isLt
      have hb0 : (wBase : Val).toNat = 0x100000 := rfl
      have hc0 : (wCryptoShaBase : Val).toNat = 0x100080 := rfl
      have heq := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hc0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    have hnone2 : ((List.finRange (shaShortBytes dispCrypto).size).map
        (fun j => (wShaShortBase + BitVec.ofNat 64 j.val,
          BitVec.ofNat 8 (shaShortBytes dispCrypto)[j.val].toNat))).find?
        (fun p => p.1 == wCryptoShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wShaShortBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
      have hj66 : j.val < 66 := by simpa [shaShortLinkedBytes_size] using j.isLt
      have hs0 : (wShaShortBase : Val).toNat = 0x100030 := rfl
      have hc0 : (wCryptoShaBase : Val).toNat = 0x100080 := rfl
      have heq := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_add, BitVec.toNat_add, hs0, hc0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [hnone1, hnone2, find?_finRange_bytes_mem hfit3 _ k (List.mem_finRange k)]
    have helem : (wShaBytes[k.val]).toNat = (Crypto.X86_64.image[i]!).toNat := by
      rw [getElem!_pos Crypto.X86_64.image i hi]
      exact congrArg UInt8.toNat (wShaBytes_getElem i hi1200)
    simp [helem]
  apply imageLoaded_preserved (by rw [shaImage_size]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hc0 : wCryptoShaBase.toNat = 0x100080 := rfl
  have hr0 : (0x300008#64 : Val).toNat = 0x300008 := rfl
  have hlt1 : 0x100080 ≤ p.toNat := by rw [← hc0]; exact hp.1
  have hlt2 : p.toNat < 0x100080 + 1200 := by
    have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hc0, shaImage_size] at this; exact this
  have h1' : 0x300008 ≤ p.toNat := by rw [← hr0]; exact h1
  have h2' : p.toNat < 0x300008 + 8 := by rw [← hr0]; exact h2
  omega

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := ((Regs.set default .rdi (BitVec.ofNat 64 wArgs.kzg_commitment)).set .rsi
      (BitVec.ofNat 64 wArgs.out)).set .rsp wRsp
    mem := wMem
    flags := { (default : Flags) with df := false }
    ms := none }

private def wEnv : Env :=
  { base := wBase
    textSize := 128 + 1200
    fetch := combinedFetch wBase
    loaded := fun mem =>
      bytesLoaded (linkedBytes dispSha) wBase mem ∧
      bytesLoaded (shaShortBytes dispCrypto) wShaShortBase mem ∧
      Crypto.X86_64.ImageLoaded wCryptoShaBase mem
    valid := True
    calleeName := fun a =>
      if a == wShaShortBase then "lantern_sha256_short"
      else if a == wCryptoShaBase then "crypto_sha256"
      else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 32 p ∨ (p - (wRsp + 8 - 688#64)).toNat < 688
        executable := fun p => (p - wBase).toNat < 1328 }
    bound := 688
    entryOffset := 0 }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wMem.read wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, ?_, rfl, rfl⟩
    intro p hp
    apply canon_lt47
    have hc0 : (wBase + 128#64 : Val).toNat = 0x100080 := rfl
    have hlt2 : p.toNat < 0x100080 + 1200 := by
      have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this
      rw [show wEnv.base = wBase from rfl, hc0, shaImage_size] at this
      exact this
    omega
  · refine
      { valid := trivial
        loaded := ⟨wMem_callerLoaded, wMem_shaShortLoaded, wMem_cryptoLoaded⟩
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
        returnCanonical := by
          change canonical (wMem.readSize .q wRsp) = true
          have h1 : wMem.readSize .q wRsp = wRet := by
            rw [wMem, Mem.writeSize, Size.bytes]
            exact readSize_q_writeN_self mkTriCodeMem wRsp wRet (by unfold Fits; decide)
          rw [h1]; decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 688)).toNat < 688 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold Lantern.Proofs.X86_64.Contract.code wEnv wBase at hcode; dsimp only at hcode; bv_omega
      · change ¬Within wArgs.kzg_commitment 48 p; unfold Within wArgs; dsimp only; bv_omega
      · change ¬Within wArgs.out 32 p; unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold Lantern.Proofs.X86_64.Contract.code wEnv wBase at hcode; dsimp only at hcode; bv_omega

end Witness

end Lantern.X86_64.lantern_kzg_commitment_to_versioned_hash
