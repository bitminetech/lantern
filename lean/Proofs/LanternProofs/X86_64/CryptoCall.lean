import LanternProofs.X86_64.Contract
import LanternReference.ExternalBridge
import Proofs.X86_64.SerialContract

/-!
External callee bridge for `crypto_sha256` on x86-64 (`asm-crypto@160e3959`).

Lifts `Crypto.X86_64.sha256_serial_contract` from `Crypto.X86_64.Execution` into
`Lantern.Models.X86_64.Run`, `Lantern.Proofs.X86_64.Contract.closes`,
`Lantern.Reference.HoldsBytes` (over `Lantern.Reference.EthLib`), and
`Crypto.Baseline.PreservedOutside`, without axioms or `sorry`.
-/
namespace Lantern.Proofs.X86_64.CryptoCall

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Reference
open Lantern.Reference.ExternalBridge

/-- Linked instruction fetch combining a caller's local `fetch` with `Crypto.X86_64.fetch shaBase`. -/
def fetchWithSha (fetchLocal : Cpu → Option Instr) (shaBase : Val) (s : Cpu) : Option Instr :=
  (fetchLocal s).or (Crypto.X86_64.fetch shaBase s)

theorem sha_away {base shaBase : Val} {textSize : Nat}
    (baseValid : base.toNat + textSize ≤ 2 ^ 64)
    (shaValid : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (apart : base.toNat + textSize ≤ shaBase.toNat ∨
      shaBase.toNat + Crypto.X86_64.image.size ≤ base.toNat)
    {off : Nat} (hoff : off < Crypto.X86_64.image.size) :
    textSize ≤ (shaBase + BitVec.ofNat 64 off - base).toNat := by
  have h1 : (shaBase + BitVec.ofNat 64 off).toNat = shaBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hmod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)
  have hb := base.isLt
  have h2 : (shaBase + BitVec.ofNat 64 off - base).toNat =
      (2 ^ 64 + (shaBase.toNat + off) - base.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, h1]
    exact congrArg (· % 2 ^ 64) (by omega)
  rcases apart with h | h
  · have hlt : (shaBase.toNat + off) - base.toNat < 2 ^ 64 := by omega
    have hmod : (2 ^ 64 + (shaBase.toNat + off) - base.toNat) % 2 ^ 64 =
        (shaBase.toNat + off) - base.toNat := by
      have : 2 ^ 64 + (shaBase.toNat + off) - base.toNat =
          2 ^ 64 + ((shaBase.toNat + off) - base.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    rw [h2, hmod]
    omega
  · have hsum : (2 ^ 64 + (shaBase.toNat + off) - base.toNat) < 2 ^ 64 := by omega
    rw [h2, Nat.mod_eq_of_lt hsum]
    omega

theorem fetchWithSha_sha {fetchLocal : Cpu → Option Instr} {base shaBase : Val} {textSize : Nat}
    (localOnly : ∀ s, textSize ≤ (s.rip - base).toNat → fetchLocal s = none)
    (baseValid : base.toNat + textSize ≤ 2 ^ 64)
    (shaValid : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (apart : base.toNat + textSize ≤ shaBase.toNat ∨
      shaBase.toNat + Crypto.X86_64.image.size ≤ base.toNat)
    {s : Cpu} {i : Instr} (h : Crypto.X86_64.fetch shaBase s = some i) :
    fetchWithSha fetchLocal shaBase s = some i := by
  obtain ⟨off, pc, bound⟩ := Crypto.X86_64.fetched_extent h
  have hcode : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
  have away : textSize ≤ (s.rip - base).toNat := by
    rw [pc]
    exact sha_away baseValid shaValid apart (by omega)
  simp [fetchWithSha, localOnly s away, h]

theorem scalar_not_call {i : Instr} (h : Crypto.X86_64.ScalarLeaf i) :
    Lantern.Models.X86_64.isCall i = false := by
  rcases i with ⟨op, len⟩
  obtain ⟨form, hform⟩ := h
  change op = form.op at hform
  subst op
  cases form <;> simp [Crypto.X86_64.ScalarForm.op, Lantern.Models.X86_64.isCall]

theorem crypto_isReturn_eq (i : Instr) :
    Crypto.X86_64.isReturn i = Lantern.Models.X86_64.isReturn i := by
  rcases i with ⟨op, len⟩
  cases op <;> rfl

/-- Lift an `asm-crypto` `Execution` of `crypto_sha256` into `Lantern.Models.X86_64.Run`. -/
theorem lift_sha {fetch : Cpu → Option Instr} {shaBase : Val}
    (hfetch : ∀ s i, Crypto.X86_64.fetch shaBase s = some i → fetch s = some i)
    {s : Cpu} {trace : List (Val × Instr)} {out : Cpu}
    (run : Crypto.X86_64.Execution shaBase s trace out) :
    Lantern.Models.X86_64.Run fetch s trace out := by
  induction run with
  | nil => exact .nil _
  | @cons s next out i trace fetched executed _ ih =>
    have live : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e =>
        simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at executed
    have eq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, live, guard, fetched] using executed
    exact .step live (hfetch s i fetched) (eq ▸ ih)

theorem closes_sha {trace : List (Val × Instr)}
    (last : trace.getLast?.map (fun e => Crypto.X86_64.isReturn e.2) = some true)
    (beforeReturn : ∀ e ∈ trace.dropLast, Crypto.X86_64.isReturn e.2 = false)
    (scalar : ∀ e ∈ trace, Crypto.X86_64.ScalarLeaf e.2) :
    Lantern.Proofs.X86_64.Contract.closes 0 trace = true := by
  induction trace with
  | nil => simp at last
  | cons hd tl ih =>
    cases tl with
    | nil =>
      have hret : Crypto.X86_64.isReturn hd.2 = true := by simpa using last
      rw [crypto_isReturn_eq] at hret
      simp [Lantern.Proofs.X86_64.Contract.closes, hret]
    | cons hd2 tl2 =>
      have hhd_ret : Crypto.X86_64.isReturn hd.2 = false :=
        beforeReturn hd (by simp)
      rw [crypto_isReturn_eq] at hhd_ret
      have hhd_call : Lantern.Models.X86_64.isCall hd.2 = false :=
        scalar_not_call (scalar hd (by simp))
      have hlast : (hd2 :: tl2).getLast?.map (fun e => Crypto.X86_64.isReturn e.2) = some true := by
        simpa using last
      have hbefore : ∀ e ∈ (hd2 :: tl2).dropLast, Crypto.X86_64.isReturn e.2 = false := by
        intro e he
        exact beforeReturn e (by simpa using Or.inr he)
      have hscalar : ∀ e ∈ (hd2 :: tl2), Crypto.X86_64.ScalarLeaf e.2 := by
        intro e he
        exact scalar e (by simp [he])
      simpa [Lantern.Proofs.X86_64.Contract.closes, hhd_ret, hhd_call] using
        ih hlast hbefore hscalar

/-- Compositional `closes` rule for an embedded `crypto_sha256` call inside a caller trace:
entering `trace` at call depth `d + 1` consumes `trace` and continues `rest` at depth `d`. -/
theorem closes_append_sha {trace rest : List (Val × Instr)} (d : Nat)
    (last : trace.getLast?.map (fun e => Crypto.X86_64.isReturn e.2) = some true)
    (beforeReturn : ∀ e ∈ trace.dropLast, Crypto.X86_64.isReturn e.2 = false)
    (scalar : ∀ e ∈ trace, Crypto.X86_64.ScalarLeaf e.2) :
    Lantern.Proofs.X86_64.Contract.closes (d + 1) (trace ++ rest) =
      Lantern.Proofs.X86_64.Contract.closes d rest := by
  induction trace with
  | nil => simp at last
  | cons hd tl ih =>
    cases tl with
    | nil =>
      have hret : Crypto.X86_64.isReturn hd.2 = true := by simpa using last
      rw [crypto_isReturn_eq] at hret
      simp [Lantern.Proofs.X86_64.Contract.closes, hret]
    | cons hd2 tl2 =>
      have hhd_ret : Crypto.X86_64.isReturn hd.2 = false :=
        beforeReturn hd (by simp)
      rw [crypto_isReturn_eq] at hhd_ret
      have hhd_call : Lantern.Models.X86_64.isCall hd.2 = false :=
        scalar_not_call (scalar hd (by simp))
      have hlast : (hd2 :: tl2).getLast?.map (fun e => Crypto.X86_64.isReturn e.2) = some true := by
        simpa using last
      have hbefore : ∀ e ∈ (hd2 :: tl2).dropLast, Crypto.X86_64.isReturn e.2 = false := by
        intro e he
        exact beforeReturn e (by simpa using Or.inr he)
      have hscalar : ∀ e ∈ (hd2 :: tl2), Crypto.X86_64.ScalarLeaf e.2 := by
        intro e he
        exact scalar e (by simp [he])
      simpa [Lantern.Proofs.X86_64.Contract.closes, hhd_ret, hhd_call] using
        ih hlast hbefore hscalar

theorem calls_empty_of_scalar (e : Lantern.Proofs.X86_64.Contract.Env)
    (obs : List (Cpu × Instr))
    (hscalar : ∀ p ∈ obs, Crypto.X86_64.ScalarLeaf p.2) :
    Lantern.Proofs.X86_64.Contract.calls e obs = [] := by
  unfold Lantern.Proofs.X86_64.Contract.calls
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have hnc := scalar_not_call (hscalar x hx)
  cases hop : x.2.op <;> simp [hop, Lantern.Models.X86_64.isCall] at hnc
  all_goals simp [Lantern.Proofs.X86_64.Contract.callName, hop]

/-- Summary of a verified `crypto_sha256` call in `Lantern.Models.X86_64`. -/
structure Sha256CallResult (fetch : Cpu → Option Instr) (shaBase : Val)
    (s out : Cpu) (m : Lantern.Reference.Memory) (inAddr outAddr : Nat)
    (trace : List (Val × Instr)) : Prop where
  run : Lantern.Models.X86_64.Run fetch s trace out
  closes : Lantern.Proofs.X86_64.Contract.closes 0 trace = true
  closesAppend : ∀ d rest,
    Lantern.Proofs.X86_64.Contract.closes (d + 1) (trace ++ rest) =
      Lantern.Proofs.X86_64.Contract.closes d rest
  steps : trace.length = Crypto.X86_64.callSteps (Lantern.Reference.byteListBytes m inAddr).size
  noCalls : ∀ p ∈ trace, Lantern.Models.X86_64.isCall p.2 = false
  live : out.ms = none
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  rsp : out.regs.get .rsp = s.regs.get .rsp + 8
  status : out.regs.get .rax = 0
  calleeSaved : ∀ g ∈ Lantern.Models.X86_64.sysvCalleeSaved,
    out.regs.get g = s.regs.get g
  df : out.flags.df = s.flags.df
  digest : Lantern.Reference.HoldsBytes out.mem.read outAddr
    (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (Lantern.Reference.byteListBytes m inAddr)))
  frame : Crypto.Baseline.PreservedOutside s.mem.read out.mem.read
    (Crypto.X86_64.outputRegion s) (Crypto.X86_64.stackRegion s)

private theorem saved_eq (out s : Cpu)
    (hsaved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) :
    ∀ g ∈ Lantern.Models.X86_64.sysvCalleeSaved, out.regs.get g = s.regs.get g := by
  intro g hg
  simp only [Lantern.Models.X86_64.sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsaved 0
  · exact hsaved 1
  · exact hsaved 2
  · exact hsaved 3
  · exact hsaved 4
  · exact hsaved 5

/-- Execute `crypto_sha256` at `shaBase` via `Crypto.X86_64.sha256_serial_contract` and lift
all postconditions into `Lantern` / `EthLib` guarantees. -/
theorem sha256_call {fetch : Cpu → Option Instr} {shaBase : Val} {s : Cpu}
    {m : Lantern.Reference.Memory} {inAddr outAddr extent : Nat}
    (hfetch : ∀ u i, Crypto.X86_64.fetch shaBase u = some i → fetch u = some i)
    (hout : s.regs.get .rsi = Lantern.Reference.addr outAddr)
    (hbound : (Lantern.Reference.byteListBytes m inAddr).size < 2 ^ 61)
    (entry : Crypto.X86_64.CallerEntry shaBase s (byteListAt m inAddr) extent) :
    ∃ out trace, Sha256CallResult fetch shaBase s out m inAddr outAddr trace := by
  obtain ⟨out, trace, observations, sc⟩ := Crypto.X86_64.sha256_serial_contract entry
  have hrun := lift_sha hfetch sc.executed
  have hcl := closes_sha sc.last sc.beforeReturn sc.scalar
  have hclApp : ∀ d rest,
      Lantern.Proofs.X86_64.Contract.closes (d + 1) (trace ++ rest) =
        Lantern.Proofs.X86_64.Contract.closes d rest := fun d rest =>
    closes_append_sha d sc.last sc.beforeReturn sc.scalar
  have hnoCalls : ∀ p ∈ trace, Lantern.Models.X86_64.isCall p.2 = false := fun p hp =>
    scalar_not_call (sc.scalar p hp)
  have hstatus : out.regs.get .rax = 0 := by
    have hs := sc.status
    rw [crypto_sha256_status] at hs
    exact hs
  have hdf : out.flags.df = s.flags.df := by
    have hpf := sc.platform
    exact congrArg (fun x => x.2.2.2.2.2) hpf
  have hvec : Vector.ofFn (fun i : Fin 32 => (byteAt out.mem.read (outAddr + i.val)).toBitVec) =
      (Crypto.Reference.sha256 (byteListAt m inAddr)).2.map UInt8.toBitVec := by
    have hd := sc.digest
    rw [hout] at hd
    rw [← hd]
    apply Vector.ext
    intro i hi
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
      Crypto.X86_64.byteView_read, byteAt, addr, BitVec.ofNat_add]
  have hdigest : Lantern.Reference.HoldsBytes out.mem.read outAddr
      (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (Lantern.Reference.byteListBytes m inAddr))) := by
    have hb := holdsBytes_of_digestBytes32 out.mem.read outAddr
      (Crypto.Reference.sha256 (byteListAt m inAddr)).2 hvec
    rwa [crypto_sha256_digest_eq (byteListAt m inAddr) hbound, byteListAt_bytes] at hb
  exact ⟨out, trace, ⟨hrun, hcl, hclApp, sc.count, hnoCalls, sc.live, sc.pc, sc.stack,
    hstatus, saved_eq out s sc.saved, hdf, hdigest, sc.frame⟩⟩

end Lantern.Proofs.X86_64.CryptoCall
