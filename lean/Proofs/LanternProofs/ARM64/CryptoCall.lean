import LanternProofs.ARM64.Contract
import LanternReference.ExternalBridge
import Proofs.ARM64.ImportedVerifiedCall

/-!
External callee bridge for `crypto_sha256` on ARM64 (`asm-crypto@160e3959`).

Lifts `Crypto.ARM64.Imported.whole_call_sha256_staticPath` and `whole_call_memory_frame`
into `Lantern.Proofs.ARM64.Contract.DWalk`, AAPCS64 register preservation (`X19..X29`,
`X18`, `SP`, `X30`), `Lantern.Reference.HoldsBytes` (over `Lantern.Reference.EthLib`),
and the 416-byte stack + 32-byte output memory frame, without axioms or `sorry`.
-/
namespace Lantern.Proofs.ARM64.CryptoCall

open Arm64
open Crypto.ARM64.Imported
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Reference
open Lantern.Reference.ExternalBridge

/-- Shift and compose a depth-`d` `DWalk` onto a continuation `DWalk` at depth `k`,
yielding a `DWalk` at depth `d + k + 1`. -/
theorem dwalk_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s mid final : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s mid evs1) (w2 : DWalk prog mkEv k mid final evs2) :
    DWalk prog mkEv (d + k + 1) s final (evs1 ++ evs2) := by
  induction w1 generalizing k final evs2 with
  | @last s i running fetched isret alive =>
    have hinner : ¬(isReturn i = true ∧ 0 + k + 1 = 0) := by omega
    have hdepth : depthAfter i (0 + k + 1) = k := by
      rw [Nat.zero_add, depthAfter_ret (k + 1) isret]
      omega
    have hw : DWalk prog mkEv (depthAfter i (0 + k + 1)) (prog.evalInst i s) final evs2 :=
      hdepth.symm ▸ w2
    exact .step running fetched hinner (by simpa using hw)
  | @step d' s mid' i evs' running fetched inner rest ih =>
    have hinner : ¬(isReturn i = true ∧ d' + k + 1 = 0) := by omega
    have hshift : depthAfter i (d' + (k + 1)) = depthAfter i d' + (k + 1) :=
      depthAfter_shift i d' (k + 1) inner
    have hdepth : depthAfter i (d' + k + 1) = depthAfter i d' + k + 1 := by
      simpa [Nat.add_assoc] using hshift
    exact .step running fetched hinner (hdepth ▸ ih w2)

/-- Compositional `DWalk` rule for an embedded `crypto_sha256` call starting at depth `0`. -/
theorem dwalk_bind0 {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {k : Nat} {s mid final : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv 0 s mid evs1) (w2 : DWalk prog mkEv k mid final evs2) :
    DWalk prog mkEv (k + 1) s final (evs1 ++ evs2) := by
  simpa using dwalk_bind w1 w2

/-- Transfer a `DWalk` from `p1` to `p2` whenever `p2` agrees with `p1` on every
fetched instruction and its evaluation. -/
theorem dwalk_transfer {p1 p2 : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    (hfetch : ∀ (u : Arm64.State) (i : Arm64.Instr),
      p1.fetchMem u.mem u.pc = some i → p2.fetchMem u.mem u.pc = some i)
    (heval : ∀ (u : Arm64.State) (i : Arm64.Instr),
      p1.fetchMem u.mem u.pc = some i → p2.evalInst i u = p1.evalInst i u)
    {d : Nat} {s out : Arm64.State} {evs : List Event}
    (w : DWalk p1 mkEv d s out evs) :
    DWalk p2 mkEv d s out evs := by
  induction w with
  | @last s i running fetched isret alive =>
    have hf := hfetch s i fetched
    have he := heval s i fetched
    have halive : (p2.evalInst i s).status = .Running := by simpa [he] using alive
    have hlast : DWalk p2 mkEv 0 s (p2.evalInst i s) [mkEv i s] :=
      .last running hf isret halive
    simpa [he] using hlast
  | @step d s t i evs running fetched inner rest ih =>
    have hf := hfetch s i fetched
    have he := heval s i fetched
    exact .step running hf inner (he ▸ ih)

theorem permitted_not_call {i : Arm64.Instr} (h : permittedInstruction i = true) :
    Lantern.Models.ARM64.isCall i = false := by
  cases i <;> simp_all [permittedInstruction, Lantern.Models.ARM64.isCall]

private theorem not_ret_of_ne {i : Arm64.Instr} (h : ∀ r, i ≠ .ret r) :
    Lantern.Models.ARM64.isReturn i = false := by
  cases i with
  | ret r => exact absurd rfl (h r)
  | _ => rfl

/-- Extract a depth-0 `DWalk` (and exact instruction pairs proving zero `BL`/`BLR` calls)
from `Crypto.ARM64.Imported`'s `StaticPath` + `runWords` proof. -/
theorem dwalk_of_staticPath (base : BitVec 64) (mkEv : Arm64.Instr → Arm64.State → Event)
    (before : List (BitVec 32)) (returnWord : BitVec 32) (returnReg : Arm64.Reg)
    (s out : Arm64.State)
    (decodedReturn : Arm64.decode returnWord = some (.ret returnReg))
    (noReturns : NoReturns before)
    (permitted : PermittedWords (before ++ [returnWord]))
    (loaded : (Crypto.ARM64.Imported.program base).CodeLoaded s.mem)
    (executed : runWords (before ++ [returnWord]) s = some out)
    (path : StaticPath base (before ++ [returnWord]) s)
    (running : out.status = .Running) :
    ∃ (evs : List Event) (pairs : List (Arm64.Instr × Arm64.State)), DWalk (Crypto.ARM64.Imported.program base) mkEv 0 s out evs ∧
      evs = pairs.map (fun x : Arm64.Instr × Arm64.State => mkEv x.1 x.2) ∧
      pairs.length = before.length + 1 ∧
      (∀ x ∈ pairs, Lantern.Models.ARM64.isCall x.1 = false) := by
  induction before generalizing s with
  | nil =>
    simp only [List.nil_append, runWords, decodedReturn] at executed
    have outEq : Arm64.execInstWithSvc Arm64.noSyscalls (.ret returnReg) s = out := by
      simpa only [runWords, Option.bind_some, Option.some.injEq] using executed
    have parts : (Crypto.ARM64.Imported.program base).fetch s.pc = some (.ret returnReg) ∧ True := by
      simpa only [List.nil_append, StaticPath, decodedReturn] using path
    have allowed := permitted returnWord (by simp) (.ret returnReg) decodedReturn
    have afterRunning : (Arm64.execInstWithSvc Arm64.noSyscalls (.ret returnReg) s).status = .Running := by
      rw [outEq]; exact running
    have beforeRunning := permitted_running_before (.ret returnReg) allowed s afterRunning
    have hfetched := loaded_fetch_of_fetch loaded parts.1
    have heval := evalInst_permitted base (.ret returnReg) allowed
    have hlast : DWalk (Crypto.ARM64.Imported.program base) mkEv 0 s out [mkEv (Arm64.Instr.ret returnReg) s] := by
      have hw := DWalk.last (prog := Crypto.ARM64.Imported.program base) (mkEv := mkEv)
        beforeRunning hfetched rfl (by rw [heval]; exact afterRunning)
      simpa [heval, outEq] using hw
    refine ⟨[mkEv (Arm64.Instr.ret returnReg) s], [(Arm64.Instr.ret returnReg, s)], hlast, rfl, rfl, ?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    rfl
  | cons word rest ih =>
    cases decoded : Arm64.decode word with
    | none => simp [runWords, decoded] at executed
    | some instruction =>
      change runWords (word :: (rest ++ [returnWord])) s = some out at executed
      rw [runWords, decoded] at executed
      change runWords (rest ++ [returnWord])
        (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) = some out at executed
      have parts : (Crypto.ARM64.Imported.program base).fetch s.pc = some instruction ∧
          StaticPath base (rest ++ [returnWord])
            (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) := by
        simpa only [List.cons_append, StaticPath, decoded] using path
      have allowed := permitted word (by simp) instruction decoded
      have nextPermitted : PermittedWords (rest ++ [returnWord]) := permitted.tail
      have nextRunning := runWords_running_before _ _ out nextPermitted executed running
      have beforeRunning := permitted_running_before instruction allowed s nextRunning
      have notReturn : ∀ r, instruction ≠ .ret r := by
        intro r eq
        exact noReturns word (by simp) r (by rw [decoded, eq])
      obtain ⟨evs, pairs, hw, hevs, hlen, hnc⟩ :=
        ih (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) noReturns.tail
          nextPermitted (permitted_codeLoaded instruction allowed s loaded) executed parts.2
      have hfetched := loaded_fetch_of_fetch loaded parts.1
      have hnr : Lantern.Models.ARM64.isReturn instruction = false := not_ret_of_ne notReturn
      have hnotcall : Lantern.Models.ARM64.isCall instruction = false := permitted_not_call allowed
      have hdepth : depthAfter instruction 0 = 0 := depthAfter_flat 0 hnr hnotcall
      have hinner : ¬(Lantern.Models.ARM64.isReturn instruction = true ∧ 0 = 0) := by
        simp [hnr]
      have heval := evalInst_permitted base instruction allowed
      have hstep : DWalk (Crypto.ARM64.Imported.program base) mkEv 0 s out
          (mkEv instruction s :: evs) :=
        .step beforeRunning hfetched hinner (by rw [heval, hdepth]; exact hw)
      refine ⟨mkEv instruction s :: evs, (instruction, s) :: pairs, hstep, ?_, ?_, ?_⟩
      · simp [hevs]
      · simp [hlen]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnotcall
        · exact hnc x hx

/-- Summary of a verified `crypto_sha256` call in `Lantern.Proofs.ARM64.Contract`. -/
structure Sha256CallResult (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    (s out : Arm64.State) (m : Lantern.Reference.Memory) (inAddr outAddr : Nat)
    (evs : List Event) : Prop where
  dwalk : DWalk prog mkEv 0 s out evs
  noCalls : ∃ pairs : List (Arm64.Instr × Arm64.State),
    evs = pairs.map (fun x => mkEv x.1 x.2) ∧
    (∀ x ∈ pairs, Lantern.Models.ARM64.isCall x.1 = false)
  stepsBound : evs.length ≤ 512 + 4000 * (((Lantern.Reference.byteListBytes m inAddr).size + 8) / 64 + 1)
  steps : Arm64.Steps prog s out
  sp : out.sp = s.sp
  pc : out.pc = s.readReg64 (argReg 30)
  status : out.readReg64 (argReg 0) = 0#64
  running : out.status = .Running
  calleeSaved : ∀ k, 19 ≤ k → k ≤ 29 → out.readReg64 (argReg k) = s.readReg64 (argReg k)
  x18 : out.readReg64 (argReg 18) = s.readReg64 (argReg 18)
  digest : Lantern.Reference.HoldsBytes (fun p => out.mem.read8 p) outAddr
    (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (Lantern.Reference.byteListBytes m inAddr)))
  frame : ∀ p, 416 ≤ (p - Crypto.ARM64.Imported.entryStack s).toNat →
    32 ≤ (p - Lantern.Reference.addr outAddr).toNat → out.mem.cells p = s.mem.cells p

private theorem nv_to_reg {s out : Arm64.State} (hnv : nonvolatile out = nonvolatile s)
    {k : Nat} (hk1 : 18 ≤ k) (hk2 : k ≤ 29) :
    out.readReg64 (argReg k) = s.readReg64 (argReg k) := by
  have h := congrFun hnv ⟨k - 18, by omega⟩
  simp only [nonvolatile, argReg] at h ⊢
  have heq : BitVec.ofNat 5 (18 + (k - 18)) = BitVec.ofNat 5 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rwa [heq] at h

/-- Execute `crypto_sha256` at `shaBase` via `Crypto.ARM64.Imported.whole_call_sha256_staticPath`
and lift all postconditions into `Lantern.Proofs.ARM64.Contract` guarantees. -/
theorem sha256_call {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {shaBase : BitVec 64} {s : Arm64.State}
    {m : Lantern.Reference.Memory} {inAddr outAddr extent : Nat}
    (hfetch : ∀ (u : Arm64.State) (i : Arm64.Instr), (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      prog.fetchMem u.mem u.pc = some i)
    (heval : ∀ (u : Arm64.State) (i : Arm64.Instr), (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      prog.evalInst i u = (Crypto.ARM64.Imported.program shaBase).evalInst i u)
    (hout : s.readReg64 .x1 = Lantern.Reference.addr outAddr)
    (hbound : (Lantern.Reference.byteListBytes m inAddr).size < 2 ^ 61)
    (entry : Crypto.ARM64.Imported.CallerEntry shaBase s (byteListAt m inAddr) extent) :
    ∃ out evs, Sha256CallResult prog mkEv s out m inAddr outAddr evs := by
  let data := Lantern.Reference.byteListBytes m inAddr
  have ci : Crypto.ARM64.Imported.CallInputs shaBase s data :=
    Crypto.ARM64.Imported.caller_entry_inputs shaBase s (byteListAt m inAddr) extent entry
  obtain ⟨out, executed, path, _, nv, hsp, hpc, hzero, hrun, hdig⟩ :=
    Crypto.ARM64.Imported.whole_call_sha256_staticPath shaBase s data ci
  have hframe := Crypto.ARM64.Imported.whole_call_memory_frame shaBase s data ci out executed
  have hbound64 : data.size < 2 ^ 64 := by dsimp [data]; omega
  have hcount : (BitVec.ofNat 64 data.size).toNat = data.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound64]
  have hcodeBound := whole_call_code_bound (BitVec.ofNat 64 data.size)
  rw [hcount] at hcodeBound
  have hlenEq : (wholeCallBeforeReturnCode (BitVec.ofNat 64 data.size)).length + 1 =
      (wholeCallCode (BitVec.ofNat 64 data.size)).length := by
    rw [whole_call_final_return, List.length_append, List.length_singleton]
  obtain ⟨evs, pairs, hw, hevs, hplen, hnc⟩ :=
    dwalk_of_staticPath shaBase mkEv (wholeCallBeforeReturnCode (BitVec.ofNat 64 data.size))
      Crypto.ARM64.imageWords[150]! .x30 s out final_return_decode
      (whole_call_without_return (BitVec.ofNat 64 data.size)).2
      (by rw [← whole_call_final_return]; exact whole_call_permitted (BitVec.ofNat 64 data.size))
      ci.loaded
      (by rw [← whole_call_final_return]; exact executed)
      (by rw [← whole_call_final_return]; exact path)
      hrun
  have hw' : DWalk prog mkEv 0 s out evs := dwalk_transfer hfetch heval hw
  have hstepsBound : evs.length ≤ 512 + 4000 * ((data.size + 8) / 64 + 1) := by
    rw [hevs, List.length_map, hplen, hlenEq]
    exact hcodeBound
  have hpc' : out.pc = s.readReg64 (argReg 30) := by
    change out.pc = s.readReg64 (.gpr (BitVec.ofNat 5 30))
    exact hpc
  have hstatus' : out.readReg64 (argReg 0) = 0#64 := by
    change out.readReg64 (.gpr (BitVec.ofNat 5 0)) = 0#64
    exact hzero
  have hvec : Vector.ofFn (fun i : Fin 32 => (byteAt (fun p => out.mem.read8 p) (outAddr + i.val)).toBitVec) =
      (EthLib.Cryptography.Hash.Sha256.hash32 data).map UInt8.toBitVec := by
    rw [hout] at hdig
    have hc : Crypto.Reference.digest data = EthLib.Cryptography.Hash.Sha256.hash32 data :=
      crypto_digest_eq data hbound
    rw [hc] at hdig
    rw [← hdig]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn, byteAt, addr, BitVec.ofNat_add]
  have hdigest : Lantern.Reference.HoldsBytes (fun p => out.mem.read8 p) outAddr
      (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 data)) :=
    holdsBytes_of_digestBytes32 (fun p => out.mem.read8 p) outAddr
      (EthLib.Cryptography.Hash.Sha256.hash32 data) hvec
  have hframe' : ∀ p, 416 ≤ (p - Crypto.ARM64.Imported.entryStack s).toNat →
      32 ≤ (p - Lantern.Reference.addr outAddr).toNat → out.mem.cells p = s.mem.cells p := by
    intro p hs ho
    rw [hout] at hframe
    exact hframe p hs ho
  exact ⟨out, evs, ⟨hw', ⟨pairs, hevs, hnc⟩, hstepsBound, hw'.steps, hsp, hpc', hstatus',
    hrun, fun k hk1 hk2 => nv_to_reg nv (by omega) hk2, nv_to_reg nv (by omega) (by omega),
    hdigest, hframe'⟩⟩

end Lantern.Proofs.ARM64.CryptoCall
