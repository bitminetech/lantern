import LanternProofs.ARM64.lantern_merkle_add.Spec

/-! The ordinary Linux mainnet Phase0 addresses measured from the linked binary. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Arm64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private def wShortBase : BitVec 64 := 0x474b50#64
private def wCallerBase : BitVec 64 := 0x47c210#64
private def wCryptoBase : BitVec 64 := 0x686310#64
private def wSp : BitVec 64 := 0x3000000#64
private def wArgs : Args := ⟨0x2000000, 0x2100000⟩

private def wLayout (s : Arm64.State) (p : Arm64.Program) : Contract.Env :=
  { state := s
    prog := p
    base := wShortBase
    textBytes := 0x686310 - 0x474b50 + 896
    calleeName := fun p => if p = wShortBase then "lantern_sha256_short" else if p = wCryptoBase then "crypto_sha256" else ""
    mkEvent := lantern_sha256_short.mkEvent
    stackBytes := 768
    entryOffset := 0x47c210 - 0x474b50 }

private def wEmptyState : Arm64.State :=
  { pc := wCallerBase
    sp := wSp
    regs := (RegFile.empty.write 0#5 (addr wArgs.tree)).write 1#5 (addr wArgs.leaf)
    mem := { cells := fun _ => none }
    status := .Running
    pstate := default }

private def wTemplate : Contract.Env := wLayout wEmptyState (Arm64.Program.ofWords wCallerBase [])
private def wCaller : Arm64.Program := linkedProg wTemplate
private def wShort : Arm64.Program := shortProg wTemplate
private def wCrypto : Arm64.Program := Crypto.ARM64.Imported.program wCryptoBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if 0x47c210 ≤ p.toNat ∧ p.toNat < 0x47c210 + 228 then
        some (some Perm.rx, wCaller.code[p.toNat - 0x47c210]!)
      else if 0x474b50 ≤ p.toNat ∧ p.toNat < 0x474b50 + 84 then
        some (some Perm.rx, wShort.code[p.toNat - 0x474b50]!)
      else if 0x686310 ≤ p.toNat ∧ p.toNat < 0x686310 + 896 then
        some (some Perm.rx, wCrypto.code[p.toNat - 0x686310]!)
      else some (some Perm.rw, 0#8) }

private def wEnv : Contract.Env := wLayout { wEmptyState with mem := wMem } wCaller
private def wMemory : Lantern.Reference.Memory := fun p => wMem.read8 p

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hal : prog.base.toNat % 4 = 0) (hlen : prog.code.length = n) (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n → m.cells (prog.base + BitVec.ofNat 64 i) = some (some Arm64.Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hal, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have h1 := hcells i (by rwa [← hlen])
  rw [getElem!_pos prog.code i hi] at h1
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h1]
  exact ⟨trivial, rfl, rfl⟩

private theorem wCallerLoaded : wCaller.CodeLoaded wMem := by
  refine codeLoaded_of_cells_fn wCaller wMem 228 (by decide) rfl (by decide) (fun i hi => ?_)
  have hp : (wCaller.base + BitVec.ofNat 64 i).toNat = 0x47c210 + i := by
    have hbase : wCaller.base.toNat = 0x47c210 := rfl
    rw [bv_add_toNat (by omega), hbase]
  dsimp only [wMem]
  rw [hp, ite_eq_left (by omega), show 0x47c210 + i - 0x47c210 = i by omega]

private theorem wShortLoaded : wShort.CodeLoaded wMem := by
  refine codeLoaded_of_cells_fn wShort wMem 84 (by decide) rfl (by decide) (fun i hi => ?_)
  have hp : (wShort.base + BitVec.ofNat 64 i).toNat = 0x474b50 + i := by
    have hbase : wShort.base.toNat = 0x474b50 := rfl
    rw [bv_add_toNat (by omega), hbase]
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega), ite_eq_left (by omega), show 0x474b50 + i - 0x474b50 = i by omega]

private theorem wCryptoLoaded : wCrypto.CodeLoaded wMem := by
  refine codeLoaded_of_cells_fn wCrypto wMem 896 (by decide)
    (Crypto.ARM64.Imported.program_code_length _) (by decide) (fun i hi => ?_)
  have hp : (wCrypto.base + BitVec.ofNat 64 i).toNat = 0x686310 + i := by
    have hbase : wCrypto.base.toNat = 0x686310 := rfl
    rw [bv_add_toNat (by omega), hbase]
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 0x686310 + i - 0x686310 = i by omega]

private theorem wWritable (p : BitVec 64) (hp : 0x686310 + 896 ≤ p.toNat) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hc : wMem.cells p = some (some Perm.rw, 0#8) := by
    dsimp only [wMem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp0 : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
    simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hp0.1, hp0.2]
  exact ⟨rfl, rfl⟩

theorem linkedNonVacuity : ∃ e m a, spec.entry m a ∧ linkedMachine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs TREE_BYTES MERKLE_DEPTH
    decide
  · refine ⟨⟨by decide, by decide, by decide, rfl, rfl, wShortLoaded, wCryptoLoaded, by decide, rfl, rfl⟩, ?_⟩
    refine
      { loaded := wCallerLoaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
    · intro p hp
      change 0x3000000 - 768 ≤ p.toNat ∧ p.toNat < 0x3000000 at hp
      refine ⟨?_, ?_, ?_⟩
      · intro h; change 0x474b50 ≤ p.toNat ∧ p.toNat < 0x686310 + 896 at h; omega
      · intro h; change Within 0x2000000 1288 p ∨ Within 0x2100000 32 p at h
        rcases h with h | h <;> have := h.2 <;> omega
      · intro h; change Within 0x2000000 1288 p at h
        have := h.2; omega
    · intro p hp h
      change Within 0x2000000 1288 p at hp
      change 0x474b50 ≤ p.toNat ∧ p.toNat < 0x686310 + 896 at h
      have := hp.1; omega
    · intro p hp
      change 0x3000000 - 768 ≤ p.toNat ∧ p.toNat < 0x3000000 at hp
      exact wWritable p (by omega)
    · intro p hp
      change Within 0x2000000 1288 p ∨ Within 0x2100000 32 p at hp
      exact (wWritable p (hp.elim (fun h => by have := h.1; omega) (fun h => by have := h.1; omega))).1
    · intro p hp
      change Within 0x2000000 1288 p at hp
      exact wWritable p (by have := hp.1; omega)

end Lantern.Proofs.ARM64.lantern_merkle_add
