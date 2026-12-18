import LanternProofs.ARM64.ComputeCommittee.Program

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShaBase : BitVec 64 := wBase + 2048#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨.mainnet,0x200000,0x210000,0x220000,0x230000,0x240000,0x250000,32,8,32⟩

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (linkedWords 2048) [] Arm64.noSyscalls

private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wChild := Program.ofWords (wBase+96#64) (ShuffledIndex.words .mainnet).toList
private def wFront := Program.ofWords (wBase+864#64) (words .mainnet).toList

private def wData (p : Reference.Address) : BitVec 8 :=
  if p = addr wArgs.input then 32#8 else if p = addr (wArgs.input+8) then 24#8 else
  if p = addr (wArgs.input+16) then 1#8 else if p = addr wArgs.out then 32#8 else
  if p = addr wArgs.work then 8#8 else if p = addr wArgs.count then 1#8 else 0#8

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 84 then
        some (some Perm.rx, wProg.code[p.toNat - 0x100000]!)
      else if 0x100060 ≤ p.toNat ∧ p.toNat < 0x100060 + 300 then
        some (some Perm.rx, wChild.code[p.toNat - 0x100060]!)
      else if 0x100360 ≤ p.toNat ∧ p.toNat < 0x100360 + 272 then
        some (some Perm.rx, wFront.code[p.toNat - 0x100360]!)
      else if 0x100800 ≤ p.toNat ∧ p.toNat < 0x100800 + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - 0x100800]!)
      else some (some Perm.rw, wData p) }

private def wMemory : Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase + 864#64
    sp := wSp
    regs := (((((RegFile.empty.write 0#5 (addr wArgs.input)).write 1#5 (addr wArgs.seed)).write
        2#5 (addr wArgs.index)).write 3#5 (addr wArgs.count)).write 4#5 (addr wArgs.work)).write 5#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 2048 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else if p = wBase then "lantern_sha256_short" else if p = wBase+96#64 then "lantern_compute_shuffled_index" else ""
    mkEvent := mkEvent
    stackBytes := 864
    entryOffset := 864 }

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hal : prog.base.toNat % 4 = 0) (hlen : prog.code.length = n) (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n →
      m.cells (prog.base + BitVec.ofNat 64 i) = some (some Arm64.Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hal, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  let p := prog.base + BitVec.ofNat 64 i
  have h := hcells i (by rwa [← hlen])
  rw [getElem!_pos prog.code i hi] at h
  change m.read8 p = _ ∧ m.perm p = _ ∧ m.isLazyFree p = _
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, p, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hlen : wProg.code.length = 84 := by
    change (Arm64.Program.ofWords wBase (linkedWords 2048)).code.length = 84
    rw [ofWords_code_length]
    rfl
  refine codeLoaded_of_cells_fn wProg wMem 84 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = 0x100000 + i := by
    change (BitVec.ofNat 64 0x100000 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100000 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_left (by omega : 0x100000 ≤ 0x100000 + i ∧ 0x100000 + i < 0x100000 + 84)]
  simp

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = 0x100800 + i := by
    change (BitVec.ofNat 64 0x100800 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100800 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100800 + i ∧ 0x100800 + i < 0x100000 + 84)),
    ite_eq_right (by omega : ¬ (0x100060 ≤ 0x100800 + i ∧ 0x100800 + i < 0x100060 + 300)),
    ite_eq_right (by omega : ¬ (0x100360 ≤ 0x100800 + i ∧ 0x100800 + i < 0x100360 + 272)),
    ite_eq_left (by omega : 0x100800 ≤ 0x100800 + i ∧ 0x100800 + i < 0x100800 + 896)]
  simp

private theorem wCell (p : Reference.Address) (high : 0x100800 + 896 ≤ p.toNat) :
    wMem.cells p = some (some Perm.rw, wData p) := by
  dsimp only [wMem]
  rw [ite_eq_right (by omega : ¬ (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 84)),
    ite_eq_right (by omega : ¬ (0x100060 ≤ p.toNat ∧ p.toNat < 0x100060 + 300)),
    ite_eq_right (by omega : ¬ (0x100360 ≤ p.toNat ∧ p.toNat < 0x100360 + 272)),
    ite_eq_right (by omega : ¬ (0x100800 ≤ p.toNat ∧ p.toNat < 0x100800 + 896))]

private theorem wCanRW (p : Reference.Address) (high : 0x100800 + 896 ≤ p.toNat) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hcell := wCell p high
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Arm64.Perm.rw]
  decide


private theorem wChild_loaded : wChild.CodeLoaded wMem := by
  have len : wChild.code.length = 300 := by rw [wChild,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wChild wMem 300 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wChild.base + BitVec.ofNat 64 i).toNat = 0x100060 + i := by
    change (BitVec.ofNat 64 0x100060 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100060 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100060 + i ∧ 0x100060 + i < 0x100000+84)),
    ite_eq_left (by omega : 0x100060 ≤ 0x100060 + i ∧ 0x100060 + i < 0x100060+300)]
  simp

private theorem wFront_loaded : wFront.CodeLoaded wMem := by
  have len : wFront.code.length = 272 := by rw [wFront,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wFront wMem 272 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wFront.base + BitVec.ofNat 64 i).toNat = 0x100360 + i := by
    change (BitVec.ofNat 64 0x100360 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100360 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100360 + i ∧ 0x100360 + i < 0x100000+84)),
    ite_eq_right (by omega : ¬ (0x100060 ≤ 0x100360 + i ∧ 0x100360 + i < 0x100060 + 300)),
    ite_eq_left (by omega : 0x100360 ≤ 0x100360 + i ∧ 0x100360 + i < 0x100360+272)]
  simp

private theorem rdRange (p : Reference.Address) (h : Readable wArgs p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x330000 := by
  simp only [Readable,Within,wArgs] at h
  omega

private theorem wrRange (p : Reference.Address) (h : Writable wArgs p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x330000 := by
  simp only [Writable,Within,wArgs] at h
  omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv,wMemory,wArgs,?_,?_⟩
  · change Entry wMemory wArgs
    constructor <;> first | rfl | (simp only [wArgs,Fits,Apart];decide)
  · change admitted wEnv wMemory wArgs
    refine ⟨⟨rfl,by decide,wFront_loaded,⟨rfl,by decide,wChild_loaded,
      ⟨by decide,rfl,rfl,rfl,rfl,wShaProg_loaded,by decide +kernel⟩,rfl⟩,rfl⟩,?_⟩
    refine {
      loaded := wProg_loaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := ?_
      argFit := by decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => decide +revert
      | _ + 6 => change _ < 6 at hi; omega
    · intro p hs
      change 0x400000 - 864 ≤ p.toNat ∧ p.toNat < 0x400000 at hs
      refine ⟨?_, ?_, ?_⟩
      · intro hi; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (2048 + 896) at hi; omega
      · intro hp;have := rdRange p hp;omega
      · intro hp;have := wrRange p hp;omega
    · intro p hw hi
      have := wrRange p hw
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (2048 + 896) at hi
      omega
    · intro p hp
      change 0x400000 - 864 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
      exact wCanRW p (by omega)
    · intro p hp
      have := rdRange p hp
      exact (wCanRW p (by omega)).1
    · intro p hp
      have := wrRange p hp
      exact wCanRW p (by omega)

end Witness

end Lantern.ARM64.ComputeCommittee
