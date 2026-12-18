import LanternProofs.ARM64.GetDomain.Program

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShaBase : BitVec 64 := wBase + 384#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200100, 0x200108, 0x210000, 0x320000, 256, 1048576⟩

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (Lantern.Proofs.ARM64.lantern_sha256_at.Linked.relocatedWords 328#64).toList [] Arm64.noSyscalls

private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wFront := Program.ofWords (wBase+80#64) ForkDataRoot.words.toList
private def wCaller := Program.ofWords (wBase+176#64) ComputeDomain.words.toList
private def wGet := Program.ofWords (wBase+272#64) words.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76 then
        some (some Perm.rx, wProg.code[p.toNat - 0x100000]!)
      else if 0x100050 ≤ p.toNat ∧ p.toNat < 0x100050 + 96 then
        some (some Perm.rx, wFront.code[p.toNat - 0x100050]!)
      else if 0x1000b0 ≤ p.toNat ∧ p.toNat < 0x1000b0 + 96 then
        some (some Perm.rx, wCaller.code[p.toNat - 0x1000b0]!)
      else if 0x100110 ≤ p.toNat ∧ p.toNat < 0x100110 + 40 then
        some (some Perm.rx, wGet.code[p.toNat - 0x100110]!)
      else if 0x100180 ≤ p.toNat ∧ p.toNat < 0x100180 + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - 0x100180]!)
      else some (some Perm.rw, if p = addr (wArgs.work+2) then 16#8 else 0#8) }

private def wMemory : Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase + 272#64
    sp := wSp
    regs := ((((RegFile.empty.write 0#5 (addr wArgs.state)).write 1#5 (addr wArgs.kind)).write
        2#5 (addr wArgs.epoch)).write 3#5 (addr wArgs.work)).write 4#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 384 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else "lantern_compute_fork_data_root"
    mkEvent := mkEvent
    stackBytes := 496
    entryOffset := 272 }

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
  have hlen : wProg.code.length = 76 := by
    change (Arm64.Program.ofWords wBase (Lantern.Proofs.ARM64.lantern_sha256_at.Linked.relocatedWords 328#64).toList).code.length = 76
    rw [ofWords_code_length, Array.length_toList]
    rfl
  refine codeLoaded_of_cells_fn wProg wMem 76 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = 0x100000 + i := by
    change (BitVec.ofNat 64 0x100000 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100000 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_left (by omega : 0x100000 ≤ 0x100000 + i ∧ 0x100000 + i < 0x100000 + 76)]
  simp

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = 0x100180 + i := by
    change (BitVec.ofNat 64 0x100180 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100180 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100180 + i ∧ 0x100180 + i < 0x100000 + 76)),
    ite_eq_right (by omega : ¬ (0x100050 ≤ 0x100180 + i ∧ 0x100180 + i < 0x100050 + 96)),
    ite_eq_right (by omega : ¬ (0x1000b0 ≤ 0x100180 + i ∧ 0x100180 + i < 0x1000b0 + 96)),
    ite_eq_right (by omega : ¬ (0x100110 ≤ 0x100180 + i ∧ 0x100180 + i < 0x100110 + 40)),
    ite_eq_left (by omega : 0x100180 ≤ 0x100180 + i ∧ 0x100180 + i < 0x100180 + 896)]
  simp

private theorem wCanRW (p : Reference.Address) (high : 0x100180 + 896 ≤ p.toNat) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hcell : wMem.cells p = some (some Perm.rw, if p = addr (wArgs.work+2) then 16#8 else 0#8) := by
    dsimp only [wMem]
    rw [ite_eq_right (by omega : ¬ (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76)),
      ite_eq_right (by omega : ¬ (0x100050 ≤ p.toNat ∧ p.toNat < 0x100050 + 96)),
      ite_eq_right (by omega : ¬ (0x1000b0 ≤ p.toNat ∧ p.toNat < 0x1000b0 + 96)),
      ite_eq_right (by omega : ¬ (0x100110 ≤ p.toNat ∧ p.toNat < 0x100110 + 40)),
      ite_eq_right (by omega : ¬ (0x100180 ≤ p.toNat ∧ p.toNat < 0x100180 + 896))]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Arm64.Perm.rw]
  decide


private theorem wFront_loaded : wFront.CodeLoaded wMem := by
  have len : wFront.code.length = 96 := by rw [wFront,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wFront wMem 96 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wFront.base + BitVec.ofNat 64 i).toNat = 0x100050 + i := by
    change (BitVec.ofNat 64 0x100050 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100050 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100050 + i ∧ 0x100050 + i < 0x100000+76)),
    ite_eq_left (by omega : 0x100050 ≤ 0x100050 + i ∧ 0x100050 + i < 0x100050+96)]
  simp

private theorem wCaller_loaded : wCaller.CodeLoaded wMem := by
  have len : wCaller.code.length = 96 := by rw [wCaller,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wCaller wMem 96 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wCaller.base + BitVec.ofNat 64 i).toNat = 0x1000b0 + i := by
    change (BitVec.ofNat 64 0x1000b0 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x1000b0 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x1000b0 + i ∧ 0x1000b0 + i < 0x100000+76)),
    ite_eq_right (by omega : ¬ (0x100050 ≤ 0x1000b0 + i ∧ 0x1000b0 + i < 0x100050+96)),
    ite_eq_left (by omega : 0x1000b0 ≤ 0x1000b0 + i ∧ 0x1000b0 + i < 0x1000b0+96)]
  simp

private theorem wGet_loaded : wGet.CodeLoaded wMem := by
  have len : wGet.code.length = 40 := by rw [wGet,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wGet wMem 40 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wGet.base + BitVec.ofNat 64 i).toNat = 0x100110 + i := by
    change (BitVec.ofNat 64 0x100110 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100110 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100110 + i ∧ 0x100110 + i < 0x100000+76)),
    ite_eq_right (by omega : ¬ (0x100050 ≤ 0x100110 + i ∧ 0x100110 + i < 0x100050+96)),
    ite_eq_right (by omega : ¬ (0x1000b0 ≤ 0x100110 + i ∧ 0x100110 + i < 0x1000b0+96)),
    ite_eq_left (by omega : 0x100110 ≤ 0x100110 + i ∧ 0x100110 + i < 0x100110+40)]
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
    refine ⟨⟨rfl,by decide,wGet_loaded,⟨rfl,by decide,wCaller_loaded,⟨rfl,by decide,wFront_loaded,
      ⟨by decide,rfl,rfl,rfl,rfl,wShaProg_loaded,by decide +kernel⟩⟩,by decide⟩⟩,?_⟩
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
      | 0 | 1 | 2 | 3 | 4 => decide +revert
      | _ + 5 => change _ < 5 at hi; omega
    · intro p hs
      change 0x400000 - 496 ≤ p.toNat ∧ p.toNat < 0x400000 at hs
      refine ⟨?_, ?_, ?_⟩
      · intro hi; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (384 + 896) at hi; omega
      · intro hp;have := rdRange p hp;omega
      · intro hp;have := wrRange p hp;omega
    · intro p hw hi
      have := wrRange p hw
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (384 + 896) at hi
      omega
    · intro p hp
      change 0x400000 - 496 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
      exact wCanRW p (by omega)
    · intro p hp
      have := rdRange p hp
      exact (wCanRW p (by omega)).1
    · intro p hp
      have := wrRange p hp
      exact wCanRW p (by omega)

end Witness

end Lantern.ARM64.GetDomain
