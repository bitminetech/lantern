import LanternProofs.ARM64.MerkleRoot.Program

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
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
private def wShaBase : BitVec 64 := wBase + 1024#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000,0x210000,0x220000,0x240000,1,0⟩

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (Lantern.Proofs.ARM64.lantern_sha256_at.Linked.relocatedWords 968#64).toList [] Arm64.noSyscalls

private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wFront := Program.ofWords (wBase+624#64) words.toList

private def wData (p : Reference.Address) : BitVec 8 :=
  if 0x210000 ≤ p.toNat ∧ p.toNat < 0x210000 + 1280 then
    (MerkleZeros.rootByte (p.toNat - 0x210000)).toBitVec
  else if p = addr wArgs.depth then 1#8 else 0#8

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76 then
        some (some Perm.rx, wProg.code[p.toNat - 0x100000]!)
      else if 0x100270 ≤ p.toNat ∧ p.toNat < 0x100270 + 280 then
        some (some Perm.rx, wFront.code[p.toNat - 0x100270]!)
      else if 0x100400 ≤ p.toNat ∧ p.toNat < 0x100400 + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - 0x100400]!)
      else some (some Perm.rw, wData p) }

private def wMemory : Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase + 624#64
    sp := wSp
    regs := (((RegFile.empty.write 0#5 (addr wArgs.tree)).write 1#5 (addr wArgs.zeros)).write
        2#5 (addr wArgs.depth)).write 3#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 1024 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else if p = wBase then "lantern_sr_hash" else ""
    mkEvent := mkEvent
    stackBytes := 688
    entryOffset := 624 }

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
    change (Arm64.Program.ofWords wBase (Lantern.Proofs.ARM64.lantern_sha256_at.Linked.relocatedWords 968#64).toList).code.length = 76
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
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = 0x100400 + i := by
    change (BitVec.ofNat 64 0x100400 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100400 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100400 + i ∧ 0x100400 + i < 0x100000 + 76)),
    ite_eq_right (by omega : ¬ (0x100270 ≤ 0x100400 + i ∧ 0x100400 + i < 0x100270 + 280)),
    ite_eq_left (by omega : 0x100400 ≤ 0x100400 + i ∧ 0x100400 + i < 0x100400 + 896)]
  simp

private theorem wCell (p : Reference.Address) (high : 0x100400 + 896 ≤ p.toNat) :
    wMem.cells p = some (some Perm.rw, wData p) := by
  dsimp only [wMem]
  rw [ite_eq_right (by omega : ¬ (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76)),
    ite_eq_right (by omega : ¬ (0x100270 ≤ p.toNat ∧ p.toNat < 0x100270 + 280)),
    ite_eq_right (by omega : ¬ (0x100400 ≤ p.toNat ∧ p.toNat < 0x100400 + 896))]

private theorem wCanRW (p : Reference.Address) (high : 0x100400 + 896 ≤ p.toNat) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hcell := wCell p high
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Arm64.Perm.rw]
  decide


private theorem wFront_loaded : wFront.CodeLoaded wMem := by
  have len : wFront.code.length = 280 := by rw [wFront,ofWords_code_length];rfl
  refine codeLoaded_of_cells_fn wFront wMem 280 (by decide) len (by decide) (fun i hi => ?_)
  have hp : (wFront.base + BitVec.ofNat 64 i).toNat = 0x100270 + i := by
    change (BitVec.ofNat 64 0x100270 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100270 + i < 2^64;omega)];rfl
  dsimp only [wMem]
  rw [hp,ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100270 + i ∧ 0x100270 + i < 0x100000+76)),
    ite_eq_left (by omega : 0x100270 ≤ 0x100270 + i ∧ 0x100270 + i < 0x100270+280)]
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
    constructor <;> try (first | rfl | (simp only [wArgs,Fits,Apart];decide))
    intro i hi
    have hp : (addr (wArgs.zeros+i)).toNat = 0x210000+i := by
      simp only [addr,wArgs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 0x210000+i < 2^64)]
    have hc := wCell (addr (wArgs.zeros+i)) (by omega)
    unfold byteAt wMemory Arm64.Memory.read8
    simp only [hc,wData,hp,ite_eq_left (by omega : 0x210000 ≤ 0x210000+i ∧ 0x210000+i < 0x210000+1280),
      Nat.add_sub_cancel_left]
  · change admitted wEnv wMemory wArgs
    refine ⟨⟨rfl,by decide,wFront_loaded,
      ⟨by decide,rfl,rfl,rfl,rfl,wShaProg_loaded,by decide +kernel⟩,rfl⟩,?_⟩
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
      | 0 | 1 | 2 | 3 => decide +revert
      | _ + 4 => change _ < 4 at hi; omega
    · intro p hs
      change 0x400000 - 688 ≤ p.toNat ∧ p.toNat < 0x400000 at hs
      refine ⟨?_, ?_, ?_⟩
      · intro hi; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (1024 + 896) at hi; omega
      · intro hp;have := rdRange p hp;omega
      · intro hp;have := wrRange p hp;omega
    · intro p hw hi
      have := wrRange p hw
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (1024 + 896) at hi
      omega
    · intro p hp
      change 0x400000 - 688 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
      exact wCanRW p (by omega)
    · intro p hp
      have := rdRange p hp
      exact (wCanRW p (by omega)).1
    · intro p hp
      have := wrRange p hp
      exact wCanRW p (by omega)

end Witness

end Lantern.ARM64.MerkleRoot
