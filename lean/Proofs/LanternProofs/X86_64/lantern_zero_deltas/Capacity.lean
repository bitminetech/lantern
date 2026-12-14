import LanternProofs.X86_64.lantern_zero_deltas.Prefix

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev validCount (e : Env) (m : Memory) (a : Args) : Cpu :=
  atPC e (checkedCount e m a) 22

abbrev requiredState (e : Env) (m : Memory) (a : Args) : Cpu :=
  atPC e (put (validCount e m a) .rcx (addr (required m a))) 30

def checkedSize (e : Env) (m : Memory) (a : Args) : Cpu :=
  let s := requiredState e m a
  atPC e { s with flags := Flags.sub .q (addr a.extent) (addr (required m a)) s.flags } 33

theorem compareMemoryRegister (s : Cpu) (hlive : Live s) :
    step compareSize s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi))
          (s.regs.get .rcx) s.flags
        rip := s.rip + 3 } := by
  have hnil : s.ms = none := hlive
  simp [step, Cpu.stopped, hnil, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
    Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, getReg_q, trunc_q]

theorem capacityPath (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) :
    Prefix e (atPC e (checkedSize e m a) (if a.extent < required m a then 76 else 35))
      (countPath e ++ [(e.base + 20, jumpInvalid), (e.base + 22, requiredSize),
        (e.base + 30, compareSize), (e.base + 33, jumpShort)])
      [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩] := by
  have hcode := (hm.loaded ▸ ha.loaded).1
  have hpc := countBranch e m a hm ha
  rw [ite_eq_right (Nat.not_lt.mpr hn)] at hpc
  have hs1 := advance (ac := []) hm (beginPrefix e m a he hm ha) hcode
    (rfl : (checkedCount e m a).rip = e.base + addr 20)
    (show instrAt (callDisp e c) 20 = some jumpInvalid by rfl) (by decide) (by decide)
    ha.live hpc rfl
    (by simpa [checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have hlea : step requiredSize (validCount e m a) = requiredState e m a := by
    rw [step_lea .q .rcx _ (show Live (validCount e m a) from ha.live) rfl]
    simp [atPC, checkedCount, Regs.get_set_same, Regs.get_set_ne, Ea.offset, addr,
      required, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_mul, Scale.toVal]
    rw [BitVec.add_comm, BitVec.mul_comm]
  have hs2 := advance (ac := []) hm hs1 hcode
    (rfl : (validCount e m a).rip = e.base + addr 22)
    (show instrAt (callDisp e c) 22 = some requiredSize by rfl) (by decide) (by decide)
    ha.live hlea rfl
    (by simpa [checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have hmem : e.cpu.mem.readSize .q (addr a.list) = addr a.extent := by
    rw [← he.accurate]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.memory (by
      have hf := he.listFits
      have hh := he.headerFits
      unfold Fits at hf ⊢
      omega)
  have hr : (requiredState e m a).regs.get .rsi = addr a.list := by
    simp [requiredState, validCount, checkedCount, atPC, Regs.get_set_ne, argList ha]
  have hcmp : step compareSize (requiredState e m a) = checkedSize e m a := by
    rw [compareMemoryRegister _ (show Live (requiredState e m a) from ha.live)]
    simp [checkedSize, hr, requiredState, atPC, Regs.get_set_same, hmem, checkedCount, addr, BitVec.add_assoc, Regs.get_set_ne, argList ha]
  have hread : accessOf compareSize (requiredState e m a) = [⟨false, addr a.list, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hr]
  have hs3 := advance hm hs2 hcode
    (rfl : (requiredState e m a).rip = e.base + addr 30)
    (show instrAt (callDisp e c) 30 = some compareSize by rfl) (by decide) (by decide)
    ha.live hcmp hread
    (by simpa [requiredState, checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have hcanonical : canonical (e.base + addr (33 + 2 + 41)) = true :=
    bytesLoaded_canonical_at hcode _ (by rw [imageSize]; decide)
  have hbranch := conditional e (checkedSize e m a) 33 41 rfl (show Live (checkedSize e m a) from ha.live)
    hcanonical
  change step jumpShort (checkedSize e m a) = _ at hbranch
  have hsize : a.extent < 2 ^ 64 := by
    rw [← he.accurate]
    exact Zero.count_lt m ⟨a.list, a.countPtr⟩
  have hcarry : (checkedSize e m a).flags.cf = decide (a.extent < required m a) := by
    change Cc.b.eval (checkedSize e m a).flags = _
    simp [checkedSize, cc_b_of_sub, uval_q, addr, Nat.mod_eq_of_lt hsize,
      Nat.mod_eq_of_lt (required_fits hn)]
  rw [hcarry] at hbranch
  have hs4 := advance (ac := []) hm hs3 hcode
    (rfl : (checkedSize e m a).rip = e.base + addr 33)
    (show instrAt (callDisp e c) 33 = some jumpShort by rfl) (by decide) (by decide)
    ha.live (by simpa using hbranch) rfl
    (by simpa [checkedSize, requiredState, checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  simpa [List.append_assoc, addr] using hs4

end Lantern.Proofs.X86_64.lantern_zero_deltas
