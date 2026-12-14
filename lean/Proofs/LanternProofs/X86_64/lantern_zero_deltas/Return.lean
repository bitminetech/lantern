import LanternProofs.X86_64.lantern_zero_deltas.Capacity

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option linter.unusedSimpArgs false

abbrev epiloguePath (e : Env) : List (Val × Instr) :=
  [(e.base + 81, addSp), (e.base + 85, returnInst)]

abbrev frameReturn (e : Env) (s : Cpu) : Cpu :=
  { put s .rsp (sp e + 8) with
    flags := Flags.add .q (frameSP e) 8 s.flags
    rip := e.cpu.mem.readSize .q (sp e) }

theorem epilogue (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    {s : Cpu} {trace : List (Val × Instr)} {events : List DataAccess}
    (hp : Prefix e s trace events) (hpc : s.rip = e.base + addr 81)
    (hlive : Live s) (hs : s.regs.get .rsp = frameSP e)
    (hret : s.mem.readSize .q (sp e) = e.cpu.mem.readSize .q (sp e))
    (hcode : bytesLoaded (linkedBytes (callDisp e c)) e.base s.mem) :
    Prefix e (frameReturn e s) (trace ++ epiloguePath e)
      (events ++ [⟨false, sp e, 8⟩]) := by
  let t := atPC e { put s .rsp (sp e) with
    flags := Flags.add .q (frameSP e) 8 s.flags } 85
  have hadd : step addSp s = t := by
    have hnil : s.ms = none := hlive
    simp [step, Cpu.stopped, hnil, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q, hs,
      hpc, t, atPC, Flags.addResult, BitVec.add_assoc, addr, frameSP, sp, BitVec.sub_add_cancel]
  have hpa := advance (ac := []) hm hp hcode hpc
    (show instrAt (callDisp e c) 81 = some addSp by rfl) (by decide) (by decide)
    hlive hadd rfl (by rw [hs]; exact frameCost e)
  have hts : t.regs.get .rsp = sp e := by simp [t, atPC, Regs.get_set_same]
  have hcanon : canonical (t.readMem .q (t.regs.get .rsp)) = true := by
    rw [Cpu.readMem, hts, show t.mem = s.mem from rfl, hret]
    exact ha.returnCanonical
  have htr : step returnInst t = frameReturn e s := by
    rw [step_ret_taken (show Live t from hlive) hcanon, hts]
    simp [t, atPC, Cpu.setReg, Cpu.readMem, hret, Regs.set_set_same]
  have htread : accessOf returnInst t = [⟨false, sp e, 8⟩] := by
    simp [accessOf, dataAccesses, hts]
  have hpb := advance hm hpa hcode (rfl : t.rip = e.base + addr 85)
    (show instrAt (callDisp e c) 85 = some returnInst by rfl) (by decide) (by decide)
    hlive htr htread (by rw [hts]; exact spCost e)
  simpa [List.append_assoc, addr, epiloguePath] using hpb

abbrev failedInvalid (e : Env) (m : Memory) (a : Args) : Cpu :=
  atPC e (put (checkedCount e m a) .rax 70) 81

abbrev failedShort (e : Env) (m : Memory) (a : Args) : Cpu :=
  atPC e (put (checkedSize e m a) .rax 1) 81

theorem invalidPath (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : validatorLimit < count m a) :
    Prefix e (frameReturn e (failedInvalid e m a))
      (countPath e ++ [(e.base + 20, jumpInvalid), (e.base + 69, setInvalid),
        (e.base + 74, skipShort)] ++ epiloguePath e)
      [⟨false, addr a.countPtr, 8⟩, ⟨false, sp e, 8⟩] := by
  have hcode := (hm.loaded ▸ ha.loaded).1
  have hbranch := countBranch e m a hm ha
  rw [ite_eq_left hn] at hbranch
  let t := atPC e (checkedCount e m a) 69
  let u := atPC e (put (checkedCount e m a) .rax 70) 74
  have h1 := advance (ac := []) hm (beginPrefix e m a he hm ha) hcode
    (rfl : (checkedCount e m a).rip = e.base + addr 20)
    (show instrAt (callDisp e c) 20 = some jumpInvalid by rfl) (by decide) (by decide)
    ha.live (show step jumpInvalid (checkedCount e m a) = t from hbranch) rfl
    (by simpa [checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have hmov : step setInvalid t = u := by
    rw [step_mov_reg_imm .d .rax 70 (show Live t from ha.live)]
    simp [t, u, atPC, Value.writeView, Value.trunc, Size.mask, addr, BitVec.add_assoc]
  have h2 := advance (ac := []) hm h1 hcode
    (rfl : t.rip = e.base + addr 69)
    (show instrAt (callDisp e c) 69 = some setInvalid by rfl) (by decide) (by decide)
    ha.live hmov rfl
    (by simpa [t, checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have hc : canonical (e.base + addr 81) = true :=
    bytesLoaded_canonical_at hcode _ (by rw [imageSize]; decide)
  have hjump : step skipShort u = failedInvalid e m a := by
    rw [step_jmp_rel _ (show Live u from ha.live) (by simpa [u, atPC, addr, BitVec.add_assoc] using hc)]
    simp [u, atPC, addr, BitVec.add_assoc]
  have h3 := advance (ac := []) hm h2 hcode
    (rfl : u.rip = e.base + addr 74)
    (show instrAt (callDisp e c) 74 = some skipShort by rfl) (by decide) (by decide)
    ha.live hjump rfl
    (by simpa [u, checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have h4 := epilogue e m a hm ha h3 rfl ha.live
    (by simp [atPC, checkedCount, Regs.get_set_same, Regs.get_set_ne]) rfl hcode
  simpa [List.append_assoc, addr] using h4

theorem shortPath (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hshort : a.extent < required m a) :
    Prefix e (frameReturn e (failedShort e m a))
      (countPath e ++ [(e.base + 20, jumpInvalid), (e.base + 22, requiredSize),
        (e.base + 30, compareSize), (e.base + 33, jumpShort), (e.base + 76, setShort)] ++ epiloguePath e)
      [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩, ⟨false, sp e, 8⟩] := by
  have hcode := (hm.loaded ▸ ha.loaded).1
  let t := atPC e (checkedSize e m a) 76
  have hcap := capacityPath e m a he hm ha hn
  rw [ite_eq_left hshort] at hcap
  have hmov : step setShort t = failedShort e m a := by
    rw [step_mov_reg_imm .d .rax 1 (show Live t from ha.live)]
    simp [t, atPC, Value.writeView, Value.trunc, Size.mask, addr, BitVec.add_assoc]
  have h1 := advance (ac := []) hm hcap hcode
    (rfl : t.rip = e.base + addr 76)
    (show instrAt (callDisp e c) 76 = some setShort by rfl) (by decide) (by decide)
    ha.live hmov rfl
    (by simpa [t, checkedSize, checkedCount, Regs.get_set_same, Regs.get_set_ne] using frameCost e)
  have h2 := epilogue e m a hm ha h1 rfl ha.live
    (by simp [checkedSize, atPC, checkedCount, Regs.get_set_same, Regs.get_set_ne]) rfl hcode
  simpa [List.append_assoc, addr] using h2

end Lantern.Proofs.X86_64.lantern_zero_deltas
