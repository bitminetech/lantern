import LanternProofs.X86_64.lantern_zero_deltas.Memory

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def offsetMem (e : Env) (a : Args) : Mem :=
  e.cpu.mem.writeSize .q (addr (a.list + 8)) 24

def lengthMem (e : Env) (m : Memory) (a : Args) : Mem :=
  (offsetMem e a).writeSize .q (addr (a.list + 16)) (addr (count m a))

def stagedMem (e : Env) (m : Memory) (a : Args) : Mem :=
  (lengthMem e m a).writeSize .q (frameSP e) (addr (8 * count m a))

def enteredMem (e : Env) (m : Memory) (a : Args) : Mem :=
  (stagedMem e m a).writeSize .q (callSP e) (e.base + 67)

def callPrep (e : Env) (m : Memory) (a : Args) : Cpu :=
  let s := atPC e { checkedSize e m a with mem := lengthMem e m a } 47
  let t := step scaleCount s
  let u := put { t with mem := stagedMem e m a } .rdi (frameSP e)
  atPC e { put u .rsi (addr (a.list + 24)) with
    flags := Flags.add .q (addr a.list) 24 t.flags } 62

abbrev entered (e : Env) (m : Memory) (a : Args) (c : Val) : Cpu :=
  { put (callPrep e m a) .rsp (callSP e) with mem := enteredMem e m a, rip := c }

def preparationPath (e : Env) (c : Val) : List (Val × Instr) :=
  [(e.base + 20, jumpInvalid), (e.base + 22, requiredSize),
   (e.base + 30, compareSize), (e.base + 33, jumpShort),
   (e.base + 35, storeOffset), (e.base + 43, storeCount),
   (e.base + 47, scaleCount), (e.base + 51, saveLength),
   (e.base + 55, passLength), (e.base + 58, passBuffer),
   (e.base + 62, invokeZero (callDisp e c))]

theorem stagedStack {e : Env} {c : Val} (hm : Match e c) (i : Nat) (hi : i < 8) :
    stack e (frameSP e + addr i) := by
  have h := stackAt hm 8 i (by omega)
  rwa [show callSP e + addr 8 = frameSP e by dsimp [callSP, frameSP, addr]; bv_omega] at h

theorem enteredStack {e : Env} {c : Val} (hm : Match e c) (i : Nat) (hi : i < 8) :
    stack e (callSP e + addr i) := by
  simpa [addr] using stackAt hm 0 i (by omega)

theorem callMemoriesLoaded (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hcap : required m a ≤ a.extent) :
    Loaded e c (offsetMem e a) ∧ Loaded e c (lengthMem e m a) ∧
      Loaded e c (stagedMem e m a) ∧ Loaded e c (enteredMem e m a) := by
  have hcode := ha.loaded
  rw [hm.loaded] at hcode
  have ho : Loaded e c (offsetMem e a) :=
    dataKeepsLoaded hm ha hcode (fun i hi => headerWriteWithin hcap he (n := 8) (by omega))
  have hn : Loaded e c (lengthMem e m a) :=
    dataKeepsLoaded hm ha ho (fun i hi => headerWriteWithin hcap he (n := 16) (by omega))
  have hs : Loaded e c (stagedMem e m a) :=
    frameKeepsLoaded hm ha hn (stagedStack hm)
  exact ⟨ho, hn, hs, frameKeepsLoaded hm ha hs (enteredStack hm)⟩

theorem callPath (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent) :
    Prefix e (entered e m a c) (countPath e ++ preparationPath e c)
      [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩,
       ⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩,
       ⟨true, frameSP e, 8⟩, ⟨true, callSP e, 8⟩] := by
  have hcode := (hm.loaded ▸ ha.loaded).1
  obtain ⟨hmo, hmn, hms, hme⟩ := callMemoriesLoaded e m a he hm ha hcap
  have h0 := capacityPath e m a he hm ha hn
  rw [ite_eq_right (Nat.not_lt.mpr hcap)] at h0
  let s0 := atPC e (checkedSize e m a) 35
  let s1 := atPC e { s0 with mem := offsetMem e a } 43
  let s2 := atPC e { s1 with mem := lengthMem e m a } 47
  let s3 := step scaleCount s2
  let s4 := atPC e { s3 with mem := stagedMem e m a } 55
  let s5 := atPC e (put s4 .rdi (frameSP e)) 58
  have sp0 : s0.regs.get .rsp = frameSP e := by
    simp [s0, atPC, checkedSize, checkedCount, Regs.get_set_ne, Regs.get_set_same]
  have a0 : s0.regs.get .rsi = addr a.list := by
    simp [s0, atPC, checkedSize, checkedCount, Regs.get_set_ne, argList ha]
  have n0 : s0.regs.get .rdx = addr (count m a) := by
    simp [s0, atPC, checkedSize, checkedCount, Regs.get_set_ne, Regs.get_set_same]
  have ho : step storeOffset s0 = s1 := by
    have hl : s0.ms = none := ha.live
    have ha : s0.rip = e.base + 35 := rfl
    have hm : s0.mem = e.cpu.mem := rfl
    simp [step, storeOffset, Cpu.stopped, hl, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, trunc_q, Ea.addr, Ea.offset, a0,
      s1, offsetMem, atPC, ha, hm, addr, BitVec.ofNat_add, BitVec.add_assoc]
  have hao : accessOf storeOffset s0 = [⟨true, addr (a.list + 8), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, a0, addr, BitVec.ofNat_add]
  have h1 := advance hm h0 hcode (rfl : s0.rip = e.base + addr 35)
    (show instrAt (callDisp e c) 35 = some storeOffset by rfl) (by decide) (by decide)
    ha.live ho hao (by rw [sp0]; exact frameCost e)
  have hh : step storeCount s1 = s2 := by
    rw [step_mov_mem_reg .q _ .rdx (show Live s1 from ha.live) rfl]
    simp [s1, s2, lengthMem, atPC, Ea.addr, Ea.offset, getReg_q,
      show s1.regs = s0.regs from rfl, a0, n0, addr, BitVec.ofNat_add, BitVec.add_assoc]
  have hah : accessOf storeCount s1 = [⟨true, addr (a.list + 16), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
      show s1.regs = s0.regs from rfl, a0, addr, BitVec.ofNat_add]
  have h2 := advance hm h1 hmo.1 (rfl : s1.rip = e.base + addr 43)
    (show instrAt (callDisp e c) 43 = some storeCount by rfl) (by decide) (by decide)
    ha.live hh hah (by rw [show s1.regs = s0.regs from rfl, sp0]; exact frameCost e)
  have hshift := step_shift_reg_nonzero (s := s2) (len := 4) .shl .q .rdx 3
    (show Live s2 from ha.live) (by decide)
  have hsp3 : s3.regs.get .rsp = frameSP e := by
    simp [s3, hshift, Regs.get_set_ne, show s2.regs = s0.regs from rfl, sp0]
  have ht3 : s3.rip = e.base + addr 51 := by
    simp [s3, hshift, s2, atPC, addr, BitVec.add_assoc]
  have hm3 : s3.mem = lengthMem e m a := by rw [show s3 = step scaleCount s2 from rfl, hshift]
  have hlive3 : Live s3 := by rw [show s3 = step scaleCount s2 from rfl, hshift]; exact ha.live
  have hn3 : s3.regs.get .rdx = addr (8 * count m a) := by
    simp [s3, hshift, Regs.get_set_same, getReg_q, show s2.regs = s0.regs from rfl,
      n0, show Flags.shiftCount Size.q 3 = 3 by decide, trunc_q, addr, BitVec.ofNat_mul]
    rw [BitVec.mul_comm]
    exact BitVec.shiftLeft_eq_mul_twoPow _ _
  have h3 := advance (ac := []) hm h2 hmn.1 (rfl : s2.rip = e.base + addr 47)
    (show instrAt (callDisp e c) 47 = some scaleCount by rfl) (by decide) (by decide)
    ha.live (rfl : step scaleCount s2 = s3) rfl
    (by rw [show s2.regs = s0.regs from rfl, sp0]; exact frameCost e)
  have hsave : step saveLength s3 = s4 := by
    rw [step_mov_mem_reg .q _ .rdx hlive3 rfl]
    simp [s4, atPC, Ea.addr, Ea.offset, hsp3, getReg_q, hn3, hm3,
      stagedMem, ht3, addr, BitVec.add_assoc]
  have h4 := advance hm h3 (by rw [hm3]; exact hmn.1) ht3
    (show instrAt (callDisp e c) 51 = some saveLength by rfl) (by decide) (by decide)
    hlive3 hsave
    (show accessOf saveLength s3 = [⟨true, frameSP e, 8⟩] by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hsp3])
    (by rw [hsp3]; exact frameCost e)
  have hpass : step passLength s4 = s5 := by
    rw [step_mov_reg_reg .q .rdi .rsp (show Live s4 from hlive3)]
    simp [s4, s5, atPC, getReg_q, hsp3, addr, BitVec.add_assoc]
  have h5 := advance (ac := []) hm h4 hms.1 (rfl : s4.rip = e.base + addr 55)
    (show instrAt (callDisp e c) 55 = some passLength by rfl) (by decide) (by decide)
    hlive3 hpass rfl (by rw [show s4.regs = s3.regs from rfl, hsp3]; exact frameCost e)
  have ha5 : s5.regs.get .rsi = addr a.list := by
    simp [s5, s4, s3, atPC, hshift, Regs.get_set_ne, show s2.regs = s0.regs from rfl, a0]
  have hsp5 : s5.regs.get .rsp = frameSP e := by
    simp [s5, s4, atPC, Regs.get_set_ne, hsp3]
  have hbuf : step passBuffer s5 = callPrep e m a := by
    have hadd (s : Cpu) (hl : Live s) : step passBuffer s =
        { put s .rsi (s.regs.get .rsi + 24) with
          flags := Flags.add .q (s.regs.get .rsi) 24 s.flags
          rip := s.rip + 4 } := by
      have hnil : s.ms = none := hl
      simp [step, Cpu.stopped, hnil, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q, Flags.addResult]
    rw [hadd _ (show Live s5 from hlive3), ha5]
    change { put s5 .rsi (addr a.list + 24) with
      flags := Flags.add .q (addr a.list) 24 s5.flags
      rip := (e.base + 58) + 4 } = _
    rw [show addr a.list + 24 = addr (a.list + 24) by simp [addr, BitVec.ofNat_add],
      show (e.base + 58) + 4 = e.base + 62 by bv_omega]
    rfl
  have h6 := advance (ac := []) hm h5 hms.1 (rfl : s5.rip = e.base + addr 58)
    (show instrAt (callDisp e c) 58 = some passBuffer by rfl) (by decide) (by decide)
    hlive3 hbuf rfl (by rw [hsp5]; exact frameCost e)
  have hsp6 : (callPrep e m a).regs.get .rsp = frameSP e := by
    change ((s5.regs).set .rsi _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), hsp5]
  have hdest : (callPrep e m a).rip + addr 5 + callDisp e c = c := by
    change e.base + addr 62 + addr 5 + _ = _
    change (e.base + 62) + 5 + (c - (e.base + 67)) = _
    bv_omega
  have hcall : step (invokeZero (callDisp e c)) (callPrep e m a) = entered e m a c := by
    rw [step_call_rel _ (show Live (callPrep e m a) from hlive3)
      (by rw [hdest]; simpa using bytesLoaded_canonical_at hme.2 0 (by decide))]
    rw [hsp6, hdest]
    change { put (callPrep e m a) .rsp (frameSP e - 8) with
      mem := (stagedMem e m a).writeSize .q (frameSP e - 8) ((e.base + 62) + 5),
      rip := c } = _
    rw [show frameSP e - 8 = callSP e by dsimp only [frameSP, callSP]; bv_omega,
      show (e.base + 62) + 5 = e.base + 67 by bv_omega]
    rfl
  have haCall : accessOf (invokeZero (callDisp e c)) (callPrep e m a) =
      [⟨true, callSP e, 8⟩] := by
    simp [accessOf, dataAccesses, hsp6, callSP, frameSP]
    bv_omega
  have h7 := advance hm h6 hms.1 (rfl : (callPrep e m a).rip = e.base + addr 62)
    (show instrAt (callDisp e c) 62 = some (invokeZero (callDisp e c)) by simp [instrAt, program])
    (by change 62 + 5 ≤ 86; decide) (by decide) hlive3 hcall haCall (by rw [hsp6]; exact frameCost e)
  simpa [preparationPath, List.append_assoc, addr] using h7

end Lantern.Proofs.X86_64.lantern_zero_deltas
