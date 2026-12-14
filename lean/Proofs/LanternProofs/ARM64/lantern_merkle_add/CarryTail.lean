import LanternProofs.ARM64.lantern_merkle_add.HashCall

/-! Update the carry state and use the physical loop-back or exit branch. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

private def shiftSize : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 20#5) 1 63
private def nextLevel : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false
private def compareLimit : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 21#5) 40#12 false
private def repeatCarry : Arm64.Instr := .bCond .CC 0xffffffffffffffac#64
private def exitCarry : Arm64.Instr := .b 32#64

private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem compareResult :
    ∀ k : Fin 41, Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (BitVec.ofNat 64 k.val) (~~~40#64) true).2 =
      decide (k.val < 40) := by decide

def carryTailEvents (base sp : BitVec 64) (level : Nat) : List Event :=
  [evNoMem base 37 sp, evNoMem base 38 sp, evNoMem base 39 sp, evNoMem base 40 sp] ++
    if level + 1 < MERKLE_DEPTH then [] else [evNoMem base 41 sp]

theorem runCarryTail (e : Contract.Env) (layout : HasLinkedCode e) (s : Arm64.State)
    (hcl : e.prog.CodeLoaded s.mem) (hpc : s.pc = caller e + 148#64) (hrun : s.status = .Running)
    (size level : Nat) (hsize : size < 2 ^ 64) (hlevel : level < MERKLE_DEPTH)
    (hsz : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 size)
    (hlv : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 level) :
    ∃ f, DWalkSeg e.prog e.mkEvent 0 0 s f (carryTailEvents (caller e) s.sp level) ∧
      f.status = .Running ∧
      f.pc = caller e + (if level + 1 < MERKLE_DEPTH then 76#64 else 196#64) ∧
      f.mem = s.mem ∧ f.sp = s.sp ∧
      f.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (size / 2) ∧
      f.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (level + 1) ∧
      (∀ r : BitVec 5, r ≠ 20#5 → r ≠ 21#5 → f.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let s1 := (s.writeReg64 (.gpr 20#5) (BitVec.ofNat 64 (size / 2))).advancePC
  let s2 := (s1.writeReg64 (.gpr 21#5) (BitVec.ofNat 64 (level + 1))).advancePC
  let s3 := (s2.setPState (Arm64.AddWithCarry64 (BitVec.ofNat 64 (level + 1)) (~~~40#64) true).2).advancePC
  have pc1 : s1.pc = caller e + 152#64 := by change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have pc2 : s2.pc = caller e + 156#64 := by change s1.pc + 4#64 = _; rw [pc1]; bv_omega
  have pc3 : s3.pc = caller e + 160#64 := by change s2.pc + 4#64 = _; rw [pc2]; bv_omega
  have fetch0 : e.prog.fetchMem s.mem s.pc = some shiftSize := by
    rw [hpc]
    exact (fetchCaller layout s hcl ⟨37, by decide⟩).trans (by change Arm64.decode 0xd341fe94#32 = _; rfl)
  have fetch1 : e.prog.fetchMem s1.mem s1.pc = some nextLevel := by
    rw [pc1]
    exact (fetchCaller layout s hcl ⟨38, by decide⟩).trans (by change Arm64.decode 0x910006b5#32 = _; rfl)
  have fetch2 : e.prog.fetchMem s2.mem s2.pc = some compareLimit := by
    rw [pc2]
    exact (fetchCaller layout s hcl ⟨39, by decide⟩).trans (by change Arm64.decode 0xf100a2bf#32 = _; rfl)
  have fetch3 : e.prog.fetchMem s3.mem s3.pc = some repeatCarry := by
    rw [pc3]
    exact (fetchCaller layout s hcl ⟨40, by decide⟩).trans (by change Arm64.decode 0x54fffd63#32 = _; rfl)
  have eval0 : e.prog.evalInst shiftSize s = s1 := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    change (s.writeReg64 (.gpr 20#5) (s.readReg64 (.gpr 20#5) >>> 1)).advancePC = s1
    rw [hsz, bv_lsr1_ofNat size hsize]
  have eval1 : e.prog.evalInst nextLevel s1 = s2 := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls)
      (.addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false) s1 = s2
    rw [exec_addSub_add_noflags, show s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5)
      from writeReg64_readReg64_diff s 20#5 21#5 _ (by decide), hlv]
    change (s1.writeReg64 (.gpr 21#5) (BitVec.ofNat 64 level + 1#64)).advancePC = _
    rw [← BitVec.ofNat_add]
  have hlv2 : s2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (level + 1) :=
    writeReg64_readReg64_same s1 21#5 (by decide) _
  have hsz2 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (size / 2) :=
    (writeReg64_readReg64_diff s1 21#5 20#5 _ (by decide)).trans (writeReg64_readReg64_same s 20#5 (by decide) _)
  have eval2 : e.prog.evalInst compareLimit s2 = s3 := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    change (s2.setPState (Arm64.AddWithCarry64 (s2.readReg64 (.gpr 21#5)) (~~~40#64) true).2).advancePC = s3
    rw [hlv2]
  have cond : Arm64.ConditionHolds .CC s3.pstate = decide (level + 1 < MERKLE_DEPTH) := by
    exact compareResult ⟨level + 1, by have : level < 40 := hlevel; omega⟩
  have first : DWalkSeg e.prog e.mkEvent 0 0 s s3
      [e.mkEvent shiftSize s, e.mkEvent nextLevel s1, e.mkEvent compareLimit s2] := by
    refine .step hrun fetch0 (by simp [shiftSize, isReturn]) ?_
    rw [eval0]; change DWalkSeg e.prog e.mkEvent 0 0 s1 s3 _
    refine .step hrun fetch1 (by simp [nextLevel, isReturn]) ?_
    rw [eval1]; change DWalkSeg e.prog e.mkEvent 0 0 s2 s3 _
    refine .step hrun fetch2 (by simp [compareLimit, isReturn]) ?_
    rw [eval2]; exact .refl 0 s3
  have tr1 : [e.mkEvent shiftSize s, e.mkEvent nextLevel s1, e.mkEvent compareLimit s2,
        e.mkEvent repeatCarry s3] =
      [evNoMem (caller e) 37 s.sp, evNoMem (caller e) 38 s.sp,
       evNoMem (caller e) 39 s.sp, evNoMem (caller e) 40 s.sp] := by
    rw [layout.event]
    have hsp1 : s1.sp = s.sp := rfl
    have hsp2 : s2.sp = s.sp := rfl
    have hsp3 : s3.sp = s.sp := rfl
    simp only [evNoMem, shiftSize, nextLevel, compareLimit, repeatCarry, lantern_sha256_short.mkEvent,
      dataAccesses, hpc, pc1, pc2, pc3, hsp1, hsp2, hsp3]
  have eval3 : e.prog.evalInst repeatCarry s3 =
      if level + 1 < MERKLE_DEPTH then s3.setPC (caller e + 76#64) else s3.advancePC := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    change (if Arm64.ConditionHolds .CC s3.pstate then s3.setPC (s3.pc + 0xffffffffffffffac#64)
            else s3.advancePC) = _
    rw [cond, pc3, show caller e + 160#64 + 0xffffffffffffffac#64 = caller e + 76#64 by bv_omega]
    simp
  have reg (r : BitVec 5) (h20 : r ≠ 20#5) (h21 : r ≠ 21#5) :
      s3.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (writeReg64_readReg64_diff s1 21#5 r _ h21).trans (writeReg64_readReg64_diff s 20#5 r _ h20)
  by_cases next : level + 1 < MERKLE_DEPTH
  · let f := s3.setPC (caller e + 76#64)
    have tail : DWalkSeg e.prog e.mkEvent 0 0 s3 f [e.mkEvent repeatCarry s3] := by
      refine .step hrun fetch3 (by simp [repeatCarry, isReturn]) ?_
      rw [eval3, ite_eq_left next]; exact .refl 0 f
    have walk := first.trans tail
    change DWalkSeg e.prog e.mkEvent 0 0 s f
      [e.mkEvent shiftSize s, e.mkEvent nextLevel s1, e.mkEvent compareLimit s2, e.mkEvent repeatCarry s3] at walk
    rw [tr1] at walk
    exact ⟨f, by simpa [carryTailEvents, next] using walk, hrun, by simp [f, next], rfl, rfl, hsz2, hlv2, reg⟩
  · let s4 := s3.advancePC
    let f := s4.setPC (caller e + 196#64)
    have pc4 : s4.pc = caller e + 164#64 := by change s3.pc + 4#64 = _; rw [pc3]; bv_omega
    have fetch4 : e.prog.fetchMem s4.mem s4.pc = some exitCarry := by
      rw [pc4]
      exact (fetchCaller layout s hcl ⟨41, by decide⟩).trans (by change Arm64.decode 0x14000008#32 = _; rfl)
    have eval4 : e.prog.evalInst exitCarry s4 = f := by
      rw [layout.program, linkedProg, evalInst_ofWords]
      change s4.setPC (s4.pc + 32#64) = s4.setPC (caller e + 196#64)
      rw [pc4, show caller e + 164#64 + 32#64 = caller e + 196#64 by bv_omega]
    have tail : DWalkSeg e.prog e.mkEvent 0 0 s3 f [e.mkEvent repeatCarry s3, e.mkEvent exitCarry s4] := by
      refine .step hrun fetch3 (by simp [repeatCarry, isReturn]) ?_
      rw [eval3, ite_eq_right next]
      refine .step hrun fetch4 (by simp [exitCarry, isReturn]) ?_
      rw [eval4]; exact .refl 0 f
    have walk := first.trans tail
    change DWalkSeg e.prog e.mkEvent 0 0 s f
      ([e.mkEvent shiftSize s, e.mkEvent nextLevel s1, e.mkEvent compareLimit s2, e.mkEvent repeatCarry s3] ++
       [e.mkEvent exitCarry s4]) at walk
    rw [tr1] at walk
    have tr4 : e.mkEvent exitCarry s4 = evNoMem (caller e) 41 s.sp := by
      rw [layout.event]
      have hsp4 : s4.sp = s.sp := rfl
      simp only [evNoMem, exitCarry, lantern_sha256_short.mkEvent, dataAccesses, pc4, hsp4]
    rw [tr4] at walk
    exact ⟨f, by simpa [carryTailEvents, next] using walk, hrun, by simp [f, next], rfl, rfl, hsz2, hlv2, reg⟩

end Lantern.Proofs.ARM64.lantern_merkle_add
