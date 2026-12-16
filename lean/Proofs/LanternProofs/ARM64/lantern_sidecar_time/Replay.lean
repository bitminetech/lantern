import LanternProofs.ARM64.lantern_sidecar_time.Steps
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.ARM64.lantern_sidecar_time

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000

open Lantern.Proofs.SidecarTime
open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep)

theorem getPState (s : State) (p : PState) (k : Nat) : get (s.setPState p) k = get s k := rfl
theorem getMem (s : State) (mem : Arm64.Memory) (j : Nat) : get (s.setMem mem) j = get s j := rfl

attribute [local irreducible] field sat flag later finalizedHit ref

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) ∧ machine.returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.view := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.out := h.argRegs 1 (by simp [argsList])
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  let v1 : BitVec 64 := addr top
  let s1 := (put s0 8 v1).advancePC
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have got0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    change e.prog.evalInst (.moveWide .W64 .MOVN (r 8) 0 0) s0 = _
    rw [maxStep] <;>
      rfl
  have g1_0 : get s1 0 = addr a.view := by
    simp only [s1,getNext,getPState]
    exact (getPutOther s0 0 8 v1 (by decide)).trans fromArg
  have g1_1 : get s1 1 = addr a.out := by
    simp only [s1,getNext,getPState]
    exact (getPutOther s0 1 8 v1 (by decide)).trans outArg
  have g1_8 : get s1 8 = v1 := by
    simp only [s1,getNext,getPState]
    exact getPutSame s0 8 v1 (by decide)
  let v2 : BitVec 64 := addr (field m a 0)
  let s2 := (put s1 9 v2).advancePC
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have in1 : get s1 0 + 0 = addr (a.view + 0) := by
    rw [g1_0]
    exact (BitVec.ofNat_add _ _).symm
  have got1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 0) 8 = true := by
      rw [in1]
      exact entryRead ha he (off := 0) (by decide)
    rw [show instrs[1]! = load 9 0 from rfl,loadStep _ _ _ _ perm,in1,
      show s1.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s2,v2,field]
  have g2_0 : get s2 0 = addr a.view := by
    simp only [s2,getNext,getPState]
    exact (getPutOther s1 0 9 v2 (by decide)).trans g1_0
  have g2_1 : get s2 1 = addr a.out := by
    simp only [s2,getNext,getPState]
    exact (getPutOther s1 1 9 v2 (by decide)).trans g1_1
  have g2_8 : get s2 8 = v1 := by
    simp only [s2,getNext,getPState]
    exact (getPutOther s1 8 9 v2 (by decide)).trans g1_8
  have g2_9 : get s2 9 = v2 := by
    simp only [s2,getNext,getPState]
    exact getPutSame s1 9 v2 (by decide)
  let v3 : BitVec 64 := addr (field m a 8)
  let s3 := (put s2 10 v3).advancePC
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have in2 : get s2 0 + 8 = addr (a.view + 8) := by
    rw [g2_0]
    exact (BitVec.ofNat_add _ _).symm
  have got2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    have perm : s2.mem.canRead (get s2 0 + 8) 8 = true := by
      rw [in2]
      exact entryRead ha he (off := 8) (by decide)
    rw [show instrs[2]! = load 10 8 from rfl,loadStep _ _ _ _ perm,in2,
      show s2.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s3,v3,field]
  have g3_0 : get s3 0 = addr a.view := by
    simp only [s3,getNext,getPState]
    exact (getPutOther s2 0 10 v3 (by decide)).trans g2_0
  have g3_1 : get s3 1 = addr a.out := by
    simp only [s3,getNext,getPState]
    exact (getPutOther s2 1 10 v3 (by decide)).trans g2_1
  have g3_8 : get s3 8 = v1 := by
    simp only [s3,getNext,getPState]
    exact (getPutOther s2 8 10 v3 (by decide)).trans g2_8
  have g3_9 : get s3 9 = v2 := by
    simp only [s3,getNext,getPState]
    exact (getPutOther s2 9 10 v3 (by decide)).trans g2_9
  have g3_10 : get s3 10 = v3 := by
    simp only [s3,getNext,getPState]
    exact getPutSame s2 10 v3 (by decide)
  let v4 : BitVec 64 := addr (field m a 0 * field m a 8)
  let s4 := (put s3 11 v4).advancePC
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have got3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    change e.prog.evalInst (.dataProc3 .W64 .MADD (r 11) (r 9) (r 10) .xzr) s3 = _
    rw [lowStep, g3_9, g3_10] <;>
      exact congrArg (fun v => (put s3 11 v).advancePC) (BitVec.ofNat_mul _ _).symm
  have g4_0 : get s4 0 = addr a.view := by
    simp only [s4,getNext,getPState]
    exact (getPutOther s3 0 11 v4 (by decide)).trans g3_0
  have g4_1 : get s4 1 = addr a.out := by
    simp only [s4,getNext,getPState]
    exact (getPutOther s3 1 11 v4 (by decide)).trans g3_1
  have g4_8 : get s4 8 = v1 := by
    simp only [s4,getNext,getPState]
    exact (getPutOther s3 8 11 v4 (by decide)).trans g3_8
  have g4_9 : get s4 9 = v2 := by
    simp only [s4,getNext,getPState]
    exact (getPutOther s3 9 11 v4 (by decide)).trans g3_9
  have g4_10 : get s4 10 = v3 := by
    simp only [s4,getNext,getPState]
    exact (getPutOther s3 10 11 v4 (by decide)).trans g3_10
  have g4_11 : get s4 11 = v4 := by
    simp only [s4,getNext,getPState]
    exact getPutSame s3 11 v4 (by decide)
  let v5 : BitVec 64 := addr (field m a 0 * field m a 8 / 2^64)
  let s5 := (put s4 12 v5).advancePC
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have got4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 12) (r 9) (r 10) .xzr) s4 = _
    rw [highStep, g4_9, g4_10] <;>
      exact congrArg (fun v => (put s4 12 v).advancePC) (highProduct (fieldLt m a 0) (fieldLt m a 8))
  have g5_0 : get s5 0 = addr a.view := by
    simp only [s5,getNext,getPState]
    exact (getPutOther s4 0 12 v5 (by decide)).trans g4_0
  have g5_1 : get s5 1 = addr a.out := by
    simp only [s5,getNext,getPState]
    exact (getPutOther s4 1 12 v5 (by decide)).trans g4_1
  have g5_8 : get s5 8 = v1 := by
    simp only [s5,getNext,getPState]
    exact (getPutOther s4 8 12 v5 (by decide)).trans g4_8
  have g5_9 : get s5 9 = v2 := by
    simp only [s5,getNext,getPState]
    exact (getPutOther s4 9 12 v5 (by decide)).trans g4_9
  have g5_11 : get s5 11 = v4 := by
    simp only [s5,getNext,getPState]
    exact (getPutOther s4 11 12 v5 (by decide)).trans g4_11
  have g5_12 : get s5 12 = v5 := by
    simp only [s5,getNext,getPState]
    exact getPutSame s4 12 v5 (by decide)
  let fl6 := (AddWithCarry64 v5 (~~~(0 : BitVec 64)) true).2
  let s6 := (s5.setPState fl6).advancePC
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have got5 : e.prog.evalInst instrs[5]! s5 = s6 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 12) .xzr) s5 = _
    rw [compareZero, g5_12] <;>
      rfl
  have g6_0 : get s6 0 = addr a.view := by
    simp only [s6,getNext,getPState]
    exact g5_0
  have g6_1 : get s6 1 = addr a.out := by
    simp only [s6,getNext,getPState]
    exact g5_1
  have g6_8 : get s6 8 = v1 := by
    simp only [s6,getNext,getPState]
    exact g5_8
  have g6_9 : get s6 9 = v2 := by
    simp only [s6,getNext,getPState]
    exact g5_9
  have g6_11 : get s6 11 = v4 := by
    simp only [s6,getNext,getPState]
    exact g5_11
  let v7 : BitVec 64 := addr (sat (field m a 0 * field m a 8))
  let s7 := (put s6 11 v7).advancePC
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have got6 : e.prog.evalInst instrs[6]! s6 = s7 := by
    change e.prog.evalInst (isel 11 11 8 .EQ) s6 = _
    rw [selectStep, g6_11, g6_8, show s6.pstate = fl6 from rfl] <;>
      exact congrArg (fun v => (put s6 11 v).advancePC) (selectCap (fieldLt m a 0) (fieldLt m a 8))
  have g7_0 : get s7 0 = addr a.view := by
    simp only [s7,getNext,getPState]
    exact (getPutOther s6 0 11 v7 (by decide)).trans g6_0
  have g7_1 : get s7 1 = addr a.out := by
    simp only [s7,getNext,getPState]
    exact (getPutOther s6 1 11 v7 (by decide)).trans g6_1
  have g7_8 : get s7 8 = v1 := by
    simp only [s7,getNext,getPState]
    exact (getPutOther s6 8 11 v7 (by decide)).trans g6_8
  have g7_9 : get s7 9 = v2 := by
    simp only [s7,getNext,getPState]
    exact (getPutOther s6 9 11 v7 (by decide)).trans g6_9
  have g7_11 : get s7 11 = v7 := by
    simp only [s7,getNext,getPState]
    exact getPutSame s6 11 v7 (by decide)
  let v8 : BitVec 64 := addr (field m a 16)
  let s8 := (put s7 10 v8).advancePC
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have in7 : get s7 0 + 16 = addr (a.view + 16) := by
    rw [g7_0]
    exact (BitVec.ofNat_add _ _).symm
  have got7 : e.prog.evalInst instrs[7]! s7 = s8 := by
    have perm : s7.mem.canRead (get s7 0 + 16) 8 = true := by
      rw [in7]
      exact entryRead ha he (off := 16) (by decide)
    rw [show instrs[7]! = load 10 16 from rfl,loadStep _ _ _ _ perm,in7,
      show s7.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s8,v8,field]
  have g8_0 : get s8 0 = addr a.view := by
    simp only [s8,getNext,getPState]
    exact (getPutOther s7 0 10 v8 (by decide)).trans g7_0
  have g8_1 : get s8 1 = addr a.out := by
    simp only [s8,getNext,getPState]
    exact (getPutOther s7 1 10 v8 (by decide)).trans g7_1
  have g8_8 : get s8 8 = v1 := by
    simp only [s8,getNext,getPState]
    exact (getPutOther s7 8 10 v8 (by decide)).trans g7_8
  have g8_9 : get s8 9 = v2 := by
    simp only [s8,getNext,getPState]
    exact (getPutOther s7 9 10 v8 (by decide)).trans g7_9
  have g8_11 : get s8 11 = v7 := by
    simp only [s8,getNext,getPState]
    exact (getPutOther s7 11 10 v8 (by decide)).trans g7_11
  have g8_10 : get s8 10 = v8 := by
    simp only [s8,getNext,getPState]
    exact getPutSame s7 10 v8 (by decide)
  let v9 : BitVec 64 := addr (sat (field m a 0 * field m a 8) + field m a 16)
  let fl9 := (AddWithCarry64 v7 v8 false).2
  let s9 := ((put s8 11 v9).setPState fl9).advancePC
  have at9 : s9.pc = pcAt e 9 := advancePcAt at8
  have got8 : e.prog.evalInst instrs[8]! s8 = s9 := by
    change e.prog.evalInst (regOp .ADDS (r 11) (r 11) (r 10)) s8 = _
    rw [addsStep, g8_11, g8_10] <;>
      exact congrArg (fun v => ((put s8 11 v).setPState fl9).advancePC) (BitVec.ofNat_add _ _).symm
  have g9_0 : get s9 0 = addr a.view := by
    simp only [s9,getNext,getPState]
    exact (getPutOther s8 0 11 v9 (by decide)).trans g8_0
  have g9_1 : get s9 1 = addr a.out := by
    simp only [s9,getNext,getPState]
    exact (getPutOther s8 1 11 v9 (by decide)).trans g8_1
  have g9_8 : get s9 8 = v1 := by
    simp only [s9,getNext,getPState]
    exact (getPutOther s8 8 11 v9 (by decide)).trans g8_8
  have g9_9 : get s9 9 = v2 := by
    simp only [s9,getNext,getPState]
    exact (getPutOther s8 9 11 v9 (by decide)).trans g8_9
  have g9_11 : get s9 11 = v9 := by
    simp only [s9,getNext,getPState]
    exact getPutSame s8 11 v9 (by decide)
  let v10 : BitVec 64 := addr (sat (field m a 0 * field m a 8 + field m a 16))
  let s10 := (put s9 11 v10).advancePC
  have at10 : s10.pc = pcAt e 10 := advancePcAt at9
  have got9 : e.prog.evalInst instrs[9]! s9 = s10 := by
    change e.prog.evalInst (isel 11 8 11 .CS) s9 = _
    rw [selectStep, g9_8, g9_11, show s9.pstate = fl9 from rfl] <;>
      exact congrArg (fun v => (put s9 11 v).advancePC) ((selectSum (capLt _) (fieldLt m a 16)).trans
        (congrArg addr (capAdd (field m a 0 * field m a 8) (field m a 16))))
  have g10_0 : get s10 0 = addr a.view := by
    simp only [s10,getNext,getPState]
    exact (getPutOther s9 0 11 v10 (by decide)).trans g9_0
  have g10_1 : get s10 1 = addr a.out := by
    simp only [s10,getNext,getPState]
    exact (getPutOther s9 1 11 v10 (by decide)).trans g9_1
  have g10_8 : get s10 8 = v1 := by
    simp only [s10,getNext,getPState]
    exact (getPutOther s9 8 11 v10 (by decide)).trans g9_8
  have g10_9 : get s10 9 = v2 := by
    simp only [s10,getNext,getPState]
    exact (getPutOther s9 9 11 v10 (by decide)).trans g9_9
  have g10_11 : get s10 11 = v10 := by
    simp only [s10,getNext,getPState]
    exact getPutSame s9 11 v10 (by decide)
  let v11 : BitVec 64 := addr (field m a 24)
  let s11 := (put s10 10 v11).advancePC
  have at11 : s11.pc = pcAt e 11 := advancePcAt at10
  have in10 : get s10 0 + 24 = addr (a.view + 24) := by
    rw [g10_0]
    exact (BitVec.ofNat_add _ _).symm
  have got10 : e.prog.evalInst instrs[10]! s10 = s11 := by
    have perm : s10.mem.canRead (get s10 0 + 24) 8 = true := by
      rw [in10]
      exact entryRead ha he (off := 24) (by decide)
    rw [show instrs[10]! = load 10 24 from rfl,loadStep _ _ _ _ perm,in10,
      show s10.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s11,v11,field]
  have g11_0 : get s11 0 = addr a.view := by
    simp only [s11,getNext,getPState]
    exact (getPutOther s10 0 10 v11 (by decide)).trans g10_0
  have g11_1 : get s11 1 = addr a.out := by
    simp only [s11,getNext,getPState]
    exact (getPutOther s10 1 10 v11 (by decide)).trans g10_1
  have g11_8 : get s11 8 = v1 := by
    simp only [s11,getNext,getPState]
    exact (getPutOther s10 8 10 v11 (by decide)).trans g10_8
  have g11_9 : get s11 9 = v2 := by
    simp only [s11,getNext,getPState]
    exact (getPutOther s10 9 10 v11 (by decide)).trans g10_9
  have g11_11 : get s11 11 = v10 := by
    simp only [s11,getNext,getPState]
    exact (getPutOther s10 11 10 v11 (by decide)).trans g10_11
  have g11_10 : get s11 10 = v11 := by
    simp only [s11,getNext,getPState]
    exact getPutSame s10 10 v11 (by decide)
  let v12 : BitVec 64 := addr (field m a 32)
  let s12 := (put s11 12 v12).advancePC
  have at12 : s12.pc = pcAt e 12 := advancePcAt at11
  have in11 : get s11 0 + 32 = addr (a.view + 32) := by
    rw [g11_0]
    exact (BitVec.ofNat_add _ _).symm
  have got11 : e.prog.evalInst instrs[11]! s11 = s12 := by
    have perm : s11.mem.canRead (get s11 0 + 32) 8 = true := by
      rw [in11]
      exact entryRead ha he (off := 32) (by decide)
    rw [show instrs[11]! = load 12 32 from rfl,loadStep _ _ _ _ perm,in11,
      show s11.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s12,v12,field]
  have g12_0 : get s12 0 = addr a.view := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 0 12 v12 (by decide)).trans g11_0
  have g12_1 : get s12 1 = addr a.out := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 1 12 v12 (by decide)).trans g11_1
  have g12_8 : get s12 8 = v1 := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 8 12 v12 (by decide)).trans g11_8
  have g12_9 : get s12 9 = v2 := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 9 12 v12 (by decide)).trans g11_9
  have g12_11 : get s12 11 = v10 := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 11 12 v12 (by decide)).trans g11_11
  have g12_10 : get s12 10 = v11 := by
    simp only [s12,getNext,getPState]
    exact (getPutOther s11 10 12 v12 (by decide)).trans g11_10
  have g12_12 : get s12 12 = v12 := by
    simp only [s12,getNext,getPState]
    exact getPutSame s11 12 v12 (by decide)
  let v13 : BitVec 64 := addr (field m a 24 + field m a 32)
  let fl13 := (AddWithCarry64 v11 v12 false).2
  let s13 := ((put s12 10 v13).setPState fl13).advancePC
  have at13 : s13.pc = pcAt e 13 := advancePcAt at12
  have got12 : e.prog.evalInst instrs[12]! s12 = s13 := by
    change e.prog.evalInst (regOp .ADDS (r 10) (r 10) (r 12)) s12 = _
    rw [addsStep, g12_10, g12_12] <;>
      exact congrArg (fun v => ((put s12 10 v).setPState fl13).advancePC) (BitVec.ofNat_add _ _).symm
  have g13_0 : get s13 0 = addr a.view := by
    simp only [s13,getNext,getPState]
    exact (getPutOther s12 0 10 v13 (by decide)).trans g12_0
  have g13_1 : get s13 1 = addr a.out := by
    simp only [s13,getNext,getPState]
    exact (getPutOther s12 1 10 v13 (by decide)).trans g12_1
  have g13_8 : get s13 8 = v1 := by
    simp only [s13,getNext,getPState]
    exact (getPutOther s12 8 10 v13 (by decide)).trans g12_8
  have g13_9 : get s13 9 = v2 := by
    simp only [s13,getNext,getPState]
    exact (getPutOther s12 9 10 v13 (by decide)).trans g12_9
  have g13_11 : get s13 11 = v10 := by
    simp only [s13,getNext,getPState]
    exact (getPutOther s12 11 10 v13 (by decide)).trans g12_11
  have g13_10 : get s13 10 = v13 := by
    simp only [s13,getNext,getPState]
    exact getPutSame s12 10 v13 (by decide)
  let v14 : BitVec 64 := addr (sat (field m a 24 + field m a 32))
  let s14 := (put s13 10 v14).advancePC
  have at14 : s14.pc = pcAt e 14 := advancePcAt at13
  have got13 : e.prog.evalInst instrs[13]! s13 = s14 := by
    change e.prog.evalInst (isel 10 8 10 .CS) s13 = _
    rw [selectStep, g13_8, g13_10, show s13.pstate = fl13 from rfl] <;>
      exact congrArg (fun v => (put s13 10 v).advancePC) (selectSum (fieldLt m a 24) (fieldLt m a 32))
  have g14_0 : get s14 0 = addr a.view := by
    simp only [s14,getNext,getPState]
    exact (getPutOther s13 0 10 v14 (by decide)).trans g13_0
  have g14_1 : get s14 1 = addr a.out := by
    simp only [s14,getNext,getPState]
    exact (getPutOther s13 1 10 v14 (by decide)).trans g13_1
  have g14_8 : get s14 8 = v1 := by
    simp only [s14,getNext,getPState]
    exact (getPutOther s13 8 10 v14 (by decide)).trans g13_8
  have g14_9 : get s14 9 = v2 := by
    simp only [s14,getNext,getPState]
    exact (getPutOther s13 9 10 v14 (by decide)).trans g13_9
  have g14_11 : get s14 11 = v10 := by
    simp only [s14,getNext,getPState]
    exact (getPutOther s13 11 10 v14 (by decide)).trans g13_11
  have g14_10 : get s14 10 = v14 := by
    simp only [s14,getNext,getPState]
    exact getPutSame s13 10 v14 (by decide)
  let fl15 := (AddWithCarry64 v14 (~~~(v10 : BitVec 64)) true).2
  let s15 := (s14.setPState fl15).advancePC
  have at15 : s15.pc = pcAt e 15 := advancePcAt at14
  have got14 : e.prog.evalInst instrs[14]! s14 = s15 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) s14 = _
    rw [cmpStep, g14_10, g14_11] <;>
      rfl
  have g15_0 : get s15 0 = addr a.view := by
    simp only [s15,getNext,getPState]
    exact g14_0
  have g15_1 : get s15 1 = addr a.out := by
    simp only [s15,getNext,getPState]
    exact g14_1
  have g15_8 : get s15 8 = v1 := by
    simp only [s15,getNext,getPState]
    exact g14_8
  have g15_9 : get s15 9 = v2 := by
    simp only [s15,getNext,getPState]
    exact g14_9
  let v16 : BitVec 64 := if later m a then 1 else 0
  let s16 := (put s15 13 v16).advancePC
  have at16 : s16.pc = pcAt e 16 := advancePcAt at15
  have got15 : e.prog.evalInst instrs[15]! s15 = s16 := by
    change e.prog.evalInst (.condSelect .W64 .CSINC (r 13) .xzr .xzr .CS) s15 = _
    rw [csetStep, show s15.pstate = fl15 from rfl] <;>
      exact congrArg (fun v => (put s15 13 v).advancePC) (csetFuture m a)
  have g16_0 : get s16 0 = addr a.view := by
    simp only [s16,getNext,getPState]
    exact (getPutOther s15 0 13 v16 (by decide)).trans g15_0
  have g16_1 : get s16 1 = addr a.out := by
    simp only [s16,getNext,getPState]
    exact (getPutOther s15 1 13 v16 (by decide)).trans g15_1
  have g16_8 : get s16 8 = v1 := by
    simp only [s16,getNext,getPState]
    exact (getPutOther s15 8 13 v16 (by decide)).trans g15_8
  have g16_9 : get s16 9 = v2 := by
    simp only [s16,getNext,getPState]
    exact (getPutOther s15 9 13 v16 (by decide)).trans g15_9
  have g16_13 : get s16 13 = v16 := by
    simp only [s16,getNext,getPState]
    exact getPutSame s15 13 v16 (by decide)
  let v17 : BitVec 64 := addr (field m a 40)
  let s17 := (put s16 10 v17).advancePC
  have at17 : s17.pc = pcAt e 17 := advancePcAt at16
  have in16 : get s16 0 + 40 = addr (a.view + 40) := by
    rw [g16_0]
    exact (BitVec.ofNat_add _ _).symm
  have got16 : e.prog.evalInst instrs[16]! s16 = s17 := by
    have perm : s16.mem.canRead (get s16 0 + 40) 8 = true := by
      rw [in16]
      exact entryRead ha he (off := 40) (by decide)
    rw [show instrs[16]! = load 10 40 from rfl,loadStep _ _ _ _ perm,in16,
      show s16.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s17,v17,field]
  have g17_0 : get s17 0 = addr a.view := by
    simp only [s17,getNext,getPState]
    exact (getPutOther s16 0 10 v17 (by decide)).trans g16_0
  have g17_1 : get s17 1 = addr a.out := by
    simp only [s17,getNext,getPState]
    exact (getPutOther s16 1 10 v17 (by decide)).trans g16_1
  have g17_8 : get s17 8 = v1 := by
    simp only [s17,getNext,getPState]
    exact (getPutOther s16 8 10 v17 (by decide)).trans g16_8
  have g17_9 : get s17 9 = v2 := by
    simp only [s17,getNext,getPState]
    exact (getPutOther s16 9 10 v17 (by decide)).trans g16_9
  have g17_13 : get s17 13 = v16 := by
    simp only [s17,getNext,getPState]
    exact (getPutOther s16 13 10 v17 (by decide)).trans g16_13
  have g17_10 : get s17 10 = v17 := by
    simp only [s17,getNext,getPState]
    exact getPutSame s16 10 v17 (by decide)
  let v18 : BitVec 64 := addr (field m a 48)
  let s18 := (put s17 11 v18).advancePC
  have at18 : s18.pc = pcAt e 18 := advancePcAt at17
  have in17 : get s17 0 + 48 = addr (a.view + 48) := by
    rw [g17_0]
    exact (BitVec.ofNat_add _ _).symm
  have got17 : e.prog.evalInst instrs[17]! s17 = s18 := by
    have perm : s17.mem.canRead (get s17 0 + 48) 8 = true := by
      rw [in17]
      exact entryRead ha he (off := 48) (by decide)
    rw [show instrs[17]! = load 11 48 from rfl,loadStep _ _ _ _ perm,in17,
      show s17.mem = e.state.mem from rfl,uintRead e ha]
    simp only [s18,v18,field]
  have g18_1 : get s18 1 = addr a.out := by
    simp only [s18,getNext,getPState]
    exact (getPutOther s17 1 11 v18 (by decide)).trans g17_1
  have g18_8 : get s18 8 = v1 := by
    simp only [s18,getNext,getPState]
    exact (getPutOther s17 8 11 v18 (by decide)).trans g17_8
  have g18_9 : get s18 9 = v2 := by
    simp only [s18,getNext,getPState]
    exact (getPutOther s17 9 11 v18 (by decide)).trans g17_9
  have g18_13 : get s18 13 = v16 := by
    simp only [s18,getNext,getPState]
    exact (getPutOther s17 13 11 v18 (by decide)).trans g17_13
  have g18_10 : get s18 10 = v17 := by
    simp only [s18,getNext,getPState]
    exact (getPutOther s17 10 11 v18 (by decide)).trans g17_10
  have g18_11 : get s18 11 = v18 := by
    simp only [s18,getNext,getPState]
    exact getPutSame s17 11 v18 (by decide)
  let v19 : BitVec 64 := addr (field m a 40 * field m a 48)
  let s19 := (put s18 12 v19).advancePC
  have at19 : s19.pc = pcAt e 19 := advancePcAt at18
  have got18 : e.prog.evalInst instrs[18]! s18 = s19 := by
    change e.prog.evalInst (.dataProc3 .W64 .MADD (r 12) (r 10) (r 11) .xzr) s18 = _
    rw [lowStep, g18_10, g18_11] <;>
      exact congrArg (fun v => (put s18 12 v).advancePC) (BitVec.ofNat_mul _ _).symm
  have g19_1 : get s19 1 = addr a.out := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 1 12 v19 (by decide)).trans g18_1
  have g19_8 : get s19 8 = v1 := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 8 12 v19 (by decide)).trans g18_8
  have g19_9 : get s19 9 = v2 := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 9 12 v19 (by decide)).trans g18_9
  have g19_13 : get s19 13 = v16 := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 13 12 v19 (by decide)).trans g18_13
  have g19_10 : get s19 10 = v17 := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 10 12 v19 (by decide)).trans g18_10
  have g19_11 : get s19 11 = v18 := by
    simp only [s19,getNext,getPState]
    exact (getPutOther s18 11 12 v19 (by decide)).trans g18_11
  have g19_12 : get s19 12 = v19 := by
    simp only [s19,getNext,getPState]
    exact getPutSame s18 12 v19 (by decide)
  let v20 : BitVec 64 := addr (field m a 40 * field m a 48 / 2^64)
  let s20 := (put s19 10 v20).advancePC
  have at20 : s20.pc = pcAt e 20 := advancePcAt at19
  have got19 : e.prog.evalInst instrs[19]! s19 = s20 := by
    change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 10) (r 10) (r 11) .xzr) s19 = _
    rw [highStep, g19_10, g19_11] <;>
      exact congrArg (fun v => (put s19 10 v).advancePC) (highProduct (fieldLt m a 40) (fieldLt m a 48))
  have g20_1 : get s20 1 = addr a.out := by
    simp only [s20,getNext,getPState]
    exact (getPutOther s19 1 10 v20 (by decide)).trans g19_1
  have g20_8 : get s20 8 = v1 := by
    simp only [s20,getNext,getPState]
    exact (getPutOther s19 8 10 v20 (by decide)).trans g19_8
  have g20_9 : get s20 9 = v2 := by
    simp only [s20,getNext,getPState]
    exact (getPutOther s19 9 10 v20 (by decide)).trans g19_9
  have g20_13 : get s20 13 = v16 := by
    simp only [s20,getNext,getPState]
    exact (getPutOther s19 13 10 v20 (by decide)).trans g19_13
  have g20_10 : get s20 10 = v20 := by
    simp only [s20,getNext,getPState]
    exact getPutSame s19 10 v20 (by decide)
  have g20_12 : get s20 12 = v19 := by
    simp only [s20,getNext,getPState]
    exact (getPutOther s19 12 10 v20 (by decide)).trans g19_12
  let fl21 := (AddWithCarry64 v20 (~~~(0 : BitVec 64)) true).2
  let s21 := (s20.setPState fl21).advancePC
  have at21 : s21.pc = pcAt e 21 := advancePcAt at20
  have got20 : e.prog.evalInst instrs[20]! s20 = s21 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 10) .xzr) s20 = _
    rw [compareZero, g20_10] <;>
      rfl
  have g21_1 : get s21 1 = addr a.out := by
    simp only [s21,getNext,getPState]
    exact g20_1
  have g21_8 : get s21 8 = v1 := by
    simp only [s21,getNext,getPState]
    exact g20_8
  have g21_9 : get s21 9 = v2 := by
    simp only [s21,getNext,getPState]
    exact g20_9
  have g21_13 : get s21 13 = v16 := by
    simp only [s21,getNext,getPState]
    exact g20_13
  have g21_12 : get s21 12 = v19 := by
    simp only [s21,getNext,getPState]
    exact g20_12
  let v22 : BitVec 64 := addr (sat (field m a 40 * field m a 48))
  let s22 := (put s21 12 v22).advancePC
  have at22 : s22.pc = pcAt e 22 := advancePcAt at21
  have got21 : e.prog.evalInst instrs[21]! s21 = s22 := by
    change e.prog.evalInst (isel 12 12 8 .EQ) s21 = _
    rw [selectStep, g21_12, g21_8, show s21.pstate = fl21 from rfl] <;>
      exact congrArg (fun v => (put s21 12 v).advancePC) (selectCap (fieldLt m a 40) (fieldLt m a 48))
  have g22_1 : get s22 1 = addr a.out := by
    simp only [s22,getNext,getPState]
    exact (getPutOther s21 1 12 v22 (by decide)).trans g21_1
  have g22_8 : get s22 8 = v1 := by
    simp only [s22,getNext,getPState]
    exact (getPutOther s21 8 12 v22 (by decide)).trans g21_8
  have g22_9 : get s22 9 = v2 := by
    simp only [s22,getNext,getPState]
    exact (getPutOther s21 9 12 v22 (by decide)).trans g21_9
  have g22_13 : get s22 13 = v16 := by
    simp only [s22,getNext,getPState]
    exact (getPutOther s21 13 12 v22 (by decide)).trans g21_13
  have g22_12 : get s22 12 = v22 := by
    simp only [s22,getNext,getPState]
    exact getPutSame s21 12 v22 (by decide)
  let fl23 := (AddWithCarry64 v22 (~~~(v2 : BitVec 64)) true).2
  let s23 := (s22.setPState fl23).advancePC
  have at23 : s23.pc = pcAt e 23 := advancePcAt at22
  have got22 : e.prog.evalInst instrs[22]! s22 = s23 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 9)) s22 = _
    rw [cmpStep, g22_12, g22_9] <;>
      rfl
  have g23_1 : get s23 1 = addr a.out := by
    simp only [s23,getNext,getPState]
    exact g22_1
  have g23_8 : get s23 8 = v1 := by
    simp only [s23,getNext,getPState]
    exact g22_8
  have g23_13 : get s23 13 = v16 := by
    simp only [s23,getNext,getPState]
    exact g22_13
  have g23_12 : get s23 12 = v22 := by
    simp only [s23,getNext,getPState]
    exact g22_12
  let v24 : BitVec 64 := addr (flag m a)
  let s24 := (put s23 12 v24).advancePC
  have at24 : s24.pc = pcAt e 24 := advancePcAt at23
  have got23 : e.prog.evalInst instrs[23]! s23 = s24 := by
    change e.prog.evalInst (isel 12 8 12 .CC) s23 = _
    rw [selectStep, g23_8, g23_12, show s23.pstate = fl23 from rfl] <;>
      exact congrArg (fun v => (put s23 12 v).advancePC) (skipEarly m a)
  have g24_1 : get s24 1 = addr a.out := by
    simp only [s24,getNext,getPState]
    exact (getPutOther s23 1 12 v24 (by decide)).trans g23_1
  have g24_8 : get s24 8 = v1 := by
    simp only [s24,getNext,getPState]
    exact (getPutOther s23 8 12 v24 (by decide)).trans g23_8
  have g24_13 : get s24 13 = v16 := by
    simp only [s24,getNext,getPState]
    exact (getPutOther s23 13 12 v24 (by decide)).trans g23_13
  have g24_12 : get s24 12 = v24 := by
    simp only [s24,getNext,getPState]
    exact getPutSame s23 12 v24 (by decide)
  let fl25 := (AddWithCarry64 v24 (~~~(v1 : BitVec 64)) true).2
  let s25 := (s24.setPState fl25).advancePC
  have at25 : s25.pc = pcAt e 25 := advancePcAt at24
  have got24 : e.prog.evalInst instrs[24]! s24 = s25 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 8)) s24 = _
    rw [cmpStep, g24_12, g24_8] <;>
      rfl
  have g25_1 : get s25 1 = addr a.out := by
    simp only [s25,getNext,getPState]
    exact g24_1
  have g25_13 : get s25 13 = v16 := by
    simp only [s25,getNext,getPState]
    exact g24_13
  let v26 : BitVec 64 := if finalizedHit m a then 1 else 0
  let s26 := (put s25 10 v26).advancePC
  have at26 : s26.pc = pcAt e 26 := advancePcAt at25
  have got25 : e.prog.evalInst instrs[25]! s25 = s26 := by
    change e.prog.evalInst (.condSelect .W64 .CSINC (r 10) .xzr .xzr .EQ) s25 = _
    rw [csetStep, show s25.pstate = fl25 from rfl] <;>
      exact congrArg (fun v => (put s25 10 v).advancePC) (csetEpoch he)
  have g26_1 : get s26 1 = addr a.out := by
    simp only [s26,getNext,getPState]
    exact (getPutOther s25 1 10 v26 (by decide)).trans g25_1
  have g26_13 : get s26 13 = v16 := by
    simp only [s26,getNext,getPState]
    exact (getPutOther s25 13 10 v26 (by decide)).trans g25_13
  have g26_10 : get s26 10 = v26 := by
    simp only [s26,getNext,getPState]
    exact getPutSame s25 10 v26 (by decide)
  let v27 : BitVec 64 := addr (ref m a)
  let s27 := (put s26 13 v27).advancePC
  have at27 : s27.pc = pcAt e 27 := advancePcAt at26
  have got26 : e.prog.evalInst instrs[26]! s26 = s27 := by
    change e.prog.evalInst (.logicalShift .W64 .ORR (r 13) (r 13) (r 10) .LSL 0) s26 = _
    rw [combineStep, g26_13, g26_10] <;>
      exact congrArg (fun v => (put s26 13 v).advancePC) (joinFlags he)
  have g27_1 : get s27 1 = addr a.out := by
    simp only [s27,getNext,getPState]
    exact (getPutOther s26 1 13 v27 (by decide)).trans g26_1
  have g27_13 : get s27 13 = v27 := by
    simp only [s27,getNext,getPState]
    exact getPutSame s26 13 v27 (by decide)
  let post := e.state.mem.write64 (addr a.out) v27
  let s28 := (s27.setMem post).advancePC
  have at28 : s28.pc = pcAt e 28 := advancePcAt at27
  have got27 : e.prog.evalInst instrs[27]! s27 = s28 := by
    have perm : s27.mem.canWrite (get s27 1) 8 = true := by
      rw [g27_1]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj =>
        (h.writePerm _ (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    change e.prog.evalInst (.str .X64 (r 13) (.Offset (r 1) 0)) s27 = _
    rw [storeStep _ _ perm,g27_1,g27_13] <;> rfl
  have hmem : e.prog.CodeLoaded post := codeAfterStore hi he.outFits v27 h.dataApart h.loaded
  let v29 : BitVec 64 := 0
  let s29 := (put s28 0 v29).advancePC
  have at29 : s29.pc = pcAt e 29 := advancePcAt at28
  have got28 : e.prog.evalInst instrs[28]! s28 = s29 := by
    change e.prog.evalInst (movZ 0 0) s28 = _
    rw [movZStep] <;>
      rfl
  have saved (i : Nat) (lo : 18 ≤ i) (up : i ≤ 30) : get s29 i = get e.state i := by
    have hn (j : Nat) (hj : j ≤ 13) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
      intro heq
      have hx := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at hx
      omega
    simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0,
      getNext,getPState,getMem,
      getPutOther _ _ _ _ (hn 0 (by decide)),
      getPutOther _ _ _ _ (hn 8 (by decide)),
      getPutOther _ _ _ _ (hn 9 (by decide)),
      getPutOther _ _ _ _ (hn 10 (by decide)),
      getPutOther _ _ _ _ (hn 11 (by decide)),
      getPutOther _ _ _ _ (hn 12 (by decide)),
      getPutOther _ _ _ _ (hn 13 (by decide))]
  have obs0 : event instrs[0]! s0 = atStep e a 0 :=
    Event.mk.injEq .. |>.mpr ⟨at0, rfl, rfl, rfl⟩
  have obs1 : event instrs[1]! s1 = atStep e a 1 :=
    Event.mk.injEq .. |>.mpr ⟨at1, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in1, rfl⟩
  have obs2 : event instrs[2]! s2 = atStep e a 2 :=
    Event.mk.injEq .. |>.mpr ⟨at2, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in2, rfl⟩
  have obs3 : event instrs[3]! s3 = atStep e a 3 :=
    Event.mk.injEq .. |>.mpr ⟨at3, rfl, rfl, rfl⟩
  have obs4 : event instrs[4]! s4 = atStep e a 4 :=
    Event.mk.injEq .. |>.mpr ⟨at4, rfl, rfl, rfl⟩
  have obs5 : event instrs[5]! s5 = atStep e a 5 :=
    Event.mk.injEq .. |>.mpr ⟨at5, rfl, rfl, rfl⟩
  have obs6 : event instrs[6]! s6 = atStep e a 6 :=
    Event.mk.injEq .. |>.mpr ⟨at6, rfl, rfl, rfl⟩
  have obs7 : event instrs[7]! s7 = atStep e a 7 :=
    Event.mk.injEq .. |>.mpr ⟨at7, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in7, rfl⟩
  have obs8 : event instrs[8]! s8 = atStep e a 8 :=
    Event.mk.injEq .. |>.mpr ⟨at8, rfl, rfl, rfl⟩
  have obs9 : event instrs[9]! s9 = atStep e a 9 :=
    Event.mk.injEq .. |>.mpr ⟨at9, rfl, rfl, rfl⟩
  have obs10 : event instrs[10]! s10 = atStep e a 10 :=
    Event.mk.injEq .. |>.mpr ⟨at10, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in10, rfl⟩
  have obs11 : event instrs[11]! s11 = atStep e a 11 :=
    Event.mk.injEq .. |>.mpr ⟨at11, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in11, rfl⟩
  have obs12 : event instrs[12]! s12 = atStep e a 12 :=
    Event.mk.injEq .. |>.mpr ⟨at12, rfl, rfl, rfl⟩
  have obs13 : event instrs[13]! s13 = atStep e a 13 :=
    Event.mk.injEq .. |>.mpr ⟨at13, rfl, rfl, rfl⟩
  have obs14 : event instrs[14]! s14 = atStep e a 14 :=
    Event.mk.injEq .. |>.mpr ⟨at14, rfl, rfl, rfl⟩
  have obs15 : event instrs[15]! s15 = atStep e a 15 :=
    Event.mk.injEq .. |>.mpr ⟨at15, rfl, rfl, rfl⟩
  have obs16 : event instrs[16]! s16 = atStep e a 16 :=
    Event.mk.injEq .. |>.mpr ⟨at16, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in16, rfl⟩
  have obs17 : event instrs[17]! s17 = atStep e a 17 :=
    Event.mk.injEq .. |>.mpr ⟨at17, rfl, congrArg (fun p => [DataAccess.mk false p 8]) in17, rfl⟩
  have obs18 : event instrs[18]! s18 = atStep e a 18 :=
    Event.mk.injEq .. |>.mpr ⟨at18, rfl, rfl, rfl⟩
  have obs19 : event instrs[19]! s19 = atStep e a 19 :=
    Event.mk.injEq .. |>.mpr ⟨at19, rfl, rfl, rfl⟩
  have obs20 : event instrs[20]! s20 = atStep e a 20 :=
    Event.mk.injEq .. |>.mpr ⟨at20, rfl, rfl, rfl⟩
  have obs21 : event instrs[21]! s21 = atStep e a 21 :=
    Event.mk.injEq .. |>.mpr ⟨at21, rfl, rfl, rfl⟩
  have obs22 : event instrs[22]! s22 = atStep e a 22 :=
    Event.mk.injEq .. |>.mpr ⟨at22, rfl, rfl, rfl⟩
  have obs23 : event instrs[23]! s23 = atStep e a 23 :=
    Event.mk.injEq .. |>.mpr ⟨at23, rfl, rfl, rfl⟩
  have obs24 : event instrs[24]! s24 = atStep e a 24 :=
    Event.mk.injEq .. |>.mpr ⟨at24, rfl, rfl, rfl⟩
  have obs25 : event instrs[25]! s25 = atStep e a 25 :=
    Event.mk.injEq .. |>.mpr ⟨at25, rfl, rfl, rfl⟩
  have obs26 : event instrs[26]! s26 = atStep e a 26 :=
    Event.mk.injEq .. |>.mpr ⟨at26, rfl, rfl, rfl⟩
  have obs27 : event instrs[27]! s27 = atStep e a 27 :=
    Event.mk.injEq .. |>.mpr ⟨at27, rfl, congrArg (fun p => [DataAccess.mk true p 8]) ((BitVec.add_zero _).trans g27_1), rfl⟩
  have obs28 : event instrs[28]! s28 = atStep e a 28 :=
    Event.mk.injEq .. |>.mpr ⟨at28, rfl, rfl, rfl⟩
  let f := s29.setPC (ret e)
  have got29 : e.prog.evalInst instrs[29]! s29 = f := by
    change e.prog.evalInst retInst s29 = _
    rw [retStep, saved 30 (by decide) (by decide)]
    rfl
  have obs29 : event instrs[29]! s29 = atStep e a 29 := by
    exact congrArg (fun p => Event.mk p e.state.sp [] none) at29
  have w29 : DWalk e.prog e.mkEvent 0 s29 f [atStep e a 29] := by
    have one := DWalk.last (s := s29) (prog := e.prog) (mkEv := e.mkEvent) h.running
      (fetch (s := s29) (i := ⟨29, by decide⟩) hi hmem at29) (by rfl) (by rw [got29]; exact h.running)
    rw [got29, show e.mkEvent instrs[29]! s29 = _ from (congrFun (congrFun hi.mkEvent instrs[29]!) s29).trans obs29] at one
    exact one
  have walk : DWalk e.prog e.mkEvent 0 e.state f (footprint e m a) := by
    exact (one (s := s0) (t := s1) (i := ⟨0, by decide⟩) hi h.loaded h.running at0 rfl rfl got0 obs0 _ _
      (one (s := s1) (t := s2) (i := ⟨1, by decide⟩) hi h.loaded h.running at1 rfl rfl got1 obs1 _ _
      (one (s := s2) (t := s3) (i := ⟨2, by decide⟩) hi h.loaded h.running at2 rfl rfl got2 obs2 _ _
      (one (s := s3) (t := s4) (i := ⟨3, by decide⟩) hi h.loaded h.running at3 rfl rfl got3 obs3 _ _
      (one (s := s4) (t := s5) (i := ⟨4, by decide⟩) hi h.loaded h.running at4 rfl rfl got4 obs4 _ _
      (one (s := s5) (t := s6) (i := ⟨5, by decide⟩) hi h.loaded h.running at5 rfl rfl got5 obs5 _ _
      (one (s := s6) (t := s7) (i := ⟨6, by decide⟩) hi h.loaded h.running at6 rfl rfl got6 obs6 _ _
      (one (s := s7) (t := s8) (i := ⟨7, by decide⟩) hi h.loaded h.running at7 rfl rfl got7 obs7 _ _
      (one (s := s8) (t := s9) (i := ⟨8, by decide⟩) hi h.loaded h.running at8 rfl rfl got8 obs8 _ _
      (one (s := s9) (t := s10) (i := ⟨9, by decide⟩) hi h.loaded h.running at9 rfl rfl got9 obs9 _ _
      (one (s := s10) (t := s11) (i := ⟨10, by decide⟩) hi h.loaded h.running at10 rfl rfl got10 obs10 _ _
      (one (s := s11) (t := s12) (i := ⟨11, by decide⟩) hi h.loaded h.running at11 rfl rfl got11 obs11 _ _
      (one (s := s12) (t := s13) (i := ⟨12, by decide⟩) hi h.loaded h.running at12 rfl rfl got12 obs12 _ _
      (one (s := s13) (t := s14) (i := ⟨13, by decide⟩) hi h.loaded h.running at13 rfl rfl got13 obs13 _ _
      (one (s := s14) (t := s15) (i := ⟨14, by decide⟩) hi h.loaded h.running at14 rfl rfl got14 obs14 _ _
      (one (s := s15) (t := s16) (i := ⟨15, by decide⟩) hi h.loaded h.running at15 rfl rfl got15 obs15 _ _
      (one (s := s16) (t := s17) (i := ⟨16, by decide⟩) hi h.loaded h.running at16 rfl rfl got16 obs16 _ _
      (one (s := s17) (t := s18) (i := ⟨17, by decide⟩) hi h.loaded h.running at17 rfl rfl got17 obs17 _ _
      (one (s := s18) (t := s19) (i := ⟨18, by decide⟩) hi h.loaded h.running at18 rfl rfl got18 obs18 _ _
      (one (s := s19) (t := s20) (i := ⟨19, by decide⟩) hi h.loaded h.running at19 rfl rfl got19 obs19 _ _
      (one (s := s20) (t := s21) (i := ⟨20, by decide⟩) hi h.loaded h.running at20 rfl rfl got20 obs20 _ _
      (one (s := s21) (t := s22) (i := ⟨21, by decide⟩) hi h.loaded h.running at21 rfl rfl got21 obs21 _ _
      (one (s := s22) (t := s23) (i := ⟨22, by decide⟩) hi h.loaded h.running at22 rfl rfl got22 obs22 _ _
      (one (s := s23) (t := s24) (i := ⟨23, by decide⟩) hi h.loaded h.running at23 rfl rfl got23 obs23 _ _
      (one (s := s24) (t := s25) (i := ⟨24, by decide⟩) hi h.loaded h.running at24 rfl rfl got24 obs24 _ _
      (one (s := s25) (t := s26) (i := ⟨25, by decide⟩) hi h.loaded h.running at25 rfl rfl got25 obs25 _ _
      (one (s := s26) (t := s27) (i := ⟨26, by decide⟩) hi h.loaded h.running at26 rfl rfl got26 obs26 _ _
      (one (s := s27) (t := s28) (i := ⟨27, by decide⟩) hi h.loaded h.running at27 rfl rfl got27 obs27 _ _
      (one (s := s28) (t := s29) (i := ⟨28, by decide⟩) hi hmem h.running at28 rfl rfl got28 obs28 _ _
      w29)))))))))))))))))))))))))))))
  have hstatus : (get f 0).toNat = Status.OK := by
    simp only [f,getPc,s29,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  refine ⟨f, walk, ⟨⟨rfl,rfl,?_,?_⟩,rfl⟩, ⟨hstatus,bound m a,?_⟩, ?_⟩
  · intro i lo up
    change get f i = get e.state i
    rw [getPc]
    exact saved i (by omega) (by omega)
  · change get f 18 = get e.state 18
    rw [getPc]
    exact saved 18 (by decide) (by decide)
  · exact (readLE_write64 e.state.mem a.out v27 he.outFits).trans (exactWord (bound m a))
  · intro p hp
    change (e.state.mem.write64 (addr a.out) v27).read8 p = m p
    rw [read8_write64_outside _ _ he.outFits _ _ hp,h.memory]
end Lantern.ARM64.lantern_sidecar_time
