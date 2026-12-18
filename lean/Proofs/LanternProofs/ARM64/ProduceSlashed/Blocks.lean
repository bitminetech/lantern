import LanternProofs.ARM64.ProduceSlashed.Call

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

open Lantern.Proofs.ARM64.lantern_app_store_slot (get cmpStep addRegStep subRegStep)

theorem branchStep (prog : Program) (u : State) (off : BitVec 64) :
    prog.evalInst (.b off) u = u.setPC (u.pc + off) := rfl

theorem backPc : addr (4*33) + (-88#64) = addr (4*11) := by decide

theorem wordPlus (u v : Nat) : addr u + addr v = addr (u+v) := (BitVec.ofNat_add ..).symm

def initEvents (e : Env) (a : Args) := [quiet e 7,quiet e 8,rd e 9 a.length,quiet e 10]

theorem start (ha : admitted e m a) (he : Entry m a) :
    ∃ t, Ready e m a t 11 ∧ Core t a a.records a.draft ∧
      Prefix e e.state t (saveEvents e ++ initEvents e a) := by
  obtain ⟨s,fr,w⟩ := enter ha
  have h : Ready e m a s 7 := ⟨fr.pc,fr.live,fr.sp,fr.fp,fr.regs 18 (by decide) (by decide),
    fr.memory.permissions,fun q hs _ => (fr.memory.outside q hs).trans (ha.2.memory q),
    fun _ _ hk => fr.memory.saved _ _ hk (savedBound hk)⟩
  have arg0 : value s 0 = addr a.index := (fr.regs 0 (by decide) (by decide)).trans (ha.2.argRegs 0 (by change 0 < 4;decide))
  have arg1 : value s 1 = addr a.records := (fr.regs 1 (by decide) (by decide)).trans (ha.2.argRegs 1 (by change 1 < 4;decide))
  have arg2 : value s 2 = addr a.length := (fr.regs 2 (by decide) (by decide)).trans (ha.2.argRegs 2 (by change 2 < 4;decide))
  have arg3 : value s 3 = addr a.out := (fr.regs 3 (by decide) (by decide)).trans (ha.2.argRegs 3 (by change 3 < 4;decide))
  let s7 := s
  have h7 := h
  let s8 := put s7 19 (addr a.index)
  have h8 : Ready e m a s8 8 := h7.write 19 (addr a.index) (by decide) (by decide)
  have w7 : Prefix e s7 s8 [quiet e 7] := by as_aux_lemma =>
    refine stepAt ha.1 h7.live h7.memory.ok.loaded h7.pc (by decide) (show instructions[7]! = copyReg 19 0 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s7 19 (value s7 0) = _
    simp (config := {decide := true}) only [s7, vf, vn, vj, putValue, putOther, arg0] <;> rfl
  let s9 := put s8 20 (addr a.records)
  have h9 : Ready e m a s9 9 := h8.write 20 (addr a.records) (by decide) (by decide)
  have w8 : Prefix e s8 s9 [quiet e 8] := by as_aux_lemma =>
    refine stepAt ha.1 h8.live h8.memory.ok.loaded h8.pc (by decide) (show instructions[8]! = copyReg 20 1 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s8 20 (value s8 1) = _
    simp (config := {decide := true}) only [s7, s8, vf, vn, vj, putValue, putOther, arg1] <;> rfl
  let s10 := put s9 21 (addr (used a.draft))
  have h10 : Ready e m a s10 10 := h9.write 21 (addr (used a.draft)) (by decide) (by decide)
  have w9 : Prefix e s9 s10 [rd e 9 a.length] := by
    have w := loadInput ha he h9 21 2 0 (he.length) (by simp (config := {decide := true}) only [s7, s8, s9, vf, vn, vj, putValue, putOther, arg2] <;> first | exact BitVec.add_zero _ | exact wordPlus _ 0) rfl (by decide)
    rw [he.lengthEq] at w
    exact w
  let s11 := put s10 22 (addr a.out)
  have h11 : Ready e m a s11 11 := h10.write 22 (addr a.out) (by decide) (by decide)
  have w10 : Prefix e s10 s11 [quiet e 10] := by as_aux_lemma =>
    refine stepAt ha.1 h10.live h10.memory.ok.loaded h10.pc (by decide) (show instructions[10]! = copyReg 22 3 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s10 22 (value s10 3) = _
    simp (config := {decide := true}) only [s7, s8, s9, s10, vf, vn, vj, putValue, putOther, arg3] <;> rfl
  exact ⟨s11,h11,by constructor <;> simp (config := {decide := true}) only [s7, s8, s9, s10, s11, vf, vn, vj, putValue, putOther] <;> rfl,Prefix.append w (Prefix.append (Prefix.append (Prefix.append w7 w8) w9) w10)⟩

def advanceEvents (e : Env) (p : Nat) :=
  [rd e 28 (p+8),quiet e 29,quiet e 30,quiet e 31,quiet e 32,quiet e 33]

theorem Core.scratch (c : Core s a p rs) (d : Nat) (v : BitVec 64) (hd : d < 19) :
    Core (put s d v) a p rs :=
  ⟨(putOther s d 19 v (by omega) (by decide) (by omega)).trans c.idx,
   (putOther s d 20 v (by omega) (by decide) (by omega)).trans c.ptr,
   (putOther s d 21 v (by omega) (by decide) (by omega)).trans c.rem,
   (putOther s d 22 v (by omega) (by decide) (by omega)).trans c.out⟩

theorem Core.jump (c : Core s a p rs) (v : BitVec 64) : Core (s.setPC v) a p rs :=
  ⟨c.idx,c.ptr,c.rem,c.out⟩

theorem Core.next (c : Core s a p (z::rs)) :
    Core (put (put s 21 (addr (used rs))) 20 (addr (p+stride z))) a (p+stride z) rs := by
  constructor <;> simp (config := {decide := true}) only [putOther,putValue,c.idx,c.out]

theorem advance (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Ready e m a s 28) (c : Core s a p (z::rs)) :
    ∃ t, Ready e m a t 11 ∧ Core t a (p+stride z) rs ∧ Prefix e s t (advanceEvents e p) := by
  let s28 := s
  have h28 := h
  let s29 := put s28 10 (addr z.size)
  have h29 : Ready e m a s29 29 := h28.write 10 (addr z.size) (by decide) (by decide)
  have w28 : Prefix e s28 s29 [rd e 28 (p+8)] := by
    have w := loadInput ha he h28 10 20 8 (cur.size he) (by simp (config := {decide := true}) only [s28, vf, vn, vj, putValue, putOther, c.ptr] <;> first | exact BitVec.add_zero _ | exact wordPlus _ 8) rfl (by decide)
    rw [cur.head.size] at w
    exact w
  let s30 := put s29 10 (addr z.size + 23)
  have h30 : Ready e m a s30 30 := h29.write 10 (addr z.size + 23) (by decide) (by decide)
  have w29 : Prefix e s29 s30 [quiet e 29] := by as_aux_lemma =>
    refine stepAt ha.1 h29.live h29.memory.ok.loaded h29.pc (by decide) (show instructions[29]! = immOp .ADD 10 10 23 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩) ?_
    rw [plus23]
    simp (config := {decide := true}) only [s28, s29, vf, vn, vj, putValue, putOther] <;> rfl
  let s31 := put s30 10 (addr (stride z))
  have h31 : Ready e m a s31 31 := h30.write 10 (addr (stride z)) (by decide) (by decide)
  have w30 : Prefix e s30 s31 [quiet e 30] := by as_aux_lemma =>
    refine stepAt ha.1 h30.live h30.memory.ok.loaded h30.pc (by decide) (show instructions[30]! = .logicalImm .W64 .AND (r 10) (r 10) (-8) from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩) ?_
    change put s30 10 (value s30 10 &&& (-8#64)) = _
    simp (config := {decide := true}) only [s28, s29, s30, vf, vn, vj, putValue, putOther, stepSize] <;> rfl
  let s32 := put s31 21 (addr (used rs))
  have h32 : Ready e m a s32 32 := h31.write 21 (addr (used rs)) (by decide) (by decide)
  have w31 : Prefix e s31 s32 [quiet e 31] := by as_aux_lemma =>
    refine stepAt ha.1 h31.live h31.memory.ok.loaded h31.pc (by decide) (show instructions[31]! = regOp .SUB (r 21) (r 21) (r 10) from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩) ?_
    rw [subRegStep]
    change put s31 21 (value s31 21 - value s31 10) = _
    simp (config := {decide := true}) only [s28, s29, s30, s31, vf, vn, vj, putValue, putOther, c.rem,remaining] <;> rfl
  let s33 := put s32 20 (addr (p+stride z))
  have h33 : Ready e m a s33 33 := h32.write 20 (addr (p+stride z)) (by decide) (by decide)
  have w32 : Prefix e s32 s33 [quiet e 32] := by as_aux_lemma =>
    refine stepAt ha.1 h32.live h32.memory.ok.loaded h32.pc (by decide) (show instructions[32]! = regOp .ADD (r 20) (r 20) (r 10) from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩) ?_
    rw [addRegStep]
    change put s32 20 (value s32 20 + value s32 10) = _
    simp (config := {decide := true}) only [s28, s29, s30, s31, s32, vf, vn, vj, putValue, putOther, c.ptr,wordPlus] <;> rfl
  let s11 := s33.setPC (s33.pc+(-88#64))
  have h11 : Ready e m a s11 11 := h33.jump (-88#64) (j := 11) backPc
  have w33 : Prefix e s33 s11 [quiet e 33] := by as_aux_lemma =>
    refine stepAt ha.1 h33.live h33.memory.ok.loaded h33.pc (by decide) (show instructions[33]! = .b (-88) from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩) ?_
    exact branchStep _ _ (-88#64)
  have a29 : Core s29 a p (z::rs) := c.scratch 10 (addr z.size) (by decide)
  have a30 : Core s30 a p (z::rs) := a29.scratch 10 (addr z.size + 23) (by decide)
  have a31 : Core s31 a p (z::rs) := a30.scratch 10 (addr (stride z)) (by decide)
  have a33 : Core s33 a (p+stride z) rs := a31.next
  exact ⟨s11,h11,a33.jump (s33.pc+(-88#64)),(Prefix.append (Prefix.append (Prefix.append (Prefix.append (Prefix.append w28 w29) w30) w31) w32) w33)⟩

end Lantern.ARM64.ProduceSlashed
