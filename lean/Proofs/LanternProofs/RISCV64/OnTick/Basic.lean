import LanternProofs.RISCV64.OnTick.Frame
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega



theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]




theorem jump16 (h : Ready e pr 16 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 13).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 20) v t ∧ Segment e u s v t [quiet e 16] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 13 14 168 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 13 14 168 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 14 168 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 14 168 .BLTU) := by
      change (if decide ((s.reg 13).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (168#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 13).toNat < (s.reg 14).toNat then s.pc + (168#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 184 else 20)}
  have cpu : effect s (br 13 14 168 .BLTU) = t := by
    change (if decide ((s.reg 13).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (168#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode16 pr _ h.board) rt rfl cpu
    h.code (quiet e 16) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump20 (h : Ready e pr 20 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 15).toNat < (s.reg 14).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 184 else 24) v t ∧ Segment e u s v t [quiet e 20] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 15 14 164 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s (br 15 14 164 .BLTU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 14 164 .BLTU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 14 164 .BLTU) := by
      change (if decide ((s.reg 15).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (164#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 15).toNat < (s.reg 14).toNat then s.pc + (164#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 184 else 24)}
  have cpu : effect s (br 15 14 164 .BLTU) = t := by
    change (if decide ((s.reg 15).toNat < (s.reg 14).toNat) then {s with pc := s.pc + (164#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode20 pr _ h.board) rt rfl cpu
    h.code (quiet e 20) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump48 (h : Ready e pr 48 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 52) v t ∧ Segment e u s v t [quiet e 48] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 17 128 (by decide) hp
  have rt : Retired u s (br 15 17 128 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 17 128 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 17 128 .BGEU) := by
      change (if decide ((s.reg 17).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (128#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat ≤ (s.reg 15).toNat then s.pc + (128#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 176 else 52)}
  have cpu : effect s (br 15 17 128 .BGEU) = t := by
    change (if decide ((s.reg 17).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (128#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode48 pr _ h.board) rt rfl cpu
    h.code (quiet e 48) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump76 (h : Ready e pr 76 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 17).toNat ≤ (s.reg 15).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 80) v t ∧ Segment e u s v t [quiet e 76] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 15 17 100 (by decide) hp
  have rt : Retired u s (br 15 17 100 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 15 17 100 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 15 17 100 .BGEU) := by
      change (if decide ((s.reg 17).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (100#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 17).toNat ≤ (s.reg 15).toNat then s.pc + (100#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 176 else 80)}
  have cpu : effect s (br 15 17 100 .BGEU) = t := by
    change (if decide ((s.reg 17).toNat ≤ (s.reg 15).toNat) then {s with pc := s.pc + (100#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode76 pr _ h.board) rt rfl cpu
    h.code (quiet e 76) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump88 (h : Ready e pr 88 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 128 else 92) v t ∧ Segment e u s v t [quiet e 88] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 14 40 (by decide) hp
  have rt : Retired u s (br 13 14 40 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 14 40 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 14 40 .BGEU) := by
      change (if decide ((s.reg 14).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat ≤ (s.reg 13).toNat then s.pc + (40#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 128 else 92)}
  have cpu : effect s (br 13 14 40 .BGEU) = t := by
    change (if decide ((s.reg 14).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode88 pr _ h.board) rt rfl cpu
    h.code (quiet e 88) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

theorem jump136 (h : Ready e pr 136 u s) (flag : Prop) [Decidable flag]
    (test : (s.reg 14).toNat ≤ (s.reg 13).toNat ↔ flag) :
    ∃ v t, Ready e pr (if flag then 176 else 140) v t ∧ Segment e u s v t [quiet e 136] ∧
      t.mem = s.mem ∧ ∀ d, t.reg d = s.reg d := by
  have hp : s.pc.toNat % 2 = 0 := by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBgeu u s h.agree h.board 13 14 40 (by decide) hp
  have rt : Retired u s (br 13 14 40 .BGEU) := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : effect s (br 13 14 40 .BGEU) =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 13 14 40 .BGEU) := by
      change (if decide ((s.reg 14).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 14).toNat ≤ (s.reg 13).toNat then s.pc + (40#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then 176 else 140)}
  have cpu : effect s (br 13 14 40 .BGEU) = t := by
    change (if decide ((s.reg 14).toNat ≤ (s.reg 13).toNat) then {s with pc := s.pc + (40#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.pc,BitVec.add_assoc];rfl
    · simp only [t,yes,ite_false];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode136 pr _ h.board) rt rfl cpu
    h.code (quiet e 136) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨l,rfl,?_⟩,w,rfl,fun _ => rfl⟩
  exact h.sp

open Lantern.Reference.ForkDataRoot (Wrote)
variable {x : Nat}
theorem storeOutput (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 200)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 8 q → writable a q)
    (val : s.reg d = addr x) (bound : x < 2^64) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 x := by
  have can (q : Addr) (z : Within p 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : effect s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (out q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)

  exact ⟨v,t,ht,path,regs,w⟩

end Lantern.Proofs.RISCV64.OnTick
