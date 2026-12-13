import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Observation
import LanternProofs.RISCV64.lantern_all_zero.Equal
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System

/-! Fetch and retire the two real instructions at each Bellatrix call site. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_sha256_short (decode_AUIPC decode_JALR retire_jalr)

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def wrapperLoaded (p : Preset) (base : Addr) (s : CPU) : Prop :=
  ∀ i < (linkedBytes p).size, s.mem (base + BitVec.ofNat 64 i) = linkedByte p i

abbrev auipc : instruction :=
  .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))

abbrev callImmediate (off : Nat) : BitVec 12 := ((callWord off) >>> 20).setWidth 12

abbrev jalr (off : Nat) : instruction :=
  .Make_instruction_J (.JALR (callImmediate off, .Regidx 1#5, .Regidx 1#5))

private theorem callBounds {p : Preset} {off : Nat} (h : off ∈ callSites p) :
    off + 8 ≤ (linkedBytes p).size ∧ off % 2 = 0 ∧ (off + 4) % 2 = 0 := by
  cases p <;> simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem callRvc {p : Preset} {off : Nat} (h : off ∈ callSites p) :
    isRVC ((linkedByte p (off + 1)).append (linkedByte p off)) = false ∧
    isRVC ((linkedByte p (off + 4 + 1)).append (linkedByte p (off + 4))) = false := by
  cases p <;> simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem jalrEncoding {off : Nat} {p : Preset} (h : off ∈ callSites p) :
    callWord off = callImmediate off ++ 0x080e7#20 := by
  cases p <;> simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> decide

theorem step32At {base : Addr} {size : Nat} {m m' : SailMachine} {s : CPU}
    (win : RAMWindow base size) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (off : Nat) (hoff : off + 4 ≤ size) (heven : off % 2 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (word : BitVec 32) (i : instruction) (hword : readValue s.mem s.pc 4 = word)
    (hbase : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode word).run m = .ok i m)
    (hret : (retireScalar 4 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  have hwin : RAMWindow s.pc 4 := hpc ▸ win.offset hoff
  have hfit := win.2
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega)]
    omega
  refine stepScalar_base m m' s agree board hmod2 hwin
    (fun _ => canReadSpan_of_ramWindow _ _ hwin) ?_ ?_ word hword hbase i hdec hret
  · intro _
    rw [hpc]
    exact canReadSpan_of_ramWindow _ _ (win.offset (k := off) (size := 2) (by omega))
  · intro _
    rw [hpc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add]
    exact canReadSpan_of_ramWindow _ _ (win.offset (k := off + 2) (size := 2) (by omega))

def calledState (base : Addr) (off : Nat) (s : CPU) : CPU :=
  cpuPut { s with pc := leafBase base } 1#5 (base + BitVec.ofNat 64 (off + 8))

def callEvents (base sp : Addr) (off : Nat) : List Event :=
  [row base sp off, row base sp (off+4) [] (some (leafBase base))]

private theorem updateZeroOfEven (v : Addr) (h : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have hz : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases he : i = 0
  · subst he; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hz]
  · have hm : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi he; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hm]

private theorem runLinkedJalr (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (even : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let dest := s.reg x + imm.signExtend 64
  have hz : dest[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]
    exact Nat.mod_two_eq_zero_iff_testBit_zero.mp even
  have hJump := run_jump_to m dest board.bare (congrArg BitVec.ofBool hz)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, updateZeroOfEven _ even, hJump, run_writeGpr, dest]

/-- Retiring an actual AUIPC/JALR pair enters the linked leaf with its genuine
return PC in ra. Every other integer register and the memory are unchanged. -/
theorem linkedCall {base : Addr} {p : Preset} {m : SailMachine} {s : CPU} {off : Nat}
    (win : RAMWindow base (linkedBytes p).size) (align : base.toNat % 2 = 0)
    (leafAlign : (leafBase base).toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : wrapperLoaded p base s) (hsite : off ∈ callSites p)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m₁ m₂, let s₂ := calledState base off s
      stepScalar.run m = .ok (some auipc) m₁ ∧
      stepScalar.run m₁ = .ok (some (jalr off)) m₂ ∧
      ScalarBoard m₂ ∧ StateAgrees ramWindowPred m₂ s₂ ∧
      s₂.pc = leafBase base ∧ s₂.reg 1#5 = base + BitVec.ofNat 64 (off + 8) ∧
      s₂.mem = s.mem ∧ (∀ r ≠ 1#5, s₂.reg r = s.reg r) ∧
      Observed m m₂ (callEvents base (s.reg 2#5) off) := by
  let s₁ := cpuPut (cpuAdvance s 4) 1#5 s.pc
  have hbnd := callBounds hsite
  have ht := callTarget base hsite
  have hrvc := callRvc hsite
  have ex := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 0#20
  have ex' : (executeSupported auipc).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) 1#5 s.pc) := by
    simpa using ex
  obtain ⟨m₁, hret₁, hb₁, ha₁, hsys₁⟩ := lantern_can_builder_cover_bid.retireGpr m s agree board 4 auipc 1#5 s.pc ex'
  change StateAgrees ramWindowPred m₁ s₁ at ha₁
  have hword₁ : readValue s.mem s.pc 4 = 0x00000097#32 := by
    rw [hpc, readValue_code_4 s base _ _ off (by omega) hload]
    exact ht.1
  have hbase₁ : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base _ _ off (by omega) hload]
    exact hrvc.1
  have st₁ := step32At win align board agree off (by omega) hbnd.2.1 hpc
    _ _ hword₁ hbase₁ (decode_AUIPC m board 0#20) hret₁
  have hpc₁ : s₁.pc = base + BitVec.ofNat 64 (off + 4) := by
    simp only [s₁, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.ofNat_add, BitVec.add_assoc]
  have hmem₁ : s₁.mem = s.mem := by simp [s₁]
  have hw₁ : wrapperLoaded p base s₁ := by
    unfold wrapperLoaded
    rw [hmem₁]
    exact hload
  have htarget : s₁.reg 1#5 + (callImmediate off).signExtend 64 = leafBase base := by
    simpa only [s₁, cpuPut_reg, show (1#5 : Reg) ≠ 0 by decide,
      ↓reduceIte, hpc, callImmediate] using ht.2.2
  have hEven : (s₁.reg 1#5 + (callImmediate off).signExtend 64).toNat % 2 = 0 :=
    htarget ▸ leafAlign
  obtain ⟨m₂, hret₂, hb₂, ha₂⟩ := retire_jalr m₁ s₁ ha₁ hb₁ (callImmediate off) 1#5 1#5 hEven
  have hword₂ : readValue s₁.mem s₁.pc 4 = callWord off := by
    rw [hpc₁, readValue_code_4 s₁ base _ _ (off + 4) (by omega) hw₁]
    exact ht.2.1
  have hbase₂ : isRVC (readValue s₁.mem s₁.pc 2) = false := by
    rw [hpc₁, readValue_code_2 s₁ base _ _ (off + 4) (by omega) hw₁]
    exact hrvc.2
  have hdec₂ : (ext_decode (callWord off)).run m₁ = .ok (jalr off) m₁ := by
    rw [jalrEncoding hsite]
    exact decode_JALR m₁ hb₁ (callImmediate off)
  have st₂ := step32At win align hb₁ ha₁ (off + 4) (by omega) hbnd.2.2 hpc₁
    _ _ hword₂ hbase₂ hdec₂ hret₂
  have hlink : (cpuAdvance s₁ 4).pc = base + BitVec.ofNat 64 (off + 8) := by
    rw [cpuAdvance_pc, hpc₁, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [htarget, hlink] at ha₂
  let s₂ := calledState base off s
  have hs₂ : cpuPut { s₁ with pc := leafBase base } 1#5
      (base + BitVec.ofNat 64 (off + 8)) = s₂ := by
    simp only [s₁, cpuAdvance, cpuPut, writeRegCpu, show (1#5 : Reg) ≠ 0 by decide, ↓reduceIte]
    unfold s₂ calledState cpuPut writeRegCpu
    simp only [show (1#5 : Reg) ≠ 0 by decide, ↓reduceIte]
    congr 1
    funext r
    split <;> rfl
  rw [hs₂] at ha₂
  refine ⟨m₁, m₂, st₁, st₂, hb₂, ha₂, by simp [calledState], ?_, ?_, ?_, ?_⟩
  · simp [calledState, cpuPut_reg]
  · simp [calledState]
  · intro r hr
    by_cases hz : r = 0
    · subst r; rfl
    · simp only [calledState, cpuPut_reg, hz, hr, ↓reduceIte]; rfl
  · have hsp : s₁.reg 2#5 = s.reg 2#5 := by simp [s₁, cpuPut_reg]
    have ho₁ : cpuObservation s auipc = row base (s.reg 2#5) off := by
      simp only [cpuObservation, auipc, instructionAccesses, instructionCall, row, hpc]
    have ho₂ : cpuObservation s₁ (jalr off) =
        row base (s.reg 2#5) (off+4) [] (some (leafBase base)) := by
      simp only [cpuObservation, jalr, instructionAccesses, instructionCall, row, hpc₁, hsp,
        ite_true, htarget, updateZeroOfEven _ leafAlign, Lantern.Reference.addr]
    let link := (cpuAdvance s₁ 4).pc
    let next := setNextPC m₁ link
    let dest := s₁.reg 1#5 + (callImmediate off).signExtend 64
    let redirected := setNextPC next dest
    let written := writeGpr redirected 1#5 link
    have hsys₂ : SystemRegistersAgree m₁ m₂ :=
      lantern_can_builder_cover_bid.retireKeepsSystem ha₁
        (runLinkedJalr next s₁ (ha₁.regs.next link) (hb₁.of_system (SystemRegistersAgree.setNextPC m₁ link))
          (callImmediate off) 1#5 1#5 link (lookup_setNextPC m₁ link) hEven)
        (show written.regs.get? .nextPC = some dest by rw [lookup_writeGpr_nextPC, lookup_setNextPC])
        hret₂ (((SystemRegistersAgree.setNextPC m₁ link).trans
          (SystemRegistersAgree.setNextPC next dest)).trans
          (SystemRegistersAgree.writeGpr redirected 1#5 link))
    exact .nextAt st₁ hsys₁ agree.regs ho₁ (.nextAt st₂ hsys₂ ha₁.regs ho₂ (.done _))

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
