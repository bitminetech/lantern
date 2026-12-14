import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-! Sail execution of the relocated AUIPC/JALR pair at the direct call site. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 16384

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_sha256_short (decode_AUIPC decode_JALR retire_jalr)

private abbrev auipc (hi : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))

private abbrev jalr (lo : BitVec 12) : instruction :=
  .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))

private theorem wordFromBytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  have h24 : (w.extractLsb' 24 8).append (w.extractLsb' 16 8) = w.extractLsb' 16 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8)
  have h16 : (w.extractLsb' 16 16).append (w.extractLsb' 8 8) = w.extractLsb' 8 24 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8)
  have h8 : (w.extractLsb' 8 24).append (w.extractLsb' 0 8) = w.extractLsb' 0 32 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8)
  rw [h24, h16, h8, BitVec.extractLsb'_eq_self]

private theorem fullWidth {n k : Nat} (hi : BitVec n) (lo : BitVec k)
    (hk : 2 ≤ k) (hop : lo.extractLsb' 0 2 = 3#2) :
    isRVC (((hi ++ lo).extractLsb' 8 8) ++ ((hi ++ lo).extractLsb' 0 8)) = false := by
  have hbits : (((hi ++ lo).extractLsb' 8 8) ++ ((hi ++ lo).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 8),
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 2 ≤ 8),
      BitVec.extractLsb'_append_eq_of_add_le hk, hop]
  dsimp only [isRVC, Functions.not, Sail.BitVec.extractLsb, BitVec.extractLsb]
  change (!(BitVec.extractLsb' 0 2 _ == 3#2)) = false
  rw [hbits]
  rfl

private theorem readAuipc (l : Placement) (p : Preset) (s : CPU)
    (hload : CallerCodePlaced l p s.mem) :
    readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p)) 4 =
        l.upperImmediate ++ 0x097#12 ∧
      isRVC (readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p)) 2) = false := by
  constructor
  · have hsz : (callOffset p) + 3 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_4 s l.caller _ _ _ hsz hload]
    cases p <;> exact wordFromBytes (l.upperImmediate ++ 0x097#12)
  · have hsz : (callOffset p) + 1 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_2 s l.caller _ _ _ hsz hload]
    cases p <;> exact fullWidth l.upperImmediate 0x097#12 (by decide) (by decide)

private theorem readJalr (l : Placement) (p : Preset) (s : CPU)
    (hload : CallerCodePlaced l p s.mem) :
    readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p + 4)) 4 =
        l.lowerImmediate ++ 0x080e7#20 ∧
      isRVC (readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p + 4)) 2) = false := by
  constructor
  · have hsz : (callOffset p + 4) + 3 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_4 s l.caller _ _ _ hsz hload]
    cases p <;> exact wordFromBytes (l.lowerImmediate ++ 0x080e7#20)
  · have hsz : (callOffset p + 4) + 1 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_2 s l.caller _ _ _ hsz hload]
    cases p <;> exact fullWidth l.lowerImmediate 0x080e7#20 (by decide) (by decide)

theorem step32At {l : Placement} {p : Preset} {m m' : SailMachine} {s : CPU}
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ fetchBytes p) (heven : off % 2 = 0)
    (word : BitVec 32) (i : instruction) (hword : readValue s.mem s.pc 4 = word)
    (hbase : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode word).run m = .ok i m)
    (hret : (retireScalar 4 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  have hwin := hp.1.offset (k := off) (size := 4) hoff
  have hfit := hp.1.2
  have hmod2 : s.pc.toNat % 2 = 0 := by
    have hbase4 := hp.2.2.1
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show l.caller.toNat + off < 2 ^ 64 by omega)]
    omega
  refine stepScalar_base m m' s ha hb hmod2 (hpc ▸ hwin)
    (fun _ => by rw [hpc]; exact canReadSpan_of_ramWindow _ _ hwin) ?_ ?_
    word hword hbase i hdec hret
  · intro _
    rw [hpc]
    exact canReadSpan_of_ramWindow _ _ (hp.1.offset (k := off) (size := 2) (by omega))
  · intro _
    rw [hpc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add]
    exact canReadSpan_of_ramWindow _ _ (hp.1.offset (k := off + 2) (size := 2) (by omega))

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

/-- At the loaded call site, the next two Sail retirements land at the linked
callee and write the caller's actual return PC. Neither instruction uses data memory. -/
theorem linked_call {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (callOffset p)) :
    ∃ m₁ m₂, let s₁ := CalleeTrace.cpuStep s (auipc l.upperImmediate)
              let s₂ := CalleeTrace.cpuStep s₁ (jalr l.lowerImmediate)
      stepScalar.run m = .ok (some (auipc l.upperImmediate)) m₁ ∧
      StateAgrees ramWindowPred m₁ s₁ ∧
      stepScalar.run m₁ = .ok (some (jalr l.lowerImmediate)) m₂ ∧
      ScalarBoard m₂ ∧ StateAgrees ramWindowPred m₂ s₂ ∧
      s₂.pc = l.callee ∧ s₂.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset p + 8) ∧
      s₂.mem = s.mem ∧ (∀ r ≠ 1#5, s₂.reg r = s.reg r) ∧ SystemRegistersAgree m m₂ := by
  let s₁ := CalleeTrace.cpuStep s (auipc l.upperImmediate)
  let s₂ := CalleeTrace.cpuStep s₁ (jalr l.lowerImmediate)
  have exec₁ := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 l.upperImmediate
  obtain ⟨m₁, hret₁, hb₁, ha₁, hsys₁⟩ := retireGpr m s agree board 4 (auipc l.upperImmediate) 1#5 _ exec₁
  change StateAgrees ramWindowPred m₁ s₁ at ha₁
  have ⟨hw₁, hw₁Base⟩ := readAuipc l p s hload
  have step₁ := step32At hp board agree _ hpc (by cases p <;> decide) (by cases p <;> decide)
    _ _ (hpc ▸ hw₁) (hpc ▸ hw₁Base) (decode_AUIPC m board l.upperImmediate) hret₁
  have hpc₁ : s₁.pc = l.caller + BitVec.ofNat 64 (callOffset p + 4) := by
    simp only [s₁, CalleeTrace.cpuStep, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.ofNat_add, BitVec.add_assoc]
  have hmem₁ : s₁.mem = s.mem := by simp only [s₁, CalleeTrace.cpuStep, cpuPut_mem, cpuAdvance_mem]
  have htarget : s₁.reg 1#5 + l.lowerImmediate.signExtend 64 = l.callee := by
    have hreach := hp.2.2.2.2.2
    unfold Placement.CallReach at hreach
    simpa only [s₁, CalleeTrace.cpuStep, cpuPut_reg, show (1#5 : Reg) ≠ 0 by decide,
      ↓reduceIte, hpc] using hreach
  have heven : (s₁.reg 1#5 + l.lowerImmediate.signExtend 64).toNat % 2 = 0 := by
    have h4 := hp.2.2.2.1
    rw [htarget]; omega
  obtain ⟨m₂, hret₂, hb₂, ha₂⟩ := retire_jalr m₁ s₁ ha₁ hb₁ l.lowerImmediate 1#5 1#5 heven
  have ⟨hw₂, hw₂Base⟩ := readJalr l p s₁ (by rw [hmem₁]; exact hload)
  have step₂ := step32At hp hb₁ ha₁ _ hpc₁ (by cases p <;> decide) (by cases p <;> decide)
    _ _ (hpc₁ ▸ hw₂) (hpc₁ ▸ hw₂Base) (decode_JALR m₁ hb₁ l.lowerImmediate) hret₂
  let link := (cpuAdvance s₁ 4).pc
  let next := setNextPC m₁ link
  let dest := s₁.reg 1#5 + l.lowerImmediate.signExtend 64
  let redirected := setNextPC next dest
  let written := writeGpr redirected 1#5 link
  have hsys₂ : SystemRegistersAgree m₁ m₂ :=
    retireKeepsSystem ha₁
      (runLinkedJalr next s₁ (ha₁.regs.next link) (hb₁.of_system (SystemRegistersAgree.setNextPC m₁ link))
        l.lowerImmediate 1#5 1#5 link (lookup_setNextPC m₁ link) heven)
      (show written.regs.get? .nextPC = some dest by rw [lookup_writeGpr_nextPC, lookup_setNextPC])
      hret₂ (((SystemRegistersAgree.setNextPC m₁ link).trans
        (SystemRegistersAgree.setNextPC next dest)).trans
        (SystemRegistersAgree.writeGpr redirected 1#5 link))
  have hu := updateZeroOfEven _ heven
  refine ⟨m₁, m₂, step₁, ha₁, step₂, hb₂, ?_, ?_, ?_, ?_, ?_, hsys₁.trans hsys₂⟩
  · change StateAgrees ramWindowPred m₂
      { cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc with
        pc := Sail.BitVec.update (s₁.reg 1#5 + l.lowerImmediate.signExtend 64) 0 0#1 }
    rw [hu]
    exact ha₂
  · change Sail.BitVec.update (s₁.reg 1#5 + l.lowerImmediate.signExtend 64) 0 0#1 = l.callee
    exact hu.trans htarget
  · change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).reg 1#5 = _
    simp only [cpuPut_reg, show (1#5 : Reg) ≠ 0 by decide, ↓reduceIte, cpuAdvance_pc, hpc₁]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).mem = _
    rw [cpuPut_mem, hmem₁]
  · intro r hr
    change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).reg r = _
    by_cases hz : r = (0 : Reg)
    · subst r; rfl
    · simp only [cpuPut_reg, hz, hr, ↓reduceIte, s₁, CalleeTrace.cpuStep, cpuAdvance_reg]

/-- Prefix a continuation at call depth one with the decoded direct call.
The appended trace identifies the linked callee entry point. -/
theorem linked_call_walk {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (callOffset p)) :
    ∃ atCallee cpu, ScalarBoard atCallee ∧ StateAgrees ramWindowPred atCallee cpu ∧
      cpu.pc = l.callee ∧ cpu.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset p + 8) ∧
      cpu.mem = s.mem ∧ (∀ r ≠ 1#5, cpu.reg r = s.reg r) ∧
      SystemRegistersAgree m atCallee ∧ ∀ fm f evs, CalleeTrace.SailDWalk ramWindowPred 1 atCallee cpu fm f evs →
        CalleeTrace.SailDWalk ramWindowPred 0 m s fm f
          (⟨s.pc, s.reg 2#5, [], none⟩ ::
            ⟨s.pc + 4#64, s.reg 2#5, [], some l.callee⟩ :: evs) := by
  obtain ⟨m₁, m₂, run₁, agree₁, run₂, board₂, agree₂, pc₂, ra₂, mem₂, reg₂, hsys⟩ :=
    linked_call hp board agree hload hpc
  let s₁ := CalleeTrace.cpuStep s (auipc l.upperImmediate)
  let s₂ := CalleeTrace.cpuStep s₁ (jalr l.lowerImmediate)
  have ht : CalleeTrace.targetAt s₁ (jalr l.lowerImmediate) = some l.callee := congrArg some pc₂
  have hs₁_pc : s₁.pc = s.pc + 4#64 := by simp only [s₁, CalleeTrace.cpuStep, cpuPut_pc, cpuAdvance_pc]
  have hs₁_sp : s₁.reg 2#5 = s.reg 2#5 := by
    simp only [s₁, CalleeTrace.cpuStep, cpuPut_reg, cpuAdvance_reg,
      show (2#5 : Reg) ≠ 0 from by decide, show (2#5 : Reg) ≠ 1#5 from by decide, ↓reduceIte]
  refine ⟨m₂, s₂, board₂, agree₂, pc₂, ra₂, mem₂, reg₂, hsys, fun fm f evs hw => ?_⟩
  have hrun := CalleeTrace.SailDWalk.step (d := 0) rfl rfl run₁ rfl agree₁
    (CalleeTrace.SailDWalk.call rfl run₂ rfl agree₂ hw)
  change CalleeTrace.SailDWalk ramWindowPred 0 m s fm f
    (CalleeTrace.mkEvent s (auipc l.upperImmediate) ::
      ⟨s₁.pc, s₁.reg 2#5, [], CalleeTrace.targetAt s₁ (jalr l.lowerImmediate)⟩ :: evs) at hrun
  rw [hs₁_pc, hs₁_sp, ht] at hrun
  exact hrun

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
