import LanternProofs.RISCV64.lantern_merkle_add.Linked

/-! The unrelaxed backward call from the Phase0 Merkle-add body to short SHA. -/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

private theorem stepLinkedWord (caller : Addr) (off : Nat) (s : CPU) (m m' : SailMachine)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (window : RAMWindow caller 272) (aligned : caller.toNat % 2 = 0)
    (room : off + 4 ≤ 272) (evenOffset : off % 2 = 0)
    (pc : s.pc = caller + BitVec.ofNat 64 off)
    (word : BitVec 32) (inst : instruction)
    (read : readValue s.mem (caller + BitVec.ofNat 64 off) 4 = word)
    (wide : isRVC (readValue s.mem (caller + BitVec.ofNat 64 off) 2) = false)
    (decode : (ext_decode word).run m = .ok inst m)
    (retire : (retireScalar 4 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  have window4 : RAMWindow (caller + BitVec.ofNat 64 off) 4 := window.offset room
  have window2 : RAMWindow (caller + BitVec.ofNat 64 off) 2 := window.offset (by omega)
  have window2High : RAMWindow (caller + BitVec.ofNat 64 off + 2#64) 2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact window.offset (k := off + 2) (by omega)
  have evenPC : s.pc.toNat % 2 = 0 := by
    have fit := window.noWrap
    have offFits : off < 2 ^ 64 := by omega
    have sumFits : caller.toNat + off < 2 ^ 64 := by omega
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits,
      Nat.mod_eq_of_lt sumFits, Nat.add_mod, aligned, evenOffset]
  exact stepScalar_base m m' s agree board evenPC (pc ▸ window4)
    (fun _ => pc ▸ canReadSpan_of_ramWindow _ 4 window4)
    (fun _ => pc ▸ canReadSpan_of_ramWindow _ 2 window2)
    (fun _ => pc ▸ canReadSpan_of_ramWindow _ 2 window2High)
    word (pc ▸ read) (pc ▸ wide) inst decode retire

open Lantern.RISCV64.lantern_sha256_short in
/-- Retire the exact two words found in the loaded caller and enter short SHA
with its return address set to the first instruction after the call. -/
theorem stepShortCall (caller short : Addr) (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (window : RAMWindow caller 272) (aligned : caller.toNat % 2 = 0)
    (destAligned : short.toNat % 2 = 0)
    (loaded : CallerLoaded caller short s.mem)
    (pc : s.pc = caller + 0x88#64)
    (encodes : computedDisp (displacement caller short) = displacement caller short) :
    let disp := displacement caller short
    let ui : instruction := .Make_instruction_U (.UTYPE (upper disp, .Regidx 1#5, .AUIPC))
    let ji : instruction := .Make_instruction_J (.JALR (lower disp, .Regidx 1#5, .Regidx 1#5))
    let next := cpuPut (cpuAdvance s 4) 1#5 (s.pc + (upper disp ++ 0#12).signExtend 64)
    let after := cpuPut { s with pc := short } 1#5 (caller + 0x90#64)
    ∃ m1 m2, stepScalar.run m = .ok (some ui) m1 ∧
      stepScalar.run m1 = .ok (some ji) m2 ∧ ScalarBoard m2 ∧
      StateAgrees ramWindowPred m1 next ∧ StateAgrees ramWindowPred m2 after := by
  intro disp ui ji next after
  let imm := (upper disp ++ 0#12).signExtend 64
  have stepU := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    1#5 (upper disp)
  obtain ⟨m1, retireU, board1, agree1⟩ :=
    retire_gpr m s agree board 4 ui 1#5 (s.pc + imm) stepU
  have fetched := callerFetchCallWords caller short s loaded
  have width := callerFetchCallFullWidth caller short s loaded
  have ranU := stepLinkedWord caller 0x88 s m m1 board agree window aligned
    (by decide) (by decide) pc (auipc disp) ui fetched.1 width.1
    (decode_AUIPC m board (upper disp)) retireU
  have pc1 : next.pc = caller + 0x8c#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have nextMem : next.mem = s.mem := by simp [next]
  have nextRa : next.reg 1#5 = s.pc + imm := by simp [next, cpuPut_reg, imm]
  have target : next.reg 1#5 + (lower disp).signExtend 64 = short := by
    rw [nextRa, pc, BitVec.add_assoc]
    change caller + 0x88#64 + computedDisp (displacement caller short) = short
    rw [encodes]
    unfold displacement
    bv_omega
  have dest : (next.reg 1#5 + (lower disp).signExtend 64).toNat % 2 = 0 := by
    rwa [target]
  obtain ⟨m2, retireJ, board2, agree2⟩ :=
    retire_jalr m1 next agree1 board1 (lower disp) 1#5 1#5 dest
  have jfetched := callerFetchCallWords caller short next (nextMem ▸ loaded)
  have jwidth := callerFetchCallFullWidth caller short next (nextMem ▸ loaded)
  have ranJ := stepLinkedWord caller 0x8c next m1 m2 board1 agree1 window aligned
    (by decide) (by decide) pc1 (jalr disp) ji jfetched.2 jwidth.2
    (decode_JALR m1 board1 (lower disp)) retireJ
  have sameState :
      cpuPut { next with pc := next.reg 1#5 + (lower disp).signExtend 64 }
        1#5 (cpuAdvance next 4).pc = after := by
    have link : (cpuAdvance next 4).pc = caller + 0x90#64 := by
      rw [cpuAdvance_pc, pc1, BitVec.add_assoc]
      rfl
    rw [target, link]
    simp [after, next, cpuPut, cpuAdvance, writeRegCpu]
    funext r
    by_cases h : r = 1#5 <;> simp [h]
  exact ⟨m1, m2, ranU, ranJ, board2, agree1, sameState ▸ agree2⟩

end Lantern.Proofs.RISCV64.lantern_merkle_add
