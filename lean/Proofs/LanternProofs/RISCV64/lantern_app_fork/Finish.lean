import LanternProofs.RISCV64.lantern_app_fork.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_fork

open LeanRV64D Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open lantern_app_store_slot (aluCpu retireAddi retireReturn retireSrl retire_store_8 shift returnInst)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def finishTrace (e : Env) (a : Args) : List Event :=
  [quietEvent e 9, ⟨pcAt e 10, get e.cpu 2, [⟨true, addr a.out, 8⟩], none⟩,
    quietEvent e 11, quietEvent e 12]

def trace (e : Env) (m : Memory) (a : Args) : List Event :=
  [readEvent e 0 a.slot, quietEvent e 1, quietEvent e 2] ++
    loopTrace e m a 7 ++ finishTrace e a

theorem trace_bound (e : Env) (m : Memory) (a : Args) : (trace e m a).length ≤ stepBound m a := by
  have h := loopTrace_bound e m a 7
  simp only [trace, finishTrace, stepBound, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem abiKept (r : Nat) (hr : r ∈ lp64dPreservedRegs) : kept (BitVec.ofNat 5 r) := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem finish (e : Env) (m : Memory) (a : Args) (hent : Entry m a) (ha : admitted e m a)
    (mach : SailMachine) (s : CPU) (pos : At e a.preset mach s 9) (mem : s.mem = m)
    (k : Nat) (hk : k ≤ 7) (index : get s 6 = addr (16 * k)) :
    ∃ f, SailWalk e.canRead mach s f.sail f.cpu (finishTrace e a) ∧
      Returned e f ∧ SystemRegistersAgree e.sail f.sail ∧
      f.cpu.reg 10 = 0 ∧ f.cpu.mem = store64Mem m (addr a.out) (addr k) := by
  have h9 : atIns a.preset 9 = shift 6 6 4 .SRLI := by cases a.preset <;> rfl
  have r9 : Retired e.canRead mach s (atIns a.preset 9) := by
    rw [h9]; exact retireSrl _ _ pos.core.agrees pos.core.board 6 6 4
  have shr : get s 6 >>> 4 = addr k := by
    rw [index]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [addr, BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : 16*k < 2^64)]
    omega
  let s10 := aluCpu s 6 (addr k)
  obtain ⟨m10, p10, w9⟩ := liftALU (i := ⟨9, by decide⟩) pos r9 (by rw [h9]; rfl)
    (by rw [h9]; rfl) 6 (addr k) (by decide) (by rw [h9]; change aluCpu s 6 (get s 6 >>> 4) = aluCpu s 6 (addr k); rw [shr])
  have hx12 : get s10 12 = addr a.out :=
    (p10.core.keptReg 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  have hx6 : get s10 6 = addr k := getAluSame _ _ _ (by decide)
  have dst : s10.reg 12 + (0#12).signExtend 64 = addr a.out := by
    change get s10 12 + 0#64 = addr a.out; rw [BitVec.add_zero, hx12]
  have hal : (addr a.out).toNat % 8 = 0 := by
    simpa only [Nat.add_zero] using alignedWord a.out 0 (by simpa using hent.outFits) hent.outAligned (by decide)
  have h10 : atIns a.preset 10 = store := by cases a.preset <;> rfl
  obtain ⟨m11, hret10, b11, h11, sys11⟩ := retire_store_8 m10 s10 p10.core.agrees p10.core.board 4 6 12 0
    (dst.symm ▸ ha.2.2.2.2) (dst.symm ▸ hal)
  let s11 : CPU := { s10 with pc := pcAt e 11, mem := store64Mem m (addr a.out) (addr k) }
  have smem : s10.mem = m := by simpa only [s10, aluCpu, cpuPut_mem, cpuAdvance_mem] using mem
  have hpc11 : (cpuAdvance s10 4).pc = pcAt e 11 := increment p10.pc
  have sem10 : cpuStep s10 (atIns a.preset 10) = s11 := by
    rw [h10]
    change ({s10 with pc := (cpuAdvance s10 4).pc, mem := store64Mem s10.mem (s10.reg 12 + (0#12).signExtend 64) (get s10 6)} : CPU) = s11
    rw [hpc11, smem, dst, hx6]
  have agree11 : StateAgrees e.canRead m11 s11 := by
    change StateAgrees e.canRead m11 ({s10 with pc := (cpuAdvance s10 4).pc, mem := store64Mem s10.mem (s10.reg 12 + (0#12).signExtend 64) (get s10 6)} : CPU) at h11
    rw [hpc11, smem, dst, hx6] at h11
    exact h11
  have hm := ha.1
  have hplaced : Placed a.preset e.canRead e.base s11.mem := by
    refine ⟨p10.core.placed.window, p10.core.placed.aligned, ?_, p10.core.placed.mapped⟩
    intro j hj
    have hp : image e (e.base + addr j) := by
      unfold image Within; rw [hm.size, pcNat p10.core.placed hj]; omega
    have hout : ¬Within a.out 8 (e.base + addr j) := fun h => ha.2.1.dataApart _ h hp
    change store64Mem m (addr a.out) (addr k) (e.base + addr j) = _
    rw [store64Mem_outside _ _ _ hent.outFits _ hout, ← smem]
    exact p10.core.placed.loaded j hj
  have p11 : At e a.preset m11 s11 11 :=
    ⟨⟨b11, agree11, p10.core.sys.trans sys11, hplaced, p10.core.keptReg⟩, rfl⟩
  have w10 : Fragment e m10 s10 m11 s11 [⟨pcAt e 10, get e.cpu 2,
      [⟨true, addr a.out, 8⟩], none⟩] := by
    apply fragmentStep (i := ⟨10, by decide⟩) p10 (by rwa [h10])
      (by rw [h10]; rfl) sem10.symm agree11
    refine Event.mk.injEq .. |>.mpr ⟨p10.pc, p10.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [h10]
    change [DataAccess.mk true (s10.reg 12 + (0#12).signExtend 64) 8] = _
    rw [dst]
  have haddi : atIns a.preset 11 = addi 10 0 0 := by cases a.preset <;> rfl
  have r11 : Retired e.canRead m11 s11 (atIns a.preset 11) := by
    rw [haddi]; exact retireAddi _ _ p11.core.agrees p11.core.board 10 0 0
  let s12 := aluCpu s11 10 0
  obtain ⟨m12, p12, w11⟩ := liftALU (i := ⟨11, by decide⟩) p11 r11
    (by rw [haddi]; rfl) (by rw [haddi]; rfl) 10 0 (by decide) (by rw [haddi]; rfl)
  have ra : s12.reg 1 = e.cpu.reg 1 := p12.core.keptReg 1 (by decide)
  have raEven : (s12.reg 1).toNat % 2 = 0 := ra ▸ ha.2.1.raEven
  have ret : atIns a.preset 12 = returnInst := by cases a.preset <;> rfl
  obtain ⟨n, hret12, _, agrees, sys12⟩ :=
    retireReturn m12 s12 p12.core.agrees p12.core.board raEven
  let t := {s12 with pc := e.cpu.reg 1}
  have sem12 : cpuStep s12 (atIns a.preset 12) = t := by
    rw [ret]
    change ({s12 with pc := s12.reg 1 &&& ~~~(1#64)} : CPU) = t
    rw [lantern_db_size.evenMask _ raEven, ra]
  have agree12 : StateAgrees e.canRead n t := by
    rw [← sem12, ret]; exact agrees
  have last : SailWalk e.canRead m12 s12 n t [quietEvent e 12] := by
    have ev : (Event.mk s12.pc (s12.reg 2) (accesses s12 (atIns a.preset 12)) none) = quietEvent e 12 :=
      Event.mk.injEq .. |>.mpr ⟨p12.pc, p12.core.keptReg 2 (by decide), by rw [ret]; rfl, rfl⟩
    rw [← ev]
    exact GenericSailWalk.last (by rw [ret]; rfl)
      (stepAt (i := ⟨12, by decide⟩) p12.core p12.pc (by rwa [ret])) sem12.symm agree12
  refine ⟨⟨n, t⟩, w9 _ _ _ (w10 _ _ _ (w11 _ _ _ last)),
    ⟨rfl, fun r hr => p12.core.keptReg _ (abiKept r hr)⟩, p12.core.sys.trans sys12, ?_, ?_⟩
  · exact getAluSame s11 10 0 (by decide)
  · rfl

theorem execute (e : Env) (m : Memory) (a : Args) (hent : Entry m a) (ha : admitted e m a) :
    ∃ f, SailWalk e.canRead e.sail e.cpu f.sail f.cpu (trace e m a) ∧
      Returned e f ∧ SystemRegistersAgree e.sail f.sail ∧
      f.cpu.reg 10 = 0 ∧ f.cpu.mem = store64Mem m (addr a.out) (addr (select m a.schedule (slotEpoch m a) 7)) := by
  obtain ⟨n, s, ps, hs, q, k, prefixWalk⟩ := executePrefix e m a hent ha
  obtain ⟨n', s', ps', hs', k', loopWalk⟩ := executeLoop e m a hent ha 7 (by decide) n s ps hs q k
  obtain ⟨f, htail, hret, hsys, hstatus, hmem⟩ :=
    finish e m a hent ha n' s' ps' hs' (select m a.schedule (slotEpoch m a) 7) (select_le ..) k'
  refine ⟨f, ?_, hret, hsys, hstatus, hmem⟩
  simpa only [trace, List.append_assoc] using prefixWalk _ _ _ (loopWalk _ _ _ htail)

end Lantern.Proofs.RISCV64.lantern_app_fork
