import LanternProofs.RISCV64.DbDiffer.Publish

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

def fastLog (e : Env) (a : Args) :=
  quiet e 24 :: readLog e 28 (a.state+a.start) :: quiet e 32 :: readLog e 36 (a.base+a.start) ::
  quiet e 40 :: quiet e 44 :: resultLog e a

theorem fast (he : Entry m a) (ha : admitted e m a) (hf : a.start+8 ≤ a.common)
    (h : Ready e 24 u s) (ix : s.reg 7 = addr a.start) (basePtr : s.reg 10 = addr a.base) :
    Runs e m a u s (ref m a) (fastLog e a) := by
  have := he.shorter
  have base : s.reg 10 = addr a.base := by
    exact basePtr
  have state : s.reg 11 = addr a.state := (h.saved 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  refine putStep ha h _ (by decide) (by decide) (by decide) (decode24 u h.board)
    rfl 29 (by decide) (addr (a.state+a.start)) [] ?_ _ ?_
  · have hv : s.reg 11 + s.reg 7 = addr (a.state+a.start) := by rw [show s.reg 11 = _ from state,show s.reg 7 = _ from ix,← BitVec.ofNat_add]
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h.agree h.board 4 (alu 29 11 7 .ADD) 29 _
      (exec_RTYPE _ s (h.agree.regs.next _) 7 11 29 .ADD)
    rw [← hv]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 _ val1 keep1
  have fits28 : Fits (a.state+a.start) 8 := by have hf := he.stateFit;unfold Fits at hf ⊢;omega
  have ram28 : RAMWindow (addr (a.state+a.start)) 8 := by
    unfold addr;rw [BitVec.ofNat_add]
    exact ha.2.2.2.1.offset (by omega)
  have al28 : (a.state+a.start) % 8 = 0 := by
    have := he.stateAligned
    unfold Args.start
    omega
  refine putStep ha h1 _ (by decide) (by decide) (by decide) (decode28 u1 h1.board)
    rfl 29 (by decide) (addr (u64At m (a.state+a.start))) [⟨false,addr (a.state+a.start),8⟩] ?_ _ ?_
  · exact loadField ha h1.agree h1.board 29 (a.state+a.start) 8 (val1) (h1.mem.trans (funext ha.2.1.memory)) fits28 al28 ram28 (fun q hq => .inl (.inr (by unfold Within at hq ⊢;omega))) 29 0 (by decide) (by decide)
  intro u2 s2 h2 _ val2 keep2
  refine putStep ha h2 _ (by decide) (by decide) (by decide) (decode32 u2 h2.board)
    rfl 30 (by decide) (addr (a.base+a.start)) [] ?_ _ ?_
  · have hv : s2.reg 10 + s2.reg 7 = addr (a.base+a.start) := by rw [show s2.reg 10 = _ from ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base)),show s2.reg 7 = _ from ((keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans ix)),← BitVec.ofNat_add]
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h2.agree h2.board 4 (alu 30 10 7 .ADD) 30 _
      (exec_RTYPE _ s2 (h2.agree.regs.next _) 7 10 30 .ADD)
    rw [← hv]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u3 s3 h3 _ val3 keep3
  have fits36 : Fits (a.base+a.start) 8 := by have hf := he.baseFit;unfold Fits at hf ⊢;omega
  have ram36 : RAMWindow (addr (a.base+a.start)) 8 := by
    unfold addr;rw [BitVec.ofNat_add]
    exact ha.2.2.1.offset (by omega)
  have al36 : (a.base+a.start) % 8 = 0 := by
    have := he.baseAligned
    unfold Args.start
    omega
  refine putStep ha h3 _ (by decide) (by decide) (by decide) (decode36 u3 h3.board)
    rfl 30 (by decide) (addr (u64At m (a.base+a.start))) [⟨false,addr (a.base+a.start),8⟩] ?_ _ ?_
  · exact loadField ha h3.agree h3.board 30 (a.base+a.start) 8 (val3) (h3.mem.trans (funext ha.2.1.memory)) fits36 al36 ram36 (fun q hq => .inl (.inl (by unfold Within at hq ⊢;omega))) 30 0 (by decide) (by decide)
  intro u4 s4 h4 _ val4 keep4
  refine putStep ha h4 _ (by decide) (by decide) (by decide) (decode40 u4 h4.board)
    rfl 29 (by decide) (addr (u64At m (a.state+a.start)) ^^^ addr (u64At m (a.base+a.start))) [] ?_ _ ?_
  · have hv : s4.reg 29 ^^^ s4.reg 30 = addr (u64At m (a.state+a.start)) ^^^ addr (u64At m (a.base+a.start)) := by rw [show s4.reg 29 = _ from ((keep4 29 (by decide)).trans ((keep3 29 (by decide)).trans val2)),show s4.reg 30 = _ from val4]
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h4.agree h4.board 4 (alu 29 29 30 .XOR) 29 _
      (exec_RTYPE _ s4 (h4.agree.regs.next _) 30 29 29 .XOR)
    rw [← hv]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u5 s5 h5 _ val5 keep5
  refine branch ha h5 _ (by decide) (by decide) (by decide) (decode44 u5 h5.board)
    rfl rfl 92 ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := NodeStreamList.retireBeq u5 s5 h5.agree h5.board 0 0 48
      (by decide) (h5.even ha (by decide) (by decide))
    have eq : cpuStep s5 (br 0 0 48 .BEQ) = {s5 with pc := pcAt e 92} := by
      change (if decide (s5.reg 0 = s5.reg 0) then {s5 with pc := s5.pc + (48#13).signExtend 64}
        else cpuAdvance s5 4) = _
      rw [ite_eq_left (by simp),h5.pc,pcAt,BitVec.add_assoc];rfl
    change StateAgrees e.canRead w (cpuStep s5 (br 0 0 48 .BEQ)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq⟩
  intro w hw
  exact publishFlag he ha hw _ val5 (full he hf)

end Lantern.Proofs.RISCV64.DbDiffer
