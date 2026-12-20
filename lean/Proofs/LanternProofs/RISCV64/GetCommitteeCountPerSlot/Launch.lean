import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Basic
import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Invoke


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


open Lantern.RISCV64.lantern_get_seed
  (relocationLow relocationHigh callUpper callLower signedDisplacement callWordsDecode)
open StateCopySize (advanceAt)

private theorem wideCall {pr : Preset} {c : Calls} {w : BitVec 32} (eq : word pr c i = w)
    (tag : w.extractLsb' 0 2 = 3#2) : isRVC (half pr c i) = false := by
  have ext : (word pr c i).extractLsb' 0 2 = (half pr c i).extractLsb' 0 2 := by
    let b := linkedByte pr c
    change (((b (i+3) ++ b (i+2)) ++ b (i+1)) ++ b i : BitVec 32).extractLsb' 0 2 =
      (b (i+1) ++ b i : BitVec 16).extractLsb' 0 2
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  change Bool.not ((half pr c i).extractLsb' 0 2 == 3#2) = false
  rw [← ext,eq]
  rw [tag];rfl

def branchEvent (e : Setup) (i : Nat) (dest : Addr) : Event :=
  ⟨start e + addr (i+4),addr (frame e),[],some dest⟩

theorem launch (ha : Admitted e m a) (h : Ready e i u s)
    (hi : i+8 < length e.pr) (al : i%2 = 0)
    (sp : s.reg 2 = addr (frame e)) (before : Before (stack e.env) m s.mem)
    (d dest : Addr) (op1 : word e.pr (deltas e.layout e.pr) i = callUpper d)
    (op2 : word e.pr (deltas e.layout e.pr) (i+4) = callLower d)
    (go : start e + addr i + signedDisplacement d = dest)
    (masked : (start e + addr i + signedDisplacement d) &&& 0xfffffffffffffffe#64 = dest)
    (even : dest.getLsbD 0 = false) :
    ∃ v t, Calling e v t ∧ t.pc = dest ∧ t.reg 1 = start e + addr (i+8) ∧ t.mem = s.mem ∧
      (∀ k, k ≠ 1 → t.reg k = s.reg k) ∧
      Segment e u s v t [quiet e i,branchEvent e i dest] := by
  have tag1 : (callUpper d).extractLsb' 0 2 = 3#2 := by
    unfold callUpper;rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)];rfl
  have tag2 : (callLower d).extractLsb' 0 2 = 3#2 := by
    unfold callLower;rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)];rfl
  let high := relocationHigh d
  let low := relocationLow d
  let ins1 := instruction.Make_instruction_U (.UTYPE (high,.Regidx 1,.AUIPC))
  let ins2 := instruction.Make_instruction_J (.JALR (low,.Regidx 1,.Regidx 1))
  have dec1 : Dec32 e.pr (deltas e.layout e.pr) u i ins1 := by
    unfold Dec32;rw [op1];exact (callWordsDecode _ _ h.board).1
  obtain ⟨u1,s1,h1,w1,x1⟩ := write32 ha h al (by omega) ins1 (wideCall op1 tag1) dec1
    (lantern_zero_deltas.retireAuipc u s h.agree h.board high) rfl 1 (by decide)
    (s.pc + (high ++ 0#12).signExtend 64) rfl (y := quiet e i)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  have dec2 : Dec32 e.pr (deltas e.layout e.pr) u1 (i+4) ins2 := by
    unfold Dec32;rw [op2];exact (callWordsDecode _ _ h1.board).2
  have target : s1.reg 1 + low.signExtend 64 = dest := by
    rw [x1.value,h.pc,BitVec.add_assoc];exact go
  have even' : (s1.reg 1 + low.signExtend 64).toNat % 2 = 0 := by
    rw [target]
    have flag : dest[0] = false := even
    rw [BitVec.getElem_eq_testBit_toNat,Nat.testBit_zero] at flag
    simp at flag
    omega
  have clear : (s1.reg 1 + low.signExtend 64) &&& (~~~1#64) = dest := by
    rw [x1.value,h.pc,BitVec.add_assoc];exact masked
  let t := cpuPut {s1 with pc := dest} 1 (cpuAdvance s1 4).pc
  have cpu : cpuStep s1 ins2 = t := by
    change cpuPut {s1 with pc := (s1.reg 1 + low.signExtend 64) &&& (~~~1#64)} 1 _ = _
    rw [clear]
  have rt : Retired u1 s1 4 ins2 := by
    obtain ⟨v,w,b,ag,sys⟩ := lantern_zero_deltas.retireCall u1 s1 h1.agree h1.board low even'
    refine ⟨v,w,b,?_,sys⟩
    rw [cpu]
    change StateAgrees ramWindowPred v
      {cpuPut (cpuAdvance s1 4) 1 (s1.pc+4#64) with pc := Sail.BitVec.update (s1.reg 1 + low.signExtend 64) 0 0#1} at ag
    rw [lantern_zero_deltas.sail_update_even _ even',target] at ag
    exact ag
  have keep (k : Reg) (ne : k ≠ 1) : t.reg k = s.reg k := by
    have eq := x1.other _ ne
    by_cases z : k = 0
    · subst k;rfl
    · unfold t;rw [cpuPut_reg,ite_eq_right z,ite_eq_right ne];exact eq
  have mem : t.mem = s.mem := x1.mem
  have link : t.reg 1 = start e + addr (i+8) := by
    unfold t;rw [cpuPut_reg];exact advanceAt h1.pc 4
  have ret : (t.reg 1).toNat % 2 = 0 := by
    rw [link,pcNat h.code (Nat.lt_of_lt_of_le hi (extendsBody _))]
    have := h.code.aligned
    omega
  obtain ⟨v,l,w⟩ := execute32 ha h1 (by omega) (by omega) ins2 (wideCall op2 tag2) dec2 rt rfl cpu
    (by rw [mem];exact h.code) (branchEvent e i dest)
    (Event.mk.injEq .. |>.mpr ⟨h1.pc,(x1.other 2 (by decide)).trans sp,rfl,congrArg some clear⟩)
  exact ⟨v,t,⟨l.board,l.agree,(keep _ (by decide)).trans sp,ret,
    restoreLoaded ha (by rw [mem];exact before)⟩,rfl,link,mem,keep,w1.join w⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
