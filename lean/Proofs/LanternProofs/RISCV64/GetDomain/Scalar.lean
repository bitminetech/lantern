import LanternProofs.RISCV64.GetDomain.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.GetDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open ComputeDomain (Walk effect observe span)
open StateCopySize (putOther putSelf advanceAt)
open ForkDataRoot (Put)

theorem writeReg (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 36)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (d : Reg) (ok : d ≠ 0) (x : Addr) (eq : effect s ins = cpuPut (cpuAdvance s 4) d x)
    (sp : if d = 2 then x = atSP e (i+4) else atSP e i = atSP e (i+4))
    {ds : List DataAccess} (obs : observe s ins = row e i ds) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [row e i ds] ∧ Put s t d x := by
  obtain ⟨v,l,w⟩ := execute h even lim ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code) _ obs
  refine ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 4,?_⟩,w,
    putSelf _ _ _ _ ok,fun _ hn => putOther _ _ _ _ _ hn, cpuPut_mem ..⟩
  split at sp
  · subst d; exact (putSelf _ _ _ _ (by decide : (2 : Reg) ≠ 0)).trans sp
  · exact (putOther _ _ _ _ _ (Ne.symm ‹d ≠ 2›)).trans (h.sp.trans sp)

theorem load8 (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 36)
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d rs imm))
    (p : Nat) (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 8] ∧
      Put s t d (addr (readLE s.mem p 8)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (readAt d rs imm) :=
    lantern_node_aggregate.retire_load_8 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg rs + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit];rfl

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]





theorem guardStep (h : Ready e 12 u s)
    (taken : (s.reg 5).toNat < (s.reg 6).toNat ↔ j = 20)
    (loc : j = 20 ∨ j = 16) :
    ∃ v t, Ready e j v t ∧ Segment e u s v t [quiet e 12] ∧
      (∀ d, t.reg d = s.reg d) ∧ t.mem = s.mem := by
  have target : s.pc + (8#13).signExtend 64 = start e + addr 20 := by
    rw [h.pc,BitVec.add_assoc];rfl
  have rt : Retired u s (br 5 6 8 .BLTU) :=
    lantern_store_size.retireBltu _ s h.agree h.board 5 6 8 (by
      apply access0_of_mod2
      change (s.pc + (8#13).signExtend 64).toNat % 2 = 0
      rw [target,pcNat h.code (by decide)]
      have := h.code.aligned
      omega)
  have eq : cpuStep s (br 5 6 8 .BLTU) = {s with pc := start e + addr j} := by
    change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (8#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,taken,target]
    split
    · subst j; rfl
    · have : j = 16 := by omega
      subst j
      exact congrArg (fun p => {s with pc := p}) (advanceAt h.pc 4)

  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode12 _ h.board) rt rfl eq
    h.code (quiet e 12) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl,h.sp⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.GetDomain
