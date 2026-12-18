import LanternProofs.RISCV64.GetDomain.Prepare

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
attribute [local irreducible] selected
theorem Transfer.sp (h : Transfer e m a v t) : t.reg 2 = e.cpu.reg 2 :=
  h.held 2 (by decide) (by decide) (by decide) (by decide)
theorem Transfer.ra (h : Transfer e m a v t) : t.reg 1 = e.cpu.reg 1 :=
  h.held 1 (by decide) (by decide) (by decide) (by decide)
theorem Transfer.preserved (h : Transfer e m a v t) (j : Nat) (hj : j ∈ lp64dPreservedRegs) :
    t.reg (BitVec.ofNat 5 j) = e.cpu.reg (BitVec.ofNat 5 j) := by
  by_cases eq : j = 2
  · subst j; exact h.sp
  obtain ⟨_,_,k5,k6,k7,k10,k11,k12,_⟩ := ComputeDomain.avoid j hj eq
  exact h.held _ ⟨k5,k6,k7⟩ k10 k11 k12

theorem Transfer.stackEq (h : Transfer e m a v t) (q : Reference.Address) :
    stack (sub e v t) q ↔ stack e q := by simp only [stack,sub,h.sp]

private theorem regArgs (x : Nat) (ha : admitted e m a) (h : Transfer e m a v t)
    (hv : t.reg 11 = addr x) :
    ∀ i (hi : i < [a.kind,x,a.state+16,a.work,a.out].length),
      t.reg (BitVec.ofNat 5 (10 + i)) = addr [a.kind,x,a.state+16,a.work,a.out][i] := by
  intro i hi
  match i with
  | 0 => exact h.kind
  | 1 => exact hv
  | 2 => exact h.genesis
  | 3 => exact (h.held 13 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argRegs 3 (by simp [argsList]))
  | 4 => exact (h.held 14 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argRegs 4 (by simp [argsList]))
  | _+5 => change _ < 5 at hi;omega

theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (h : Transfer e m a v t) :
    ComputeDomain.admitted (sub e v t) m (child m a) := by
  have fx : ComputeDomain.fixed (sub e v t) :=
    ⟨rfl,Nat.le_trans (by decide : 324 ≤ 372) ha.1.space,ha.1.aligned,ha.1.disp,ha.1.base,
      ha.1.names,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,ha.1.exec⟩
  refine ⟨fx,h.live.board,h.live.agree,ha.2.placed,?_,?_,h.pc,show 5 ≤ 8 by decide,?_,?_,
    ?_,ha.2.stackBound,?_,?_,?_,ha.2.dataApart,?_,?_,ha.2.writePerm⟩
  · obtain ⟨a,b,c,_⟩ := ha.1.code.mp ha.2.imageRead
    simp only [sub,h.mem]
    exact ⟨a,b,c⟩
  · intro p
    change t.mem p = _
    rw [h.mem,ha.2.memory]
  · simp only [ComputeDomain.argsList,child,sub]
    exact regArgs (selected m a) ha h h.version
  · intro p hp
    have hb := bounds m a
    have hs := he.stateFit
    have hm := he.minSize
    have hk := he.kindFit
    have hw := he.workFit
    have hg := he.header
    have ho := he.outFit
    unfold Fits at *
    simp [ComputeDomain.argsList,child] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · exact h.sp.symm ▸ ha.2.spAligned
  · change 0x80000000 + 560 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat ≤ 0x100000000
    rw [h.sp];exact ha.2.stackRAM
  · change (t.reg 1).toNat % 2 = 0
    rw [h.ra];exact ha.2.raEven
  · intro q hq
    have z := ha.2.stackApart q ((h.stackEq q).mp hq)
    exact ⟨z.1,fun r => z.2.1 (he.readChild r),z.2.2⟩
  · exact fun q hq => ha.2.stackPerm _ ((h.stackEq q).mp hq)
  · exact fun q hr => ha.2.readPerm q (he.readChild hr)

theorem Transfer.samePublic {e' : Env} {n : Reference.Memory} {t' : CPU} {v' : SailMachine}
    (h : Transfer e m a v t) (h' : Transfer e' n a v' t') (pub : SamePublic e e')
    (sel : selected m a = selected n a) :
    SamePublic (sub e v t) (sub e' v' t') := by
  obtain ⟨base,text,_,bound,_,ra,sp,regs⟩ := pub
  refine ⟨base,text,rfl,bound,h.pc.trans (by change _ = t'.pc;rw [h'.pc,ComputeDomain.start,base];rfl),
    h.ra.trans (ra.trans h'.ra.symm),h.sp.trans (sp.trans h'.sp.symm),?_⟩
  intro j hj
  change t.reg _ = t'.reg _
  have reg := regs j hj
  simp only [lp64dArgRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.kind.trans h'.kind.symm
  · exact h.version.trans ((congrArg addr sel).trans h'.version.symm)
  · exact h.genesis.trans h'.genesis.symm
  · exact (h.held 13 (by decide) (by decide) (by decide) (by decide)).trans (reg.trans
      (h'.held 13 (by decide) (by decide) (by decide) (by decide)).symm)
  · exact (h.held 14 (by decide) (by decide) (by decide) (by decide)).trans (reg.trans
      (h'.held 14 (by decide) (by decide) (by decide) (by decide)).symm)
  · exact (h.held 15 (by decide) (by decide) (by decide) (by decide)).trans (reg.trans
      (h'.held 15 (by decide) (by decide) (by decide) (by decide)).symm)
  · exact (h.held 16 (by decide) (by decide) (by decide) (by decide)).trans (reg.trans
      (h'.held 16 (by decide) (by decide) (by decide) (by decide)).symm)
  · exact (h.held 17 (by decide) (by decide) (by decide) (by decide)).trans (reg.trans
      (h'.held 17 (by decide) (by decide) (by decide) (by decide)).symm)

end Lantern.Proofs.RISCV64.GetDomain
