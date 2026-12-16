import LanternProofs.RISCV64.EarlierConsolidation.Pre

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.EarlierConsolidation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.EarlierConsolidation

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l u s) :
    Lantern.Reference.ActivationCall.Inputs .balance m s.mem a :=
  Lantern.Reference.ActivationCall.inputs ent.toEntry fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm

theorem slotAbove (v : Valid e m a) (pre : Pre e a l u s)
    (j : Nat) (hj : j + 8 ≤ 48) (p : Addr) (hp : Within (cell e j).toNat 8 p) :
    ¬stack (child e l u s) p := by
  intro bad
  have lt := (substack v pre.stack l u p bad).2
  rw [frameNat v] at lt
  rw [cellNat v j hj] at hp
  unfold Within at hp
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)

    (pre : Pre e a l u s) :
    Lantern.Reference.BalanceChurn.Entry .balance s.mem (args e a) ∧ Lantern.Proofs.RISCV64.BalanceChurn.Valid .balance (child e l u s) s.mem (args e a) ∧
      Lantern.Proofs.RISCV64.BalanceChurn.Layout .balance (child e l u s) (args e a) l.chain := by
  have inp := inputEq v ent pre
  have sub := substack v pre.stack l u
  have noImg (p : Addr) (st : stack e p) : ¬image (child e l u s) p := by
    intro im
    change Within l.target.toNat 74 p at im
    apply (h.perm p _).2.1 st
    unfold Within at im ⊢
    omega
  have sb : bias + 16 + 8 ≤ 48 := by decide
  refine ⟨inp.enter ent.toEntry (slot h v ent),?_,?_⟩
  · refine {
      board := pre.board
      view := pre.view
      placed := ⟨h.win,h.aligned,?_⟩
      imageRead := fun p hp => (h.perm p hp).1
      memory := fun _ => rfl
      pc := by simp [child,pre.pc]
      argCount := by simp [Lantern.Reference.BalanceChurn.argsList]
      argRegs := ?_
      argFit := ?_
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := fun p hp => ⟨noImg p (sub _ hp).1,
        fun rd => (v.stackApart p (sub p hp).1).2.1 (.inl ((inp.readable_iff (tmp e) _).mp rd)),
        fun wh => slotAbove v pre (bias + 16) sb p wh hp⟩
      dataApart := fun p hp => noImg p (cellIn v (bias + 16) sb p hp)
      stackPerm := fun p hp => v.stackPerm p (sub p hp).1
      readPerm := fun p hp => v.readPerm p (.inl ((inp.readable_iff (tmp e) _).mp hp))
      writePerm := fun p hp => v.stackPerm p (cellIn v (bias + 16) sb p hp) }
    · intro i hi
      have lt : i < 76 := Nat.lt_of_lt_of_le hi (by decide : 74 ≤ 76)
      exact (pre.outside _ (h.perm _ (byteIn h.win lt)).2.1).trans (h.target i hi)
    · intro i hi
      change i < 4 at hi
      match i with
      | 0 => exact pre.state
      | 1 => exact pre.config
      | 2 => exact pre.scratch
      | 3 => exact pre.dest
      | r+4 => omega
    · intro z hz
      change z ∈ [a.state,a.config,a.scratch,tmp e] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
      · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
      · exact v.argFit _ (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
      · exact BitVec.isLt _
    · change (s.reg 2#5).toNat % 16 = 0
      rw [pre.stack,frameNat v]
      have := v.stackRAM.1
      have al : (sp e).toNat % 16 = 0 := v.spAligned
      change 0x80000000 + 224 ≤ (sp e).toNat at this
      omega
    · change 0x80000000 + 176 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
      rw [pre.stack,frameNat v]
      have lo : 0x80000000 + 224 ≤ (sp e).toNat := v.stackRAM.1
      have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
      omega
    · change (s.reg 1#5).toNat % 2 = 0
      rw [pre.ra]
      have al := (placed h v).2.1
      simp only [body] <;> bv_omega

  · have g := h.inner
    refine ⟨g.preset,rfl,rfl,rfl,rfl,rfl,rfl,h.ram,rfl,g.reachable,g.name,g.win,g.aligned,?_,?_,
      g.epoch,g.slot,g.name1,g.name3,g.win1,g.al1,?_,?_,g.win3,g.al3,?_,?_,?_,h.state,h.scratch,h.sr,h.sw⟩
    · intro i hi
      have lt : i < l.chain.size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
      exact (pre.outside _ (h.separated _ (.inl (byteIn g.win lt))).1).trans (g.active i hi)
    · intro p hp
      obtain ⟨rd,_,im,wr⟩ := g.perm p hp
      exact ⟨rd,fun x => (h.separated p (.inl hp)).1 (sub _ x).1,im,wr⟩
    · intro p hp
      obtain ⟨rd,_,im,wr,other⟩ := g.perm1 p hp
      exact ⟨rd,fun x => (h.separated p (.inr (.inl hp))).1 (sub _ x).1,im,wr,other⟩
    · intro i hi
      have lt : i < 24 := Nat.lt_of_lt_of_le hi (by decide)
      exact (pre.outside _ (h.separated _ (.inr (.inl (byteIn g.win1 lt)))).1).trans (g.code1 i hi)
    · intro p hp
      obtain ⟨rd,_,im,sep,wr,other⟩ := g.perm3 p hp
      exact ⟨rd,fun x => (h.separated p (.inr (.inr hp))).1 (sub _ x).1,im,sep,wr,other⟩
    · intro i hi
      have lt : i < 12 := Nat.lt_of_lt_of_le hi (by unfold Lantern.Proofs.RISCV64.BalanceChurn.slotCode; cases l.chain.preset <;> decide)
      exact (pre.outside _ (h.separated _ (.inr (.inr (byteIn g.win3 lt)))).1).trans (g.code3 i hi)
    · intro p arg st
      rcases arg with (state|scratch|out)|cfg
      · exact h.separate p (.inl (.inl state)) (sub p st).1
      · exact h.separate p (.inl (.inr (.inl scratch))) (sub p st).1
      · exact slotAbove v pre (bias + 16) sb p out st
      · exact h.separate p (.inr cfg) (sub p st).1

end Lantern.Proofs.RISCV64.EarlierConsolidation
