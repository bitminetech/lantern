import LanternProofs.X86_64.ActivationChurn.Enter

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Proofs.X86_64.BalanceChurn (readSize_eq_of_agree)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


structure Resume (k : Kind) (e : Contract.Env) (m : Memory) (a : Args) (t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = e.base + 23#64
  df : t.flags.df = false
  sp : t.regs.get .rsp = rsp e - 40#64
  saved : Saved e t
  outside : Outside e t.mem
  cfg : t.mem.readSize .q (rsp e - 40#64) = addr a.config
  out : t.mem.readSize .q (rsp e - 32#64) = addr a.out
  caller : t.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  status : (t.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : (t.regs.get .rax).toNat = Status.OK →
    HoldsU64 t.mem.read (tmp e) (Lantern.Reference.BalanceChurn.rounded k m a)

theorem restore (h : Layout k e a l) (v : Valid k e m a) (pre : Pre k e viewer a l s)
    (unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child k e l s) p → t.mem.read p = s.mem.read p)
    (b : Nat) (hb : b = 0 ∨ b = 32 ∨ b = 40) :
    t.mem.readSize .q (rsp e - BitVec.ofNat 64 b) =
    s.mem.readSize .q (rsp e - BitVec.ofNat 64 b) := by
  apply readSize_eq_of_agree
  intro i hi
  have r := room h v
  have hp := slotByte h v b (by omega) i hi
  rw [slotNat h v b (by omega)] at hp
  unfold Within at hp
  apply unch
  · unfold Within tmp
    rw [slotNat h v _ (by decide)]
    omega
  · intro bad
    have := (childStack h v pre.sp _ bad).2
    omega

theorem liftBound (pre : Pre k e viewer a l s) {xs : List (Cpu × Instr)}
    (hb : Lantern.Proofs.X86_64.BalanceChurn.bounded (child k e l s) xs) : bounded e xs := by
  intro y hy
  have d : (s.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat ≤ 168 := hb y hy
  rw [pre.sp] at d
  have eq : rsp e + 8 - y.1.regs.get .rsp =
      (rsp e - 48#64 + 8 - y.1.regs.get .rsp) + 48#64 := by bv_omega
  rw [eq,BitVec.toNat_add]
  have : (48#64 : Val).toNat = 48 := rfl
  omega

theorem innerSlot (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    Lantern.Reference.ActivationCall.Slot a (slot e 72) := by
  have ft := slotFits h v 72 (by decide)
  have al : slot e 72 % 8 = 0 := by
    have sp := room h v
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [slotNat h v 72 (by decide)]
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toBalance ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toBalance) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.toBalance.preset <;> decide
    omega
  refine ⟨⟨al,ft,?_,?_⟩,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (slotIn h v 72 (by decide) p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (slotIn h v 72 (by decide) p t))
  · exact apart_of_not_both_within ft ent.cfg (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (slotIn h v 72 (by decide) p t))


def activeArgs (e : Contract.Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a.toBalance (slot e 72)

theorem activeEntry (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    Lantern.Reference.GetTotalActiveBalance.entry m (activeArgs e a) :=
  (Lantern.Reference.BalanceCall.inputs (m₂ := m) ent.balance (fun _ _ => rfl)).enter ent.balance (innerSlot h v ent).toSlot

theorem shifted (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (same : ∀ p, Lantern.Reference.BalanceChurn.readable k m a p → m p = n p) :
    Lantern.Reference.BalanceCall.Inputs m n (activeArgs e a) := by
  apply Lantern.Reference.BalanceCall.inputs (activeEntry h v ent)
  intro p hp
  exact same p (.inl hp)

theorem subArgs (pre : Pre k e viewer a l s) :
    Lantern.Proofs.X86_64.BalanceChurn.args (child k e l s) (args e a) = activeArgs e a := by
  have loc : Lantern.Proofs.X86_64.BalanceChurn.tmp (child k e l s) = slot e 72 := by
    change (s.regs.get .rsp - 24#64).toNat = (rsp e - 72#64).toNat
    rw [pre.sp]
    bv_omega
  unfold Lantern.Proofs.X86_64.BalanceChurn.args
  rw [loc]
  rfl

def nestedReadsIn (viewer e : Contract.Env) (k : Kind) (m : Memory) (a : Args) :=
  Lantern.Proofs.X86_64.BalanceChurn.calleeReads viewer m (activeArgs e a) ++ Lantern.Proofs.X86_64.BalanceChurn.added viewer k m (args e a)

def nestedReads (e : Contract.Env) := nestedReadsIn e e

def calleePCs (e : Contract.Env) (l : Site) (k : Kind) (m : Memory) (a : Args) :=
  let c := child k e l e.cpu
  (Lantern.Proofs.X86_64.BalanceChurn.firstTrace c l.chain).map Prod.fst ++
    (lantern_get_total_active_balance.controlPCs l.chain.callee l.chain.epoch l.chain.slot m (activeArgs e a) ++
      (Lantern.Proofs.X86_64.BalanceChurn.tailTrace c k m (args e a)).map Prod.fst)

theorem subStatus (inp : Lantern.Reference.ActivationCall.Inputs k m n a) :
    Lantern.Proofs.X86_64.BalanceChurn.good m (args e a) = Lantern.Proofs.X86_64.BalanceChurn.good n (args e a) := by
  have aux : Lantern.Reference.BalanceCall.status m (args e a).toBalance = Lantern.Reference.BalanceCall.status n (args e a).toBalance := by
    change Lantern.Reference.BalanceCall.status m (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)) = Lantern.Reference.BalanceCall.status n (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e))
    unfold Lantern.Reference.BalanceCall.status
    rw [Lantern.Reference.BalanceCall.redirected_sum,Lantern.Reference.BalanceCall.redirected_sum,inp.base.total]
    have ss : Lantern.Reference.GetTotalActiveBalance.scratchSize m (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)) =
        Lantern.Reference.GetTotalActiveBalance.scratchSize n (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)) := inp.base.scratch
    have req : Lantern.Reference.GetTotalActiveBalance.requiredScratchSize m (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)) =
        Lantern.Reference.GetTotalActiveBalance.requiredScratchSize n (Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)) := inp.base.required
    rw [ss,req]
  unfold Lantern.Proofs.X86_64.BalanceChurn.good
  rw [aux]

structure Invocation (k : Kind) (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (s t : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer s t tr (nestedReadsIn viewer e k m a) [] ["lantern_get_total_active_balance","lantern_get_current_epoch"]
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = calleePCs e l k m a
  len : tr.length ≤ Lantern.Proofs.X86_64.BalanceChurn.stepBound m a
  post : Resume k e m a t

end Lantern.Proofs.X86_64.ActivationChurn
