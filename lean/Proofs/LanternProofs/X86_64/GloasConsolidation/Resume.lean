import LanternProofs.X86_64.GloasConsolidation.Enter
import LanternProofs.X86_64.GloasConsolidation.Reads

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


structure Resume (e : Contract.Env) (m : Memory) (a : Args) (t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = e.base + 26#64
  df : t.flags.df = false
  sp : t.regs.get .rsp = rsp e - 40#64
  saved : Saved e t
  outside : Outside e t.mem
  cfg : t.mem.readSize .q (rsp e - 40#64) = addr a.config
  out : t.mem.readSize .q (rsp e - 32#64) = addr a.out
  caller : t.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  status : (t.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : (t.regs.get .rax).toNat = Status.OK →
    HoldsU64 t.mem.read (tmp e) (Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance)

theorem restore (h : Layout k e a l) (v : Valid k e m a) (pre : Pre e viewer a l s)
    (unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child e l s) p → t.mem.read p = s.mem.read p)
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

theorem liftBound (pre : Pre e viewer a l s) {xs : List (Cpu × Instr)}
    (hb : stackUse (child e l s) xs ≤ 120) : bounded e xs := by
  let depth := fun y : Cpu × Instr => (s.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat
  let op := fun n y => max n (depth y)
  have all : ∀ (ys : List (Cpu × Instr)) (n : Nat), ys.foldl op n ≤ 120 →
      n ≤ 120 ∧ ∀ y ∈ ys, depth y ≤ 120 := by
    intro ys
    induction ys with
    | nil => exact fun _ hn => ⟨hn,by simp⟩
    | cons x xs ih =>
      intro n hn
      obtain ⟨mx,rest⟩ := ih _ hn
      obtain ⟨le,dx⟩ := Nat.max_le.mp mx
      refine ⟨le,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|mem
      · exact dx
      · exact rest _ mem
  intro y hy
  have d := (all xs 0 hb).2 y hy
  unfold depth at d
  rw [pre.sp] at d
  have eq : rsp e + 8 - y.1.regs.get .rsp =
      (rsp e - 48#64 + 8 - y.1.regs.get .rsp) + 48#64 := by bv_omega
  rw [eq,BitVec.toNat_add]
  have : (48#64 : Val).toNat = 48 := rfl
  omega

def calleePCs (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :=
  lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot m (args e a)

theorem relocated (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    Lantern.Reference.GetTotalActiveBalance.entry m (args e a) :=
  (Lantern.Reference.BalanceCall.inputs (m₂ := m) ent.balance (fun _ _ => rfl)).enter ent.balance (tmpSlot h v ent)

theorem shifted (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (same : ∀ p, Lantern.Reference.GetTotalActiveBalance.readable m a.toBalance p → m p = n p) :
    Lantern.Reference.BalanceCall.Inputs m n (args e a) := by
  apply Lantern.Reference.BalanceCall.inputs (relocated h v ent)
  intro p hp
  exact same p hp

structure Invocation (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (s t : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer s t tr (calleeReads viewer m (args e a)) [] ["lantern_get_current_epoch"]
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = calleePCs e l m a
  len : tr.length ≤ lantern_get_total_active_balance.stepBound m a.toBalance
  post : Resume e m a t

end Lantern.Proofs.X86_64.GloasConsolidation
