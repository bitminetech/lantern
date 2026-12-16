import LanternProofs.X86_64.ValidatorReward.Inc

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


variable {c : Contract.Env}

structure Resume (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = e.base + 31#64
  df : t.flags.df = false
  sp : t.regs.get .rsp = frame e l
  saved : Saved e t
  outside : Outside e t.mem
  out : t.mem.readSize .q (localAddr e l 16) = addr a.out
  arg0 : t.mem.readSize .q (localAddr e l 0) = addr a.state
  arg1 : t.mem.readSize .q (localAddr e l 8) = addr a.index
  caller : t.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  status : (t.regs.get .rax).toNat = GetBaseReward.code m a
  result : (t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e l) (response m a)

theorem resume (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l c.cpu)
    (lim : own l + c.bound = low l)
    (live : t.ms = none) (ret : Returned c t)
    (unch : ∀ p, ¬Within (tmp e l) 8 p → ¬stack c p → t.mem.read p = c.cpu.mem.read p)
    (one : (t.regs.get .rax).toNat = GetBaseReward.code m a ∧
      ((t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e l) (response m a))) :
    Resume e m a l t := by
  have dim := dims l
  have sub := subStack (c:=c) h v pre lim
  have keep (b : Nat) (hb : b = 0 ∨ (own l-16 ≤ b ∧ b ≤ own l)) :
      t.mem.readSize .q (rsp e - BitVec.ofNat 64 b) =
      c.cpu.mem.readSize .q (rsp e - BitVec.ofNat 64 b) := by
    apply readSize_eq_of_agree
    intro i hi
    have r := room h v
    have hp := slotByte h v b (by omega) i hi
    rw [slotNat h v b (by omega)] at hp
    unfold Within at hp
    apply unch
    · unfold Within tmp
      rw [slotNat h v _ (by omega)]
      omega
    · intro bad
      have := (sub _ bad).2
      omega
  refine ⟨live,?_,ret.2.2.2,?_,?_,?_,(keep (own l-16) (by omega)).trans pre.out,
    (keep (own l-0) (by omega)).trans pre.arg0,(keep (own l-8) (by omega)).trans pre.arg1,
    ?_,one.1,one.2⟩
  · have retPC : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := ret.1
    rw [retPC,pre.sp,pre.ret]
  · have sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8 := ret.2.1
    rw [sp,pre.sp,← fsub];bv_omega
  · exact fun g hg => (ret.2.2.1 g hg).trans (pre.saved g hg)
  · exact fun p ns => (unch p (fun hp => ns (slotIn h v (own l-24) (by omega) p hp))
      (fun sc => ns (sub _ sc).1)).trans (pre.outside _ ns)
  · have rest := keep 0 (.inl rfl)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at rest
    exact rest.trans pre.caller

theorem lift (h : Layout e a l) (pre : Pre e viewer a l c.cpu)
    (lim : own l + c.bound = low l) {xs : List (Cpu × Instr)}
    (hb : ∀ y ∈ xs, (c.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat ≤ c.bound) :
    bounded e xs := by
  intro y hy
  have le := hb y hy
  rw [pre.sp] at le
  have eq : rsp e + 8 - y.1.regs.get .rsp =
      (callAddr e l + 8 - y.1.regs.get .rsp) + addr (own l+8) := by unfold callAddr;bv_omega
  rw [h.bound,eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.add_le_add le (Nat.mod_le ..)) (by omega))

theorem liftBalance (h : Layout e a l) (pre : Pre e viewer a l s) (old : l.k = true)
    {xs : List (Cpu × Instr)} (hb : stackUse (child e l s) xs ≤ 120) : bounded e xs := by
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

  exact lift (c:=child e l s) h pre (by unfold own low;rw [old];rfl) (all xs 0 hb).2

theorem relocated (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.GetTotalActiveBalance.entry m (args e l a) :=
  (Lantern.Reference.BalanceCall.inputs (m₂ := m) ent.balance (fun _ _ => rfl)).enter ent.balance (tmpSlot h v ent)

theorem shifted (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (same : ∀ p, Lantern.Reference.GetTotalActiveBalance.readable m a.toArgs p → m p = n p) :
    Lantern.Reference.BalanceCall.Inputs m n (args e l a) := by
  apply Lantern.Reference.BalanceCall.inputs (relocated h v ent)
  intro p hp
  exact same p hp


def feed (e : Contract.Env) (a : Args) (l : Site) :=
  if l.k then args e l a else BaseReward.args (canonicalInc e l) (args e l a)

def helperPC (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :=
  if l.k then lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot m (args e l a)
  else BaseReward.control (canonicalInc e l) m (args e l a) l.toSite

def helperCalls (l : Site) (m : Memory) (a : Args) :=
  if l.k then ["lantern_get_current_epoch"]
  else ["lantern_get_total_active_balance","lantern_get_current_epoch"] ++ BaseReward.rootCalls m a.toArgs

structure Invocation (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site)
    (s t : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer s t tr (BaseReward.calleeReads viewer m (feed e a l)) [] (helperCalls l m a)
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = helperPC e l m a
  len : tr.length ≤ BaseReward.stepBound m a.toArgs
  post : Resume e m a l t

end Lantern.Proofs.X86_64.ValidatorReward
