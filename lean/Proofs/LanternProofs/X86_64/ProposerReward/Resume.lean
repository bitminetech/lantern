import LanternProofs.X86_64.ProposerReward.Enter

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open Lantern.Reference (Memory)
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem miss (h : Layout e a l) (t : Cpu) (absent : ¬Contract.code e t.rip) :
    e.fetch t = (child e l e.cpu).fetch t := by
  rw [h.code]
  unfold fetch
  have no : fetchAt (linkedBytes (disp e l)) (instrAt (disp e l)) e.base t = none := by
    unfold fetchAt
    dsimp only
    split
    next ins got =>
      have lt := instrAt_lt got
      exact (absent (by unfold Contract.code; rw [h.text]; exact lt)).elim
    next => rfl

  rw [no]

theorem subFetch (h : Layout e a l) (s t : Cpu) (i : Instr)
    (hit : (child e l s).fetch t = some i) : e.fetch t = some i := by
  suffices absent : ¬Contract.code e t.rip by rw [miss h t absent];exact hit
  intro present
  obtain ⟨outer,deep,root⟩ := h.disjoint _ present
  let c := child e l s
  change ValidatorReward.fetch c l.base t = _ at hit
  unfold ValidatorReward.fetch at hit
  split at hit
  next j hj =>
    unfold fetchAt at hj
    dsimp only at hj
    split at hj
    next k hk =>
      have lt := ValidatorReward.instrAt_lt hk
      rw [h.fork] at lt
      exact outer lt
    next => contradiction
  next =>
    rw [ite_eq_left h.fork] at hit
    rcases ValidatorReward.restImage c l.base t i hit with one|two
    · exact root one
    · exact deep two

theorem chain (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l s) :
    ValidatorReward.Layout (child e l s) (args e a) l.base := by
  have ch := h.chain
  refine ⟨ch.preset,ch.fork,ch.text,ch.incReach,ch.incName,ch.incCanon,ch.incPerm,ch.incApart,
    ch.rootReach,ch.rootName,ch.rootCanon,ch.rootPerm,ch.rootApart,ch.entry,ch.bound,ch.valid,
    ch.link,ch.reach,ch.name,ch.canon,ch.perm,ch.disjoint,rfl,rfl,?_,h.state,h.scratch⟩
  intro p hp hs
  have sub := subStack (c:=child e l s) h v pre rfl p hs
  rcases hp with (u|u|u)|u
  · exact h.separate p (.inl (.inl u)) sub.1
  · exact h.separate p (.inl (.inr (.inl u))) sub.1
  · change Within (slot e 16) 8 p at u
    rw [slotNat h v _ (by decide)] at u
    unfold Within at u
    omega
  · exact h.separate p (.inr u) sub.1

variable {c : Contract.Env}

structure Resume (e : Contract.Env) (m : Memory) (a : Args) (_l : Site) (t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = e.base + 18#64
  df : t.flags.df = false
  sp : t.regs.get .rsp = frame e
  saved : Saved e t
  outside : Outside e t.mem
  out : t.mem.readSize .q (frame e) = addr a.out
  caller : t.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  status : (t.regs.get .rax).toNat = GetBaseReward.code m a
  result : (t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (GetBaseReward.reward m a)

theorem resume (h : Layout e a l) (v : Valid e m a) (pre : Pre e viewer a l c.cpu)
    (lim : 24 + c.bound = 208)
    (live : t.ms = none) (ret : Returned c t)
    (unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack c p → t.mem.read p = c.cpu.mem.read p)
    (one : (t.regs.get .rax).toNat = GetBaseReward.code m a ∧
      ((t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (GetBaseReward.reward m a))) :
    Resume e m a l t := by
  have sub := subStack (c:=c) h v pre lim
  have keep (b : Nat) (hb : b = 0 ∨ b = 24) :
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
  refine ⟨live,?_,ret.2.2.2,?_,?_,?_,(keep 24 (by omega)).trans pre.out,
    ?_,one.1,one.2⟩
  · have retPC : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := ret.1
    rw [retPC,pre.sp,pre.ret]
  · have sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8 := ret.2.1
    rw [sp,pre.sp,← fsub];bv_omega
  · exact fun g hg => (ret.2.2.1 g hg).trans (pre.saved g hg)
  · exact fun p ns => (unch p (fun hp => ns (slotIn h v 16 (by omega) p hp))
      (fun sc => ns (sub _ sc).1)).trans (pre.outside _ ns)
  · have rest := keep 0 (.inl rfl)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at rest
    exact rest.trans pre.caller

theorem lift (h : Layout e a l) (pre : Pre e viewer a l c.cpu)
    (lim : 24 + c.bound = 208) {xs : List (Cpu × Instr)}
    (hb : ∀ y ∈ xs, (c.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat ≤ c.bound) :
    bounded e xs := by
  intro y hy
  have le := hb y hy
  rw [pre.sp] at le
  have eq : rsp e + 8 - y.1.regs.get .rsp =
      (callAddr e + 8 - y.1.regs.get .rsp) + addr (24+8) := by unfold callAddr;bv_omega
  rw [h.bound,eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.add_le_add le (Nat.mod_le ..)) (by omega))

end Lantern.Proofs.X86_64.ProposerReward
