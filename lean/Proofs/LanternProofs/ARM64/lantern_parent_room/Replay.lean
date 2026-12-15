import LanternProofs.ParentRoomMath
import LanternProofs.ARM64.lantern_parent_room.Pending

namespace Lantern.Proofs.ARM64.lantern_parent_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.ParentRoom
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def Framed (m : Lantern.Reference.Memory) (a : Args) (after : Lantern.Reference.Memory) :=
  ∀ q, ¬writable m a q → after q = m q

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  depositsTrace e a ++ withdrawalsTrace e a ++ consolidationsTrace e a ++ buildersTrace e a ++ pendingTrace e a

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 63 ∧ get t 10 = addr (Lantern.Reference.ParentRoom.ref m a) ∧
      Fragment e e.state t (pathTrace e m a) := by
  obtain ⟨_,p0,v0,w0⟩ := doDeposits he ha
  obtain ⟨_,p1,v1,w1⟩ := doWithdrawals he ha p0 v0
  obtain ⟨_,p2,v2,w2⟩ := doConsolidations he ha p1 v1
  obtain ⟨_,p3,v3,w3⟩ := doBuilders he ha p2 v2
  obtain ⟨_,p4,v4,w4⟩ := doPending he ha p3 v3
  exact ⟨_,p4,v4,(fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4)⟩

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathTrace e m a ++ [quietEvent e 63,quietEvent e 64]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : machine.returned e final

private theorem returnProof (ha : admitted e m a) (before : State)
    (beforePC : before.pc = pcAt e 64) (beforeSP : before.sp = e.state.sp)
    (beforeRunning : before.status = .Running) (status : get before 0 = addr (ref m a))
    (beforeSaved : ∀ k, 18 ≤ k → k ≤ 30 → get before k = get e.state k)
    (code : e.prog.CodeLoaded before.mem) (fp : floatingState before = floatingState e.state)
    (ok : result m a (addr (ref m a)).toNat before.mem.read8 ∧ Framed m a before.mem.read8)
    (past : Fragment e e.state before (pathTrace e m a ++
      [quietEvent e 63])) :
    Nonempty (Completed e m a) := by
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval a.preset e.prog 64 before = final := by
    change e.prog.evalInst retInst before = final
    rw [retStep, link]
  have finalEvent : e.mkEvent (instrs a.preset)[64]! before = quietEvent e 64 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 code (i := ⟨64, by decide⟩) beforePC)
    (show isReturn (instrs a.preset)[64]! = true from rfl)
    (show (eval a.preset e.prog 64 before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval a.preset e.prog 64 before) [e.mkEvent (instrs a.preset)[64]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := past _ _ endWalk
  have statusF : get final 0 = addr (ref m a) := (getPc before 0 (ret e)).trans status
  refine ⟨⟨before,final,by rw [events];rw [List.append_assoc] at hpath;exact hpath,beforeSP,link,by rw [statusF];exact ok.1,ok.2,
    ⟨⟨rfl,beforeSP,fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩,fp⟩⟩⟩

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨first,pos,ep,past⟩ := prepare he ha
  have P := pos.frame
  have code : e.prog.CodeLoaded first.mem := by rw [P.memory];exact ha.2.loaded
  have running := P.running.trans ha.2.running
  have mem : first.mem.read8 = m := by rw [P.memory];exact funext ha.2.memory
  let answer := addr (ref m a)
  have ok : result m a answer.toNat first.mem.read8 ∧ Framed m a first.mem.read8 := by
    refine ⟨⟨?_,mem⟩,fun q _ => congrFun mem q⟩
    unfold answer ref
    split <;> rfl
  let before := (put first 0 answer).advancePC
  have beforePC : before.pc = pcAt e 64 := advancePcAt (s := put first 0 answer) pos.pc
  have beforeSP : before.sp = e.state.sp := P.stack
  have beforeRunning : before.status = .Running := running
  have status : get before 0 = answer := (getNext (put first 0 answer) 0).trans (getPutSame first 0 answer (by decide))
  have beforeSaved (k : Nat) (lo : 18 ≤ k) (hi : k ≤ 30) :
      get before k = get e.state k := by
    have different : BitVec.ofNat 5 k ≠ (0 : BitVec 5) := by
      intro same
      have hk := congrArg BitVec.toNat same
      change k % 32 = 0 at hk
      rw [Nat.mod_eq_of_lt (by omega)] at hk
      omega
    exact (getNext (put first 0 answer) k).trans <| (getPutOther first k 0 answer different).trans (P.regs k (Or.inr ⟨lo, hi⟩))
  have statusPath := fragmentStep (i := ⟨63, by decide⟩) ha.1 code running pos.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 63 first = before from by rw [show eval a.preset e.prog 63 first = (put first 0 (get first 10)).advancePC from regCopy ..,ep])
    (show event (instrs a.preset)[63]! first = quietEvent e 63 from
      Event.mk.injEq .. |>.mpr ⟨pos.pc, P.stack, rfl, rfl⟩)
  apply returnProof ha before beforePC beforeSP beforeRunning status beforeSaved code P.float ok
  exact fragmentAppend past statusPath

end Lantern.Proofs.ARM64.lantern_parent_room
