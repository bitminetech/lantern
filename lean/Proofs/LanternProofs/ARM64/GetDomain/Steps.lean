import LanternProofs.ARM64.GetDomain.Program

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (platform field addImm byteIn)
open Lantern.Reference.ForkDataRoot (Wrote)

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

structure Ready (e : Env) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : platform s = platform e.state
  saved : ∀ j, 3 ≤ j → j ≤ 30 → (j < 9 ∨ 12 < j) → get s j = get e.state j
  mem : s.mem = e.state.mem

abbrev Tick := Nat × List DataAccess
def observe (e : Env) (x : Tick) : Event := ⟨atPC e x.1,e.state.sp,x.2,none⟩
abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p : Nat) : List DataAccess := [⟨true,addr p,8⟩]
def Segment (e : Env) (s t : State) (l : List Tick) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 0 t f log →
    DWalk e.prog e.mkEvent 0 s f (l.map (observe e) ++ log)

theorem Segment.join {u : State} {xs ys : List Tick}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.map_append,List.append_assoc]
  exact x (y w)

theorem one (ha : admitted e m a) (h : Ready e i s) (hi : i < 10)
    {op : Instr} (code : ops[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (kind : List DataAccess)
    (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    Segment e s t [(i,kind)] := by
  intro f l w
  have fetch := (fetch ha.1 (h.mem.symm ▸ ha.1.loaded) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.mkEvent) h.running fetch nr nc (cpu.symm ▸ w)
  rw [ha.1.mkEvent] at walk ⊢
  rw [obs] at walk
  exact walk

theorem register (ha : admitted e m a) (h : Ready e i s) (hi : i < 10)
    {op : Instr} (code : ops[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 3 ∨ 9 ≤ j ∧ j ≤ 12) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ⟨atPC e i,e.state.sp,kind,none⟩) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [(i,kind)] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.mem⟩,one ha h hi code nr nc cpu kind obs,?_,same,rfl⟩
  · intro r l u ne
    exact (same r (by omega) (by omega)).trans (h.saved r l u ne)
  · rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]


theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 10)
    (d b off : Nat) (hd : 9 ≤ d ∧ d ≤ 12) (code : ops[i]! = field d b (addr off))
    (fit : Fits p 8) (g : ∀ q, Within p 8 q → Readable a q) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [(i,rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem := by
  have perm : s.mem.canRead (get s b + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      ha.2.readPerm _ (g _ (byteIn fit hj)))
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl d (Or.inr hd) _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ perm,loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


abbrev flags (s : State) :=
  (s.setPState (AddWithCarry64 (get s 9) (~~~get s 10) true).2).advancePC

theorem selectStep (p : Program) (s : State) :
    p.evalInst choose (flags s) = (put (flags s) 11
      (if (get s 9).toNat < (get s 10).toNat then get s 11 else get s 12)).advancePC := by
  have aux (t : State) : p.evalInst choose t =
      (put t 11 (if ConditionHolds .CC t.pstate then get t 11 else get t 12)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,choose,ConditionHolds,State.readReg,State.writeReg]
  rw [aux]
  change (put _ 11 (if ConditionHolds .CC (AddWithCarry64 (get s 9) (~~~get s 10) true).2 then
    get s 11 else get s 12)).advancePC = _
  change (put _ 11 (if (!(AddWithCarry64 (get s 9) (~~~get s 10) true).2.c) then
    get s 11 else get s 12)).advancePC = _
  rw [subC]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le]

end Lantern.ARM64.GetDomain
