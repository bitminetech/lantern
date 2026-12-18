import LanternProofs.ARM64.ShuffledPermutation.Stage

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {x y j b : Nat} {u : State}

theorem keepSeed {b c : Reference.Memory} (ha : admitted e m a)
    (same : ∀ q, Within (low e) 128 q → c q = b q) :
    seedAt c (buf e) = seedAt b (buf e) := by
  apply rootExt
  intro k hk
  have hq := inside (localFit ha (by decide : 96+32 ≤ 176)) hk
  exact congrArg UInt8.ofBitVec (same _ (by unfold Within at *;unfold buf;omega))


structure Cycle (e : Env) (m : Reference.Memory) (a : Args) (s : State) (n j : Nat) : Prop
    extends Prepared e m a s n where
  number : get s 24 = addr j
  work : get s 27 = addr (a.work+8)
  seed : seedAt s.mem.read8 (buf e) = seedAt m a.seed

def seedCopy (e : Env) (a : Args) :=
  [ev e 36,ev e 37] ++ seedEvents e a 38 0 ++ seedEvents e a 40 16 ++ [ev e 42]

theorem toCycle {s36 : State} (l : Layout m a n) (ha : admitted e m a) (h36 : Ready e 36 s36)
    (pre : Prepared e m a s36 n) (arr : Init a s36.mem.read8 n) :
    ∃ t, Ready e 43 t ∧ Segment e s36 t (seedCopy e a) ∧ Cycle e m a t n 0 ∧
      Table a t.mem.read8 (seedAt m a.seed) n 0 0 := by
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op := immOp .ADD 27 21 8) rfl rfl rfl 27 (by decide) (addr (a.work+8)) (by
      rw [ForkDataRoot.addImm,pre.args.work]
      exact congrArg (fun v => (put s36 27 v).advancePC) (BitVec.ofNat_add (a.work) 8).symm) [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := register ha h37 (by decide)
    (op := spReg 9 96) rfl rfl rfl 9 (by decide) (addr (buf e)) (by
      rw [spReg,addSP,h37.sp]
      exact congrArg (fun x => (put s37 9 x).advancePC) (BitVec.ofNat_add (low e) 96).symm) [] (Event.mk.injEq .. |>.mpr ⟨h37.pc,h37.sp,rfl,rfl⟩)

  have a38 := pre.keep (m37.trans m36) (fun j lo hi =>
    (r37 j (by omega) (by omega)).trans (r36 j (by omega) (by omega)))
  obtain ⟨v,hv,pv,wv,p38,src1,dst1,w0,w1,keep1⟩ := seedPair l ha h38 a38 (by decide) (o := 0)
    (by decide) rfl rfl a38.args.seed x37
  obtain ⟨w,hw,pw,ww,p40,_,_,w2,w3,keep⟩ := seedPair l ha hv pv (by decide) (o := 16)
    (by decide) rfl rfl src1 dst1
  obtain ⟨t,ht,p42,x42,r42,m42⟩ := register ha hw (by decide)
    (op := movZ 24 0) rfl rfl rfl 24 (by decide) (addr 0) (movZStep _ _ _ _)
    [] (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  have first (j) (hj : j+8 ≤ 16) : u64At w.mem.read8 (low e+96+j) = u64At v.mem.read8 (low e+96+j) := by
    apply wordEq
    · rw [Nat.add_assoc];exact localFit ha (by omega)
    · intro q hq;exact keep q (by unfold Within at *;omega)
  have seed : seedAt t.mem.read8 (buf e) = seedAt m a.seed := by
    rw [m42]
    exact ShuffledIndex.sameRoot _ _ _ _ ((first 0 (by decide)).trans w0)
      ((first 8 (by decide)).trans w1) w2 w3
  have keepData (q) (hq : Within a.out a.outBytes q) : t.mem.read8 q = s36.mem.read8 q := by
    have ns : ¬Within (low e) 176 q :=
      fun hq' => (ha.2.stackApart q (localStack ha hq')).2.2 (.inr hq)
    rw [m42,keep q (by unfold Within at *;omega),keep1 q (by unfold Within at *;omega),m37,m36]
  refine ⟨_,ht,(((p36.join p37).join p38).join p40).join p42,⟨?_,x42,?_,seed⟩,(arr.done _).keep l keepData⟩
  · exact ⟨pw.args.keep (fun k lo hi => r42 k (by omega) (by omega)),
      (r42 _ (by decide) (by decide)).trans pw.bc,(r42 _ (by decide) (by decide)).trans pw.base,
      by rw [m42];exact pw.regs,by rw [m42];exact pw.frame,by rw [m42];exact pw.heads⟩
  · rw [r42 _ (by decide) (by decide),ww,wv,r37 _ (by decide) (by decide),x36]

structure Round (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i n j : Nat) : Prop
    extends Ready e i s, Cycle e m a s n j

theorem Round.carry (h : Round e m a s i n j) (hr : Ready e k t)
    (mem : t.mem = s.mem) (regs : ∀ b, 19 ≤ b → b ≤ 27 → b ≠ 25 → get t b = get s b) :
    Round e m a t k n j :=
  ⟨hr,⟨⟨h.args.keep (fun b lo hi => regs b lo (by omega) (by omega)),
      (regs 26 (by decide) (by decide) (by decide)).trans h.bc,
      (regs 23 (by decide) (by decide) (by decide)).trans h.base,
      by rw [mem];exact h.regs,by rw [mem];exact h.frame,by rw [mem];exact h.heads⟩,
    (regs 24 (by decide) (by decide) (by decide)).trans h.number,
    (regs 27 (by decide) (by decide) (by decide)).trans h.work,by rw [mem];exact h.seed⟩⟩

theorem Round.write (h : Round e m a s i n j) (ha : admitted e m a)
    (hi : i < 114) {op : Instr} (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (d : Nat) (small : d < 18 ∨ d = 25 ∨ d = 28) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s d v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ev e i kind) :
    ∃ t, Round e m a t (i+1) n j ∧ Segment e s t [ev e i kind] ∧ get t d = v ∧
      (∀ b, b < 31 → b ≠ d → get t b = get s b) ∧ t.mem = s.mem := by
  obtain ⟨t,ht,walk,eq,regs,mem⟩ := register ha h.toReady hi code nr nc d (by omega) v cpu kind obs
  exact ⟨_,h.carry ht mem (fun k lo hi ne => regs k (by omega) (by omega)),walk,eq,regs,mem⟩


theorem roundCheck (ha : admitted e m a) (h : Round e m a s 43 n j) (hj : j ≤ rounds a.preset) :
    ∃ t, Round e m a t (if j < rounds a.preset then 45 else 90) n j ∧
      Segment e s t [ev e 43,ev e 44] ∧ t.mem = s.mem := by
  have hr := roundBound a.preset
  have cpu : e.prog.evalInst (checkRounds a.preset) s =
      (s.setPState (AddWithCarry64 (addr j) (~~~addr (rounds a.preset)) true).2).advancePC := by
    rw [← h.number]
    cases a.preset <;> rfl
  obtain ⟨t,ht,path,mem,regs⟩ := compareBranch ha h.toReady (by decide) (checkRounds a.preset)
    rfl rfl rfl (x := j) (y := rounds a.preset) (by omega) (by omega)
    cpu (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CS 184 90 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if j < rounds a.preset then 45 else 90)
    (.inl ⟨rfl,fun ge => ite_eq_right (by omega),fun lt => ite_eq_left lt⟩)

  exact ⟨_,h.carry ht mem (fun k _ _ _ => regs k),path,mem⟩

end Lantern.ARM64.ShuffledPermutation
