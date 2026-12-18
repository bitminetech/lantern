import LanternProofs.ARM64.ShuffledIndex.Hash

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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

structure Site (pr : Preset) (i b n : Nat) (off : BitVec 64) : Prop where
  valid : i+6 < 75
  reg : b = 22 ∨ b = 9
  length : n = 33 ∨ n = 37
  msg : (ops pr)[i]! = countStore (r b) 128
  first : (ops pr)[i+1]! = spReg 0 96
  size : (ops pr)[i+2]! = movZ 9 (BitVec.ofNat 16 n)
  header : (ops pr)[i+3]! = countStore (r 9) 168
  len : (ops pr)[i+4]! = spReg 1 168
  out : (ops pr)[i+5]! = spReg 2 136
  branch : (ops pr)[i+6]! = .bl off
  target : ∀ e, atPC e (i+6)+off = e.base

theorem pivotSite (pr : Preset) : Site pr 23 22 33 (-212) :=
  ⟨by decide,.inl rfl,.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun e => by
    rw [atPC,startPC,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _⟩

theorem bucketSite (pr : Preset) : Site pr 42 9 37 (-288) :=
  ⟨by decide,.inr rfl,.inr rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun e => by
    rw [atPC,startPC,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _⟩

def preparations (e : Env) (i : Nat) :=
  [ev e i (wr (low e+128) 8),ev e (i+1),ev e (i+2),ev e (i+3) (wr (low e+168) 8),
    ev e (i+4),ev e (i+5),callEvent e (i+6)]

theorem stage (ha : admitted e m a) (h : Ready e i u) {off : BitVec 64}
    (site : Site a.preset i b n off) (hy : y < 2^64) (val : get u b = addr y) :
    ∃ s, Call e (i+6) s ∧ ToChild e u s (preparations e i) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → get s k = get u k) ∧
      u64At s.mem.read8 (buf e+32) = y ∧ u64At s.mem.read8 (buf e+72) = n ∧
      ∀ q, ¬stack e q ∨ Within (low e) 128 q → s.mem.read8 q = u.mem.read8 q := by
  have hi := site.valid
  obtain ⟨s1,h1,p0,r0,w0⟩ := saveCount ha h (by omega) (r b) 128 site.msg (by decide) y hy val
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by omega)
    site.first rfl rfl 0 (by decide) (addr (low e+96)) (by
      rw [spReg,addSP,h1.sp]
      exact congrArg (fun x => (put s1 0 x).advancePC) (BitVec.ofNat_add (low e) 96).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have hn := site.length
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by omega)
    site.size rfl rfl 9 (by decide) (addr n) (by
      rw [movZStep];rcases hn with rfl|rfl <;> rfl)
    [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  obtain ⟨s4,h4,p3,r3,w3⟩ := saveCount ha h3 (by omega) (r 9) 168 site.header (by decide) n (by omega) x2
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by omega)
    site.len rfl rfl 1 (by decide) (addr (low e+168)) (by
      rw [spReg,addSP,h4.sp]
      exact congrArg (fun x => (put s4 1 x).advancePC) (BitVec.ofNat_add (low e) 168).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by omega)
    site.out rfl rfl 2 (by decide) (addr (low e+136)) (by
      rw [spReg,addSP,h5.sp]
      exact congrArg (fun x => (put s5 2 x).advancePC) (BitVec.ofNat_add (low e) 136).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have a0 : get s6 0 = addr (buf e) := by
    rw [r5 _ (by decide) (by decide),r4 _ (by decide) (by decide),r3,r2 _ (by decide) (by decide),x1];rfl
  obtain ⟨s,c,call,eq,kept⟩ := invoke ha h6 hi off site.branch (site.target e) a0
    ((r5 _ (by decide) (by decide)).trans x4) x5
  refine ⟨s,c,?_,?_,?_,?_,?_⟩
  · intro f log w
    exact (((((p0.join p1).join p2).join p3).join p4).join p5) (call w)
  · intro k lo hi
    rw [kept k lo hi,r5 _ (by omega) (by omega),r4 _ (by omega) (by omega),r3,
      r2 _ (by omega) (by omega),r1 _ (by omega) (by omega),r0]
  · rw [eq,m5,m4]
    have msg := w0.1
    rw [← m1,← m2] at msg
    exact (wordEq (localFit ha (by decide : 128+8 ≤ 176))
      (fun q hq => w3.2 q (by unfold Within at *;omega))).trans msg
  · rw [eq,m5,m4];exact w3.1
  · intro q hq
    have no : ¬Within (low e+128) 48 q := by
      rcases hq with ns | inFr
      · have := mt (localStack ha (q := q)) ns
        unfold Within at *;omega
      · unfold Within at *;omega
    rw [eq,m5,m4,w3.2 q (by unfold Within at *;omega),m2,m1,w0.2 q (by unfold Within at *;omega)]

end Lantern.ARM64.ShuffledIndex
