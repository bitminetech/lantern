import LanternProofs.ARM64.ShuffledPermutation.Guard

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


abbrev Walk (e : Env) (s t : State) := DWalk e.prog e.mkEvent 0 s t

inductive Exit where
  | ok | invalid | short

def lastPair (failed : Exit) := match failed with | .ok => 96 | .invalid => 104 | .short => 112
theorem popRange (failed : Exit) : 96 ≤ lastPair failed ∧ lastPair failed ≤ 112 := by cases failed <;> decide
def statusWord (failed : Exit) : BitVec 64 := match failed with | .ok => 0 | .invalid => 5 | .short => 1
def lastEvent (failed : Exit) (e : Env) : Event := ⟨atPC e (lastPair failed+1),e.state.sp,[],none⟩
variable {failed : Exit}

structure Restoring (failed : Exit) (e : Env) (s : State) (n : Nat) : Prop where
  ready : Ready e ((lastPair failed)-n) s
  saved : Saved e s.mem.read8
  status : get s 0 = statusWord failed
  regs : ∀ j, 19+2*n ≤ j → j ≤ 28 → get s j = get e.state j

theorem pop (ha : admitted e m a) (h : Restoring failed e s n) (lo : 1 ≤ n) (hi : n ≤ 5)
    (code : (ops a.preset)[(lastPair failed)-n]! = popPair (17+2*n) (addr (16*n))) :
    ∃ t, Restoring failed e t (n-1) ∧ Segment e s t [ev e ((lastPair failed)-n) (slots e false (16*n))] ∧ t.mem = s.mem := by
  have limit := popRange failed
  let j := 17+2*n
  let o := 16*n
  have loJ : 19 ≤ j := by unfold j;omega
  have hiJ : j+1 ≤ 28 := by unfold j;omega
  have o1 : o+16 ≤ 96 := by unfold o;omega
  let v := put (put s j (get e.state j)) (j+1) (get e.state (j+1))
  let t := v.advancePC
  have p1 : s.sp+addr o = addr (low e+o) := by rw [h.ready.sp];exact (BitVec.ofNat_add _ _).symm
  have p2 : s.sp+addr o+8#64 = addr (low e+o+8) := by rw [p1];exact (BitVec.ofNat_add _ 8).symm
  have c1 : s.mem.canRead (s.sp+addr o) 8 = true := p1.symm ▸ canGet ha h.ready.stable (i := o) (by omega)
  have c2 : s.mem.canRead (s.sp+addr o+8#64) 8 = true := p2.symm ▸ canGet ha h.ready.stable (i := o+8) (by omega)
  have x : s.mem.read64 (s.sp+addr o) = get e.state j := by
    rw [p1];exact readWord (h.saved.2 n lo (by omega)).1
  have y : s.mem.read64 (s.sp+addr o+8#64) = get e.state (j+1) := by
    rw [p2];exact readWord (h.saved.2 n lo (by omega)).2
  have cpu : e.prog.evalInst (popPair j (addr o)) s = t := by
    have hc : checkAddrSPAligned s (.Offset .sp (addr o)) = true := h.ready.alignedSP ha
    have hev : evalAddrMode s (.Offset .sp (addr o)) = (s.sp+addr o, none) := rfl
    simp only [Program.evalInst,popPair,execInstWithSvc,execLdp,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,c1,c2,Bool.and_self,Arm64.Memory.readSized,State.writeReg,x,y]
    rfl
  have obs : mkEvent (popPair j (addr o)) s = ev e ((lastPair failed)-n) (slots e false o) := by
    change Event.mk s.pc s.sp [⟨false,s.sp+addr o,8⟩,⟨false,s.sp+addr o+8#64,8⟩] none = _
    rw [p2,p1,h.ready.sp,h.ready.pc];rfl
  have neq (k l : Nat) (hk : k ≤ 31) (hl : l ≤ 31) (ne : k ≠ l) :
      BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
    intro hx
    have := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_ofNat] at this
    omega
  have eq (k : Nat) (hk : k ≤ 28) (hh : k = j ∨ k = j+1 ∨ get s k = get e.state k) :
      get t k = get e.state k := by
    unfold t v
    rw [getNext]
    by_cases a1 : k = j+1
    · subst k;rw [getPutSame _ _ _ (neq _ 31 (by omega) (by omega) (by omega))]
    rw [getPutOther _ _ _ _ (neq k (j+1) (by omega) (by omega) a1)]
    by_cases a2 : k = j
    · subst k;rw [getPutSame _ _ _ (neq _ 31 (by omega) (by omega) (by omega))]
    rw [getPutOther _ _ _ _ (neq k j (by omega) (by omega) a2)]
    exact (hh.resolve_left a2).resolve_left a1
  refine ⟨t,⟨⟨?_,h.ready.running,h.ready.sp,h.ready.fp,?_,h.ready.stable⟩,h.saved,?_,?_⟩,
    one ha h.ready (by omega) code rfl rfl cpu _ obs,rfl⟩
  · rw [show (lastPair failed)-(n-1) = (lastPair failed)-n+1 by omega]
    exact forward (s := v) h.ready.pc
  · exact eq 18 (by decide) (.inr (.inr h.ready.saved))
  · unfold t v
    rw [getNext,getPutOther _ _ _ _ (neq 0 (j+1) (by omega) (by omega) (by omega)),
      getPutOther _ _ _ _ (neq 0 j (by omega) (by omega) (by omega)),h.status]
  · intro k l u
    apply eq k u
    by_cases a1 : k = j
    · exact .inl a1
    by_cases a2 : k = j+1
    · exact .inr (.inl a2)
    exact .inr (.inr (h.regs k (by unfold j at *;omega) u))
def back (failed : Exit) (e : Env) := [ev e (lastPair failed) (slots e false 0),lastEvent failed e]

theorem finish (ha : admitted e m a) (h : Ready e (lastPair failed) s) (reg : savedRegs e s.mem.read8)
    (kept : ∀ j, 19 ≤ j → j ≤ 28 → get s j = get e.state j) :
    ∃ f, Walk e s f (back failed e) ∧ machine.returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have loc : s.sp+8#64 = addr (low e+8) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have top : s.sp+176#64 = e.state.sp := by
    rw [h.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _
  let u := put (put s 29 (get e.state 29)) 30 (get e.state 30)
  let t := (u.writeReg64 .sp e.state.sp).advancePC
  have cpu : e.prog.evalInst leave s = t := by
    have z := exec_ldp_post_29_30 (evalSvc e.prog.svc) s 176#64 (h.alignedSP ha)
      (by rw [h.sp]; exact canGet ha h.stable (i := 0) (by decide))
      (by rw [loc]; exact canGet ha h.stable (i := 8) (by decide))
    rw [loc,top,h.sp,readWord reg.1,readWord reg.2] at z
    exact z
  have obs : mkEvent leave s = ev e (lastPair failed) (slots e false 0) := by
    change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [loc,h.sp,h.pc];rfl
  have seg := one ha h (by cases failed <;> decide) (op := leave) (by cases failed <;> rfl) rfl rfl cpu _ obs
  have pc : t.pc = atPC e (lastPair failed+1) := forward (s := u.writeReg64 .sp e.state.sp) h.pc
  have hf : e.prog.fetchMem t.mem t.pc = some retInst := by
    have f := fetch (s := t) ha.1 (Ready.loaded (s := s) ha h) ⟨(lastPair failed+1),by cases failed <;> decide⟩ pc
    exact f.trans (by cases failed <;> rfl)
  have last : Walk e t (t.setPC (get t 30)) [lastEvent failed e] := by
    have evr : e.mkEvent retInst t = lastEvent failed e := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩
    rw [← evr,← retStep e.prog t]
    exact .last h.running hf rfl h.running
  refine ⟨_,seg last,⟨⟨rfl,rfl,?_,?_⟩,h.fp⟩,rfl,rfl⟩
  · intro j lo hi
    by_cases eq : j = 29
    · subst j;rfl
    change get u j = get e.state j
    have diff (k : Nat) (hk : k = 29 ∨ k = 30) :
        BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
      intro hx
      have := congrArg BitVec.toNat hx
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [show u = put (put s 29 (get e.state 29)) 30 (get e.state 30) from rfl,
      getPutOther _ _ _ _ (diff 30 (Or.inr rfl)),getPutOther _ _ _ _ (diff 29 (Or.inl rfl))]
    exact kept j lo (by omega)
  · exact h.saved


def recover (failed : Exit) (e : Env) := [ev e (lastPair failed-5) (slots e false 80),ev e (lastPair failed-4) (slots e false 64),
  ev e (lastPair failed-3) (slots e false 48),ev e (lastPair failed-2) (slots e false 32),ev e (lastPair failed-1) (slots e false 16)] ++ back failed e

theorem returnAll (ha : admitted e m a) (h : Restoring failed e s 5) :
    ∃ f, Walk e s f (recover failed e) ∧ machine.returned e f ∧ f.mem = s.mem ∧ get f 0 = statusWord failed := by
  obtain ⟨s4,h4,p5,m5⟩ := pop ha h (by decide) (by decide) (by cases failed <;> rfl)
  obtain ⟨s3,h3,p4,m4⟩ := pop ha h4 (by decide) (by decide) (by cases failed <;> rfl)
  obtain ⟨s2,h2,p3,m3⟩ := pop ha h3 (by decide) (by decide) (by cases failed <;> rfl)
  obtain ⟨s1,h1,p2,m2⟩ := pop ha h2 (by decide) (by decide) (by cases failed <;> rfl)
  obtain ⟨s0,h0,p1,m1⟩ := pop ha h1 (by decide) (by decide) (by cases failed <;> rfl)

  obtain ⟨f,p,r,m,z⟩ := finish ha h0.ready h0.saved.1 h0.regs
  exact ⟨f,p5 (p4 (p3 (p2 (p1 p)))),r,m.trans (m1.trans (m2.trans (m3.trans (m4.trans m5)))),z.trans h0.status⟩

end Lantern.ARM64.ShuffledPermutation
