import LanternProofs.ARM64.MerkleBranch.Stage

namespace Lantern.ARM64.MerkleBranch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleBranch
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx cur x y : Nat} {v : Reference.MerkleBranch.Root}

def copies (e : Env) (x y : Nat) :=
  (List.range 8).flatMap (copyEvents e x y) ++ [ev e 35,ev e 36 (wr (low e+184) 8)]

theorem copyAll (ha : admitted e m a) (h : Ready e 19 s)
    (l : Source e a x) (r : Source e a y) (first : get s 9 = addr x) (second : get s 10 = addr y) :
    ∃ t, Ready e 37 t ∧ Segment e s t (copies e x y) ∧
      PairReady t.mem.read8 (buf e) (rootAt s.mem.read8 x) (rootAt s.mem.read8 y) ∧
      (∀ q, ¬Within (buf e+24) 72 q → t.mem.read8 q = s.mem.read8 q) ∧
      ∀ j, 19 ≤ j → j ≤ 24 → get t j = get s j := by
  have h0 : Copying e s.mem.read8 s x y 0 := ⟨h,first,second,stageStart ..⟩
  obtain ⟨s1,h1,p0,r0⟩ := stage ha h0 (by decide) l r rfl rfl
  obtain ⟨s2,h2,p1,r1⟩ := stage ha h1 (by decide) l r rfl rfl
  obtain ⟨s3,h3,p2,r2⟩ := stage ha h2 (by decide) l r rfl rfl
  obtain ⟨s4,h4,p3,r3⟩ := stage ha h3 (by decide) l r rfl rfl
  obtain ⟨s5,h5,p4,r4⟩ := stage ha h4 (by decide) l r rfl rfl
  obtain ⟨s6,h6,p5,r5⟩ := stage ha h5 (by decide) l r rfl rfl
  obtain ⟨s7,h7,p6,r6⟩ := stage ha h6 (by decide) l r rfl rfl
  obtain ⟨s8,h8,p7,r7⟩ := stage ha h7 (by decide) l r rfl rfl

  have h35 : Ready e 35 s8 := h8.ready
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide) (op := movZ 11 64)
    rfl rfl rfl 11 (by decide) _ (movZStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p36,r36,w⟩ := saveOne ha h36 (by decide) 184 rfl (by decide) 64 (by decide) x35
  rw [m35] at w
  have z := h8.partialPair.finish (localFit ha (i := 96) (by decide)) w
  refine ⟨t,ht,((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p35).join p36,
    z.1,z.2,?_⟩
  intro j lo hi
  rw [r36,r35 _ (by omega) (by omega),r7 _ lo hi,r6 _ lo hi,r5 _ lo hi,r4 _ lo hi,
    r3 _ lo hi,r2 _ lo hi,r1 _ lo hi,r0 _ lo hi]

def prepareEvents (e : Env) (p idx cur : Nat) :=
  choose e idx ++ copies e (lptr idx cur p) (rptr idx cur p)

structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (s : State)
    (p idx n : Nat) (v : Reference.MerkleBranch.Root) : Prop where
  ready : Ready e 37 s
  saved : Saved e s.mem.read8
  original : Original e m s.mem.read8
  branch : get s 19 = addr p
  depth : get s 20 = addr n
  index : get s 21 = addr idx
  root : get s 22 = addr a.root
  out : get s 23 = addr a.out
  pair : PairReady s.mem.read8 (buf e) (left idx v (rootAt m p)) (right idx v (rootAt m p))

theorem Loop.sources (he : Entry m a) (h : Loop e m a s p idx (n+1) cur v) :
    Source e a (lptr idx cur p) ∧ Source e a (rptr idx cur p) ∧
      Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
  have src : Source e a cur := h.loc.elim (fun z => z.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
  have fit := he.branchFit
  have r := h.range
  have g : Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
    refine ⟨by unfold Fits at *;omega,fun _ hq => .inr (.inl ?_)⟩
    unfold Within at *;omega
  have z : Source e a p := .inl g
  unfold lptr rptr
  split <;> exact ⟨by assumption,by assumption,g⟩

theorem prepare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a s p idx (n+1) cur v) :
    ∃ t, Prepared e m a t p idx (n+1) v ∧ Segment e s t (prepareEvents e p idx cur) := by
  obtain ⟨u,hu,path,mem,x,y,kept⟩ := pick he ha h
  obtain ⟨l,r,fit,rd⟩ := h.sources he
  obtain ⟨t,ht,w,pair,frame,same⟩ := copyAll ha hu l r x y
  rw [mem] at pair frame
  have eq (j) (lo : 19 ≤ j) (hi : j ≤ 24) := (same j lo hi).trans (kept j lo hi)
  refine ⟨t,⟨ht,h.saved.keep ha (fun q hq => frame q (by unfold buf Within at *;omega)),?_,
    (eq 19 (by decide) (by decide)).trans h.branch,(eq 20 (by decide) (by decide)).trans h.depth,
    (eq 21 (by decide) (by decide)).trans h.index,(eq 22 (by decide) (by decide)).trans h.root,
    (eq 23 (by decide) (by decide)).trans h.out,?_⟩,path.join w⟩
  · intro q hq
    have := mt (localStack ha (q := q)) hq
    exact (frame _ (by unfold buf Within at *;omega)).trans (h.original q hq)
  · have root := h.original.root ha fit rd
    unfold left right
    unfold lptr rptr at pair
    split <;> rename_i b <;> simpa only [b,↓reduceIte,h.val,root] using pair

end Lantern.ARM64.MerkleBranch
