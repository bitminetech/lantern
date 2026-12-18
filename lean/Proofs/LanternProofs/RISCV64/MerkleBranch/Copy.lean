import LanternProofs.RISCV64.MerkleBranch.Decode4
import LanternProofs.RISCV64.MerkleBranch.Decode5
import LanternProofs.RISCV64.MerkleBranch.Stage

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
variable {x y idx cur : Nat} {value : Reference.MerkleBranch.Root}

def copies (e : Env) (x y : Nat) :=
  (List.range 8).flatMap (copyEvents e x y) ++ [quiet e 164,rwEvent e 168 true (low e+88) 8]

theorem copyAll (ha : admitted e m a) (h : Ready e 100 u s)
    (l : Source e a x) (r : Source e a y) (first : s.reg 5 = addr x) (second : s.reg 6 = addr y) :
    ∃ v t, Ready e 172 v t ∧ Segment e u s v t (copies e x y) ∧
      PairReady t.mem (low e) (rootAt s.mem x) (rootAt s.mem y) ∧
      (∀ q, ¬Within (low e+24) 72 q → t.mem q = s.mem q) ∧ Same s t := by
  have c0 : Copying e s.mem u s x y 0 := ⟨h,first,second,stageStart ..⟩
  have same0 : Same s s := fun _ _ => rfl
  obtain ⟨u108,s108,c1,w100,keep0⟩ := stage ha c0 (by decide) l r (by decide) (by decide)
    decode100 decode104
  have same1 : Same s s108 := fun d hd => (keep0 d hd).trans (same0 d hd)
  obtain ⟨u116,s116,c2,w108,keep1⟩ := stage ha c1 (by decide) l r (by decide) (by decide)
    decode108 decode112
  have same2 : Same s s116 := fun d hd => (keep1 d hd).trans (same1 d hd)
  obtain ⟨u124,s124,c3,w116,keep2⟩ := stage ha c2 (by decide) l r (by decide) (by decide)
    decode116 decode120
  have same3 : Same s s124 := fun d hd => (keep2 d hd).trans (same2 d hd)
  obtain ⟨u132,s132,c4,w124,keep3⟩ := stage ha c3 (by decide) l r (by decide) (by decide)
    decode124 decode128
  have same4 : Same s s132 := fun d hd => (keep3 d hd).trans (same3 d hd)
  obtain ⟨u140,s140,c5,w132,keep4⟩ := stage ha c4 (by decide) l r (by decide) (by decide)
    decode132 decode136
  have same5 : Same s s140 := fun d hd => (keep4 d hd).trans (same4 d hd)
  obtain ⟨u148,s148,c6,w140,keep5⟩ := stage ha c5 (by decide) l r (by decide) (by decide)
    decode140 decode144
  have same6 : Same s s148 := fun d hd => (keep5 d hd).trans (same5 d hd)
  obtain ⟨u156,s156,c7,w148,keep6⟩ := stage ha c6 (by decide) l r (by decide) (by decide)
    decode148 decode152
  have same7 : Same s s156 := fun d hd => (keep6 d hd).trans (same6 d hd)
  obtain ⟨u164,s164,c8,w156,keep7⟩ := stage ha c7 (by decide) l r (by decide) (by decide)
    decode156 decode160
  have same8 : Same s s164 := fun d hd => (keep7 d hd).trans (same7 d hd)
  have h164 : Ready e 164 u164 s164 := c8.ready
  obtain ⟨u168,s168,h168,w164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 7 0 (64)) (by decide) (decode164 _ h164.board)
    (lantern_store_size.retireAddi _ _ h164.agree h164.board 7 0 (64)) rfl 7 (by decide) (64#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨u172,s172,h172,w168,regs,wr⟩ := save ha h168 (by decide) (by decide) (by decide)
    7 88 (by decide) (decode168 _ h168.board) 88 (by decide) (by decide)
    (by rw [h168.sp];exact (BitVec.ofNat_add (low e) 88).symm)
  rw [z164.mem,z164.value] at wr
  obtain ⟨pair,frame⟩ := c8.partialPair.finish (bufferFit ha) wr
  exact ⟨_,_,h172,(((((((((w100.join w108).join w116).join w124).join w132).join w140).join w148).join w156).join w164).join w168),pair,frame,
    (same8.put z164 (by decide)).regs regs⟩

def prepareEvents (e : Env) (p idx cur : Nat) :=
  choose e idx ++ copies e (lptr idx cur p) (rptr idx cur p)

structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (p idx n : Nat) (value : Reference.MerkleBranch.Root) : Prop where
  ready : Ready e 172 u s
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  branch : s.reg 9 = addr p
  depth : s.reg 18 = addr n
  index : s.reg 19 = addr idx
  root : s.reg 20 = addr a.root
  out : s.reg 21 = addr a.out
  pair : PairReady s.mem (low e) (left idx value (rootAt m p)) (right idx value (rootAt m p))

theorem Loop.sources (he : Entry m a) (h : Loop e m a u s p idx (n+1) cur value) :
    Source e a (lptr idx cur p) ∧ Source e a (rptr idx cur p) ∧
      Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
  have src : Source e a cur := h.loc.elim (fun z => z.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,he.leafAlign,fun _ hq => .inl hq⟩)) Or.inr
  have fit := he.branchFit
  have r := h.range
  have g : Fits p 32 ∧ (∀ q, Within p 32 q → Readable a q) := by
    refine ⟨by unfold Fits at *;omega,fun _ hq => .inr (.inl ?_)⟩
    unfold Within at *;omega
  have z : Source e a p := .inl ⟨g.1,h.even,g.2⟩
  unfold lptr rptr
  split <;> exact ⟨by assumption,by assumption,g⟩

theorem prepare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a u s p idx (n+1) cur value) :
    ∃ v t, Prepared e m a v t p idx (n+1) value ∧ Segment e u s v t (prepareEvents e p idx cur) := by
  obtain ⟨u',s',hu,path,mem,x,y,kept⟩ := pick he h
  obtain ⟨l,r,fit,rd⟩ := h.sources he
  obtain ⟨v,t,ht,w,pair,frame,same⟩ := copyAll ha hu l r x y
  rw [mem] at pair frame
  have eq : Same s t := fun j hj => (same j hj).trans (kept j hj)
  refine ⟨_,_,⟨ht,fun j hj => (eq j (.inl hj)).trans (h.held j hj),
    h.saved.keep ha (by decide) (fun q hq => frame q (by unfold Within at *;omega)),?_,
    (eq 9 (by decide)).trans h.branch,(eq 18 (by decide)).trans h.depth,
    (eq 19 (by decide)).trans h.index,(eq 20 (by decide)).trans h.root,
    (eq 21 (by decide)).trans h.out,?_⟩,path.join w⟩
  · intro q hq
    exact (frame _ (fun hx => hq (localByte ha (by decide) hx))).trans (h.original q hq)
  · have root := h.original.root ha fit rd
    unfold left right
    unfold lptr rptr at pair
    split <;> rename_i b <;> simpa only [b,↓reduceIte,h.val,root] using pair

end Lantern.Proofs.RISCV64.MerkleBranch
