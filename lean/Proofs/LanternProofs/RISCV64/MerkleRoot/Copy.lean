import LanternProofs.RISCV64.MerkleRoot.Decode4
import LanternProofs.RISCV64.MerkleRoot.Decode5
import LanternProofs.RISCV64.MerkleRoot.Stage

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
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
variable {x y idx cur : Nat} {value : Reference.MerkleRoot.Root}

def copies (e : Env) (x y : Nat) :=
  (List.range 8).flatMap (copyEvents e x y) ++ [quiet e 184,rwEvent e 188 true (low e+88) 8]

theorem copyAll (ha : admitted e m a) (h : Ready e 120 u s)
    (l : Source e a x) (r : Source e a y) (first : s.reg 5 = addr x) (second : s.reg 6 = addr y) :
    ∃ v t, Ready e 192 v t ∧ Segment e u s v t (copies e x y) ∧
      PairReady t.mem (low e) (rootAt s.mem x) (rootAt s.mem y) ∧
      (∀ q, ¬Within (low e+24) 72 q → t.mem q = s.mem q) ∧ Same s t := by
  have c0 : Copying e s.mem u s x y 0 := ⟨h,first,second,stageStart ..⟩
  have same0 : Same s s := fun _ _ => rfl
  obtain ⟨u128,s128,c1,w120,keep0⟩ := stage ha c0 (by decide) l r (by decide) (by decide)
    decode120 decode124
  have same1 : Same s s128 := fun d hd => (keep0 d hd).trans (same0 d hd)
  obtain ⟨u136,s136,c2,w128,keep1⟩ := stage ha c1 (by decide) l r (by decide) (by decide)
    decode128 decode132
  have same2 : Same s s136 := fun d hd => (keep1 d hd).trans (same1 d hd)
  obtain ⟨u144,s144,c3,w136,keep2⟩ := stage ha c2 (by decide) l r (by decide) (by decide)
    decode136 decode140
  have same3 : Same s s144 := fun d hd => (keep2 d hd).trans (same2 d hd)
  obtain ⟨u152,s152,c4,w144,keep3⟩ := stage ha c3 (by decide) l r (by decide) (by decide)
    decode144 decode148
  have same4 : Same s s152 := fun d hd => (keep3 d hd).trans (same3 d hd)
  obtain ⟨u160,s160,c5,w152,keep4⟩ := stage ha c4 (by decide) l r (by decide) (by decide)
    decode152 decode156
  have same5 : Same s s160 := fun d hd => (keep4 d hd).trans (same4 d hd)
  obtain ⟨u168,s168,c6,w160,keep5⟩ := stage ha c5 (by decide) l r (by decide) (by decide)
    decode160 decode164
  have same6 : Same s s168 := fun d hd => (keep5 d hd).trans (same5 d hd)
  obtain ⟨u176,s176,c7,w168,keep6⟩ := stage ha c6 (by decide) l r (by decide) (by decide)
    decode168 decode172
  have same7 : Same s s176 := fun d hd => (keep6 d hd).trans (same6 d hd)
  obtain ⟨u184,s184,c8,w176,keep7⟩ := stage ha c7 (by decide) l r (by decide) (by decide)
    decode176 decode180
  have same8 : Same s s184 := fun d hd => (keep7 d hd).trans (same7 d hd)
  have h184 : Ready e 184 u184 s184 := c8.ready
  obtain ⟨u188,s188,h188,w184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 7 0 (64)) (by decide) (decode184 _ h184.board)
    (lantern_store_size.retireAddi _ _ h184.agree h184.board 7 0 (64)) rfl 7 (by decide) (64#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  obtain ⟨u192,s192,h192,w188,regs,wr⟩ := save ha h188 (by decide) (by decide) (by decide)
    7 88 (by decide) (decode188 _ h188.board) 88 (by decide) (by decide)
    (by rw [h188.sp];exact (BitVec.ofNat_add (low e) 88).symm)
  rw [z184.mem,z184.value] at wr
  obtain ⟨pair,frame⟩ := c8.partialPair.finish (bufferFit ha) wr
  exact ⟨_,_,h192,(((((((((w120.join w128).join w136).join w144).join w152).join w160).join w168).join w176).join w184).join w188),pair,frame,
    (same8.put z184 (by decide)).regs regs⟩

def prepareEvents (e : Env) (a : Args) (p idx n cur : Nat) :=
  choose e n idx ++ copies e (lptr n idx cur p) (rptr a (low e+128) n idx cur p)

structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (p idx n : Nat) (value : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e 192 u s
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  branch : s.reg 9 = addr p
  depth : s.reg 18 = addr n
  index : s.reg 19 = addr idx
  root : s.reg 20 = addr (a.z p)
  out : s.reg 21 = addr a.out
  length : rootAt s.mem (low e+128) = countBytes a.position
  pair : PairReady s.mem (low e) (lhs m p idx n value) (rhs m a p idx n value)

theorem Loop.sources (he : Entry m a) (h : Loop e m a u s p idx n cur value) :
    Source e a (lptr n idx cur p) ∧ Source e a (rptr a (low e+128) n idx cur p) := by
  have src : Source e a cur := h.loc.elim (fun z => z.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,he.zerosAlign,he.leafRead⟩)) (fun z => .inr (.inl z))
  by_cases done : n = 0
  · rw [lptr,rptr,ite_eq_left done,ite_eq_left done]
    exact ⟨src,.inr (.inr rfl)⟩
  obtain ⟨hp,hz⟩ := inputs he h.range done
  have left : Source e a p := .inl ⟨hp.1,h.even,hp.2⟩
  have right : Source e a (a.z p) := .inl ⟨hz.1,by
    have := he.treeAlign
    have := he.zerosAlign
    have := h.even
    unfold Args.z Args.branch;omega,hz.2⟩
  rw [lptr,rptr,ite_eq_right done,ite_eq_right done]
  split <;> exact ⟨by assumption,by assumption⟩

theorem prepare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a u s p idx n cur value) :
    ∃ v t, Prepared e m a v t p idx n value ∧ Segment e u s v t (prepareEvents e a p idx n cur) := by
  obtain ⟨u',s',hu,path,mem,x,y,kept⟩ := pick he h
  obtain ⟨l,r⟩ := h.sources he
  obtain ⟨v,t,ht,w,pair,frame,same⟩ := copyAll ha hu l r x y
  rw [mem] at pair frame
  have eq : Same s t := fun j hj => (same j hj).trans (kept j hj)
  refine ⟨_,_,⟨ht,fun j hj => (eq j (.inl hj)).trans (h.held j hj),
    h.saved.keep ha (by decide) (fun q hq => frame q (by unfold Within at *;omega)),?_,
    (eq 9 (by decide)).trans h.branch,(eq 18 (by decide)).trans h.depth,
    (eq 19 (by decide)).trans h.index,(eq 20 (by decide)).trans h.root,
    (eq 21 (by decide)).trans h.out,?_,?_⟩,path.join w⟩
  · intro q hq
    exact (frame _ (fun hx => hq (localByte ha (by decide) hx))).trans (h.original q hq)
  · refine (preserveRoot (localFit ha (by decide : 128+32 ≤ 256)) ?_).trans h.length
    exact fun q hq => frame q (by unfold Within at *;omega)
  · obtain ⟨leftEq,rightEq⟩ := operandValues he h.range h.val h.length
      (fun _ hq => h.original.root ha hq.1 hq.2) idx
    rw [leftEq,rightEq] at pair
    exact pair

end Lantern.Proofs.RISCV64.MerkleRoot
