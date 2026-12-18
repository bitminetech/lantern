import LanternProofs.RISCV64.BalanceChurn.Control
import LanternProofs.RISCV64.ConsolidationUpdate.Valid

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

variable {l : Site} {d : Env} {m' : Reference.Memory} {u' v' : SailMachine} {s' t' : CPU}
  {xs ys : List Event}

theorem childPublic (pub : SamePublic e d) (h : Call e m a u s) (h' : Call d m' a u' s') :
    SamePublic (sub e a l u s) (sub d a l u' s') := by
  have dest : target e a = target d a := by rw [target,target,pub.1]
  have lo : low e = low d := by rw [low,low,pub.2.2.2.2.2.2.1]
  have regs : ∀ j ∈ lp64dArgRegs, s.reg (BitVec.ofNat 5 j) = s'.reg (BitVec.ofNat 5 j) := by
    intro j hj
    have rest := pub.2.2.2.2.2.2.2 j hj
    simp only [lp64dArgRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.state.trans h'.state.symm
    · exact h.cfg.trans h'.cfg.symm
    · exact h.scratch.trans h'.scratch.symm
    · exact h.dest.trans (by rw [tmp,lo];exact h'.dest.symm)
    all_goals exact (h.upperRegs _ (by decide)).trans (rest.trans (h'.upperRegs _ (by decide)).symm)
  have pc := h.pc.trans (dest.trans h'.pc.symm)
  have sp : s.reg 2 = s'.reg 2 := by rw [h.sp,h'.sp,lo]
  have ra : s.reg 1 = s'.reg 1 := by rw [h.ra,h'.ra,start,start,pub.1]
  unfold sub
  split <;> exact ⟨dest,rfl,rfl,rfl,pc,ra,sp,regs⟩

def visible (e : Env) (p : Addr) := !decide (stack e p) && !decide (image e p)

theorem mask (ha : admitted e m a) (h : Call e m a u s) (w : Bool) :
    dataBytes e w xs = (dataBytes (sub e a l u s) w xs).filter (visible e) := by
  unfold dataBytes
  rw [List.filter_filter]
  congr 1
  funext p
  by_cases sk : stack e p
  · simp [visible,sk]
  by_cases im : image e p
  · simp [visible,im]
  have ns : ¬stack (sub e a l u s) p := fun hk => sk (childStack ha h hk).1
  have ni : ¬image (sub e a l u s) p := fun hi => im (inImage ha hi)
  simp [visible,sk,im,ns,ni]

theorem childSame (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (hb : admitted d m' a) (he' : Entry .consolidation m' a) (hl' : Layout d a l)
    (pub : SamePublic e d) (agree : ∀ p, readable a p → m p = m' p)
    (h : Call e m a u s) (h' : Call d m' a u' s')
    (w : Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk e.canRead 0 u s v t xs)
    (w' : Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk d.canRead 0 u' s' v' t' ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have ent' := (h'.inputs hb he').enter he' (tmpSlot hb he' hl'.separate)
  have adm := enter ha he hl h
  have adm' := enter hb he' hl' h'
  have layer := nestedLayout ha hl h
  have layer' := nestedLayout hb hl' h'
  have same := childPublic (l:=l) pub h h'
  have eq : tmp e = tmp d := by rw [tmp,tmp,low,low,pub.2.2.2.2.2.2.1]
  have mem : ∀ p, reads a s.mem (tmp e) p → s.mem p = s'.mem p := by
    intro q hq
    have rd := childRead he inp hq
    rw [h.original _ (fun sk => (ha.2.stackApart _ sk).2.1 rd),agree _ rd]
    exact (h'.original _ (fun sk => (hb.2.stackApart _ sk).2.1 rd)).symm
  have vis : visible e = visible d := by
    obtain ⟨base,text,_,size,_,_,sp,_⟩ := pub
    funext p
    simp only [visible,stack,image,size,base,text,sp]
  rw [mask (l:=l) ha h,mask (l:=l) hb h',mask (l:=l) ha h,mask (l:=l) hb h',vis]
  unfold Valid at adm adm'

  unfold layers at layer layer'
  rw [← eq] at ent' adm' layer'
  unfold sub depth reads at adm adm'
  unfold reads at mem
  unfold Lantern.Reference.GetConsolidationChurnLimit.Entry at ent ent'
  unfold Lantern.Reference.GetConsolidationChurnLimit.readable at mem adm adm'
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at ent ent' mem adm adm'
  unfold sub at same ⊢
  by_cases gl : a.fork = .gloas
  · have g : later a = true := decide_eq_true gl
    rw [ite_eq_left gl] at ent ent'
    simp only [ite_eq_left g,ite_eq_left gl] at adm adm' layer layer' mem same ⊢
    obtain ⟨pc,rd,wr,cls⟩ := Lantern.Proofs.RISCV64.GloasConsolidation.agreement (f:=⟨v,t⟩) (g:=⟨v',t'⟩)
      (xs:=xs) (ys:=ys) layer layer' adm adm' ent ent' same mem w w'
    exact ⟨pc,congrArg (List.filter (visible d)) rd,congrArg (List.filter (visible d)) wr,cls⟩
  · have g : ¬later a = true := by simp [later,gl]
    rw [ite_eq_right gl] at ent ent'
    simp only [ite_eq_right g,ite_eq_right gl] at adm adm' layer layer' mem same ⊢
    obtain ⟨pc,rd,wr,cls⟩ := Lantern.Proofs.RISCV64.EarlierConsolidation.agreement (f:=⟨v,t⟩) (g:=⟨v',t'⟩)
      (xs:=xs) (ys:=ys) layer layer' adm adm' ⟨ent,gl⟩ ⟨ent',gl⟩ same mem w w'
    exact ⟨pc,congrArg (List.filter (visible d)) rd,congrArg (List.filter (visible d)) wr,cls⟩

end Lantern.Proofs.RISCV64.ConsolidationUpdate
