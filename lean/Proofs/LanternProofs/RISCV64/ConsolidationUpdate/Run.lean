import LanternProofs.RISCV64.ConsolidationUpdate.Output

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

variable {l : Site} {xs ys : List Event} {f : Final}

set_option linter.constructorNameAsVariable false in
structure Done (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (f : Final) (tr : List Event) : Prop where
  walk : Walk e.base u s f.sail f.cpu tr
  ret : Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1
  frame : Frame e a m f.cpu.mem
  res : result .consolidation m a (f.cpu.reg 10).toNat f.cpu.mem

theorem Done.prepend (w : Segment e u s v t xs) (d : Done e m a v t f ys) :
    Done e m a u s f (xs++ys) :=
  ⟨w.1 d.walk,d.ret,d.frame,d.res⟩

def returnLog (e : Env) := [quiet e 220] ++ recover e
def updateLog (e : Env) (m : Reference.Memory) (a : Args) :=
  readLog e a ++ addressLog e ++ queueLog e a ++ calcLog e (x m a) ++
    (match (x m a).evaluate with | .error _ => badLog e a | .ok _ => okLog e a)
def tailLog (e : Env) (m : Reference.Memory) (a : Args) :=
  gateLog e m a ++ if codeAt m a = Status.BUFFER_TOO_SMALL then recover e else
    (if codeAt m a = Status.OK then updateLog e m a else badLog e a) ++ returnLog e

set_option linter.constructorNameAsVariable false in
theorem doneOk (ha : admitted e m a) (h : Exit e m a 220 u s)
    (res : result .consolidation m a Status.OK s.mem) :
    ∃ f, Done e m a u s f (returnLog e) := by
  let s220 := s
  have h220 : Ready e (mode a) 220 u s220 := h.ready
  obtain ⟨u224,s224,h224,w220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 10 0 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode220 (mode a) _ h220.board)
    (lantern_store_size.retireAddi _ _ h220.agree h220.board 10 0 0) rfl 10 (by decide) (s220.reg 0) (by change cpuPut (cpuAdvance s220 4) 10 (s220.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)

  have g : Exit e m a 224 u224 s224 :=
    ⟨h224,by rw [z220.mem];exact h.link,by rw [z220.mem];exact h.frame,h.held.put z220 (by unfold Guard;decide)⟩
  obtain ⟨f,wf,ret,ra,mf,f0⟩ := finish ha g
  refine ⟨f,w220.1 wf,⟨ret,ra⟩,by rw [mf,z220.mem];exact h.frame,?_⟩
  rw [mf,z220.mem,f0,z220.value]
  exact res

theorem update (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (ok : codeAt m a = Status.OK) (h : WithVerdict e m a 60 u s)
    (vRate : HoldsU64 s.mem (tmp e) (x m a).rate) :
    ∃ v t, Exit e m a 220 v t ∧ Segment e u s v t (updateLog e m a) ∧
      result .consolidation m a Status.OK t.mem := by
  obtain ⟨_,_,wp,hp⟩ := loadData ha he h vRate
  obtain ⟨_,_,wq,hq,ep⟩ := address hp
  obtain ⟨_,_,wu,hu,u3,u6,u7⟩ := readQueue ha he hq ep
  obtain ⟨_,_,wv,hv⟩ := compute (bounded he (isOk.mp ok).2) hu u3 u6 u7
  have pre := ((wp.join wq).join wu).join wv
  unfold Computed at hv
  unfold updateLog
  cases eq : (x m a).evaluate with
  | error err =>
    rw [eq] at hv
    obtain ⟨_,t,ht,wt,r⟩ := failWrite ha he hl hv
    exact ⟨_,_,ht,pre.join wt,errorResult (b:=t.mem) he ok eq r⟩
  | ok pair =>
    rcases pair with ⟨ep,left⟩
    rw [eq] at hv
    obtain ⟨_,t,ht,wt,r⟩ := written ha he hv.1 hv.2.2.1 hv.2.1 hv.2.2.2.2 hv.2.2.2.1
    exact ⟨_,_,ht,pre.join wt,successResult (epoch:=ep) (left:=left) (b:=t.mem) he ok eq r⟩

set_option linter.constructorNameAsVariable false in
theorem afterCall (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Resume e m a u s) : ∃ f, Done e m a u s f (tailLog e m a) := by
  obtain ⟨_,t,wt,ht⟩ := gate ha h
  unfold Gate at ht
  unfold tailLog
  by_cases small : codeAt m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at ht ⊢
    obtain ⟨f,wf,ret,ra,mf,f0⟩ := finish ha ht.1.exit
    refine ⟨f,wt.1 wf,⟨ret,ra⟩,by rw [mf];exact ht.1.exit.frame,?_⟩
    rw [mf,f0,ht.2]
    exact shortResult (b:=t.mem) .consolidation small (fun q hq => ht.1.original q (hl.separate q hq))
  rw [ite_eq_right small] at ht ⊢
  by_cases ok : codeAt m a = Status.OK
  · rw [ite_eq_left ok] at ht ⊢
    obtain ⟨_,_,hr,wr,res⟩ := update ha he hl ok ht.1 ht.2
    obtain ⟨f,d⟩ := doneOk ha hr res
    exact ⟨f,Done.prepend wt (Done.prepend wr d)⟩
  · rw [ite_eq_right ok] at ht ⊢
    obtain ⟨_,r,hr,wr,rej⟩ := failWrite ha he hl ht
    obtain ⟨f,d⟩ := doneOk ha hr (invalidResult (b:=r.mem) .consolidation small ok rej)
    exact ⟨f,Done.prepend wt (Done.prepend wr d)⟩

def trace (e : Env) (m : Reference.Memory) (a : Args) (xs : List Event) :=
  before e a ++ (xs ++ tailLog e m a)

theorem run (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l) :
    ∃ u s v t xs f, Call e m a u s ∧ Ran e m a l u s v t xs ∧
      Done e m a e.sail e.cpu f (trace e m a xs) := by
  obtain ⟨u,s,h⟩ := beginCall ha
  obtain ⟨v,t,xs,w⟩ := runLimit ha he hl h
  obtain ⟨f,d⟩ := afterCall ha he hl (resume ha h w)
  have pc : atChild e.base s.pc := by
    rw [h.pc,target,off];split <;> simp [atChild]
  have child := w.walk
  rw [ha.1.read] at child
  exact ⟨u,s,v,t,xs,f,h,w,h.path.1 (.call pc child d.walk),d.ret,d.frame,d.res⟩

end Lantern.Proofs.RISCV64.ConsolidationUpdate
