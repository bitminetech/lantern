import LanternProofs.RISCV64.ConsolidationUpdate.Equal
import LanternProofs.RISCV64.ConsolidationUpdate.Same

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

variable {l : Site} {d : Env} {m' : Reference.Memory} {xs ys : List Event}

theorem outer (pub : SamePublic e d) (eq : SameConsolidation m m' a) :
    before e a = before d a ∧ tailLog e m a = tailLog d m' a := by
  have base := pub.1
  have sp := pub.2.2.2.2.2.2.1
  have lo : low e = low d := by rw [low,low,sp]
  have st : codeAt m a = codeAt m' a := eq.limits.base.status_eq
  have inp : x m a = x m' a := eq.inputEq
  have rows : row e = row d := by funext i ds;simp only [row,atSP,start,sp,lo,base]
  constructor
  · simp only [before,prep,opening,rwEvent,quiet,linkEvent,target,start,rows,base,lo]
  · simp only [tailLog,gateLog,returnLog,recover,updateLog,readLog,addressLog,queueLog,
      calcLog,selectLog,okLog,badLog,quiet,rwEvent,rows,lo,st,inp]

theorem localSame (pub : SamePublic e d) (xs : List Event) (w : Bool) :
    dataBytes e w xs = dataBytes d w xs := by
  obtain ⟨base,text,_,size,_,_,sp,_⟩ := pub
  simp only [dataBytes,stack,image,size,base,text,sp]

theorem frontCalls (hl : Layout e a l) : calls e (before e a) = [label a] := by
  change [e.calleeName (target e a)] = _
  rw [hl.name]

theorem tailCalls (e : Env) (m : Reference.Memory) (a : Args) : calls e (tailLog e m a) = [] := by
  have calcEmpty : calls e (calcLog e (x m a)) = [] := by
    unfold calcLog selectLog
    repeat' first | rfl | split
  have update : calls e (updateLog e m a) = [] := by
    rw [updateLog,callsApp,callsApp,calcEmpty]
    split <;> rfl
  have gate : calls e (gateLog e m a) = [] := by unfold gateLog;split <;> rfl
  rw [tailLog,callsApp,gate]
  split
  · rfl
  rw [callsApp];split
  · rw [update];rfl
  · rfl

theorem agreement {f g : Final} (hl : Layout e a l) (hl' : Layout d a l)
    (ha : admitted e m a) (hb : admitted d m' a)
    (he : Entry .consolidation m a) (he' : Entry .consolidation m' a) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = m' p)
    (exec : e.execRun e.sail e.cpu f.sail f.cpu xs)
    (exec' : d.execRun d.sail d.cpu g.sail g.cpu ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,_,_,_,tr,_,h,w,r⟩ := run ha he hl
  obtain ⟨_,_,_,_,tr',_,h',w',r'⟩ := run hb he' hl'
  rw [ha.1.exec] at exec
  rw [hb.1.exec] at exec'
  obtain ⟨_,_,rfl⟩ := r.walk.unique exec
  obtain ⟨_,_,rfl⟩ := r'.walk.unique exec'
  obtain ⟨pc,rd,wr,cls⟩ := childSame ha he hl hb he' hl' pub agree h h' w.walk w'.walk
  obtain ⟨pre,post⟩ := outer pub (sameConsolidation he agree)
  unfold trace
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.map_append,pre,post,pc]
  · simp only [Lantern.Proofs.RISCV64.ActivationChurn.dataAppend,rd,localSame pub (before d a),localSame pub (tailLog d m' a),pre,post]
  · simp only [Lantern.Proofs.RISCV64.ActivationChurn.dataAppend,wr,localSame pub (before d a),localSame pub (tailLog d m' a),pre,post]
  · simp only [callsApp,cls,frontCalls hl,frontCalls hl',tailCalls]

theorem publicTrace : (spec .consolidation).PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      (spec .consolidation).entry m a → (spec .consolidation).entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, (spec .consolidation).readable m a p → ¬(spec .consolidation).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1


end Lantern.Proofs.RISCV64.ConsolidationUpdate
