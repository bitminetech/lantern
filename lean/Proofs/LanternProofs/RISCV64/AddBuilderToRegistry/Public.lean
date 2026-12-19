import LanternProofs.AddBuilderPublic
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Equal

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

variable {n : Reference.Memory} {d : Env}
variable {xs ys : List Event}

theorem sameLog (he : Entry m a) (hf : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p) :
    trace e m a = trace d n a := by
  have same := matching he agree
  have sel := same.same he hf
  have ok : enough m a ↔ enough n a := by unfold enough next;rw [sel]
  have write : writeLog e m a = writeLog d n a := by
    simp only [writeLog,log0,log1,log2,log3,log4,log5,log6,log7,log8,log9,target,sel,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]
  have aux (idx k : Nat) (bd : idx+k = a.count) :
      scanLog e m a idx k = scanLog d n a idx k := by
    induction k generalizing idx with
    | zero =>
      rw [scanLog,scanLog,write]
      simp only [ok,testLog,roomLog,extendLog,failLog,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]
    | succ k ih =>
      have hi : idx < a.count := by omega
      rw [scanLog,scanLog,write,same.clock,same.epochs idx hi,same.balances idx hi,ih (idx+1) (by omega)]
      simp only [testLog,dueLog,balanceLog,nextLog,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]
  have lastScan := aux _ _ (Nat.zero_add _)
  simp only [trace,routeLog,initLog,returnAt,ok,lastScan,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]

attribute [local irreducible] trace


theorem emptyCalls (ha : admitted e m a) (he : Entry m a) : calls e (trace e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun c hc => List.not_mem_nil ((safe ha he).names c hc)
theorem agreement {f g : Final}
    (ha : admitted e m a) (hb : admitted d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (exec : e.execRun e.sail e.cpu f.sail f.cpu xs)
    (exec' : d.execRun d.sail d.cpu g.sail g.cpu ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,w,_⟩ := run ha he
  obtain ⟨_,w',_⟩ := run hb he'
  rw [ha.1.exec] at exec
  rw [hb.1.exec] at exec'
  have eq := (exec.unique w).2.2
  have eq' := (exec'.unique w').2.2
  rw [eq,eq']
  have logs := sameLog he he' pub agree
  refine ⟨congrArg _ logs,?_,?_,(emptyCalls ha he).trans (emptyCalls hb he').symm⟩
  all_goals
    rw [logs]
    obtain ⟨base,text,_,size,_,_,sp,_⟩ := pub
    simp only [dataBytes,stack,image,sp,size,base,text]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement (f := f) (g := g) ha hb he he' pub (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [Contract.project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement (f := f) (g := g) ha hb he he' pub (fun p hp => bytes p hp (fun z => z)) run run').1



end Lantern.Proofs.RISCV64.AddBuilderToRegistry
