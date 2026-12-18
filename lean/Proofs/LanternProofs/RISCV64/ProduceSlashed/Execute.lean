import LanternProofs.RISCV64.ProduceSlashed.Leave

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

def finalEvents (e : Env) (a : Args) := [rwEvent e 168 true a.out,quiet e 172]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  initEvents e a ++ (trace e m a a.records a.draft ++ (finalEvents e a ++ restoreEvents e))

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f : Final, Walk e.canRead false e.sail e.cpu f.sail f.cpu (events e m a) ∧ machine.returned e f ∧
      result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.cpu.mem q = m q) := by
  obtain ⟨_,_,hu,cu,wu⟩ := start ha he
  obtain ⟨u,s,h,ptr,res,ws⟩ := scan ha he (Cursor.startAt he) hu cu
  let post := store64Mem s.mem (addr a.out) (addr (ref a))
  let s172 := {cpuAdvance s 4 with mem := post}
  have loc : s.reg 20 + (0#12).signExtend 64 = addr a.out := by rw [ptr];exact BitVec.add_zero _
  have rt : Retired e.canRead u s 4 (publish 5 20 0) :=
    NodeForkLimit.retire_store_8 u s h.ready.agree h.ready.board 4 5 20 0
      (loc.symm ▸ ha.2.2.2.2.2.2) (loc.symm ▸ addrAligned he.outFit he.outAligned)
  have cpu : cpuStep s (publish 5 20 0) = s172 := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 20 + (0#12).signExtend 64) (s.reg 5)} = _
    rw [loc,res];rfl
  have after := h.memory.modify ha (b' := post) (store64Mem_outside _ _ _ he.outFit)
  obtain ⟨u172,rdy,w168⟩ := execute h.ready (by decide) (by decide) _ (by decide)
    (decode168 _ h.ready.board) rt rfl rfl cpu (j := 172) (advanceAt (s := s) (i := 168) h.ready.pc 4)
    (clean ha after.outside) (ev := rwEvent e 168 true a.out)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.held.sp,congrArg (fun x => [DataAccess.mk true x 8]) loc,rfl⟩)
  have h172 : Live e a 172 u172 s172 := ⟨rdy,⟨h.held.sp,h.held.gp,h.held.tp,h.held.fp,h.held.last⟩,after⟩
  obtain ⟨u176,s176,h176,w172,v176,k176,m176⟩ := writeReg h172 (by decide) (by decide)
    (addi 10 0 0) (by decide) (decode172 _ h172.ready.board)
    (lantern_store_size.retireAddi _ _ h172.ready.agree h172.ready.board 10 0 0)
    rfl rfl 10 (by decide) (0#64) rfl rfl
  obtain ⟨f,tail,ret,sys,rv,mem⟩ := leave ha h176
  have steps := wu.join (ws.join (w168.join w172))
  have small : ref a < 2^64 := by unfold ref;cases search a.key a.draft <;> decide
  refine ⟨f,?_,⟨ret,steps.2.trans sys⟩,?_,?_⟩
  · simpa only [events,finalEvents,List.append_assoc,List.cons_append,List.nil_append] using steps.1 tail
  · rw [rv,v176,mem,m176]
    exact ⟨rfl,small,(u64At_store64Mem _ _ _ he.outFit).trans (Nat.mod_eq_of_lt small)⟩
  · intro q ns no
    rw [mem,m176]
    exact (after.outside q ns no).trans (ha.2.1.memory q)

end Lantern.Proofs.RISCV64.ProduceSlashed
