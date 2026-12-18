import LanternProofs.RISCV64.ConsolidationUpdate.Select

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
def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬writable .consolidation a q → ¬stack e q → b q = m q
open Lantern.Reference.ForkDataRoot (Wrote)
variable {x : Nat}

theorem storeOutput (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 236 ∧ i+4 ≠ 232 ∧ i ≠ 232) (lt : 0 < i)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 8 q → writable .consolidation a q)
    (val : s.reg d = addr x) (bound : x < 2^64) (save : u64At s.mem (low e+48) = (e.cpu.reg 1).toNat) (frame : Frame e a m s.mem) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 x ∧ u64At t.mem (low e+48) = (e.cpu.reg 1).toNat ∧ Frame e a m t.mem := by
  have can (q : Addr) (z : Within p 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : effect s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim lt _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (out q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)

  refine ⟨v,t,ht,path,regs,w,?_,?_⟩
  · refine (wordEq (localFit ha (by decide)) ?_).trans save
    intro q hq
    exact w.frame q fun ho =>
      (ha.2.stackApart _ (localByte ha (i:=48) (by decide) hq)).2.2 (out q ho)
  · intro q nw ns;exact (w.frame q fun ho => nw (out q ho)).trans (frame q nw ns)

structure Exit (e : Env) (m : Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e (mode a) i u s
  link : u64At s.mem (low e+48) = (e.cpu.reg 1).toNat
  frame : Frame e a m s.mem
  held : Held e s

theorem Base.exit (h : Base e m a i u s) : Exit e m a i u s :=
  ⟨h.ready,h.saved.1,fun q _ ns => h.original q ns,h.held⟩

end Lantern.Proofs.RISCV64.ConsolidationUpdate
