import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Pop

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def Completed (e : Env) (m : Reference.Memory) (a : Args) (f : Final) :=
  Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q


def exit0 (e : Env) := [quiet e 228] ++ recover e
theorem close0 (l : Layout m a) (ha : admitted e m a) (h : Loop e m a u s 228 (width m a)) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (exit0 e) ∧ Completed e m a f := by
  let s228 := s
  have h228 : Ready e a.preset 228 u s228 := h.toReady
  obtain ⟨u232,s232,h232,w228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 10 0 0) (by cases a.preset <;> decide) (decode228 a.preset _ h228.board)
    (lantern_store_size.retireAddi _ _ h228.agree h228.board 10 0 0) rfl 10 (by decide) (s228.reg 0) (by change cpuPut (cpuAdvance s228 4) 10 (s228.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have mem : s232.mem = s.mem := z228.mem
  have x : s232.reg 10 = addr 0 := z228.value
  have guard := h.held.put z228 (by decide)
  obtain ⟨f,run,ret,link,eq,val⟩ := finish ha h232 guard (by rw [mem];exact h.savedData)
  have fm := eq.trans mem
  refine ⟨_,w228.1 run,ret,link,?_,?_⟩
  · rw [val,x,fm]
    exact success l h.list
  · rw [fm];exact h.frame

def exit4 (e : Env) := [quiet e 284,quiet e 288] ++ recover e
theorem close4 (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 284) (err : Failure m a 4) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (exit4 e) ∧ Completed e m a f := by
  let s284 := s
  have h284 : Ready e a.preset 284 u s284 := h.toReady
  obtain ⟨u288,s288,h288,w284,z284⟩ := writeReg h284 (by decide) (by decide) (addi 10 0 4) (by cases a.preset <;> decide) (decode284 a.preset _ h284.board)
    (lantern_store_size.retireAddi _ _ h284.agree h284.board 10 0 4) rfl 10 (by decide) ((4#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  obtain ⟨v,t,ht,w,mm,regs⟩ := goto288 h288
  have mem : t.mem = s.mem := mm.trans z284.mem
  have x : t.reg 10 = addr 4 := (regs 10).trans z284.value
  have held := h.held.put z284 (by decide)
  have guard : Held e t := fun d hd => (regs d).trans (held d hd)
  obtain ⟨f,run,ret,link,eq,val⟩ := finish ha ht guard (by rw [mem];exact h.saved)
  have fm := eq.trans mem
  refine ⟨_,w284.1 (w.1 run),ret,link,?_,?_⟩
  · rw [val,x,fm]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.original q ns

def exit5 (e : Env) := [quiet e 292,quiet e 296] ++ recover e
theorem close5 (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 292) (err : Failure m a 5) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (exit5 e) ∧ Completed e m a f := by
  let s292 := s
  have h292 : Ready e a.preset 292 u s292 := h.toReady
  obtain ⟨u296,s296,h296,w292,z292⟩ := writeReg h292 (by decide) (by decide) (addi 10 0 5) (by cases a.preset <;> decide) (decode292 a.preset _ h292.board)
    (lantern_store_size.retireAddi _ _ h292.agree h292.board 10 0 5) rfl 10 (by decide) ((5#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  obtain ⟨v,t,ht,w,mm,regs⟩ := goto296 h296
  have mem : t.mem = s.mem := mm.trans z292.mem
  have x : t.reg 10 = addr 5 := (regs 10).trans z292.value
  have held := h.held.put z292 (by decide)
  have guard : Held e t := fun d hd => (regs d).trans (held d hd)
  obtain ⟨f,run,ret,link,eq,val⟩ := finish ha ht guard (by rw [mem];exact h.saved)
  have fm := eq.trans mem
  refine ⟨_,w292.1 (w.1 run),ret,link,?_,?_⟩
  · rw [val,x,fm]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.original q ns

def exit1 (e : Env) := [quiet e 300,quiet e 304] ++ recover e
theorem close1 (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 300) (err : Failure m a 1) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (exit1 e) ∧ Completed e m a f := by
  let s300 := s
  have h300 : Ready e a.preset 300 u s300 := h.toReady
  obtain ⟨u304,s304,h304,w300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 10 0 1) (by cases a.preset <;> decide) (decode300 a.preset _ h300.board)
    (lantern_store_size.retireAddi _ _ h300.agree h300.board 10 0 1) rfl 10 (by decide) ((1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  obtain ⟨v,t,ht,w,mm,regs⟩ := goto304 h304
  have mem : t.mem = s.mem := mm.trans z300.mem
  have x : t.reg 10 = addr 1 := (regs 10).trans z300.value
  have held := h.held.put z300 (by decide)
  have guard : Held e t := fun d hd => (regs d).trans (held d hd)
  obtain ⟨f,run,ret,link,eq,val⟩ := finish ha ht guard (by rw [mem];exact h.saved)
  have fm := eq.trans mem
  refine ⟨_,w300.1 (w.1 run),ret,link,?_,?_⟩
  · rw [val,x,fm]
    exact failure he err (fun q w => h.original q (fun sk => (ha.2.stackApart q sk).2.2 w))
  · rw [fm];exact fun q _ ns => h.original q ns

end Lantern.Proofs.RISCV64.ComputeCommittee
