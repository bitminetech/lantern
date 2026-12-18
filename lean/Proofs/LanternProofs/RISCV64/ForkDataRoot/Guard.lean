import LanternProofs.RISCV64.ForkDataRoot.Decode3
import LanternProofs.RISCV64.ForkDataRoot.Scalar

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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
abbrev Tick := Nat × List DataAccess
def observe (e : Env) (x : Tick) := row e x.1 x.2
def rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
def wr (p n : Nat) : List DataAccess := [⟨true,addr p,n⟩]
def testTicks (a : Args) : List Tick := [(0,rd a.work 8),(4,[]),(8,[])]
def shortTicks (a : Args) := testTicks a ++ [(120,[]),(124,[])]

structure Inputs (a : Args) (s : CPU) : Prop where
  version : s.reg 10 = addr a.version
  genesis : s.reg 11 = addr a.genesis
  work : s.reg 12 = addr a.work

theorem guardRun (he : Entry m a) (ha : admitted e m a)
    (taken : (a.capacity < required) ↔ j = 120) (loc : j = 120 ∨ j = 12) :
    ∃ v t, Ready e m a j v t ∧ Segment e e.sail e.cpu v t ((testTicks a).map (observe e)) ∧
      Inputs a t ∧ t.mem = m := by
  have h := Ready.initial ha
  have ptr : e.cpu.reg 12 + (0#12).signExtend 64 = addr a.work := by
    rw [show e.cpu.reg 12 = addr a.work from ha.2.argRegs 2 (by simp [argsList])]
    exact BitVec.add_zero _
  have g : Inside a a.work 8 := Or.inr (Or.inr ⟨le_rfl,le_rfl⟩)
  obtain ⟨win,al,perm⟩ := span he ha g (by decide) he.workAlign ptr
  have rt : Retired e.sail e.cpu (readAt 5 12 0) :=
    lantern_node_aggregate.retire_load_8 _ _ h.agree h.board 4 12 5 0 win al perm
  have eq : cpuStep e.cpu (readAt 5 12 0) = cpuPut (cpuAdvance e.cpu 4) 5 (addr a.capacity) := by
    change cpuPut (cpuAdvance e.cpu 4) 5 (read64Mem e.cpu.mem (e.cpu.reg 12 + (0#12).signExtend 64)) = _
    rw [ptr,funext ha.2.memory, read64Mem_eq_ofNat_u64At _ _ (g.fits he),he.count]
  obtain ⟨u4,s4,h4,w0,r4⟩ := writeReg h (by decide) (by decide) _ (by decide)
    (decode0 _ h.board) rt rfl 5 (by decide) _ eq (congrArg (fun q => [DataAccess.mk false q 8]) ptr)
  obtain ⟨u8,s8,h8,w4,r8⟩ := writeReg h4 (by decide) (by decide) _ (by decide)
    (decode4 _ h4.board) (retireUpper h4) rfl 6 (by decide) (addr required) rfl (ds := []) rfl
  obtain ⟨v,t,ht,w8,regs,mem⟩ := guardStep he h8 ((r8.other 5 (by decide)).trans r4.value) r8.value taken loc
  refine ⟨_,_,ht,(w0.join w4).join w8,⟨?_,?_,?_⟩,mem.trans (r8.mem.trans (r4.mem.trans (funext ha.2.memory)))⟩
  · rw [regs,r8.other _ (by decide),r4.other _ (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])
  · rw [regs,r8.other _ (by decide),r4.other _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [regs,r8.other _ (by decide),r4.other _ (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])

theorem preserved (r : Nat) (hr : r ∈ lp64dPreservedRegs) : Keep (BitVec.ofNat 5 r) := by
  simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

abbrev Run (e : Env) (f : Final) (l : List Event) :=
  Walk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu l

theorem shortRun (he : Entry m a) (ha : admitted e m a) (no : ¬required ≤ a.capacity) :
    ∃ f : Final, Run e f ((shortTicks a).map (observe e)) ∧ f.cpu.reg 10 = 1 ∧ f.cpu.mem = m ∧
      machine.returned e f := by
  obtain ⟨u,s,h,w,_,mem⟩ := guardRun (j := 120) he ha (by omega) (Or.inl rfl)
  obtain ⟨v,t,ht,w120,r⟩ := writeReg h (by decide) (by decide) _ (by decide)
    (decode120 _ h.board) (lantern_store_size.retireAddi _ _ h.agree h.board 10 0 1) rfl
    10 (by decide) 1 rfl (ds := []) rfl
  have ra := ht.held 1 (by decide)
  have al : (t.reg 1).toNat % 2 = 0 := ra.symm ▸ ha.2.raEven
  have rt : Retired v t return32 := StateCopySize.retireEnd _ _ ht.agree ht.board al
  obtain ⟨z,ret,_,ag,sys⟩ := rt
  have step := step32 ht.agree ht.board ht.code 124 (by decide) (by decide) ht.pc _
    (by decide) (decode124 _ ht.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes v t z (cpuStep t return32) [quiet e 124] := by
    have obs : quiet e 124 = event t return32 := by rw [event,ht.pc,ht.sp];rfl
    rw [obs]
    exact .last (ht.away (by decide)) step rfl sys ag
  refine ⟨⟨z,cpuStep t return32⟩,(w.join w120).1 run,r.value,r.mem.trans mem,
    ⟨?_,fun k hk => ht.held _ (preserved k hk)⟩,ra,(w.join w120).2.trans sys⟩
  exact (lantern_store_size.evenMask _ al).trans ra

end Lantern.Proofs.RISCV64.ForkDataRoot
