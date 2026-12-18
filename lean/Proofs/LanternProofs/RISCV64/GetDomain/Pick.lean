import LanternProofs.RISCV64.GetDomain.Scalar

noncomputable section
namespace Lantern.Proofs.RISCV64.GetDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetDomain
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
abbrev Keep (d : Reg) := d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 7

def first (e : Env) (a : Args) :=
  [rwEvent e 0 false a.epoch 8,rwEvent e 4 false (a.state+64) 8,quiet e 8,quiet e 12]

def early (m : Reference.Memory) (a : Args) : Bool :=
  decide (u64At m a.epoch < u64At m (a.state+64))

def before (e : Env) (a : Args) (b : Bool) :=
  first e a ++ (if b then [] else [quiet e 16])

structure Picked (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (t : CPU) : Prop where
  ready : Ready e 20 v t
  version : t.reg 7 = addr (selected m a)
  held : ∀ d, Keep d → t.reg d = e.cpu.reg d
  mem : t.mem = e.cpu.mem
  path : Segment e e.sail e.cpu v t (before e a (early m a))

theorem pick (he : Entry m a) (ha : admitted e m a) : ∃ v t, Picked e m a v t := by
  have h0 := Ready.initial ha
  have x : e.cpu.reg 10 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have z : e.cpu.reg 12 = addr a.epoch := ha.2.argRegs 2 (by simp [argsList])
  have mem : e.cpu.mem = m := funext ha.2.memory
  obtain ⟨u4,s4,h4,w0,r4⟩ := load8 h0 (by decide) (by decide) 5 (by decide) 12 0 (by decide)
    (decode0 _ h0.board) a.epoch he.epochFit he.epochAlign
    (fun _ h => ha.1.read ▸ ha.2.readPerm _ (.inr (.inl h)))
    (by rw [z];exact BitVec.add_zero _)
  obtain ⟨u8,s8,h8,w4,r8⟩ := load8 h4 (by decide) (by decide) 6 (by decide) 10 64 (by decide)
    (decode4 _ h4.board) (a.state+64) he.forkFit (by have := he.stateAlign;omega)
    (fun _ h => ha.1.read ▸ ha.2.readPerm _ (he.forkReadable h))
    (by rw [r4.other _ (by decide),x];exact (BitVec.ofNat_add a.state 64).symm)
  obtain ⟨u12,s12,h12,w8,r12⟩ := writeReg h8 (by decide) (by decide) _ (by decide)
    (decode8 _ h8.board) (lantern_store_size.retireAddi _ _ h8.agree h8.board 7 10 56) rfl
    7 (by decide) (s8.reg 10 + addr 56) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)

  have cmp : (s12.reg 5).toNat < (s12.reg 6).toNat ↔
      u64At m a.epoch < u64At m (a.state+64) := by
    rw [r12.other 5 (by decide),r8.other 5 (by decide),r4.value,
      r12.other 6 (by decide),r8.value,r4.mem,mem,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.readLE_lt _ _ _),
      Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.readLE_lt _ _ _)]
    rfl
  have saved (d : Reg) (k : Keep d) : s12.reg d = e.cpu.reg d := by
    rw [r12.other _ k.2.2,r8.other _ k.2.1,r4.other _ k.1]
  have memory := r12.mem.trans (r8.mem.trans r4.mem)
  by_cases prev : u64At m a.epoch < u64At m (a.state+64)
  · obtain ⟨u20,s20,h20,w12,reg,b⟩ := guardStep (j := 20) h12 (by rw [cmp];simp [prev]) (Or.inl rfl)
    refine ⟨_,_,h20,?_,fun d k => (reg d).trans (saved d k),b.trans memory,?_⟩
    · rw [reg,r12.value,r8.other _ (by decide),r4.other _ (by decide),x,
        ← BitVec.ofNat_add,selected,ite_eq_left prev]
    · rw [before,early,decide_eq_true prev,ite_eq_left rfl,List.append_nil]
      exact w0.join (w4.join (w8.join w12))
  · obtain ⟨u16,s16,h16,w12,reg,b⟩ := guardStep (j := 16) h12 (by rw [cmp];simp [prev]) (Or.inr rfl)
    obtain ⟨u20,s20,h20,w16,r20⟩ := writeReg h16 (by decide) (by decide) _ (by decide)
      (decode16 _ h16.board) (lantern_store_size.retireAddi _ _ h16.agree h16.board 7 10 60) rfl
      7 (by decide) (s16.reg 10 + addr 60) rfl rfl (ds := [])
      (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
    refine ⟨_,_,h20,?_,fun d k => (r20.other d k.2.2).trans ((reg d).trans (saved d k)),
      r20.mem.trans (b.trans memory),?_⟩
    · rw [r20.value,reg,saved 10 (by decide),x,← BitVec.ofNat_add,selected,ite_eq_right prev]
    · simp only [before,early,decide_eq_true_eq,ite_eq_right prev]
      exact w0.join (w4.join (w8.join (w12.join w16)))

end Lantern.Proofs.RISCV64.GetDomain
