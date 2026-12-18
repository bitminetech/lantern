import LanternProofs.RISCV64.GetDomain.Pick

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
def front (e : Env) (a : Args) (b : Bool) := before e a b ++
  [quiet e 20,quiet e 24,quiet e 28,quiet e 32]

structure Transfer (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (t : CPU) : Prop where
  live : Live e v t
  pc : t.pc = ComputeDomain.start e
  kind : t.reg 10 = addr a.kind
  version : t.reg 11 = addr (selected m a)
  genesis : t.reg 12 = addr (a.state+16)
  held : ∀ d, Keep d → d ≠ 10 → d ≠ 11 → d ≠ 12 → t.reg d = e.cpu.reg d
  mem : t.mem = e.cpu.mem
  path : Segment e e.sail e.cpu v t (front e a (early m a))

theorem prepare (he : Entry m a) (ha : admitted e m a) : ∃ v t, Transfer e m a v t := by
  obtain ⟨u20,s20,h⟩ := pick he ha
  have h20 := h.ready
  obtain ⟨u24,s24,h24,w20,r24⟩ := writeReg h20 (by decide) (by decide) _ (by decide)
    (decode20 _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 12 10 16) rfl
    12 (by decide) (s20.reg 10 + addr 16) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  obtain ⟨u28,s28,h28,w24,r28⟩ := writeReg h24 (by decide) (by decide) _ (by decide)
    (decode24 _ h24.board) (lantern_store_size.retireAddi _ _ h24.agree h24.board 10 11 0) rfl
    10 (by decide) (s24.reg 11 + addr 0) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨u32,s32,h32,w28,r32⟩ := writeReg h28 (by decide) (by decide) _ (by decide)
    (decode28 _ h28.board) (lantern_store_size.retireAddi _ _ h28.agree h28.board 11 7 0) rfl
    11 (by decide) (s28.reg 7 + addr 0) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)

  have rt : Retired u32 s32 (jump (-176)) :=
    ProduceInSlashing.retireJump _ _ h32.agree h32.board _ (by decide) (by
      rw [h32.pc,pcNat h32.code (by decide)]
      have := h32.code.aligned
      omega)
  have eq : cpuStep s32 (jump (-176)) = {s32 with pc := ComputeDomain.start e} := by
    change {s32 with pc := s32.pc + (-176#21).signExtend 64} = _
    rw [h32.pc,start,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  obtain ⟨v,hv,w32⟩ := execute h32 (by decide) (by decide) _ (by decide)
    (decode32 _ h32.board) rt rfl eq h32.code (quiet e 32)
    (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  refine ⟨_,_,hv,rfl,?_,?_,?_,?_,r32.mem.trans (r28.mem.trans (r24.mem.trans h.mem)),
    h.path.join (w20.join (w24.join (w28.join w32)))⟩
  · change s32.reg 10 = _
    rw [r32.other _ (by decide),r28.value,r24.other _ (by decide),h.held _ (by decide),
      show addr 0 = 0#64 from rfl,BitVec.add_zero]
    exact ha.2.argRegs 1 (by simp [argsList])
  · change s32.reg 11 = _
    rw [r32.value,r28.other _ (by decide),r24.other _ (by decide),show addr 0 = 0#64 from rfl,BitVec.add_zero]
    exact h.version
  · change s32.reg 12 = _
    rw [r32.other _ (by decide),r28.other _ (by decide),r24.value,h.held _ (by decide),
      show e.cpu.reg 10 = addr a.state from ha.2.argRegs 0 (by simp [argsList]),← BitVec.ofNat_add]
  · intro d k x y z
    exact (r32.other d y).trans ((r28.other d x).trans ((r24.other d z).trans (h.held d k)))

end Lantern.Proofs.RISCV64.GetDomain
