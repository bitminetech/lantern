import LanternProofs.RISCV64.lantern_node_db_envelope_put.Program
import LanternProofs.RISCV64.MerkleBranch.Decode3
import LanternProofs.RISCV64.MerkleBranch.Branch

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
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
def choose (e : Env) (idx : Nat) :=
  [quiet e 72,quiet e 76,quiet e 80,quiet e 84,quiet e 88] ++
    (if idx%2 = 0 then [] else [quiet e 92,quiet e 96])

def lptr (idx cur p : Nat) := if idx%2 = 0 then cur else p
def rptr (idx cur p : Nat) := if idx%2 = 0 then p else cur

variable {idx cur : Nat} {value : Reference.MerkleBranch.Root}
theorem pick (he : Entry m a) (h : Loop e m a u s p idx (n+1) cur value) :
    ∃ v t, Ready e 100 v t ∧ Segment e u s v t (choose e idx) ∧ t.mem = s.mem ∧
      t.reg 5 = addr (lptr idx cur p) ∧ t.reg 6 = addr (rptr idx cur p) ∧ Same s t := by
  have nz : s.reg 18 ≠ 0 := by
    rw [h.depth]
    have fit := he.branchFit
    have := h.range
    unfold Fits at fit
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at zero
    exact Nat.succ_ne_zero n zero
  obtain ⟨u76,s76,h76,w72,m76,r76⟩ := test72 h.ready (i := 76) (.inl ⟨nz,rfl⟩)
  obtain ⟨u80,s80,h80,w76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 5 22 (0)) (by decide) (decode76 _ h76.board)
    (lantern_store_size.retireAddi _ _ h76.agree h76.board 5 22 (0)) rfl 5 (by decide) (s76.reg 22) (by change cpuPut (cpuAdvance s76 4) 5 (s76.reg 22 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  obtain ⟨u84,s84,h84,w80,z80⟩ := writeReg h80 (by decide) (by decide) (addi 6 9 (0)) (by decide) (decode80 _ h80.board)
    (lantern_store_size.retireAddi _ _ h80.agree h80.board 6 9 (0)) rfl 6 (by decide) (s80.reg 9) (by change cpuPut (cpuAdvance s80 4) 6 (s80.reg 9 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  obtain ⟨u88,s88,h88,w84,z84⟩ := writeReg h84 (by decide) (by decide) (mask) (by decide) (decode84 _ h84.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h84.agree h84.board 7 19 1) rfl 7 (by decide) (s84.reg 19 &&& 1#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have z : s88.reg 7 = 0 ↔ idx%2 = 0 := by
    rw [z84.value,z80.other _ (by decide),z76.other _ (by decide),r76,h.index]
    exact flagZero idx
  have mem : s88.mem = s.mem := by rw [z84.mem,z80.mem,z76.mem,m76]
  have keep : Same s s88 := (show Same s s76 from fun d _ => r76 d) |>.put z76 (by decide)
    |>.put z80 (by decide) |>.put z84 (by decide)
  have path := ((w72.join w76).join w80).join w84
  by_cases even : idx%2 = 0
  · obtain ⟨u100,s100,h100,w88,m100,r100⟩ := test88 h88 (i := 100) (.inr ⟨z.mpr even,rfl⟩)
    rw [choose,lptr,rptr,ite_eq_left even,ite_eq_left even,ite_eq_left even]
    refine ⟨_,_,h100,path.join w88,m100.trans mem,?_,?_,keep.regs r100⟩
    · rw [r100,z84.other _ (by decide),z80.other _ (by decide),z76.value,r76,h.node]
    · rw [r100,z84.other _ (by decide),z80.value,z76.other _ (by decide),r76,h.branch]
  obtain ⟨u92,s92,h92,w88,m92,r92⟩ := test88 h88 (i := 92) (.inl ⟨mt z.mp even,rfl⟩)
  obtain ⟨u96,s96,h96,w92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 5 9 (0)) (by decide) (decode92 _ h92.board)
    (lantern_store_size.retireAddi _ _ h92.agree h92.board 5 9 (0)) rfl 5 (by decide) (s92.reg 9) (by change cpuPut (cpuAdvance s92 4) 5 (s92.reg 9 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  obtain ⟨u100,s100,h100,w96,z96⟩ := writeReg h96 (by decide) (by decide) (addi 6 22 (0)) (by decide) (decode96 _ h96.board)
    (lantern_store_size.retireAddi _ _ h96.agree h96.board 6 22 (0)) rfl 6 (by decide) (s96.reg 22) (by change cpuPut (cpuAdvance s96 4) 6 (s96.reg 22 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  rw [choose,lptr,rptr,ite_eq_right even,ite_eq_right even,ite_eq_right even]
  refine ⟨_,_,h100,((path.join w88).join w92).join w96,?_,?_,?_,
    (keep.regs r92).put z92 (by decide) |>.put z96 (by decide)⟩
  · rw [z96.mem,z92.mem,m92,mem]
  · rw [z96.other _ (by decide),z92.value,r92,keep 9 (by decide),h.branch]
  · rw [z96.value,z92.other _ (by decide),r92,keep 22 (by decide),h.node]

end Lantern.Proofs.RISCV64.MerkleBranch
