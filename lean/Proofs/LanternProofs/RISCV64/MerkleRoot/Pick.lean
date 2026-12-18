import LanternProofs.RISCV64.lantern_node_db_envelope_put.Program
import LanternProofs.RISCV64.MerkleRoot.Decode3
import LanternProofs.RISCV64.MerkleRoot.Branch

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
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
def choose (e : Env) (n idx : Nat) :=
  [quiet e 88,quiet e 92,quiet e 96] ++ (if n = 0 then [] else
    [quiet e 100,quiet e 104,quiet e 108] ++ (if idx%2 = 0 then [] else [quiet e 112,quiet e 116]))

variable {idx cur : Nat} {value : Reference.MerkleRoot.Root}
theorem pick (he : Entry m a) (h : Loop e m a u s p idx n cur value) :
    ∃ v t, Ready e 120 v t ∧ Segment e u s v t (choose e n idx) ∧ t.mem = s.mem ∧
      t.reg 5 = addr (lptr n idx cur p) ∧ t.reg 6 = addr (rptr a (low e+128) n idx cur p) ∧ Same s t := by
  have h88 := h.ready
  obtain ⟨u92,s92,h92,w88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 5 22 0)
    (by decide) (decode88 _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 5 22 0)
    rfl 5 (by decide) (s.reg 22) (by change cpuPut (cpuAdvance s 4) 5 (s.reg 22 + 0#64) = _;rw [BitVec.add_zero])
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨u96,s96,h96,w92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 6 2 128)
    (by decide) (decode92 _ h92.board) (lantern_store_size.retireAddi _ _ h92.agree h92.board 6 2 128)
    rfl 6 (by decide) (addr (low e+128)) (by
      change cpuPut (cpuAdvance s92 4) 6 (s92.reg 2 + 128#64) = _
      rw [h92.sp];exact congrArg (cpuPut (cpuAdvance s92 4) 6) (BitVec.ofNat_add (low e) 128).symm)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have keep96 : Same s s96 := (show Same s s from fun _ _ => rfl).put z88 (by decide) |>.put z92 (by decide)
  by_cases hn : n = 0
  · obtain ⟨v,t,r,w,m,g⟩ := test96 h96 (i := 120) (.inr ⟨by rw [keep96 _ (by decide),h.depth,hn];rfl,rfl⟩)
    refine ⟨_,_,r,?_,m.trans (z92.mem.trans z88.mem),?_,?_,keep96.regs g⟩
    · rw [choose,ite_eq_left hn];exact (w88.join w92).join w
    · rw [g,z92.other _ (by decide),z88.value,h.node,lptr,ite_eq_left hn]
    · rw [g,z92.value,rptr,ite_eq_left hn]
  have nz : s96.reg 18 ≠ 0 := by
    rw [keep96 _ (by decide),h.depth]
    have := h.range
    have := he.levels
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)] at zero
    exact hn zero
  obtain ⟨u100,s100,h100,w96,m100,r100⟩ := test96 h96 (i := 100) (.inl ⟨nz,rfl⟩)
  obtain ⟨u104,s104,h104,w100,z100⟩ := writeReg h100 (by decide) (by decide) (addi 6 20 (0)) (by decide) (decode100 _ h100.board)
    (lantern_store_size.retireAddi _ _ h100.agree h100.board 6 20 (0)) rfl 6 (by decide) (s100.reg 20) (by change cpuPut (cpuAdvance s100 4) 6 (s100.reg 20 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  obtain ⟨u108,s108,h108,w104,z104⟩ := writeReg h104 (by decide) (by decide) (mask) (by decide) (decode104 _ h104.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h104.agree h104.board 7 19 1) rfl 7 (by decide) (s104.reg 19 &&& 1#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have z : s108.reg 7 = 0 ↔ idx%2 = 0 := by
    rw [z104.value,z100.other _ (by decide),r100,keep96 19 (by decide),h.index]
    exact flagZero idx
  have mem : s108.mem = s.mem := by rw [z104.mem,z100.mem,m100,z92.mem,z88.mem]
  have keep : Same s s108 := (keep96.regs r100).put z100 (by decide) |>.put z104 (by decide)
  have path := (((w88.join w92).join w96).join w100).join w104
  by_cases even : idx%2 = 0
  · obtain ⟨u120,s120,h120,w108,m120,r120⟩ := test108 h108 (i := 120) (.inr ⟨z.mpr even,rfl⟩)
    rw [choose,lptr,rptr,ite_eq_right hn,ite_eq_right hn,ite_eq_right hn,ite_eq_left even,ite_eq_left even,ite_eq_left even]
    refine ⟨_,_,h120,path.join w108,m120.trans mem,?_,?_,keep.regs r120⟩
    · rw [r120,z104.other _ (by decide),z100.other _ (by decide),r100,z92.other _ (by decide),z88.value,h.node]
    · rw [r120,z104.other _ (by decide),z100.value,r100,keep96 20 (by decide),h.root]
  obtain ⟨u112,s112,h112,w108,m112,r112⟩ := test108 h108 (i := 112) (.inl ⟨mt z.mp even,rfl⟩)
  obtain ⟨u116,s116,h116,w112,z112⟩ := writeReg h112 (by decide) (by decide) (addi 5 9 (0)) (by decide) (decode112 _ h112.board)
    (lantern_store_size.retireAddi _ _ h112.agree h112.board 5 9 (0)) rfl 5 (by decide) (s112.reg 9) (by change cpuPut (cpuAdvance s112 4) 5 (s112.reg 9 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  obtain ⟨u120,s120,h120,w116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 6 22 (0)) (by decide) (decode116 _ h116.board)
    (lantern_store_size.retireAddi _ _ h116.agree h116.board 6 22 (0)) rfl 6 (by decide) (s116.reg 22) (by change cpuPut (cpuAdvance s116 4) 6 (s116.reg 22 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  rw [choose,lptr,rptr,ite_eq_right hn,ite_eq_right hn,ite_eq_right hn,ite_eq_right even,ite_eq_right even,ite_eq_right even]
  refine ⟨_,_,h120,((path.join w108).join w112).join w116,?_,?_,?_,
    (keep.regs r112).put z112 (by decide) |>.put z116 (by decide)⟩
  · rw [z116.mem,z112.mem,m112,mem]
  · rw [z116.other _ (by decide),z112.value,r112,keep 9 (by decide),h.branch]
  · rw [z116.value,z112.other _ (by decide),r112,keep 22 (by decide),h.node]

end Lantern.Proofs.RISCV64.MerkleRoot
