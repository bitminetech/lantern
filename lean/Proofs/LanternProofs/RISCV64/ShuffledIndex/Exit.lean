import LanternProofs.RISCV64.ShuffledIndex.Loop
import LanternProofs.RISCV64.ShuffledIndex.PopOK
import LanternProofs.RISCV64.ShuffledIndex.PopBad

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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

def errorEvents (e : Env) := [quiet e 336] ++ popBad e
def outputEvents (e : Env) (a : Args) := [rwEvent e 276 true a.out 8,quiet e 280] ++ popOK e

theorem reject (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 336 i)
    (bad : ¬Accepted m a) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (errorEvents e) ∧
      Completed e m a f := by
  let s336 := s
  have h336 : Ready e a.preset 336 u s336 := h.toReady
  obtain ⟨u340,s340,h340,w336,z336⟩ := writeReg h336 (by decide) (by decide) (addi 10 0 5) (by cases a.preset <;> decide) (decode336 a.preset _ h336.board)
    (lantern_store_size.retireAddi _ _ h336.agree h336.board 10 0 5) rfl 10 (by decide) ((5#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h336.pc,h336.sp,rfl,rfl⟩)
  obtain ⟨f,w,ret,ra,mem,status⟩ := finishBad ha h340 (h.held.put z336 (by decide)) (z336.mem.symm ▸ h.saved)
  have eq := mem.trans z336.mem
  refine ⟨_,w336.1 w,ret,ra,?_,fun q _ ns => by rw [eq,h.original q ns]⟩
  rw [status,z336.value,eq]
  apply failure bad
  intro j hj
  exact h.original _ (fun sk => (ha.2.stackApart _ sk).2.2 (inside he.outFit hj))

theorem emit (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 276 (finalIndex m a))
    (ok : Accepted m a) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (outputEvents e a) ∧
      Completed e m a f := by
  have ptr : s.reg 21 + (0#12).signExtend 64 = addr a.out := by
    change s.reg 21 + 0#64 = _
    rw [h.out,BitVec.add_zero]
  have can (q : Addr) (z : Within a.out 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q z).1
  obtain ⟨win,align,_⟩ := span he.outFit can (by decide) he.outAlign ptr
  have rt : Retired u s (sd 9 21 0) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 9 21 0 win align
  let c := store64Mem s.mem (addr a.out) (s.reg 9)
  have eq : effect s (sd 9 21 0) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 21 + (0#12).signExtend 64) (s.reg 9)} = _
    rw [ptr]
  have wr : Reference.ForkDataRoot.Wrote s.mem c a.out 8 (s.reg 9).toNat :=
    ⟨u64At_store64Mem _ _ _ he.outFit,store64Mem_outside _ _ _ he.outFit⟩
  obtain ⟨u280,s280,h280,w276,regs,write⟩ := putWord ha h.toReady (by decide) (by decide) (by decide) _
    (by cases a.preset <;> decide) (decode276 a.preset _ h.board) rt rfl eq (fun q hq => ha.2.dataApart q hq) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  have saved := h.saved.keep ha (f := s280.mem) (by decide) (fun q hq => write.frame q
    ((ha.2.stackApart _ (localByte ha (i := 80) (n := 88) (by decide) hq)).2.2))
  obtain ⟨u284,s284,h284,w280,z280⟩ := writeReg h280 (by decide) (by decide) (addi 10 0 0) (by cases a.preset <;> decide) (decode280 a.preset _ h280.board)
    (lantern_store_size.retireAddi _ _ h280.agree h280.board 10 0 0) rfl 10 (by decide) (s280.reg 0) (by change cpuPut (cpuAdvance s280 4) 10 (s280.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have held : Held e s280 := fun d hd => (regs d).trans (h.held d hd)
  obtain ⟨f,w,ret,ra,mem,status⟩ := finishOK ha h284 (held.put z280 (by decide)) (z280.mem.symm ▸ saved)
  refine ⟨_,(w276.join w280).1 w,ret,ra,?_,?_⟩
  · rw [status,z280.value,mem,z280.mem]
    apply success ok
    have fit : finalIndex m a < 2^64 := Nat.lt_trans (prefixBound _ ok.1 _) (GetRandaoMix.u64At_lt m _)
    rw [u64At,write.value,h.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro q nw ns
    rw [mem,z280.mem,write.frame q nw,h.original q ns]

end Lantern.Proofs.RISCV64.ShuffledIndex
