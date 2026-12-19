import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def countLog (e : Env) (a : Args) : List Event := [
    rwEvent e 16 false (a.store+288) 8,
    quiet e 20]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 16 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g14 : s.reg 14 = addr (a.nodes)) :
    ∃ v t, Ready e a.preset (if a.validators < a.count then 408 else 24) v t ∧
      Segment e u s v t (countLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 14 = addr (a.nodes) := by
  let s16 := s
  have h16 : Ready e a.preset 16 u s16 := h
  have k16 : Held e s16 := keep
  have b16 : s16.mem = s.mem := rfl
  obtain ⟨u20,s20,h20,p16,z16⟩ := load8 h16 (by decide) (by decide)
    17 (by decide) 10 288 (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (a.store+288) (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=288) (by decide) (by decide)).rd q hq))
    (by rw [g10];apply plusAddr (y:=288);omega)
  have x16 : s20.reg 17 = addr (a.count) :=
    z16.value.trans (congrArg addr (show readLE s16.mem (a.store+288) 8 = a.count from by rw [b16,orig];exact he.count))
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16]
  obtain ⟨u24,s24,h24,p20,m20,r20⟩ := jump20 h20 (a.validators < a.count) (by rw [z16.other 15 (by decide),g15,x16,addrVal (by have := bounds he;omega : a.validators < 2^64),addrVal (by have := bounds he;omega : a.count < 2^64)])
  have k24 : Held e s24 := fun d hd ne => (r20 _).trans (k20 d hd ne)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  exact ⟨_,
    _,
    h24,
    (p16.join p20),
    b24,
    k24,
    (by rw [r20 10, z16.other 10 (by decide), g10]),
    (by rw [r20 12, z16.other 12 (by decide), g12]),
    (by rw [r20 15, z16.other 15 (by decide), g15]),
    (by rw [r20 14, z16.other 14 (by decide), g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
