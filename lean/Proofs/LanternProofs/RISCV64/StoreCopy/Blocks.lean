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
def blocksLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.room) 8,
    rwEvent e 4 false (a.room+8) 8,
    rwEvent e 8 false (a.store+272) 8,
    quiet e 12]


theorem runBlocks (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g11 : s.reg 11 = addr (a.room))
    (g12 : s.reg 12 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if a.nodes < a.blocks then 408 else 16) v t ∧
      Segment e u s v t (blocksLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 14 = addr (a.nodes) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    14 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (a.room) ((roomSpan he).1).fit ((roomSpan he).1).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (((roomSpan he).1).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x0 : s4.reg 14 = addr (a.nodes) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.room) 8 = a.nodes from by rw [b0,orig];exact he.nodes))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := load8 h4 (by decide) (by decide)
    15 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (a.room+8) ((roomSpan he).2).fit ((roomSpan he).2).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (((roomSpan he).2).rd q hq))
    (by rw [z0.other 11 (by decide),g11];apply plusAddr (y:=8);omega)
  have x4 : s8.reg 15 = addr (a.validators) :=
    z4.value.trans (congrArg addr (show readLE s4.mem (a.room+8) 8 = a.validators from by rw [b4,orig];exact he.validators))
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := load8 h8 (by decide) (by decide)
    17 (by decide) 10 272 (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (a.store+272) (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=272) (by decide) (by decide)).rd q hq))
    (by rw [z4.other 10 (by decide),z0.other 10 (by decide),g10];apply plusAddr (y:=272);omega)
  have x8 : s12.reg 17 = addr (a.blocks) :=
    z8.value.trans (congrArg addr (show readLE s8.mem (a.store+272) 8 = a.blocks from by rw [b8,orig];exact he.blocks))
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,m12,r12⟩ := jump12 h12 (a.nodes < a.blocks) (by rw [z8.other 14 (by decide),z4.other 14 (by decide),x0,x8,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (by have := bounds he;omega : a.blocks < 2^64)])
  have k16 : Held e s16 := fun d hd ne => (r12 _).trans (k12 d hd ne)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  exact ⟨_,
    _,
    h16,
    (((p0.join p4).join p8).join p12),
    b16,
    k16,
    (by rw [r12 10, z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r12 12, z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [r12 15, z8.other 15 (by decide), x4]),
    (by rw [r12 14, z8.other 14 (by decide), z4.other 14 (by decide), x0])⟩

end Lantern.Proofs.RISCV64.StoreCopy
