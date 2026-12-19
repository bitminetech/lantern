import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def loadLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 100 false (maskAddr a j) 8,
    quiet e 104]


theorem runLoad (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem)
    (hj : j < groups a.preset)
    (h : Ready e a.preset 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j 0)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j 0)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (loadLog e a j) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a j 0)) ∧
      t.reg 11 = addr (maskAddr a j) ∧
      t.reg 12 = addr (cell a (selected a (pos a j 0)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset - j) ∧
      t.reg 14 = addr (a.masks j) ∧
      t.reg 15 = addr (bits a.preset) := by
  let s100 := s
  have h100 : Ready e a.preset 100 u s100 := h
  have k100 : Held e s100 := keep
  have b100 : s100.mem = s.mem := rfl
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    14 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (maskAddr a j) (maskSpan he hj).fit (maskSpan he hj).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((maskSpan he hj).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x100 : s104.reg 14 = addr (a.masks j) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (maskAddr a j) 8 = a.masks j from by rw [b100];exact read.readMask he hj))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100]
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (addi 15 0 (if a.preset = .mainnet then 64 else 16))
    (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (lantern_store_size.retireAddi _ _ h104.agree h104.board 15 0 (if a.preset = .mainnet then 64 else 16)) rfl 15 (by decide)
    (s104.reg 0 + ((if a.preset = .mainnet then 64 else 16) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 15 = addr (bits a.preset) := by rw [z104.value,show s104.reg 0 = 0 from rfl];generalize a.preset = pr;cases pr <;> rfl
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  exact ⟨_,
    _,
    h108,
    (p100.join p104),
    b108,
    k108,
    (by rw [z104.other 10 (by decide), z100.other 10 (by decide), g10]),
    (by rw [z104.other 11 (by decide), z100.other 11 (by decide), g11]),
    (by rw [z104.other 12 (by decide), z100.other 12 (by decide), g12]),
    (by rw [z104.other 13 (by decide), z100.other 13 (by decide), g13]),
    (by rw [z104.other 16 (by decide), z100.other 16 (by decide), g16]),
    (by rw [z104.other 14 (by decide), x100]),
    x104⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
