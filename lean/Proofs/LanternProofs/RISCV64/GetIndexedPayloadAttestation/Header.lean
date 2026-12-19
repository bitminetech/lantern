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
def headerLog (e : Env) (a : Args) : List Event := [
    quiet e 156,
    rwEvent e 160 true (a.out+8) 8]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e a.preset 156 u s)
    (keep : Held e s)
    (g11 : s.reg 11 = addr (body a))
    (g12 : s.reg 12 = addr (cell a (signers a).length))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 164 v t ∧
      Segment e u s v t (headerLog e a) ∧
      Wrote s.mem t.mem (a.out+8) 8 (168) ∧
      Held e t ∧
      t.reg 11 = addr (body a) ∧
      t.reg 12 = addr (cell a (signers a).length) ∧
      t.reg 13 = addr (a.out) := by
  let s156 := s
  have h156 : Ready e a.preset 156 u s156 := h
  have k156 : Held e s156 := keep
  have b156 : s156.mem = s.mem := rfl
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (addi 5 0 168)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_store_size.retireAddi _ _ h156.agree h156.board 5 0 168) rfl 5 (by decide)
    (s156.reg 0 + (168 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 5 = addr (168) := by rw [z156.value,show s156.reg 0 = 0 from rfl];rfl
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156]
  obtain ⟨u164,s164,h164,p160,r160,wr160⟩ := storeOutput ha h160 (by decide) (by decide)
    5 13 8 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board)
    (fixedSpan he en hit (off:=8) (by decide)).fit ((fixedSpan he en hit (off:=8) (by decide)).aligned) (by rw [z156.other 13 (by decide),g13];apply plusAddr (y:=8);omega)
    (fixedSpan he en hit (off:=8) (by decide)).wr (x:=168) x156 (by decide)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  rw [b160] at wr160
  have b164 := wr160
  exact ⟨_,
    _,
    h164,
    (p156.join p160),
    b164,
    k164,
    (by rw [r160 11, z156.other 11 (by decide), g11]),
    (by rw [r160 12, z156.other 12 (by decide), g12]),
    (by rw [r160 13, z156.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
