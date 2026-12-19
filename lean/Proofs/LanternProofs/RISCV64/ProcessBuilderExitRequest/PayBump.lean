import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def paybumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    quiet e 260,
    quiet e 264,
    quiet e 268]


theorem runPayBump (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc))
    (_orig : s.mem = m)
    (h : Ready e a.preset 260 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (payBase a+56*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (length a-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if pos+1 ≠ length a then 240 else 272) v t ∧
      Segment e u s v t (paybumpLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (payBase a+56*(pos+1)) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (length a-(pos+1)) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc) := by
  let s260 := s
  have h260 : Ready e a.preset 260 u s260 := h
  have k260 : Held e s260 := keep
  have b260 : s260.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (addi 11 11 56)
    (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board) (lantern_store_size.retireAddi _ _ h260.agree h260.board 11 11 56) rfl 11 (by decide)
    (s260.reg 11 + (56 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 11 = addr (payBase a+56*pos+56) := by rw [z260.value,g11];exact (plusAddr _ 56 _ rfl)
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260]
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (addi 13 13 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (lantern_store_size.retireAddi _ _ h264.agree h264.board 13 13 4095) rfl 13 (by decide)
    (s264.reg 13 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 13 = addr (length a-(pos+1)) := by rw [z264.value,z260.other 13 (by decide),g13];rw [← decLeft hj,BitVec.sub_eq_add_neg];rfl
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264];exact b264
  obtain ⟨u272,s272,h272,p268,m268,r268⟩ := jump268 h268 (pos+1 ≠ length a) (by rw [x264,show s268.reg 0 = 0 from rfl];exact not_congr ((addrZero (d:=length a-(pos+1)) (by have := bounds he;omega)).trans (by omega)))
  have k272 : Held e s272 := fun d hd ne => (r268 _).trans (k268 d hd ne)
  have b272 : s272.mem = s.mem := by rw [m268];exact b268
  exact ⟨_,
    _,
    h272,
    ((p260.join p264).join p268),
    b272,
    k272,
    (by rw [r268 10, z264.other 10 (by decide), z260.other 10 (by decide), g10]),
    (by rw [r268 11,z264.other 11 (by decide),x260];apply congrArg addr;omega),
    (by rw [r268 12, z264.other 12 (by decide), z260.other 12 (by decide), g12]),
    (by rw [r268 13, x264]),
    (by rw [r268 14, z264.other 14 (by decide), z260.other 14 (by decide), g14]),
    (by rw [r268 15, z264.other 15 (by decide), z260.other 15 (by decide), g15]),
    (by rw [r268 16, z264.other 16 (by decide), z260.other 16 (by decide), g16]),
    (by rw [r268 17, z264.other 17 (by decide), z260.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
