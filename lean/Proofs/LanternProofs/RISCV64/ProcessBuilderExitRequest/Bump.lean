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

def bumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    quiet e 212,
    quiet e 216,
    quiet e 220]


theorem runBump (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.bump false idx pos acc))
    (_orig : s.mem = m)
    (h : Ready e a.preset 212 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.state+a.start+40*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.count-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset 188 v t ∧
      Segment e u s v t (bumpLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.state+a.start+40*(pos+1)) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.count-(pos+1)) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc) := by
  let s212 := s
  have h212 : Ready e a.preset 212 u s212 := h
  have k212 : Held e s212 := keep
  have b212 : s212.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  obtain ⟨u216,s216,h216,p212,z212⟩ := writeReg h212 (by decide) (by decide) (addi 11 11 40)
    (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (lantern_store_size.retireAddi _ _ h212.agree h212.board 11 11 40) rfl 11 (by decide)
    (s212.reg 11 + (40 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have x212 : s216.reg 11 = addr (a.state+a.start+40*pos+40) := by rw [z212.value,g11];exact (plusAddr _ 40 _ rfl)
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212]
  obtain ⟨u220,s220,h220,p216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 13 13 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode216 a.preset _ h216.board) (lantern_store_size.retireAddi _ _ h216.agree h216.board 13 13 4095) rfl 13 (by decide)
    (s216.reg 13 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have x216 : s220.reg 13 = addr (a.count-(pos+1)) := by rw [z216.value,z212.other 13 (by decide),g13];rw [← decLeft hj,BitVec.sub_eq_add_neg];rfl
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  obtain ⟨u224,s224,h224,p220,m220,r220⟩ := jump220 h220
  have k224 : Held e s224 := fun d hd ne => (r220 _).trans (k220 d hd ne)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  exact ⟨_,
    _,
    h224,
    ((p212.join p216).join p220),
    b224,
    k224,
    (by rw [r220 10, z216.other 10 (by decide), z212.other 10 (by decide), g10]),
    (by rw [r220 11,z216.other 11 (by decide),x212];apply congrArg addr;omega),
    (by rw [r220 12, z216.other 12 (by decide), z212.other 12 (by decide), g12]),
    (by rw [r220 13, x216]),
    (by rw [r220 14, z216.other 14 (by decide), z212.other 14 (by decide), g14]),
    (by rw [r220 15, z216.other 15 (by decide), z212.other 15 (by decide), g15]),
    (by rw [r220 16, z216.other 16 (by decide), z212.other 16 (by decide), g16]),
    (by rw [r220 17, z216.other 17 (by decide), z212.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
