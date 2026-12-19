import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def epochLog (e : Env) (a : Args) : List Event := [
    rwEvent e 48 false (a.bitPtr) 8,
    rwEvent e 52 false (a.epochPtr) 8,
    quiet e 56,
    quiet e 60,
    quiet e 64,
    rwEvent e 68 false (a.state+48) 8,
    quiet e 72,
    quiet e 76]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (h : Ready e a.preset 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.bitPtr))
    (g12 : s.reg 12 = addr (a.epochPtr))
    (_g13 : s.reg 13 = addr (a.scratch))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a)) :
    ∃ v t, Ready e a.preset (if a.epoch = current a then 100 else 80) v t ∧
      Segment e u s v t (epochLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (flagsField a) ∧
      t.reg 5 = addr (current a) := by
  let s48 := s
  have h48 : Ready e a.preset 48 u s48 := h
  have k48 : Held e s48 := keep
  have b48 : s48.mem = s.mem := rfl
  obtain ⟨u52,s52,h52,p48,z48⟩ := load8 h48 (by decide) (by decide)
    13 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (a.bitPtr) (bitSpan he).fit (bitSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((bitSpan he).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x48 : s52.reg 13 = addr (a.bit) :=
    z48.value.trans (congrArg addr (show readLE s48.mem (a.bitPtr) 8 = a.bit from by rw [b48];exact (read.read he (bitSpan he).toInput).trans he.flag))
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48]
  obtain ⟨u56,s56,h56,p52,z52⟩ := load8 h52 (by decide) (by decide)
    12 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (a.epochPtr) (epochSpan he).fit (epochSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((epochSpan he).rd q hq))
    (by rw [z48.other 12 (by decide),g12];exact BitVec.add_zero _)
  have x52 : s56.reg 12 = addr (a.epoch) :=
    z52.value.trans (congrArg addr (show readLE s52.mem (a.epochPtr) 8 = a.epoch from by rw [b52];exact (read.read he (epochSpan he).toInput).trans he.request))
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52];exact b52
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (high 7 (if a.preset = .mainnet then 656 else 2))
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_validator_room.retireGpr h56.agree h56.board 4 _ 7 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 656 else 2) 7)) rfl 7 (by decide)
    ((((if a.preset = .mainnet then 656 else 2) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 7 = addr (if a.preset = .mainnet then 0x290000 else 0x2000) := by rw [z56.value];cases a.preset <;> rfl
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 7 7 (if a.preset = .mainnet then 328 else 2888))
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 7 7 (if a.preset = .mainnet then 328 else 2888)) rfl 7 (by decide)
    (s60.reg 7 + ((if a.preset = .mainnet then 328 else 2888) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 7 = addr (flagsOffset a.preset) := by rw [z60.value,x56];cases a.preset <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 7 10 7) rfl 7 (by decide)
    (s64.reg 10 + s64.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 7 = addr (flagsField a) := by rw [z64.value,z60.other 10 (by decide),z56.other 10 (by decide),z52.other 10 (by decide),z48.other 10 (by decide),g10,x60];exact (BitVec.ofNat_add (a.state) (flagsOffset a.preset)).symm
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := load8 h68 (by decide) (by decide)
    5 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),z52.other 10 (by decide),z48.other 10 (by decide),g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x68 : s72.reg 5 = addr (a.slot) :=
    z68.value.trans (congrArg addr (show readLE s68.mem (a.state+48) 8 = a.slot from by rw [b68];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireSrl _ _ h72.agree h72.board 5 5 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 5 (by decide)
    (s72.reg 5 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 5 = addr (current a) := by rw [z72.value,x68,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl,clockShift he]
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,m76,r76⟩ := jump76 h76 (a.epoch = current a) (by rw [z72.other 12 (by decide),z68.other 12 (by decide),z64.other 12 (by decide),z60.other 12 (by decide),z56.other 12 (by decide),x52,x72];exact (sameAddr he.epochLt (currentLt he)))
  have k80 : Held e s80 := fun d hd ne => (r76 _).trans (k76 d hd ne)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  exact ⟨_,
    _,
    h80,
    (((((((p48.join p52).join p56).join p60).join p64).join p68).join p72).join p76),
    b80,
    k80,
    (by rw [r76 10, z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), z52.other 10 (by decide), z48.other 10 (by decide), g10]),
    (by rw [r76 12, z72.other 12 (by decide), z68.other 12 (by decide), z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), x52]),
    (by rw [r76 13, z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), z52.other 13 (by decide), x48]),
    (by rw [r76 14, z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), z56.other 14 (by decide), z52.other 14 (by decide), z48.other 14 (by decide), g14]),
    (by rw [r76 15, z72.other 15 (by decide), z68.other 15 (by decide), z64.other 15 (by decide), z60.other 15 (by decide), z56.other 15 (by decide), z52.other 15 (by decide), z48.other 15 (by decide), g15]),
    (by rw [r76 6, z72.other 6 (by decide), z68.other 6 (by decide), z64.other 6 (by decide), z60.other 6 (by decide), z56.other 6 (by decide), z52.other 6 (by decide), z48.other 6 (by decide), g6]),
    (by rw [r76 7, z72.other 7 (by decide), z68.other 7 (by decide), x64]),
    (by rw [r76 5, x72])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
