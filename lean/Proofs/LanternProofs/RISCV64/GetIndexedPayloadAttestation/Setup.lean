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
def setupLog (e : Env) (_a : Args) : List Event := [
    quiet e 56,
    quiet e 60,
    quiet e 64,
    quiet e 68,
    quiet e 72,
    quiet e 76,
    quiet e 80,
    quiet e 84,
    quiet e 88,
    quiet e 92,
    quiet e 96]


theorem runSetup (_ha : admitted e m a) (he : Entry m a)
    (hit : available a)
    (h : Ready e a.preset 56 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.vote))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (a.requested))
    (g17 : s.reg 17 = addr (delta a)) :
    ∃ v t, Ready e a.preset 100 v t ∧
      Segment e u s v t (setupLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (seat a (0)) ∧
      t.reg 11 = addr (maskAddr a 0) ∧
      t.reg 12 = addr (cell a (selected a (0)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset-0) := by
  let s56 := s
  have h56 : Ready e a.preset 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : s56.mem = s.mem := rfl
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (shift 17 17 (if a.preset = .mainnet then 5 else 3) .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_store_size.retireSll _ _ h56.agree h56.board 17 17 (if a.preset = .mainnet then 5 else 3)) rfl 17 (by decide)
    (s56.reg 17 <<< ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 17 = addr (highPart a) := by rw [z56.value,g17];exact Eq.trans (show _ = addr (delta a) <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl) (highEq a)
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56]
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (.Make_instruction_I (.ITYPE ((if a.preset = .mainnet then 31 else 7),.Regidx 14,.Regidx 14,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_validator_room.retireGpr h60.agree h60.board 4 _ 14 _ (exec_ITYPE _ s60 (h60.agree.regs.next _) (if a.preset = .mainnet then 31 else 7) 14 14 .ANDI)) rfl 14 (by decide)
    (s60.reg 14 &&& ((if a.preset = .mainnet then 31 else 7) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 14 = addr (lowPart a) := by rw [z60.value,z56.other 14 (by decide),g14];exact Eq.trans (show _ = addr (a.requested) &&& addr (slotsPerEpoch a.preset-1) by generalize a.preset = pr;cases pr <;> rfl) (lowEq a)
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 17 17 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 17 17 14) rfl 17 (by decide)
    (s64.reg 17 + s64.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 17 = addr (index a) := by rw [z64.value,z60.other 17 (by decide),x56,x60];exact joinEq he hit
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (shift 17 17 (if a.preset = .mainnet then 12 else 7) .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (lantern_store_size.retireSll _ _ h68.agree h68.board 17 17 (if a.preset = .mainnet then 12 else 7)) rfl 17 (by decide)
    (s68.reg 17 <<< ((if a.preset = .mainnet then 12 else 7) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 17 = addr (index a * width a.preset) := by rw [z68.value,x64];exact Eq.trans (show _ = addr (index a) <<< Lantern.Reference.GetPtc.shift a.preset by generalize a.preset = pr;cases pr <;> rfl) (Lantern.Reference.GetPtc.scaleEq (query a) (index a))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (high 15 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_validator_room.retireGpr h72.agree h72.board 4 _ 15 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 15)) rfl 15 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 15 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z72.value];generalize a.preset = pr;cases pr <;> rfl
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 15 15 (if a.preset = .mainnet then 1856 else 3400))
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 15 15 (if a.preset = .mainnet then 1856 else 3400)) rfl 15 (by decide)
    (s76.reg 15 + ((if a.preset = .mainnet then 1856 else 3400) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 15 = addr (GetPtc.start a.preset) := by rw [z76.value,x72];generalize a.preset = pr;cases pr <;> rfl
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := writeReg h80 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (lantern_store_size.retireAdd _ _ h80.agree h80.board 15 10 15) rfl 15 (by decide)
    (s80.reg 10 + s80.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have x80 : s84.reg 15 = addr (a.state+GetPtc.start a.preset) := by rw [z80.value,z76.other 10 (by decide),z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),g10,x76];exact plusAddr _ _ _ rfl
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (alu 15 15 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireAdd _ _ h84.agree h84.board 15 15 17) rfl 15 (by decide)
    (s84.reg 15 + s84.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 15 = addr (seat a 0) := by rw [z84.value,x80,z80.other 17 (by decide),z76.other 17 (by decide),z72.other 17 (by decide),x68];exact plusAddr _ _ _ (by simp [seat,GetPtc.row,query])
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 10 15 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 10 15 0) rfl 10 (by decide)
    (s88.reg 15 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 10 = addr (seat a 0) := by rw [z88.value,x84];exact BitVec.add_zero _
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88];exact b88
  obtain ⟨u96,s96,h96,p92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 12 13 168)
    (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (lantern_store_size.retireAddi _ _ h92.agree h92.board 12 13 168) rfl 12 (by decide)
    (s92.reg 13 + (168 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have x92 : s96.reg 12 = addr (a.out+168) := by rw [z92.value,z88.other 13 (by decide),z84.other 13 (by decide),z80.other 13 (by decide),z76.other 13 (by decide),z72.other 13 (by decide),z68.other 13 (by decide),z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact plusAddr _ 168 _ rfl
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  obtain ⟨u100,s100,h100,p96,z96⟩ := writeReg h96 (by decide) (by decide) (addi 16 0 (if a.preset = .mainnet then 8 else 1))
    (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (lantern_store_size.retireAddi _ _ h96.agree h96.board 16 0 (if a.preset = .mainnet then 8 else 1)) rfl 16 (by decide)
    (s96.reg 0 + ((if a.preset = .mainnet then 8 else 1) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have x96 : s100.reg 16 = addr (groups a.preset) := by rw [z96.value,show s96.reg 0 = 0 from rfl];generalize a.preset = pr;cases pr <;> rfl
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  exact ⟨_,
    _,
    h100,
    ((((((((((p56.join p60).join p64).join p68).join p72).join p76).join p80).join p84).join p88).join p92).join p96),
    b100,
    k100,
    (by rw [z96.other 10 (by decide),z92.other 10 (by decide),x88]),
    (by rw [z96.other 11 (by decide),z92.other 11 (by decide),z88.other 11 (by decide),z84.other 11 (by decide),z80.other 11 (by decide),z76.other 11 (by decide),z72.other 11 (by decide),z68.other 11 (by decide),z64.other 11 (by decide),z60.other 11 (by decide),z56.other 11 (by decide),g11];rfl),
    (by rw [z96.other 12 (by decide),x92];rfl),
    (by rw [z96.other 13 (by decide), z92.other 13 (by decide), z88.other 13 (by decide), z84.other 13 (by decide), z80.other 13 (by decide), z76.other 13 (by decide), z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), g13]),
    (by rw [x96];rfl)⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
