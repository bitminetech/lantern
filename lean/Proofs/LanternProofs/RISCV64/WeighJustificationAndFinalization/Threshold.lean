import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def thresholdLog (e : Env) (a : Args) : List Event := [
    rwEvent e 48 false (a.state+48) 8,
    quiet e 52,
    quiet e 56,
    quiet e 60,
    quiet e 64,
    rwEvent e 68 false (cell a 0) 8,
    quiet e 72,
    quiet e 76,
    quiet e 80,
    quiet e 84]


theorem runThreshold (ha : admitted e m a) (he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat)+a.left.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (orig : s.mem = m)
    (h : Ready e a.preset 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ v t, Ready e a.preset (if (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat) then 144 else 88) v t ∧
      Segment e u s v t (thresholdLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (0) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a) ∧
      t.reg 17 = addr (header a) := by
  let s48 := s
  have h48 : Ready e a.preset 48 u s48 := h
  have k48 : Held e s48 := keep
  have b48 : s48.mem = s.mem := rfl
  obtain ⟨u52,s52,h52,p48,z48⟩ := load8 h48 (by decide) (by decide)
    15 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [g10];apply plusAddr (y:=48);omega)
  have x48 : s52.reg 15 = addr (a.slot.toNat) :=
    z48.value.trans (congrArg addr (show readLE s48.mem (a.state+48) 8 = a.slot.toNat from by rw [b48,orig];exact he.slot))
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48]
  obtain ⟨u56,s56,h56,p52,z52⟩ := writeReg h52 (by decide) (by decide) (shift 15 15 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (lantern_store_size.retireSrl _ _ h52.agree h52.board 15 15 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 15 (by decide)
    (s52.reg 15 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have x52 : s56.reg 15 = addr (current a) := by rw [z52.value,x48,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,slotShift]
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52];exact b52
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (high 17 (if a.preset = .mainnet then 656 else 2))
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_validator_room.retireGpr h56.agree h56.board 4 _ 17 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 656 else 2) 17)) rfl 17 (by decide)
    ((((if a.preset = .mainnet then 656 else 2) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 17 = addr ((((if a.preset = .mainnet then 656 else 2) : BitVec 20).toNat * 4096)) := by rw [z56.value];generalize a.preset = pr;cases pr <;> rfl
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 17 17 (if a.preset = .mainnet then 360 else 2920))
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 17 17 (if a.preset = .mainnet then 360 else 2920)) rfl 17 (by decide)
    (s60.reg 17 + ((if a.preset = .mainnet then 360 else 2920) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 17 = addr (offset a.preset) := by rw [z60.value,x56];generalize a.preset = pr;cases pr <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 17 17 10 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 17 17 10) rfl 17 (by decide)
    (s64.reg 17 + s64.reg 10) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 17 = addr (header a) := by rw [z64.value,x60,z60.other 10 (by decide),z56.other 10 (by decide),z52.other 10 (by decide),z48.other 10 (by decide),g10];exact plusAddr (offset a.preset) (a.state) (header a) (by unfold header;omega)
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := load8 h68 (by decide) (by decide)
    16 (by decide) 17 0 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (cell a 0) (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 0 (by decide)).rd q hq))
    (by rw [x64];apply plusAddr (y:=0);unfold cell;omega)
  have x68 : s72.reg 16 = addr ((a.words 0).toNat) :=
    z68.value.trans (congrArg addr (show readLE s68.mem (cell a 0) 8 = (a.words 0).toNat from by rw [b68,orig];exact he.words 0 (by decide)))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (shift 16 16 1 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireSll _ _ h72.agree h72.board 16 16 1) rfl 16 (by decide)
    (s72.reg 16 <<< (1:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 16 = addr ((a.words 0).toNat*2) := by rw [z72.value,x68,leftShift]
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (.Make_instruction_I (.ITYPE (14,.Regidx 16,.Regidx 16,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_validator_room.retireGpr h76.agree h76.board 4 _ 16 _ (exec_ITYPE _ _ (h76.agree.regs.next _) 14 16 16 .ANDI)) rfl 16 (by decide)
    (s76.reg 16 &&& 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 16 = addr (shifted a) := by rw [z76.value,x72];exact andAddr ((a.words 0).toNat*2) 14
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := writeReg h80 (by decide) (by decide) (addi 12 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (lantern_store_size.retireAddi _ _ h80.agree h80.board 12 0 0) rfl 12 (by decide)
    (s80.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have x80 : s84.reg 12 = addr (0) := by rw [z80.value,show s80.reg 0 = 0 from rfl];rfl
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,m84,r84⟩ := jump84 h84 ((a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat)) (by rw [z80.other 5 (by decide),z76.other 5 (by decide),z72.other 5 (by decide),z68.other 5 (by decide),z64.other 5 (by decide),z60.other 5 (by decide),z56.other 5 (by decide),z52.other 5 (by decide),z48.other 5 (by decide),g5,z80.other 11 (by decide),z76.other 11 (by decide),z72.other 11 (by decide),z68.other 11 (by decide),z64.other 11 (by decide),z60.other 11 (by decide),z56.other 11 (by decide),z52.other 11 (by decide),z48.other 11 (by decide),g11,addrVal ok.1,addrVal ok.2])
  have k88 : Held e s88 := fun d hd ne => (r84 _).trans (k84 d hd ne)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  exact ⟨_,
    _,
    h88,
    (((((((((p48.join p52).join p56).join p60).join p64).join p68).join p72).join p76).join p80).join p84),
    b88,
    k88,
    (by rw [r84 10, z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), z52.other 10 (by decide), z48.other 10 (by decide), g10]),
    (by rw [r84 11, z80.other 11 (by decide), z76.other 11 (by decide), z72.other 11 (by decide), z68.other 11 (by decide), z64.other 11 (by decide), z60.other 11 (by decide), z56.other 11 (by decide), z52.other 11 (by decide), z48.other 11 (by decide), g11]),
    (by rw [r84 12, x80]),
    (by rw [r84 13, z80.other 13 (by decide), z76.other 13 (by decide), z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), z52.other 13 (by decide), z48.other 13 (by decide), g13]),
    (by rw [r84 14, z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), z56.other 14 (by decide), z52.other 14 (by decide), z48.other 14 (by decide), g14]),
    (by rw [r84 15, z80.other 15 (by decide), z76.other 15 (by decide), z72.other 15 (by decide), z68.other 15 (by decide), z64.other 15 (by decide), z60.other 15 (by decide), z56.other 15 (by decide), x52]),
    (by rw [r84 16, z80.other 16 (by decide), x76]),
    (by rw [r84 17, z80.other 17 (by decide), z76.other 17 (by decide), z72.other 17 (by decide), z68.other 17 (by decide), x64])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
