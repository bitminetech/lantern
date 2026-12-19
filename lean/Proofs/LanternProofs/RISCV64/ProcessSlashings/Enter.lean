import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def enterLog (e : Env) (a : Args) : List Event := [
    rwEvent e 224 false (field a) 8,
    quiet e 228,
    rwEvent e 232 false (field a+8) 8,
    rwEvent e 236 false (field a+16) 8,
    quiet e 240,
    rwEvent e 244 false (a.state+48) 8,
    quiet e 248,
    quiet e 252,
    quiet e 256,
    quiet e 260]


theorem runEnter (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.mode 224 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode 264 v t ∧
      Segment e u s v t (enterLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a 0) ∧
      t.reg 14 = addr (a.validators-0) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a 0) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s224 := s
  have h224 : Ready e a.mode 224 u s224 := h
  have k224 : Held e s224 := keep
  have b224 : s224.mem = s.mem := rfl
  obtain ⟨u228,s228,h228,p224,z224⟩ := load8 h224 (by decide) (by decide)
    11 (by decide) 7 0 (by generalize a.mode = pr; cases pr <;> decide) (decode224 a.mode _ h224.board) (field a) (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide)).rd q hq))
    (by rw [g7];exact BitVec.add_zero _)
  have x224 : s228.reg 11 = addr (a.offset) :=
    z224.value.trans (congrArg addr (show readLE s224.mem (field a) 8 = a.offset from by rw [b224,orig];exact he.validators.offsetEq))
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : s228.mem = s.mem := by rw [m224]
  obtain ⟨u232,s232,h232,p228,z228⟩ := writeReg h228 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode228 a.mode _ h228.board) (lantern_store_size.retireAdd _ _ h228.agree h228.board 11 10 11) rfl 11 (by decide)
    (s228.reg 10 + s228.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have x228 : s232.reg 11 = addr (record a 0) := by rw [z228.value,z224.other 10 (by decide),g10,x224];exact plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega)
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228];exact b228
  obtain ⟨u236,s236,h236,p232,z232⟩ := load8 h232 (by decide) (by decide)
    14 (by decide) 7 8 (by generalize a.mode = pr; cases pr <;> decide) (decode232 a.mode _ h232.board) (field a+8) (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide)).rd q hq))
    (by rw [z228.other 7 (by decide),z224.other 7 (by decide),g7];apply plusAddr (y:=8);omega)
  have x232 : s236.reg 14 = addr (a.validators) :=
    z232.value.trans (congrArg addr (show readLE s232.mem (field a+8) 8 = a.validators from by rw [b232,orig];exact he.validators.countEq))
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : s236.mem = s.mem := by rw [m232];exact b232
  obtain ⟨u240,s240,h240,p236,z236⟩ := load8 h236 (by decide) (by decide)
    15 (by decide) 7 16 (by generalize a.mode = pr; cases pr <;> decide) (decode236 a.mode _ h236.board) (field a+16) (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=16) (by decide)).rd q hq))
    (by rw [z232.other 7 (by decide),z228.other 7 (by decide),z224.other 7 (by decide),g7];apply plusAddr (y:=16);omega)
  have x236 : s240.reg 15 = addr (a.start) :=
    z236.value.trans (congrArg addr (show readLE s236.mem (field a+16) 8 = a.start from by rw [b236,orig];exact he.balanceOffset))
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236];exact b236
  obtain ⟨u244,s244,h244,p240,z240⟩ := writeReg h240 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode240 a.mode _ h240.board) (lantern_store_size.retireAdd _ _ h240.agree h240.board 15 10 15) rfl 15 (by decide)
    (s240.reg 10 + s240.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have x240 : s244.reg 15 = addr (cell a 0) := by rw [z240.value,z236.other 10 (by decide),z232.other 10 (by decide),z228.other 10 (by decide),z224.other 10 (by decide),g10,x236];exact plusAddr (a.state) (a.start) (cell a 0) (by unfold cell;omega)
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : s244.mem = s.mem := by rw [m240];exact b240
  obtain ⟨u248,s248,h248,p244,z244⟩ := load8 h244 (by decide) (by decide)
    10 (by decide) 10 48 (by generalize a.mode = pr; cases pr <;> decide) (decode244 a.mode _ h244.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z240.other 10 (by decide),z236.other 10 (by decide),z232.other 10 (by decide),z228.other 10 (by decide),z224.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x244 : s248.reg 10 = addr (a.slot.toNat) :=
    z244.value.trans (congrArg addr (show readLE s244.mem (a.state+48) 8 = a.slot.toNat from by rw [b244,orig];exact he.validators.slotEq))
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244];exact b244
  obtain ⟨u252,s252,h252,p248,z248⟩ := writeReg h248 (by decide) (by decide) (shift 10 10 (if a.mode.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode248 a.mode _ h248.board) (lantern_store_size.retireSrl _ _ h248.agree h248.board 10 10 ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 10 (by decide)
    (s248.reg 10 >>> ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have x248 : s252.reg 10 = addr (current a) := by rw [z248.value,x244,show ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset by generalize a.mode = pr;cases pr <;> rfl,modePreset,unitShift a a.slot.toNat_lt];rfl
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : s252.mem = s.mem := by rw [m248];exact b248
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (high 5 (match a.mode with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0))
    (by generalize a.mode = pr; cases pr <;> decide) (decode252 a.mode _ h252.board) (lantern_validator_room.retireGpr h252.agree h252.board 4 _ 5 _ (run_UTYPE_LUI _ (match a.mode with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 5)) rfl 5 (by decide)
    ((((match a.mode with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 5 = addr ((((match a.mode with | .phase0 => 1 | .altair => 1 | .bellatrix => 1 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) : BitVec 20).toNat * 4096)) := by rw [z252.value];generalize a.mode = pr;cases pr <;> rfl
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252];exact b252
  obtain ⟨u260,s260,h260,p256,z256⟩ := writeReg h256 (by decide) (by decide) (addi 5 5 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32))
    (by generalize a.mode = pr; cases pr <;> decide) (decode256 a.mode _ h256.board) (lantern_store_size.retireAddi _ _ h256.agree h256.board 5 5 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32)) rfl 5 (by decide)
    (s256.reg 5 + ((match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 0 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  have x256 : s260.reg 5 = addr (window a.preset / 2) := by rw [z256.value,x252];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (alu 10 10 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode260 a.mode _ h260.board) (lantern_store_size.retireAdd _ _ h260.agree h260.board 10 10 5) rfl 10 (by decide)
    (s260.reg 10 + s260.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 10 = addr (due a) := by rw [z260.value,z256.other 10 (by decide),z252.other 10 (by decide),x248,x256];exact plusAddr (current a) (window a.preset / 2) (due a) (by unfold due;omega)
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260];exact b260
  exact ⟨_,
    _,
    h264,
    (((((((((p224.join p228).join p232).join p236).join p240).join p244).join p248).join p252).join p256).join p260),
    b264,
    k264,
    (by rw [z260.other 13 (by decide), z256.other 13 (by decide), z252.other 13 (by decide), z248.other 13 (by decide), z244.other 13 (by decide), z240.other 13 (by decide), z236.other 13 (by decide), z232.other 13 (by decide), z228.other 13 (by decide), z224.other 13 (by decide), g13]),
    (by rw [z260.other 11 (by decide), z256.other 11 (by decide), z252.other 11 (by decide), z248.other 11 (by decide), z244.other 11 (by decide), z240.other 11 (by decide), z236.other 11 (by decide), z232.other 11 (by decide), x228]),
    (by rw [z260.other 14 (by decide),z256.other 14 (by decide),z252.other 14 (by decide),z248.other 14 (by decide),z244.other 14 (by decide),z240.other 14 (by decide),z236.other 14 (by decide),x232];rfl),
    x260,
    (by rw [z260.other 15 (by decide), z256.other 15 (by decide), z252.other 15 (by decide), z248.other 15 (by decide), z244.other 15 (by decide), x240]),
    (by rw [z260.other 16 (by decide), z256.other 16 (by decide), z252.other 16 (by decide), z248.other 16 (by decide), z244.other 16 (by decide), z240.other 16 (by decide), z236.other 16 (by decide), z232.other 16 (by decide), z228.other 16 (by decide), z224.other 16 (by decide), g16]),
    (by rw [z260.other 17 (by decide), z256.other 17 (by decide), z252.other 17 (by decide), z248.other 17 (by decide), z244.other 17 (by decide), z240.other 17 (by decide), z236.other 17 (by decide), z232.other 17 (by decide), z228.other 17 (by decide), z224.other 17 (by decide), g17]),
    (by rw [z260.other 28 (by decide), z256.other 28 (by decide), z252.other 28 (by decide), z248.other 28 (by decide), z244.other 28 (by decide), z240.other 28 (by decide), z236.other 28 (by decide), z232.other 28 (by decide), z228.other 28 (by decide), z224.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
