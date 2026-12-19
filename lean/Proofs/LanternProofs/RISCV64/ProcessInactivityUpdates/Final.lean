import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def finalLog (e : Env) (a : Args) : List Event := [
    quiet e 60,
    quiet e 64,
    quiet e 68,
    rwEvent e 72 false (flagsField a+120) 8,
    quiet e 76,
    quiet e 80]


theorem runFinal (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 60 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a)) :
    ∃ v t, Ready e a.preset (if a.finalized.toNat < current a then 92 else 84) v t ∧
      Segment e u s v t (finalLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.config) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 12 = addr (0) ∧
      t.reg 28 = addr (flagsField a) ∧
      t.reg 5 = addr (a.finalized.toNat) := by
  let s60 := s
  have h60 : Ready e a.preset 60 u s60 := h
  have k60 : Held e s60 := keep
  have b60 : s60.mem = s.mem := rfl
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (high 28 (if a.preset = .mainnet then 656 else 2))
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_validator_room.retireGpr h60.agree h60.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 656 else 2) 28)) rfl 28 (by decide)
    ((((if a.preset = .mainnet then 656 else 2) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 28 = addr (if a.preset = .mainnet then 0x290000 else 0x2000) := by rw [z60.value];cases a.preset <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60]
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (addi 28 28 (if a.preset = .mainnet then 328 else 2888))
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAddi _ _ h64.agree h64.board 28 28 (if a.preset = .mainnet then 328 else 2888)) rfl 28 (by decide)
    (s64.reg 28 + ((if a.preset = .mainnet then 328 else 2888) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 28 = addr (flagsOffset a.preset) := by rw [z64.value,x60];cases a.preset <;> rfl
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (lantern_store_size.retireAdd _ _ h68.agree h68.board 28 10 28) rfl 28 (by decide)
    (s68.reg 10 + s68.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 28 = addr (flagsField a) := by rw [z68.value,z64.other 10 (by decide),z60.other 10 (by decide),g10,x64];exact (BitVec.ofNat_add (a.state) (flagsOffset a.preset)).symm
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := load8 h72 (by decide) (by decide)
    5 (by decide) 28 120 (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (flagsField a+120) (flagsSpan he (off:=120) (by decide)).fit (flagsSpan he (off:=120) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagsSpan he (off:=120) (by decide)).rd q hq))
    (by rw [x68];exact (BitVec.ofNat_add (flagsField a) 120).symm)
  have x72 : s76.reg 5 = addr (a.finalized.toNat) :=
    z72.value.trans (congrArg addr (show readLE s72.mem (flagsField a+120) 8 = a.finalized.toNat from by rw [b72];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=120) (by decide)).toInput).trans he.final))
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 12 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 12 0 0) rfl 12 (by decide)
    (s76.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 12 = addr (0) := by rw [z76.value,show s76.reg 0 = 0 from rfl];rfl
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,m80,r80⟩ := jump80 h80 (a.finalized.toNat < current a) (by rw [z76.other 5 (by decide),x72,z76.other 14 (by decide),z72.other 14 (by decide),z68.other 14 (by decide),z64.other 14 (by decide),z60.other 14 (by decide),g14,addrVal a.finalized.toNat_lt,addrVal (currentLt a)])
  have k84 : Held e s84 := fun d hd ne => (r80 _).trans (k80 d hd ne)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  exact ⟨_,
    _,
    h84,
    (((((p60.join p64).join p68).join p72).join p76).join p80),
    b84,
    k84,
    (by rw [r80 10, z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), g10]),
    (by rw [r80 11, z76.other 11 (by decide), z72.other 11 (by decide), z68.other 11 (by decide), z64.other 11 (by decide), z60.other 11 (by decide), g11]),
    (by rw [r80 13, z76.other 13 (by decide), z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), g13]),
    (by rw [r80 17, z76.other 17 (by decide), z72.other 17 (by decide), z68.other 17 (by decide), z64.other 17 (by decide), z60.other 17 (by decide), g17]),
    (by rw [r80 7, z76.other 7 (by decide), z72.other 7 (by decide), z68.other 7 (by decide), z64.other 7 (by decide), z60.other 7 (by decide), g7]),
    (by rw [r80 14, z76.other 14 (by decide), z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), g14]),
    (by rw [r80 12, x76]),
    (by rw [r80 28, z76.other 28 (by decide), z72.other 28 (by decide), x68]),
    (by rw [r80 5, z76.other 5 (by decide), x72])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
