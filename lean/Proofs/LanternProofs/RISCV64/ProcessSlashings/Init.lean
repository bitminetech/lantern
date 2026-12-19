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
def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 32 false (field a) 8,
    quiet e 36,
    rwEvent e 40 false (a.state+48) 8,
    quiet e 44,
    quiet e 48]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.mode 32 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators)) :
    ∃ v t, Ready e a.mode 52 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators-0) ∧
      t.reg 11 = addr (record a 0) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (0) := by
  let s32 := s
  have h32 : Ready e a.mode 32 u s32 := h
  have k32 : Held e s32 := keep
  have b32 : s32.mem = s.mem := rfl
  obtain ⟨u36,s36,h36,p32,z32⟩ := load8 h32 (by decide) (by decide)
    11 (by decide) 7 0 (by generalize a.mode = pr; cases pr <;> decide) (decode32 a.mode _ h32.board) (field a) (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide)).rd q hq))
    (by rw [g7];exact BitVec.add_zero _)
  have x32 : s36.reg 11 = addr (a.offset) :=
    z32.value.trans (congrArg addr (show readLE s32.mem (field a) 8 = a.offset from by rw [b32,orig];exact he.validators.offsetEq))
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32]
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode36 a.mode _ h36.board) (lantern_store_size.retireAdd _ _ h36.agree h36.board 11 10 11) rfl 11 (by decide)
    (s36.reg 10 + s36.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 11 = addr (record a 0) := by rw [z36.value,z32.other 10 (by decide),g10,x32];exact plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega)
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := load8 h40 (by decide) (by decide)
    12 (by decide) 10 48 (by generalize a.mode = pr; cases pr <;> decide) (decode40 a.mode _ h40.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z36.other 10 (by decide),z32.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x40 : s44.reg 12 = addr (a.slot.toNat) :=
    z40.value.trans (congrArg addr (show readLE s40.mem (a.state+48) 8 = a.slot.toNat from by rw [b40,orig];exact he.validators.slotEq))
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (shift 12 12 (if a.mode.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode44 a.mode _ h44.board) (lantern_store_size.retireSrl _ _ h44.agree h44.board 12 12 ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 12 (by decide)
    (s44.reg 12 >>> ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 12 = addr (current a) := by rw [z44.value,x40,show ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset by generalize a.mode = pr;cases pr <;> rfl,modePreset,unitShift a a.slot.toNat_lt];rfl
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,z48⟩ := writeReg h48 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode48 a.mode _ h48.board) (lantern_store_size.retireAddi _ _ h48.agree h48.board 17 0 0) rfl 17 (by decide)
    (s48.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have x48 : s52.reg 17 = addr (0) := by rw [z48.value,show s48.reg 0 = 0 from rfl];rfl
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48];exact b48
  exact ⟨_,
    _,
    h52,
    ((((p32.join p36).join p40).join p44).join p48),
    b52,
    k52,
    (by rw [z48.other 10 (by decide), z44.other 10 (by decide), z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), g10]),
    (by rw [z48.other 13 (by decide), z44.other 13 (by decide), z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), g13]),
    (by rw [z48.other 7 (by decide), z44.other 7 (by decide), z40.other 7 (by decide), z36.other 7 (by decide), z32.other 7 (by decide), g7]),
    (by rw [z48.other 14 (by decide),z44.other 14 (by decide),z40.other 14 (by decide),z36.other 14 (by decide),z32.other 14 (by decide),g14];rfl),
    (by rw [z48.other 11 (by decide), z44.other 11 (by decide), z40.other 11 (by decide), x36]),
    (by rw [z48.other 12 (by decide), x44]),
    x48⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
