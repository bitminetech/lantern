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
def productLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 288 false (record a idx+80) 8,
    quiet e 292,
    quiet e 296,
    quiet e 300]


theorem runProduct (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (record a idx+80) = (a.effective idx).toNat)
    (hi : idx < a.validators)
    (ok : safe a)
    (h : Ready e a.mode 288 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ product a idx then 376 else 304) v t ∧
      Segment e u s v t (productLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 5 = addr ((a.effective idx).toNat / 1000000000) := by
  let s288 := s
  have h288 : Ready e a.mode 288 u s288 := h
  have k288 : Held e s288 := keep
  have b288 : s288.mem = s.mem := rfl
  obtain ⟨u292,s292,h292,p288,z288⟩ := load8 h288 (by decide) (by decide)
    5 (by decide) 11 80 (by generalize a.mode = pr; cases pr <;> decide) (decode288 a.mode _ h288.board) (record a idx+80) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=80);omega)
  have x288 : s292.reg 5 = addr ((a.effective idx).toNat) :=
    z288.value.trans (congrArg addr (show readLE s288.mem (record a idx+80) 8 = (a.effective idx).toNat from by rw [b288];exact load))
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288]
  obtain ⟨u296,s296,h296,p292,z292⟩ := writeReg h292 (by decide) (by decide) (.Make_instruction_D (.DIV (.Regidx 28,.Regidx 5,.Regidx 5,true)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode292 a.mode _ h292.board) (lantern_validator_room.retireGpr h292.agree h292.board 4 _ 5 _ (exec_DIVU _ _ (h292.agree.regs.next _) 28 5 5 (by rw [z288.other 28 (by decide),g28,Ne,addrZero (show 1000000000 < 2^64 by decide)];exact (by decide : (1000000000:Nat) ≠ 0)))) rfl 5 (by decide)
    (BitVec.ofNat 64 ((s292.reg 5).toNat / (s292.reg 28).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  have x292 : s296.reg 5 = addr ((a.effective idx).toNat / 1000000000) := by rw [z292.value,x288,z288.other 28 (by decide),g28,addrVal (a.effective idx).toNat_lt,addrVal (show 1000000000 < 2^64 by decide)]
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 16,.Regidx 5,.Regidx 12,lantern_store_size.mulhuOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode296 a.mode _ h296.board) (lantern_validator_room.retireGpr h296.agree h296.board 4 _ 12 _ (exec_MUL _ _ (h296.agree.regs.next _) 16 5 12 lantern_store_size.mulhuOp)) rfl 12 (by decide)
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s296.reg 5) (s296.reg 16) .High) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 12 = addr (product a idx / 2^64) := by rw [z296.value,mult_unsigned_high,x292,z292.other 16 (by decide),z288.other 16 (by decide),g16,addrVal (unitsLt a idx),addrVal (rateLt ok)];rfl
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296];exact b296
  obtain ⟨u304,s304,h304,p300,m300,r300⟩ := jump300 h300 (2^64 ≤ product a idx) (by rw [x296,show s300.reg 0 = 0 from rfl];exact productHigh a ok idx)
  have k304 : Held e s304 := fun d hd ne => (r300 _).trans (k300 d hd ne)
  have b304 : s304.mem = s.mem := by rw [m300];exact b300
  exact ⟨_,
    _,
    h304,
    (((p288.join p292).join p296).join p300),
    b304,
    k304,
    (by rw [r300 13, z296.other 13 (by decide), z292.other 13 (by decide), z288.other 13 (by decide), g13]),
    (by rw [r300 11, z296.other 11 (by decide), z292.other 11 (by decide), z288.other 11 (by decide), g11]),
    (by rw [r300 14, z296.other 14 (by decide), z292.other 14 (by decide), z288.other 14 (by decide), g14]),
    (by rw [r300 10, z296.other 10 (by decide), z292.other 10 (by decide), z288.other 10 (by decide), g10]),
    (by rw [r300 15, z296.other 15 (by decide), z292.other 15 (by decide), z288.other 15 (by decide), g15]),
    (by rw [r300 16, z296.other 16 (by decide), z292.other 16 (by decide), z288.other 16 (by decide), g16]),
    (by rw [r300 17, z296.other 17 (by decide), z292.other 17 (by decide), z288.other 17 (by decide), g17]),
    (by rw [r300 28, z296.other 28 (by decide), z292.other 28 (by decide), z288.other 28 (by decide), g28]),
    (by rw [r300 5, z296.other 5 (by decide), x292])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
