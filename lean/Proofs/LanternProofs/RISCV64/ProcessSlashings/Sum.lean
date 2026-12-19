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
def sumLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 72 false (record a idx+80) 8,
    quiet e 76,
    quiet e 80]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e a.mode 72 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ acc+(a.effective idx).toNat then 376 else 84) v t ∧
      Segment e u s v t (sumLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) ∧
      t.reg 6 = addr (acc+(a.effective idx).toNat) := by
  let s72 := s
  have h72 : Ready e a.mode 72 u s72 := h
  have k72 : Held e s72 := keep
  have b72 : s72.mem = s.mem := rfl
  obtain ⟨u76,s76,h76,p72,z72⟩ := load8 h72 (by decide) (by decide)
    5 (by decide) 11 80 (by generalize a.mode = pr; cases pr <;> decide) (decode72 a.mode _ h72.board) (record a idx+80) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=80);omega)
  have x72 : s76.reg 5 = addr ((a.effective idx).toNat) :=
    z72.value.trans (congrArg addr (show readLE s72.mem (record a idx+80) 8 = (a.effective idx).toNat from by rw [b72,orig];exact effectiveRead he idx hi))
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72]
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (alu 6 17 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode76 a.mode _ h76.board) (lantern_store_size.retireAdd _ _ h76.agree h76.board 6 17 5) rfl 6 (by decide)
    (s76.reg 17 + s76.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 6 = addr (acc+(a.effective idx).toNat) := by rw [z76.value,z72.other 17 (by decide),g17,x72];exact plusAddr (acc) ((a.effective idx).toNat) (acc+(a.effective idx).toNat) (by omega)
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,m80,r80⟩ := jump80 h80 (2^64 ≤ acc+(a.effective idx).toNat) (by rw [x76,z76.other 17 (by decide),z72.other 17 (by decide),g17];exact carry _ _ small (a.effective idx).toNat_lt)
  have k84 : Held e s84 := fun d hd ne => (r80 _).trans (k80 d hd ne)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  exact ⟨_,
    _,
    h84,
    ((p72.join p76).join p80),
    b84,
    k84,
    (by rw [r80 10, z76.other 10 (by decide), z72.other 10 (by decide), g10]),
    (by rw [r80 13, z76.other 13 (by decide), z72.other 13 (by decide), g13]),
    (by rw [r80 7, z76.other 7 (by decide), z72.other 7 (by decide), g7]),
    (by rw [r80 14, z76.other 14 (by decide), z72.other 14 (by decide), g14]),
    (by rw [r80 11, z76.other 11 (by decide), z72.other 11 (by decide), g11]),
    (by rw [r80 12, z76.other 12 (by decide), z72.other 12 (by decide), g12]),
    (by rw [r80 17, z76.other 17 (by decide), z72.other 17 (by decide), g17]),
    (by rw [r80 6, x76])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
