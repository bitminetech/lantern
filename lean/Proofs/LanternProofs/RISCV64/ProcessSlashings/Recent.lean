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
def recentLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 140 false (slash a idx) 8,
    quiet e 144,
    quiet e 148]


theorem runRecent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (_hi : idx < window a.preset)
    (small : acc < 2^64)
    (h : Ready e a.mode 140 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g14 : s.reg 14 = addr (window a.preset - idx))
    (g11 : s.reg 11 = addr (slash a idx))
    (g5 : s.reg 5 = addr (acc)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ acc+(a.slashes idx).toNat then 376 else 152) v t ∧
      Segment e u s v t (recentLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 14 = addr (window a.preset - idx) ∧
      t.reg 11 = addr (slash a idx) ∧
      t.reg 6 = addr (acc+(a.slashes idx).toNat) ∧
      t.reg 5 = addr (acc) := by
  let s140 := s
  have h140 : Ready e a.mode 140 u s140 := h
  have k140 : Held e s140 := keep
  have b140 : s140.mem = s.mem := rfl
  obtain ⟨u144,s144,h144,p140,z140⟩ := load8 h140 (by decide) (by decide)
    15 (by decide) 11 0 (by generalize a.mode = pr; cases pr <;> decide) (decode140 a.mode _ h140.board) (slash a idx) (slashSpan he (i:=idx) (by omega)).fit (slashSpan he (i:=idx) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slashSpan he (i:=idx) (by omega)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x140 : s144.reg 15 = addr ((a.slashes idx).toNat) :=
    z140.value.trans (congrArg addr (show readLE s140.mem (slash a idx) 8 = (a.slashes idx).toNat from by rw [b140,orig];exact he.slashes idx (by omega)))
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140]
  obtain ⟨u148,s148,h148,p144,z144⟩ := writeReg h144 (by decide) (by decide) (alu 6 5 15 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode144 a.mode _ h144.board) (lantern_store_size.retireAdd _ _ h144.agree h144.board 6 5 15) rfl 6 (by decide)
    (s144.reg 5 + s144.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have x144 : s148.reg 6 = addr (acc+(a.slashes idx).toNat) := by rw [z144.value,z140.other 5 (by decide),g5,x140];exact plusAddr (acc) ((a.slashes idx).toNat) (acc+(a.slashes idx).toNat) (by omega)
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : s148.mem = s.mem := by rw [m144];exact b144
  obtain ⟨u152,s152,h152,p148,m148,r148⟩ := jump148 h148 (2^64 ≤ acc+(a.slashes idx).toNat) (by rw [x144,z144.other 5 (by decide),z140.other 5 (by decide),g5];exact carry _ _ small (a.slashes idx).toNat_lt)
  have k152 : Held e s152 := fun d hd ne => (r148 _).trans (k148 d hd ne)
  have b152 : s152.mem = s.mem := by rw [m148];exact b148
  exact ⟨_,
    _,
    h152,
    ((p140.join p144).join p148),
    b152,
    k152,
    (by rw [r148 10, z144.other 10 (by decide), z140.other 10 (by decide), g10]),
    (by rw [r148 13, z144.other 13 (by decide), z140.other 13 (by decide), g13]),
    (by rw [r148 7, z144.other 7 (by decide), z140.other 7 (by decide), g7]),
    (by rw [r148 17, z144.other 17 (by decide), z140.other 17 (by decide), g17]),
    (by rw [r148 14, z144.other 14 (by decide), z140.other 14 (by decide), g14]),
    (by rw [r148 11, z144.other 11 (by decide), z140.other 11 (by decide), g11]),
    (by rw [r148 6, x144]),
    (by rw [r148 5, z144.other 5 (by decide), z140.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
