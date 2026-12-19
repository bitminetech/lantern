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
def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 268 false (record a idx+88) 8,
    quiet e 272,
    quiet e 276]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (record a idx+88) = flagWord m a idx)
    (hi : idx < a.validators)
    (h : Ready e a.mode 268 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if slashed a idx = false then 348 else 280) v t ∧
      Segment e u s v t (flagLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s268 := s
  have h268 : Ready e a.mode 268 u s268 := h
  have k268 : Held e s268 := keep
  have b268 : s268.mem = s.mem := rfl
  obtain ⟨u272,s272,h272,p268,z268⟩ := load8 h268 (by decide) (by decide)
    5 (by decide) 11 88 (by generalize a.mode = pr; cases pr <;> decide) (decode268 a.mode _ h268.board) (record a idx+88) (itemSpan he hi (off:=88) (by decide) (by decide)).fit (itemSpan he hi (off:=88) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=88) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=88);omega)
  have x268 : s272.reg 5 = addr (flagWord m a idx) :=
    z268.value.trans (congrArg addr (show readLE s268.mem (record a idx+88) 8 = flagWord m a idx from by rw [b268];exact load))
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268]
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (shift 5 5 56 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode272 a.mode _ h272.board) (lantern_store_size.retireSll _ _ h272.agree h272.board 5 5 56) rfl 5 (by decide)
    (s272.reg 5 <<< (56:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 5 = addr (72057594037927936*(flagWord m a idx)) := by rw [z272.value,x268,leftShift,Nat.mul_comm]
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  obtain ⟨u280,s280,h280,p276,m276,r276⟩ := jump276 h276 (slashed a idx = false) (by rw [x272,show s276.reg 0 = 0 from rfl];exact flagShift he hi)
  have k280 : Held e s280 := fun d hd ne => (r276 _).trans (k276 d hd ne)
  have b280 : s280.mem = s.mem := by rw [m276];exact b276
  exact ⟨_,
    _,
    h280,
    ((p268.join p272).join p276),
    b280,
    k280,
    (by rw [r276 13, z272.other 13 (by decide), z268.other 13 (by decide), g13]),
    (by rw [r276 11, z272.other 11 (by decide), z268.other 11 (by decide), g11]),
    (by rw [r276 14, z272.other 14 (by decide), z268.other 14 (by decide), g14]),
    (by rw [r276 10, z272.other 10 (by decide), z268.other 10 (by decide), g10]),
    (by rw [r276 15, z272.other 15 (by decide), z268.other 15 (by decide), g15]),
    (by rw [r276 16, z272.other 16 (by decide), z268.other 16 (by decide), g16]),
    (by rw [r276 17, z272.other 17 (by decide), z268.other 17 (by decide), g17]),
    (by rw [r276 28, z272.other 28 (by decide), z268.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
