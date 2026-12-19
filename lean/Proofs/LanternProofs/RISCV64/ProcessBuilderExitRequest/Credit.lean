import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def creditLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    rwEvent e 200 false (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) 8,
    quiet e 204,
    quiet e 208]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc))
    (orig : s.mem = m)
    (h : Ready e a.preset 200 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.state+a.start+40*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.count-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ acc+(item a false pos).amount.toNat then 312 else 212) v t ∧
      Segment e u s v t (creditLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.state+a.start+40*pos) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.count-pos) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc+(item a false pos).amount.toNat) := by
  let s200 := s
  have h200 : Ready e a.preset 200 u s200 := h
  have k200 : Held e s200 := keep
  have b200 : s200.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  obtain ⟨u204,s204,h204,p200,z200⟩ := load8 h200 (by decide) (by decide)
    5 (by decide) 11 24 (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) (amountSpan he (pay:=false) hj).fit (amountSpan he (pay:=false) hj).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((amountSpan he (pay:=false) hj).rd q hq))
    (by rw [g11];exact plusAddr _ 24 _ rfl)
  have x200 : s204.reg 5 = addr ((item a false pos).amount.toNat) :=
    z200.value.trans (congrArg addr (show readLE s200.mem (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) 8 = (item a false pos).amount.toNat from by rw [b200,orig];exact (he.queued false pos hj).1))
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200]
  obtain ⟨u208,s208,h208,p204,z204⟩ := writeReg h204 (by decide) (by decide) (alu 17 17 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board) (lantern_store_size.retireAdd _ _ h204.agree h204.board 17 17 5) rfl 17 (by decide)
    (s204.reg 17 + s204.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have x204 : s208.reg 17 = addr (acc+(item a false pos).amount.toNat) := by rw [z204.value,z200.other 17 (by decide),g17,x200];exact (plusAddr _ _ _ rfl)
  have m204 := z204.mem
  have k208 := k204.put z204 (by unfold Guard;decide)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  obtain ⟨u212,s212,h212,p208,m208,r208⟩ := jump208 h208 (2^64 ≤ acc+(item a false pos).amount.toNat) (by rw [x204,z204.other 5 (by decide),x200];exact carry _ _ small (UInt64.toNat_lt _))
  have k212 : Held e s212 := fun d hd ne => (r208 _).trans (k208 d hd ne)
  have b212 : s212.mem = s.mem := by rw [m208];exact b208
  exact ⟨_,
    _,
    h212,
    ((p200.join p204).join p208),
    b212,
    k212,
    (by rw [r208 10, z204.other 10 (by decide), z200.other 10 (by decide), g10]),
    (by rw [r208 11, z204.other 11 (by decide), z200.other 11 (by decide), g11]),
    (by rw [r208 12, z204.other 12 (by decide), z200.other 12 (by decide), g12]),
    (by rw [r208 13, z204.other 13 (by decide), z200.other 13 (by decide), g13]),
    (by rw [r208 14, z204.other 14 (by decide), z200.other 14 (by decide), g14]),
    (by rw [r208 15, z204.other 15 (by decide), z200.other 15 (by decide), g15]),
    (by rw [r208 16, z204.other 16 (by decide), z200.other 16 (by decide), g16]),
    (by rw [r208 17, x204])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
