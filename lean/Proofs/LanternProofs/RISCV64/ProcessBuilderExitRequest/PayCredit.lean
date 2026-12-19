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

def paycreditLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    rwEvent e 248 false (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) 8,
    quiet e 252,
    quiet e 256]


theorem runPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc))
    (orig : s.mem = m)
    (h : Ready e a.preset 248 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (payBase a+56*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (length a-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ acc+(item a true pos).amount.toNat then 312 else 260) v t ∧
      Segment e u s v t (paycreditLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (payBase a+56*pos) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (length a-pos) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc+(item a true pos).amount.toNat) := by
  let s248 := s
  have h248 : Ready e a.preset 248 u s248 := h
  have k248 : Held e s248 := keep
  have b248 : s248.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  obtain ⟨u252,s252,h252,p248,z248⟩ := load8 h248 (by decide) (by decide)
    5 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board) (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) (amountSpan he (pay:=true) hj).fit (amountSpan he (pay:=true) hj).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((amountSpan he (pay:=true) hj).rd q hq))
    (by rw [g11];exact plusAddr _ 32 _ (by rfl))
  have x248 : s252.reg 5 = addr ((item a true pos).amount.toNat) :=
    z248.value.trans (congrArg addr (show readLE s248.mem (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) 8 = (item a true pos).amount.toNat from by rw [b248,orig];exact (he.queued true pos hj).1))
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : s252.mem = s.mem := by rw [m248]
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (alu 17 17 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board) (lantern_store_size.retireAdd _ _ h252.agree h252.board 17 17 5) rfl 17 (by decide)
    (s252.reg 17 + s252.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 17 = addr (acc+(item a true pos).amount.toNat) := by rw [z252.value,z248.other 17 (by decide),g17,x248];exact (plusAddr _ _ _ rfl)
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252];exact b252
  obtain ⟨u260,s260,h260,p256,m256,r256⟩ := jump256 h256 (2^64 ≤ acc+(item a true pos).amount.toNat) (by rw [x252,z252.other 5 (by decide),x248];exact carry _ _ small (UInt64.toNat_lt _))
  have k260 : Held e s260 := fun d hd ne => (r256 _).trans (k256 d hd ne)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  exact ⟨_,
    _,
    h260,
    ((p248.join p252).join p256),
    b260,
    k260,
    (by rw [r256 10, z252.other 10 (by decide), z248.other 10 (by decide), g10]),
    (by rw [r256 11, z252.other 11 (by decide), z248.other 11 (by decide), g11]),
    (by rw [r256 12, z252.other 12 (by decide), z248.other 12 (by decide), g12]),
    (by rw [r256 13, z252.other 13 (by decide), z248.other 13 (by decide), g13]),
    (by rw [r256 14, z252.other 14 (by decide), z248.other 14 (by decide), g14]),
    (by rw [r256 15, z252.other 15 (by decide), z248.other 15 (by decide), g15]),
    (by rw [r256 16, z252.other 16 (by decide), z248.other 16 (by decide), g16]),
    (by rw [r256 17, x252])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
