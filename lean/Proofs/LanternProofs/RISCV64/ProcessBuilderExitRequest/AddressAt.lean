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

def addressatLog (e : Env) (a : Args) (idx : Nat) (k : Nat) : List Event := [
    quiet e 128,
    rwEvent e 132 false (record a idx+49+k) 1,
    quiet e 136,
    rwEvent e 140 false (a.request+k) 1,
    quiet e 144]


theorem runAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k))
    (orig : s.mem = m)
    (h : Ready e a.preset 128 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (k)) :
    ∃ v t, Ready e a.preset (if byte a idx k ≠ source a k then 300 else 148) v t ∧
      Segment e u s v t (addressatLog e a idx k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (k) := by
  let s128 := s
  have h128 : Ready e a.preset 128 u s128 := h
  have k128 : Held e s128 := keep
  have b128 : s128.mem = s.mem := rfl
  obtain ⟨hi,hk⟩ := hp
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (alu 5 15 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAdd _ _ h128.agree h128.board 5 15 17) rfl 5 (by decide)
    (s128.reg 15 + s128.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 5 = addr (record a idx+k) := by rw [z128.value,g15,g17];exact (plusAddr _ _ _ rfl)
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128]
  obtain ⟨u136,s136,h136,p132,z132⟩ := load1 h132 (by decide) (by decide)
    5 (by decide) 5 49 (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (record a idx+49+k) (addressSpan he hi hk).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((addressSpan he hi hk).rd q hq))
    (by rw [x128];exact plusAddr _ 49 _ (by omega))
  have x132 : s136.reg 5 = addr (byte a idx k) :=
    z132.value.trans (congrArg addr (show readLE s132.mem (record a idx+49+k) 1 = byte a idx k from by rw [b132,orig];exact readByte (he.addresses idx hi) hk))
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (alu 6 11 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (lantern_store_size.retireAdd _ _ h136.agree h136.board 6 11 17) rfl 6 (by decide)
    (s136.reg 11 + s136.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 6 = addr (a.request+k) := by rw [z136.value,z132.other 11 (by decide),z128.other 11 (by decide),g11,z132.other 17 (by decide),z128.other 17 (by decide),g17];exact (plusAddr _ _ _ rfl)
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  obtain ⟨u144,s144,h144,p140,z140⟩ := load1 h140 (by decide) (by decide)
    6 (by decide) 6 0 (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board) (a.request+k) (sourceSpan he hk).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((sourceSpan he hk).rd q hq))
    (by rw [x136];exact plusAddr _ 0 _ rfl)
  have x140 : s144.reg 6 = addr (source a k) :=
    z140.value.trans (congrArg addr (show readLE s140.mem (a.request+k) 1 = source a k from by rw [b140,orig];exact readByte he.source hk))
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  obtain ⟨u148,s148,h148,p144,m144,r144⟩ := jump144 h144 (byte a idx k ≠ source a k) (by rw [z140.other 5 (by decide),z136.other 5 (by decide),x132,x140];exact not_congr (sameAddr (by have := (a.builder idx).executionAddress[k]!.toNat_lt;unfold byte;omega) (by have := a.query.sourceAddress[k]!.toNat_lt;unfold source;omega)))
  have k148 : Held e s148 := fun d hd ne => (r144 _).trans (k144 d hd ne)
  have b148 : s148.mem = s.mem := by rw [m144];exact b144
  exact ⟨_,
    _,
    h148,
    ((((p128.join p132).join p136).join p140).join p144),
    b148,
    k148,
    (by rw [r144 10, z140.other 10 (by decide), z136.other 10 (by decide), z132.other 10 (by decide), z128.other 10 (by decide), g10]),
    (by rw [r144 11, z140.other 11 (by decide), z136.other 11 (by decide), z132.other 11 (by decide), z128.other 11 (by decide), g11]),
    (by rw [r144 12, z140.other 12 (by decide), z136.other 12 (by decide), z132.other 12 (by decide), z128.other 12 (by decide), g12]),
    (by rw [r144 14, z140.other 14 (by decide), z136.other 14 (by decide), z132.other 14 (by decide), z128.other 14 (by decide), g14]),
    (by rw [r144 15, z140.other 15 (by decide), z136.other 15 (by decide), z132.other 15 (by decide), z128.other 15 (by decide), g15]),
    (by rw [r144 16, z140.other 16 (by decide), z136.other 16 (by decide), z132.other 16 (by decide), z128.other 16 (by decide), g16]),
    (by rw [r144 17, z140.other 17 (by decide), z136.other 17 (by decide), z132.other 17 (by decide), z128.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
