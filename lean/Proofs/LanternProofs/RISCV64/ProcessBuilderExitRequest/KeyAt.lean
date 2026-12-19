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

def keyatLog (e : Env) (a : Args) (idx : Nat) (k : Nat) : List Event := [
    quiet e 36,
    rwEvent e 40 false (record a idx+k) 4,
    quiet e 44,
    rwEvent e 48 false (a.request+20+k) 4,
    quiet e 52]


theorem runKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k))
    (orig : s.mem = m)
    (h : Ready e a.preset 36 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.size - idx))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (k)) :
    ∃ v t, Ready e a.preset (if key a idx k ≠ want a k then 72 else 56) v t ∧
      Segment e u s v t (keyatLog e a idx k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.size - idx) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (k) := by
  let s36 := s
  have h36 : Ready e a.preset 36 u s36 := h
  have k36 : Held e s36 := keep
  have b36 : s36.mem = s.mem := rfl
  obtain ⟨hi,hk,le⟩ := hp
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (alu 5 15 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAdd _ _ h36.agree h36.board 5 15 17) rfl 5 (by decide)
    (s36.reg 15 + s36.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 5 = addr (record a idx+k) := by rw [z36.value,g15,g17];exact (plusAddr _ _ _ rfl)
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36]
  obtain ⟨u44,s44,h44,p40,z40⟩ := load4 h40 (by decide) (by decide)
    5 (by decide) 5 0 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (record a idx+k) (keySpan he hi hk le).fit (by have := (keySpan he hi hk le).aligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((keySpan he hi hk le).rd q hq))
    (by rw [x36];exact plusAddr _ 0 _ rfl)
  have x40 : s44.reg 5 = addr (key a idx k) :=
    z40.value.trans (congrArg addr (show readLE s40.mem (record a idx+k) 4 = key a idx k from by rw [b40,orig];exact readKey (he.keys idx hi) le))
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (alu 6 11 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (lantern_store_size.retireAdd _ _ h44.agree h44.board 6 11 17) rfl 6 (by decide)
    (s44.reg 11 + s44.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 6 = addr (a.request+k) := by rw [z44.value,z40.other 11 (by decide),z36.other 11 (by decide),g11,z40.other 17 (by decide),z36.other 17 (by decide),g17];exact (plusAddr _ _ _ rfl)
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,z48⟩ := load4 h48 (by decide) (by decide)
    6 (by decide) 6 20 (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (a.request+20+k) (wantSpan he hk le).fit (by have := (wantSpan he hk le).aligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((wantSpan he hk le).rd q hq))
    (by rw [x44];exact plusAddr _ 20 _ (by omega))
  have x48 : s52.reg 6 = addr (want a k) :=
    z48.value.trans (congrArg addr (show readLE s48.mem (a.request+20+k) 4 = want a k from by rw [b48,orig];exact readKey he.key le))
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48];exact b48
  obtain ⟨u56,s56,h56,p52,m52,r52⟩ := jump52 h52 (key a idx k ≠ want a k) (by rw [z48.other 5 (by decide),z44.other 5 (by decide),x40,x48];exact not_congr (sameAddr (by have := packLt (a.builder idx).pubkey.bytes k;unfold key;omega) (by have := packLt a.query.pubkey.bytes k;unfold want;omega)))
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 : s56.mem = s.mem := by rw [m52];exact b52
  exact ⟨_,
    _,
    h56,
    ((((p36.join p40).join p44).join p48).join p52),
    b56,
    k56,
    (by rw [r52 10, z48.other 10 (by decide), z44.other 10 (by decide), z40.other 10 (by decide), z36.other 10 (by decide), g10]),
    (by rw [r52 11, z48.other 11 (by decide), z44.other 11 (by decide), z40.other 11 (by decide), z36.other 11 (by decide), g11]),
    (by rw [r52 12, z48.other 12 (by decide), z44.other 12 (by decide), z40.other 12 (by decide), z36.other 12 (by decide), g12]),
    (by rw [r52 13, z48.other 13 (by decide), z44.other 13 (by decide), z40.other 13 (by decide), z36.other 13 (by decide), g13]),
    (by rw [r52 14, z48.other 14 (by decide), z44.other 14 (by decide), z40.other 14 (by decide), z36.other 14 (by decide), g14]),
    (by rw [r52 15, z48.other 15 (by decide), z44.other 15 (by decide), z40.other 15 (by decide), z36.other 15 (by decide), g15]),
    (by rw [r52 16, z48.other 16 (by decide), z44.other 16 (by decide), z40.other 16 (by decide), z36.other 16 (by decide), g16]),
    (by rw [r52 17, z48.other 17 (by decide), z44.other 17 (by decide), z40.other 17 (by decide), z36.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
