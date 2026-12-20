import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Admit

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


open lantern_get_seed (mixBytes shaShortBytes)

theorem reload (ha : Admitted e m a) (s : Cpu)
    (same : ∀ p, code e.env p → s.mem.read p = e.cpu.mem.read p) : Loaded e s.mem := by
  have ld : Loaded e e.cpu.mem := ha.entry.loaded
  have keep (p : Val) (n : Nat)
      (lo : e.layout.base.toNat ≤ p.toNat) (hi : p.toNat + n ≤ e.layout.base.toNat + e.layout.size)
      (j : Nat) (hj : j < n) : s.mem.read (p+addr j) = e.cpu.mem.read (p+addr j) := by
    apply same
    apply (span_iff ha.layout.fit).2
    have ft := ha.layout.fit
    unfold Fits at ft
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have bytes (base : Val) (bs : ByteArray) (lo : e.layout.base.toNat ≤ base.toNat)
      (hi : base.toNat + bs.size ≤ e.layout.base.toNat + e.layout.size)
      (h : bytesLoaded bs base e.cpu.mem) : bytesLoaded bs base s.mem :=
    BalanceChurn.bytesLoaded_of_agree h fun k => keep _ _ lo hi k.val k.isLt
  obtain ⟨k,f,b,c,ft⟩ := intervals ha.layout
  have l := ha.linked.layout
  have seedEq : (lantern_get_seed.caller (seedBase e.layout e.cpu e.authority)).toNat =
      e.layout.base.toNat + e.layout.seedOffset := l.callerNat
  have mixEq : (lantern_get_seed.mix (seedBase e.layout e.cpu e.authority)).toNat =
      e.layout.base.toNat := rfl
  have shortEq : (lantern_get_seed.short (seedBase e.layout e.cpu e.authority)).toNat =
      e.layout.base.toNat + e.layout.shortOffset := l.shortNat
  have cryEq : (lantern_get_seed.crypto (seedBase e.layout e.cpu e.authority)).toNat =
      e.layout.base.toNat + (e.layout.size-1200) := l.cryptoNat
  have last : e.layout.seedOffset + 105 + 1200 ≤ e.layout.size := l.seedBeforeCrypto
  have first : 43 ≤ e.layout.shortOffset := l.mixBeforeShort
  have middle : e.layout.shortOffset+69 ≤ e.layout.seedOffset := l.shortBeforeSeed
  refine ⟨bytes _ _ ?_ ?_ ld.count,bytes _ _ ?_ ?_ ld.key,bytes _ _ ?_ ?_ ld.find,
    bytes _ _ ?_ ?_ ld.seed.1,bytes _ _ ?_ ?_ ld.seed.2.1,bytes _ _ ?_ ?_ ld.seed.2.2.1,?_⟩
  · omega
  · rw [bodySize];omega
  · omega
  · have sz : (lantern_committee_key.imageBytes e.pr).size = 166 := by cases e.pr <;> decide
    rw [sz];omega
  · omega
  · rw [show Lantern.X86_64.CommitteeFind.imageBytes.size = 189 by decide];omega
  · omega
  · rw [lantern_get_seed.linkedBytes_size];omega
  · omega
  · rw [lantern_get_seed.mixBytes_size];split <;> omega
  · omega
  · rw [lantern_get_seed.shaShortLinkedBytes_size];omega
  · intro j hj
    exact (keep (lantern_get_seed.crypto (seedBase e.layout e.cpu e.authority)) 1200
      (by omega) (by omega) j (by rw [lantern_get_seed.shaImage_size] at hj;exact hj)).trans
        (ld.seed.2.2.2 j hj)

theorem restoreLoaded (ha : Admitted e m a) (before : Before (stack e.env) m s.mem.read) :
    Loaded e s.mem :=
  reload ha s fun p hp => (before.code (space ha) hp).trans (ha.entry.memory p).symm

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
