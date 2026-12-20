import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Admit

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


theorem programLength (base : BitVec 64) (words : List (BitVec 32)) (symbols : List (String × BitVec 64)) :
    (Program.ofWords base words symbols Arm64.noSyscalls).code.length = 4 * words.length :=
  ofWords_code_length base words

theorem reload (ha : Admitted e m a) (s : State) (stable : Stable e.env s.mem) :
    Loaded e.layout e.pr s := by
  have h := ha.linked
  have sh := h.seedImage
  have ft := ha.layout.fit
  have h1 : 48 ≤ e.layout.shortOffset := sh.mixBeforeShort
  have h2 : e.layout.shortOffset+84 ≤ e.layout.seedOffset := sh.shortBeforeSeed
  have h3 := ha.layout.third
  have h4 := ha.layout.fourth
  have h5 := ha.layout.fifth
  have h6 : e.layout.entryOffset + length e.pr + 896 ≤ e.layout.size := ha.layout.last
  have keep {p : Program} (ld : p.CodeLoaded e.state.mem) (i n : Nat)
      (base : p.base = e.layout.atOffset i) (len : p.code.length ≤ n)
      (pos : 0 < n) (room : i+n ≤ e.layout.size) : p.CodeLoaded s.mem := by
    have loc := Layout.atNat ft (by omega : i < e.layout.size)
    apply stable.keep ld
    · change e.layout.base.toNat ≤ p.base.toNat
      rw [base,loc];omega
    · change p.base.toNat + p.code.length ≤ e.layout.base.toNat + e.layout.size
      rw [base,loc];omega
  refine ⟨?_,?_,?_,?_,⟨sh.mixBeforeShort,sh.shortBeforeSeed,sh.seedBeforeCrypto,sh.mixSigned,
    sh.shortSigned,sh.event,sh.program,sh.mixName,sh.shortName,sh.cryptoName,?_,?_,?_,sh.cryptoDecode⟩⟩
  · apply keep h.count e.layout.entryOffset (length e.pr) rfl _ _ (by omega)
    · rw [countProgram,ofWords_code_length,Array.length_toList,bodySize];cases e.pr <;> decide
    · cases e.pr <;> decide
  · apply keep h.key e.layout.keyOffset 180 rfl _ (by decide) (by omega)
    rw [keyProgram,ofWords_code_length,Array.length_toList];cases e.pr <;> decide
  · apply keep h.find e.layout.findOffset 276 rfl _ (by decide) (by omega)
    rw [findProgram,ofWords_code_length,Array.length_toList];decide
  · apply keep h.seed e.layout.seedOffset 104 rfl _ (by decide) (by omega)
    change (Program.ofWords _ _ [] Arm64.noSyscalls).code.length ≤ _
    rw [programLength,lantern_get_seed.callerLinkedWords_length]
  · apply keep sh.mixLoaded 0 48 (BitVec.add_zero _).symm _ (by decide) (by omega)
    rw [programLength,lantern_get_seed.mixWords_length];split <;> decide
  · apply keep sh.shortLoaded e.layout.shortOffset 84 rfl _ (by decide) (by omega)
    rw [lantern_get_seed.shortProg,programLength,lantern_get_seed.shaLinkedWords_length]
  · apply keep sh.cryptoLoaded (e.layout.size-896) 896 rfl _ (by decide) (by omega)
    rw [Crypto.ARM64.Imported.program,programLength];decide

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
