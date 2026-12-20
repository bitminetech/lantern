import LanternProofs.GetCommitteeCountPerSlot.Space
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Machine


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


variable {e : Setup} {a : Args} {m b : Lantern.Reference.Memory} {p : Lantern.Reference.Address} {i j n : Nat}

def top (e : Setup) := (e.cpu.reg 2).toNat
def frame (e : Setup) := top e - 336
def area (e : Setup) := frame e + 0

theorem limits (h : Admitted e m a) :
    1072 ≤ top e ∧ top e ≤ 2^64 ∧ top e % 16 = 0 := by

  have bounds : 0x80000000 + 1072 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 :=
    h.entry.stackRAM
  exact ⟨by unfold top;omega,by unfold top;omega,h.entry.spAligned⟩

theorem stackRange (_h : Admitted e m a) :
    stack e.env p ↔ top e - 1072 ≤ p.toNat ∧ p.toNat < top e := by
  rfl

theorem inFrame (h : Admitted e m a) (hp : Within (frame e) 336 p) : stack e.env p := by
  have := limits h
  apply (stackRange h).2
  unfold Within frame at hp
  omega

theorem space (h : Admitted e m a) :
    Space a (stack e.env) (image e.env) (area e) := by
  obtain ⟨lo,hi,al⟩ := limits h
  refine ⟨?_,?_,?_,h.entry.stackApart,h.entry.dataApart⟩
  · unfold area frame;omega
  · unfold Fits area frame;omega
  · intro p hp
    apply inFrame h
    unfold Within area at hp
    unfold Within;omega

theorem room (h : Admitted e m a) (he : Entry m a) : Local a (area e) :=
  (space h).localArea he

theorem frameFit (h : Admitted e m a) : Fits (frame e) 336 := by
  have := limits h
  unfold Fits frame;omega

theorem frameAligned (h : Admitted e m a) : frame e % 16 = 0 := by
  have := limits h
  unfold frame;omega

theorem bodyFit (h : Admitted e m a) : Fits e.layout.entry.toNat (fetchExtent e.pr) := by
  have fit := h.layout.fit
  have last := h.layout.last
  have sha : Layout.shaSize .riscv64 = 1344 := rfl
  rw [sha] at last
  rw [Layout.entry,Layout.atNat fit (by omega)]
  unfold Fits at *
  omega

theorem bodyInside (h : Admitted e m a) (hp : Within e.layout.entry.toNat (fetchExtent e.pr) p) :
    image e.env p := by

  exact Layout.within h.layout.fit (by have := h.layout.last;omega) hp


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
