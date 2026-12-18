import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Jump

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


def writeEvents (e : Env) (a : Args) (j : Nat) := [rwEvent e 212 true (slot a j) 8,quiet e 216,quiet e 220,quiet e 224]
theorem publishMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a u s 212 j)
    (val : s.reg 5 = addr (memberAt m a j)) :
    ∃ v t, Loop e m a v t 156 (j+1) ∧ Segment e u s v t (writeEvents e a j) := by
  obtain ⟨u216,s216,h216,w212,r212,wr,sv,fr⟩ := storeOutput ha h.toReady (by decide) (by decide) (by decide)
    5 22 0 (by cases a.preset <;> decide) (decode212 a.preset _ h.board)
    (l.slotFit hi) (by unfold slot;have := l.entry.outAlign;omega)
    (by rw [h.dest];exact BitVec.add_zero _) (fun q => l.slotRange hi) val
    (GetRandaoMix.u64At_lt _ _) h.savedData h.frame
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 22 22 8) (by cases a.preset <;> decide) (decode216 a.preset _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 22 22 8) rfl 22 (by decide) (s216.reg 22 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  obtain ⟨u224,s224,h224,w220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 19 19 1) (by cases a.preset <;> decide) (decode220 a.preset _ h220.board)
    (lantern_store_size.retireAddi _ _ h220.agree h220.board 19 19 1) rfl 19 (by decide) (s220.reg 19 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)

  obtain ⟨v,t,ht,w224,m224,r224⟩ := goto224 h224
  have mm : t.mem = s216.mem := by rw [m224,z220.mem,z216.mem]
  have cnt : u64At s216.mem (low e) = len m a := by
    refine (wordEq (localFit ha (i := 0) (by decide)) ?_).trans h.count
    exact fun q hq => wr.frame q (fun z => (ha.2.stackApart q (inLocal ha (by unfold Within at *;omega))).2.2 (l.slotRange hi z))
  have held : Held e s216 := fun d hd => (r212 d).trans (h.held d hd)
  have held' := (held.put z216 (by decide)).put z220 (by decide)
  refine ⟨_,_,⟨ht,by rw [mm];exact sv,by rw [mm];exact fr,fun d hd => (r224 d).trans (held' d hd),
    by rw [mm];exact cnt,by rw [mm];exact h.list.step l hi wr,?_,?_,?_,?_,?_,?_⟩,
      ((w212.join w216).join w220).join w224⟩
  · rw [r224,z220.other _ (by decide),z216.other _ (by decide),r212,h.input]
  · rw [r224,z220.other _ (by decide),z216.other _ (by decide),r212,h.seed]
  · rw [r224,z220.other _ (by decide),z216.other _ (by decide),r212,h.work]
  · rw [r224,z220.value,z216.other _ (by decide),r212,h.cursor,← Nat.add_assoc]
    exact (BitVec.ofNat_add _ 1).symm
  · rw [r224,z220.other _ (by decide),z216.other _ (by decide),r212,h.last]
  · rw [r224,z220.other _ (by decide),z216.value,r212,h.dest,show slot a (j+1) = slot a j+8 by unfold slot;omega]
    exact (BitVec.ofNat_add _ 8).symm

end Lantern.Proofs.RISCV64.ComputeCommittee
