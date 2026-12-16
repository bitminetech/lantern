import LanternProofs.RISCV64.SidecarFulu.Setup
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

open GetBlobParameters (configSize)
abbrev inputs (e : Env) (a : Args) := params a (buf e)
theorem prepared (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (ss : Safe e m a s) :
    SameSchedule m s.mem a.source ∧ GetBlobParameters.entry s.mem (inputs e a) := by
  have ha := frameEntry h v
  have sc : SameSchedule m s.mem a.source := by
    apply schedule he hf
    intro p hp
    rw [← sourceSize hf] at hp
    exact (ss.read v he _ (.inr hp)).symm
  have fit := ha.fits
  have storage : Fits (buf e) 24 := by unfold Fits at *;omega
  have src := he.sourceFit
  rw [sourceSize hf] at src
  refine ⟨sc,VerifyDataColumnSidecar.enter he hf sc (by have := ha.aligned;omega) storage
    (BuilderPaymentQuorum.apart_of_not_both_within storage src (by decide) (by decide) ?_)⟩
  intro q hq hsrc
  rw [← sourceSize hf] at hsrc
  exact (v.stackApart q ((frameStack v q).mp (by unfold Within at *;omega))).2.1 (.inr hsrc)

theorem childImage (_h : Layout g e a l) :
    Lantern.Proofs.RISCV64.lantern_get_blob_parameters.HasImage (child e l u s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ hw => of_decide_eq_true hw,rfl⟩

theorem enter (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (ss : Safe e m a s) (act : Active g e.base l u s)
    (pc : s.pc = l.callee) (link : s.reg 1#5 = e.base+addr 78)
    (x0 : s.reg 10 = addr (buf e)) (x1 : s.reg 11 = addr a.source) (x2 : s.reg 12 = addr (buf e+8)) :
    Admissible (GetBlobParameters.argsList (inputs e a)) 0
      (GetBlobParameters.readable s.mem (inputs e a)) (GetBlobParameters.writable s.mem (inputs e a))
      (child e l u s) s.mem := by
  have ha := frameEntry h v
  have fit := ha.fits
  have room := ha.room
  have sz : buf e < 2^64 := by unfold Fits at fit;omega
  have ram : 0x80000000 ≤ buf e ∧ buf e + 128 ≤ 0x100000000 := by
    unfold RAMWindow at room
    rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt sz] at room
  have empty (p : Addr) (hp : stack (child e l u s) p) : False := by
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hp
    omega
  have src := he.sourceFit
  rw [sourceSize hf] at src
  have srcRAM := h.source
  rw [sourceSize hf] at srcRAM
  have tgt (q : Addr) (w : Within (buf e+8) 16 q) : Within (buf e) 128 q := by
    unfold Within at *;omega
  refine ⟨act.board,act.view,⟨h.leaf.1,h.leaf.2.1,?_⟩,fun q => permWithin h.leaf.1,
    fun _ => rfl,?_,by change 3 ≤ 8;decide,?_,?_,?_,rfl,?_,?_,
    fun p hp => (empty p hp).elim,?_,fun p hp => (empty p hp).elim,?_,?_⟩
  · intro j hj
    have code := imageOffset h.leaf.1 hj
    have perm := h.perm _ code
    refine (ss.outside _ (fun st => perm.1 ((frameStack v _).mp st))
      (fun out => perm.2.2 (v.writePerm _ out).2)).trans ?_
    exact (v.memory _).symm.trans (h.leaf.2.2 j hj)
  · change s.pc = l.callee + 0#64;rw [pc,BitVec.add_zero]
  · intro j hj
    change j < 3 at hj
    match j with
    | 0 => exact x0
    | 1 => exact x1
    | 2 => exact x2
    | j+3 => omega
  · intro q hq
    simp only [GetBlobParameters.argsList,inputs,params,List.mem_cons,List.not_mem_nil,or_false] at hq
    unfold Fits configSize at src
    rcases hq with rfl|rfl|rfl <;> omega
  · change (s.reg 2#5).toNat % 16 = 0
    rw [ss.sp,natAddr _ sz,ha.aligned]
  · change 0x80000000 + 0 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
    rw [ss.sp,natAddr _ sz];omega
  · change (s.reg 1#5).toNat%2 = 0
    have bnd := act.window.noWrap
    change e.base.toNat+140 ≤ 2^64 at bnd
    have := act.aligned
    rw [link,BitVec.toNat_add,natAddr 78 (by decide),
      Nat.mod_eq_of_lt (by omega : e.base.toNat+78 < 2^64)]
    omega
  · intro p hp;exact (ha.imageApart p (tgt p hp)).1
  · intro q hq
    rcases hq with ep|src'
    · exact permWithin ha.room (by
        rw [natAddr _ sz]
        change Within (buf e) 8 q at ep
        unfold Within at *;omega)
    · exact permWithin srcRAM (by
        rw [natAddr _ (by unfold Fits configSize at src;omega)];exact src')
  · intro q hq
    exact ⟨permWithin ha.room (by rw [natAddr _ sz];exact tgt q hq),
      (v.stackPerm _ ((frameStack v q).mp (tgt q hq))).2⟩

end Lantern.Proofs.RISCV64.SidecarFulu
