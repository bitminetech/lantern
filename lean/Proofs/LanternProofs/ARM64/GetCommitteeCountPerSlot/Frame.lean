import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Stack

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

abbrev atPC (e : Setup) (i : Nat) := e.layout.entry + addr (4*i)
def inst (e : Setup) (i : Nat) : Instr := opAt e.pr (deltas e.layout e.pr) i

structure Ready (e : Setup) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  stable : Stable e.env s.mem

theorem Ready.initial (h : Admitted e m a) : Ready e 0 e.state :=
  ⟨by rw [atPC,show addr (4*0) = 0#64 from rfl,BitVec.add_zero];exact h.entry.pc,
    h.entry.running,fun _ _ => rfl,fun _ => rfl,fun _ hz => hz⟩

theorem Ready.loaded (ha : Admitted e m a) (h : Ready e i s) :
    (countProgram e.layout e.pr).CodeLoaded s.mem := by
  have endAt := ha.layout.last
  have eq : e.layout.entry.toNat = e.layout.base.toNat + e.layout.entryOffset :=
    Layout.atNat ha.layout.fit (by change _ + _ + 896 ≤ _ at endAt;omega)
  apply h.stable.keep ha.linked.count
  · change e.layout.base.toNat ≤ e.layout.entry.toNat
    omega
  · have len : (countProgram e.layout e.pr).code.length = length e.pr := by
      rw [countProgram,ofWords_code_length,Array.length_toList,bodySize]
      cases e.pr <;> decide
    rw [len]
    change e.layout.entry.toNat + length e.pr ≤ e.layout.base.toNat + e.layout.size
    omega

theorem fetch (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4) :
    e.env.prog.fetchMem s.mem s.pc = some (inst e i) := by
  rw [h.pc]
  exact (fetch_word_at e.layout.entry (body e.pr (deltas e.layout e.pr)) s.mem (h.loaded ha)
    ⟨i,by rw [bodySize];exact hi⟩).trans (fetchDecode _ _ _ hi)

theorem forward (h : s.pc = atPC e i) : s.advancePC.pc = atPC e (i+1) := by
  change s.pc + 4#64 = _
  rw [h,atPC,atPC,Nat.mul_add,Nat.mul_one,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p n : Nat) : List DataAccess := [⟨true,addr p,n⟩]
def ev (e : Setup) (i : Nat) (ds : List DataAccess := []) : Event :=
  ⟨atPC e i,addr (frame e),ds,none⟩
def Segment (e : Setup) (s t : State) (l : List Event) :=
  ∀ ⦃f log⦄, DWalk e.env.prog e.env.mkEvent 0 t f log →
    DWalk e.env.prog e.env.mkEvent 0 s f (l ++ log)

theorem Segment.join {xs ys : List Event}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.append_assoc]
  exact x (y w)

theorem one (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    {op : Instr} (code : inst e i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.env.prog.evalInst op s = t) {x : Event} (obs : event op s = x) :
    Segment e s t [x] := by
  intro f l w
  have hf := (fetch ha h hi).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.env.mkEvent) h.running hf nr nc (cpu.symm ▸ w)
  rw [show e.env.mkEvent = event from rfl,obs] at walk
  exact walk

theorem register (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    {op : Instr} (code : inst e i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 31) (v : BitVec 64)
    (cpu : e.env.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : event op s = ev e i kind) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i kind] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]

  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.stable⟩,one ha h hi code nr nc cpu obs,?_,same,rfl,rfl⟩
  rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]

theorem stableWrite {b : Arm64.Memory} (h : Stable e.env b) (fit : Fits p 8)
    (safe : ∀ q, Within p 8 q → ¬image e.env q) (x : BitVec 64) :
    Stable e.env (b.write64 (addr p) x) :=
  ⟨fun q im => (read8_write64_outside b p fit x q (fun z => safe q z im)).trans (h.unchanged q im),
    fun q => (perm_write64 b _ q x).trans (h.perm q),
    fun q hz => isLazyFree_write64_false b _ q x (h.lazy q hz)⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
