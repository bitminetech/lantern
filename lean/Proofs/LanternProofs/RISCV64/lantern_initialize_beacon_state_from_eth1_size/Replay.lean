import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Fetch
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Retire

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def encodingFacts (p : Preset) (r : Decoded) : Prop :=
  r.offset % 2 = 0 ∧
    (if r.width = 2 then
      r.offset + 2 ≤ bodySize p ∧ (r.offset % 4 = 0 → r.offset + 4 ≤ fetchBytes p) ∧
      half p r.offset = BitVec.ofNat 16 r.encoding ∧ isRVC (half p r.offset) = true
    else
      r.width = 4 ∧ r.offset + 4 ≤ bodySize p ∧
      word p r.offset = BitVec.ofNat 32 r.encoding ∧ isRVC (half p r.offset) = false)

instance (p : Preset) (r : Decoded) : Decidable (encodingFacts p r) := by
  unfold encodingFacts
  infer_instance

theorem checkedEncoding (p : Preset) :
    ((program p).all (fun r => decide (encodingFacts p r))) = true := by
  cases p <;> decide

theorem retireRow {p : Preset} {b : Addr} {f : Addr → Nat → Bool} {m : SailMachine}
    {s : CPU} {r : Decoded} (hpc : s.pc = b + addr r.offset)
    (h : StateAgrees f m s) (board : ScalarBoard m) (placed : Placed p f b s.mem)
    (hm : r ∈ program p) (hr : Retired f m s r.width r.ins) :
    ∃ m', stepScalar.run m = .ok (some r.ins) m' ∧ ScalarBoard m' ∧
      StateAgrees f m' (cpuStep s r.ins) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha, hsys⟩ := hr
  have he := of_decide_eq_true (List.all_eq_true.mp (checkedEncoding p) r hm)
  obtain ⟨hpc2, hw⟩ := he
  have hd := decodeProgram p m board r hm
  refine ⟨m', ?_, hb, ha, hsys⟩
  by_cases h2 : r.width = 2
  · rw [ite_eq_left h2] at hw
    rw [decoderResult, ite_eq_left h2, ← hw.2.2.1] at hd
    rw [h2] at hret
    exact retire16 h board placed r.offset hpc2 hw.1 hw.2.1 hpc r.ins hw.2.2.2 hd hret
  · rw [ite_eq_right h2] at hw
    rw [decoderResult, ite_eq_right h2, ← hw.2.2.1] at hd
    rw [hw.1] at hret
    exact retire32 h board placed r.offset hpc2 hw.2.1 hpc r.ins hw.2.2.2 hd hret

def observed (s : CPU) (i : instruction) : Event := ⟨s.pc, s.reg 2#5, accesses s i, none⟩

inductive Chunk (f : Addr → Nat → Bool) : SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil (m : SailMachine) (s : CPU) : Chunk f m s m s []
  | step {m m' m'' : SailMachine} {s s' s'' : CPU} {i : instruction} {ev : List Event}
      (hret : isRetIns i = false) (hr : stepScalar.run m = .ok (some i) m')
      (he : s' = cpuStep s i) (hm : StateAgrees f m' s') (k : Chunk f m' s' m'' s'' ev) :
      Chunk f m s m'' s'' (observed s i :: ev)

theorem Chunk.append {f : Addr → Nat → Bool} {m m' m'' : SailMachine} {s s' s'' : CPU}
    {x y : List Event} (h : Chunk f m s m' s' x) (k : Chunk f m' s' m'' s'' y) :
    Chunk f m s m'' s'' (x ++ y) := by
  induction h with
  | nil => exact k
  | step hn hs he hh _ ih => exact .step hn hs he hh (ih k)

theorem Chunk.close {f : Addr → Nat → Bool} {m m' m'' : SailMachine} {s s' s'' : CPU}
    {x y : List Event} (h : Chunk f m s m' s' x) (k : SailWalk f m' s' m'' s'' y) :
    SailWalk f m s m'' s'' (x ++ y) := by
  induction h with
  | nil => exact k
  | step hn hs he hh _ ih => exact .step hn hs he hh (ih k)

structure Cursor (e : Env) (p : Preset) (off : Nat) where
  sail : SailMachine
  cpu : CPU
  board : ScalarBoard sail
  view : StateAgrees e.canRead sail cpu
  placed : Placed p e.canRead e.base cpu.mem
  pc : cpu.pc = e.base + addr off
  system : SystemRegistersAgree e.sail sail

def Cursor.reindex {e : Env} {p : Preset} {i j : Nat} (c : Cursor e p i) (he : i = j) :
    Cursor e p j := ⟨c.sail, c.cpu, c.board, c.view, c.placed, he ▸ c.pc, c.system⟩

def instructionEvent (e : Env) (off : Nat) (sp : Addr) (ac : List DataAccess) : Event :=
  ⟨e.base + addr off, sp, ac, none⟩

theorem Cursor.event {e : Env} {p : Preset} {off : Nat} (c : Cursor e p off)
    {i : instruction} {sp : Addr} {ac : List DataAccess} (hs : c.cpu.reg 2 = sp)
    (ha : accesses c.cpu i = ac) : observed c.cpu i = instructionEvent e off sp ac := by
  unfold observed instructionEvent
  change c.cpu.reg 2#5 = sp at hs
  rw [c.pc, hs, ha]

theorem initialCursor {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Nonempty (Cursor e a.preset 0) := by
  refine ⟨⟨e.sail, e.cpu, ha.1.board ▸ ha.2.board, ha.1.view ▸ ha.2.view,
    ha.1.placed ▸ ha.2.placed, ?_, SystemRegistersAgree.refl e.sail⟩⟩
  have hp := ha.2.pc
  rwa [ha.1.offset] at hp

theorem Cursor.advance {e : Env} {p : Preset} {r : Decoded} {next : Nat} (c : Cursor e p r.offset)
    (hr : Retired e.canRead c.sail c.cpu r.width r.ins) (hm : r ∈ program p)
    (hc : isRetIns r.ins = false) (hpc : (cpuStep c.cpu r.ins).pc = e.base + addr next)
    (hpl : Placed p e.canRead e.base (cpuStep c.cpu r.ins).mem) :
    ∃ d : Cursor e p next, d.cpu = cpuStep c.cpu r.ins ∧
      Chunk e.canRead c.sail c.cpu d.sail d.cpu [observed c.cpu r.ins] := by
  obtain ⟨m, hm', hb, ha, hsys⟩ := retireRow c.pc c.view c.board c.placed hm hr
  let d : Cursor e p next := ⟨m, cpuStep c.cpu r.ins, hb, ha, hpl, hpc, c.system.trans hsys⟩
  exact ⟨d, rfl, .step hc hm' rfl ha (.nil _ _)⟩

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
