import LanternProofs.RISCV64.SidecarFulu.Trace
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
private def fillRam (m : Lantern.Reference.Memory) : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | n+1 => (fillRam m n).insert (0x80000000+n) (m (addr (0x80000000+n)))

private theorem fillRamGet (m : Lantern.Reference.Memory) (n q : Nat) (hlo : 0x80000000 ≤ q) (hhi : q < 0x80000000+n) :
    (fillRam m n).get? q = some (m (addr q)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fillRam]
    change ((fillRam m n).insert (0x80000000+n) (m (addr (0x80000000+n))))[q]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases hq : 0x80000000+n = q
    · simp [hq]
    · have hn : (0x80000000+n == q) = false :=
        Bool.eq_false_iff.mpr (fun h => hq (beq_iff_eq.mp h))
      simp only [hn, Bool.false_eq_true, ite_false]
      exact ih (by omega)

attribute [irreducible] fillRam

@[irreducible] private def sampleSail (s : CPU) : SailMachine :=
  scalarStateInit s.pc s.reg (fillRam s.mem 0x80000000)

private theorem sampleView (s : CPU) : StateAgrees ramWindowPred (sampleSail s) s := by
  rw [sampleSail]
  refine ⟨scalarStateInit_regsAgree _ _, ?_⟩
  intro q hq
  have h : RAMWindow q 1 := of_decide_eq_true hq
  change (fillRam s.mem 0x80000000).get? q.toNat = some (s.mem q)
  simpa only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    fillRamGet s.mem 0x80000000 q.toNat h.1 (by have := h.2; omega)

private theorem sampleBoard (s : CPU) : ScalarBoard (sampleSail s) := by
  rw [sampleSail]
  exact scalarStateInit_board _ _ _


private def base : Addr := 0x80001000
private def link : Site := ⟨0x80002000,1,-70⟩
private def arg : Args := ⟨.mainnet,.fulu,0x80003000,0x80004000,0x80005000⟩
private def mem : Lantern.Reference.Memory := fun q =>
  if 0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000+138 then
    linkedByte false link.hi link.lo (q.toNat-0x80001000)
  else if 0x80002000 ≤ q.toNat ∧ q.toNat < 0x80002000+64 then
    Lantern.Proofs.RISCV64.lantern_get_blob_parameters.linkedByte (q.toNat-0x80002000)
  else 0

private def cpu : CPU := {
  pc := base
  regs := fun r => if r = 1 then 0x80007000 else if r = 2 then 0x80006000 else
    if r = 10 then addr arg.sidecar else if r = 11 then addr arg.source else if r = 12 then addr arg.out else 0
  mem := mem
}

private def env : Env := {
  sail := sampleSail cpu
  cpu := cpu
  base := base
  textBytes := 138
  entryOffset := 0
  bound := 128
  calleeName := fun _ => "lantern_get_blob_parameters"
  view := StateAgrees ramWindowPred (sampleSail cpu) cpu
  board := ScalarBoard (sampleSail cpu)
  placed := RAMWindow base 140 ∧ base.toNat % 2 = 0 ∧ Loaded false base link cpu
  imageRead := ∀ q, Within base.toNat 140 q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := fun p n => decide (0x80003000 ≤ p.toNat ∧ p.toNat+n ≤ 0x80006000)
  execRun := Walk ramWindowPred
}

private theorem leaf : Lantern.Proofs.RISCV64.lantern_get_blob_parameters.Placed link.callee cpu := by
  refine ⟨by decide,by decide,?_⟩
  intro i hi
  change mem (link.callee+addr i) = _
  have sum : (link.callee + addr i).toNat = 0x80002000 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show link.callee.toNat = 0x80002000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
  simp [mem,sum,show ¬0x80002000 + i < 0x80001000+138 by omega,show 0x80002000 + i < 0x80002000+64 by omega]

private theorem loaded : Loaded false base link cpu := by
  intro i hi
  change i < 138 at hi
  change mem (base+addr i) = _
  have sum : (base + addr i).toNat = 0x80001000 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show base.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
  simp [mem,sum,show 0x80001000 + i < 0x80001000+138 by omega]

private theorem layout : Layout false env arg link := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => of_decide_eq_true h,rfl,by decide,rfl,leaf,?_,
    by decide,by decide,by decide⟩
  intro p hp
  change 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000+64 at hp
  refine ⟨?_,?_,?_⟩
  · change ¬(0x80006000-128 ≤ p.toNat ∧ p.toNat < 0x80006000)
    omega
  · change ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000+140)
    omega
  · intro h
    have : 0x80003000 ≤ p.toNat ∧ p.toNat+1 ≤ 0x80006000 := of_decide_eq_true h
    omega

private theorem adm : Valid env mem arg := by
  refine ⟨sampleBoard _,sampleView _,⟨by decide,by decide,loaded⟩,?_,fun _ => rfl,rfl,by decide,?_,
    by decide,by decide,rfl,by decide,by decide,?_,?_,?_,?_,?_⟩
  · intro q h
    change 0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000+140 at h
    exact decide_eq_true (show RAMWindow q 1 by unfold RAMWindow;omega)
  · intro i hi
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => change _ < 3 at hi;omega
  · intro q h
    change 0x80006000-128 ≤ q.toNat ∧ q.toNat < 0x80006000 at h
    change ¬(0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000+138) ∧
      ¬((0x80003000 ≤ q.toNat ∧ q.toNat < 0x80003000+72) ∨
        (0x80004000 ≤ q.toNat ∧ q.toNat < 0x80004000+1928)) ∧
      ¬(0x80005000 ≤ q.toNat ∧ q.toNat < 0x80005000+8)
    omega
  · intro q h
    change 0x80005000 ≤ q.toNat ∧ q.toNat < 0x80005000+8 at h
    change ¬(0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000+138)
    omega
  · intro q h
    change 0x80006000-128 ≤ q.toNat ∧ q.toNat < 0x80006000 at h
    exact ⟨decide_eq_true (show RAMWindow q 1 by unfold RAMWindow;omega),
      decide_eq_true (show 0x80003000 ≤ q.toNat ∧ q.toNat+1 ≤ 0x80006000 by omega)⟩
  · intro q h
    change (0x80003000 ≤ q.toNat ∧ q.toNat < 0x80003000+72) ∨
        (0x80004000 ≤ q.toNat ∧ q.toNat < 0x80004000+1928) at h
    exact decide_eq_true (show RAMWindow q 1 by unfold RAMWindow;omega)
  · intro q h
    change 0x80005000 ≤ q.toNat ∧ q.toNat < 0x80005000+8 at h
    exact ⟨decide_eq_true (show RAMWindow q 1 by unfold RAMWindow;omega),
      decide_eq_true (show 0x80003000 ≤ q.toNat ∧ q.toNat+1 ≤ 0x80006000 by omega)⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ machine.admissible e m a := by
  refine ⟨(⟨env,link⟩ : Instance),mem,arg,⟨rfl,?_⟩,false,layout,adm⟩
  have cnt : GetBlobParameters.blobScheduleCount mem arg.source = 0 := by decide +kernel
  constructor
  all_goals first | (solve | intro _ i j _ h;rw [cnt] at h;omega) | (unfold Fits;decide) | (unfold Apart;decide) | (intro _;decide +kernel) | decide +kernel

end Lantern.Proofs.RISCV64.SidecarFulu
