import LanternProofs.RISCV64.StateCacheSize.Short
import LanternProofs.RISCV64.StateCacheSize.Wide
import LanternProofs.RISCV64.StateCacheSize.Steps
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem width0 (d : Reloc) : isRVC (half d 0) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width2 (d : Reloc) : isRVC (half d 2) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width4 (d : Reloc) : isRVC (half d 4) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width14 (d : Reloc) : isRVC (half d 14) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width16 (d : Reloc) : isRVC (half d 16) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width20 (d : Reloc) : isRVC (half d 20) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width24 (d : Reloc) : isRVC (half d 24) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width26 (d : Reloc) : isRVC (half d 26) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width28 (d : Reloc) : isRVC (half d 28) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

structure MemoryOK (e : Env) (a : Args) (b : Lantern.Reference.Memory) : Prop where
  outside : ∀ q, ¬stack e q → ¬Writable a q → b q = e.cpu.mem q
  saved : read64Mem b (slot e 16) = e.cpu.reg 1

theorem MemoryOK.modify (ha : admitted e m a) (h : MemoryOK e a b)
    {b' : Lantern.Reference.Memory} (same : ∀ q, ¬Writable a q → b' q = b q) :
    MemoryOK e a b' := by
  refine ⟨fun q ns no => (same q no).trans (h.outside q ns no),?_⟩
  have fit := slotFits (e := e) (n := 16) (by omega)
  refine Eq.trans ?_ h.saved
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ fit,read64Mem_eq_u64At _ _ fit]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  rw [show addr (bottom e+16+j) = slot e (16)+addr j from BitVec.ofNat_add ..]
  exact same _ (ha.2.1.stackApart _ (slotByte ha (n := 16) (by omega) hj)).2.2

def Held (e : Env) (s : CPU) := ∀ k ∈ lp64dPreservedRegs, k ≠ 2 →
  s.reg (BitVec.ofNat 5 k) = e.cpu.reg (BitVec.ofNat 5 k)

theorem distinct {k : Nat} (hk : k ∈ lp64dPreservedRegs) (ne : k ≠ 2)
    (g : Reg) (hg : g = 1 ∨ g = 2 ∨ g = 11 ∨ g = 12 ∨ g = 13) : BitVec.ofNat 5 k ≠ g := by
  simp [lp64dPreservedRegs] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | (revert hg;revert g;decide)

structure Live (e : Env) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a i u s
  sp : s.reg 2 = low e
  held : Held e s
  memory : MemoryOK e a s.mem

def frameEvent (e : Env) (off : Nat) (w : Bool) := row e off (low e) [⟨w,slot e 16,8⟩]

theorem save (ha : admitted e m a) :
    ∃ u s, Live e a 4 u s ∧ s.reg 10 = addr a.validators ∧ s.reg 11 = addr a.size ∧
      Segment e e.sail e.cpu u s [row e 0 (e.cpu.reg 2) [],frameEvent e 2 true] := by
  have h := ha.2.1
  have start : Ready e a 0 e.sail e.cpu :=
    ⟨by rw [h.pc,ha.1.entryOffset],ha.1.placed ▸ h.placed,ha.1.view ▸ h.view,ha.1.board ▸ h.board⟩
  obtain ⟨u,hu,w⟩ := putShort start (by decide) (by decide) (caddi 32 2) (width0 _)
    (decode0 _ _ start.board) (lantern_zero_deltas.retireCAddi _ _ start.agree start.board _ _)
    rfl rfl 2 (low e) (by rw [lowEq ha];change _ = cpuPut _ 2 (e.cpu.reg 2 - 32)
                          simp only [BitVec.sub_eq_add_neg];rfl) rfl
  let s := cpuPut (cpuAdvance e.cpu 2) 2 (low e)
  change Ready e a 2 u s at hu
  have sp : s.reg 2 = low e := putSelf _ _ _ _ (by decide)
  have eq (g : Reg) (hg : g ≠ 2) : s.reg g = e.cpu.reg g := putOther _ _ _ _ _ hg
  have loc : s.reg 2 + ((2#6).append (0#3)).zeroExtend 64 = slot e 16 := by
    rw [sp];exact slotAddress e 16
  obtain ⟨win,al,_⟩ := slotGeom ha (n:=16) (by decide) (by decide)
  have rt := lantern_zero_deltas.retireCSave _ _ hu.agree hu.board 2#6 1
    (by change RAMWindow (s.reg 2 + ((2#6).append (0#3)).zeroExtend 64) 8; rwa [loc]) (by change (s.reg 2 + ((2#6).append (0#3)).zeroExtend 64).toNat%8 = 0; rwa [loc])
  let b := store64Mem e.cpu.mem (slot e 16) (e.cpu.reg 1)
  let t := {s with pc := (cpuAdvance s 2).pc,mem := b}
  have mem : MemoryOK e a b :=
    ⟨fun q ns _ => store64Mem_outside _ _ _ (slotFits (e:=e) (n:=16) (by decide)) q
       (fun hq => ns (withinSlot ha (by decide : 16+8 ≤ 32) hq)), readStored _ _ (slotFits (e:=e) (n:=16) (by decide))⟩
  have changeMem : cpuStep s (csave 2 1) = t := by
    change ({s with pc := (cpuAdvance s 2).pc,mem := store64Mem s.mem (s.reg 2 + ((2#6).append (0#3)).zeroExtend 64) (s.reg 1)} : CPU) = _
    rw [loc,eq 1 (by decide),show s.mem = e.cpu.mem from cpuPut_mem ..]
  obtain ⟨v,hv,w'⟩ := execute16 (j:=4) (ev:=frameEvent e 2 true) hu (by decide) (by decide)
    (csave 2 1) (width2 _) (decode2 _ _ hu.board) rt rfl rfl changeMem (advanceAt hu.pc 2)
    (clean ha mem.outside) (Event.mk.injEq .. |>.mpr ⟨hu.pc,sp,by
      change [DataAccess.mk true (s.reg 2 + ((2#6).append (0#3)).zeroExtend 64) 8] = _
      rw [loc],rfl⟩)
  exact ⟨v,t,⟨hv,sp,fun k hk ne => eq _ (distinct hk ne 2 (by decide)),mem⟩,
    (eq 10 (by decide)).trans (h.argRegs 0 (by simp [argsList])),
    (eq 11 (by decide)).trans (h.argRegs 1 (by simp [argsList])),w.join w'⟩

end Lantern.Proofs.RISCV64.StateCacheSize
