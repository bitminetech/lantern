import LanternProofs.RISCV64.StateCacheInit.Fields
import LanternProofs.RISCV64.StateCacheInit.Short
import LanternProofs.RISCV64.StateCacheInit.Wide
import LanternProofs.RISCV64.StateCacheInit.Steps
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem width0 (d : Reloc) : isRVC (half d 0) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width2 (d : Reloc) : isRVC (half d 2) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width4 (d : Reloc) : isRVC (half d 4) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width6 (d : Reloc) : isRVC (half d 6) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width16 (d : Reloc) : isRVC (half d 16) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width18 (d : Reloc) : isRVC (half d 18) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width20 (d : Reloc) : isRVC (half d 20) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width24 (d : Reloc) : isRVC (half d 24) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width28 (d : Reloc) : isRVC (half d 28) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width30 (d : Reloc) : isRVC (half d 30) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width32 (d : Reloc) : isRVC (half d 32) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width36 (d : Reloc) : isRVC (half d 36) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width38 (d : Reloc) : isRVC (half d 38) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width42 (d : Reloc) : isRVC (half d 42) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width46 (d : Reloc) : isRVC (half d 46) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width50 (d : Reloc) : isRVC (half d 50) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width54 (d : Reloc) : isRVC (half d 54) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width66 (d : Reloc) : isRVC (half d 66) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width68 (d : Reloc) : isRVC (half d 68) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width72 (d : Reloc) : isRVC (half d 72) = false := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width76 (d : Reloc) : isRVC (half d 76) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width78 (d : Reloc) : isRVC (half d 78) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width80 (d : Reloc) : isRVC (half d 80) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width82 (d : Reloc) : isRVC (half d 82) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width84 (d : Reloc) : isRVC (half d 84) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width86 (d : Reloc) : isRVC (half d 86) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

theorem width88 (d : Reloc) : isRVC (half d 88) = true := by
  simp (config := {decide := true}) [half,halfAt,linkedByte,bodySize] <;> decide

structure MemoryOK (e : Env) (a : Args) (b : Lantern.Reference.Memory) : Prop where
  outside : ∀ q, ¬stack e q → ¬Writable a q → b q = e.cpu.mem q
  saved : read64Mem b (slot e 32) = e.cpu.reg 1

theorem MemoryOK.modify (ha : admitted e m a) (h : MemoryOK e a b)
    {b' : Lantern.Reference.Memory} (same : ∀ q, ¬Writable a q → ¬Within (bottom e+16) 8 q → b' q = b q) :
    MemoryOK e a b' := by
  refine ⟨fun q ns no => (same q no (fun g => ns (withinSlot ha (by decide : 16+8 ≤ 48) g))).trans (h.outside q ns no),?_⟩
  have fit := slotFits (e := e) (n := 32) (by omega)
  refine Eq.trans ?_ h.saved
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ fit,read64Mem_eq_u64At _ _ fit]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  rw [show addr (bottom e+32+j) = slot e (32)+addr j from BitVec.ofNat_add ..]
  apply same _ (ha.2.1.stackApart _ (slotByte ha (n := 32) (by omega) hj)).2.2
  have g : Within (bottom e+32) 8 (slot e 32+addr j) :=
    addr_within_sub (slotFits (by decide)) (off:=0) (by decide) hj
  unfold Within at *
  omega

def Held (e : Env) (s : CPU) := ∀ k ∈ lp64dPreservedRegs, k ≠ 2 →
  s.reg (BitVec.ofNat 5 k) = e.cpu.reg (BitVec.ofNat 5 k)

theorem distinct {k : Nat} (hk : k ∈ lp64dPreservedRegs) (ne : k ≠ 2)
    (g : Reg) (hg : g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 6 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13) : BitVec.ofNat 5 k ≠ g := by
  simp [lp64dPreservedRegs] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | (revert hg;revert g;decide)

structure Live (e : Env) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a i u s
  sp : s.reg 2 = low e
  held : Held e s
  memory : MemoryOK e a s.mem

theorem tempOK (ha : admitted e m a) : Slot a (bottom e+16) := by
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  exact ⟨slotFits (by decide),by unfold bottom top;omega,
    fun _ g => (ha.2.1.stackApart _ (withinSlot ha (by decide) g)).2.1,
    fun _ g => (ha.2.1.stackApart _ (withinSlot ha (by decide) g)).2.2⟩

theorem equalWord {x y : Lantern.Reference.Memory} {n : Nat} (hn : n + 8 ≤ 48)
    (same : ∀ q, Within (bottom e+n) 8 q → x q = y q) :
    read64Mem x (slot e n) = read64Mem y (slot e n) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ (slotFits hn),read64Mem_eq_u64At _ _ (slotFits hn)]
  exact Lantern.Reference.SrLayout.Preserves.word same (slotFits hn)

def frameEvent (e : Env) (off : Nat) (w : Bool) := row e off (low e) [⟨w,slot e 32,8⟩]

theorem save (ha : admitted e m a) :
    ∃ u s, Live e a 4 u s ∧ s.reg 10 = addr a.validators ∧ s.reg 11 = addr a.cache ∧
      (∀ q, ¬stack e q → s.mem q = e.cpu.mem q) ∧
      Segment e e.sail e.cpu u s [row e 0 (e.cpu.reg 2) [],frameEvent e 2 true] := by
  have h := ha.2.1
  have start : Ready e a 0 e.sail e.cpu :=
    ⟨by rw [h.pc,ha.1.entryOffset],ha.1.placed ▸ h.placed,ha.1.view ▸ h.view,ha.1.board ▸ h.board⟩
  obtain ⟨u,hu,w⟩ := putShort start (by decide) (by decide) reserve (width0 _)
    (decode0 _ _ start.board) (retireReserve _ _ start.agree start.board)
    rfl rfl 2 (low e) (by rw [lowEq ha];change _ = cpuPut _ 2 (e.cpu.reg 2 - 48)
                          simp only [BitVec.sub_eq_add_neg];rfl) rfl
  let s := cpuPut (cpuAdvance e.cpu 2) 2 (low e)
  change Ready e a 2 u s at hu
  have sp : s.reg 2 = low e := putSelf _ _ _ _ (by decide)
  have eq (g : Reg) (hg : g ≠ 2) : s.reg g = e.cpu.reg g := putOther _ _ _ _ _ hg
  have loc : s.reg 2 + ((4#6).append (0#3)).zeroExtend 64 = slot e 32 := by
    rw [sp];exact slotAddress e 32
  obtain ⟨win,al,_⟩ := slotGeom ha (n:=32) (by decide) (by decide)
  have rt := lantern_zero_deltas.retireCSave _ _ hu.agree hu.board 4#6 1
    (by change RAMWindow (s.reg 2 + ((4#6).append (0#3)).zeroExtend 64) 8; rwa [loc]) (by change (s.reg 2 + ((4#6).append (0#3)).zeroExtend 64).toNat%8 = 0; rwa [loc])
  let b := store64Mem e.cpu.mem (slot e 32) (e.cpu.reg 1)
  let t := {s with pc := (cpuAdvance s 2).pc,mem := b}
  have mem : MemoryOK e a b :=
    ⟨fun q ns _ => store64Mem_outside _ _ _ (slotFits (e:=e) (n:=32) (by decide)) q
       (fun hq => ns (withinSlot ha (by decide : 32+8 ≤ 48) hq)), readStored _ _ (slotFits (e:=e) (n:=32) (by decide))⟩
  have changeMem : cpuStep s (csave 4 1) = t := by
    change ({s with pc := (cpuAdvance s 2).pc,mem := store64Mem s.mem (s.reg 2 + ((4#6).append (0#3)).zeroExtend 64) (s.reg 1)} : CPU) = _
    rw [loc,eq 1 (by decide),show s.mem = e.cpu.mem from cpuPut_mem ..]
  obtain ⟨v,hv,w'⟩ := execute16 (j:=4) (ev:=frameEvent e 2 true) hu (by decide) (by decide)
    (csave 4 1) (width2 _) (decode2 _ _ hu.board) rt rfl rfl changeMem (advanceAt hu.pc 2)
    (clean ha mem.outside) (Event.mk.injEq .. |>.mpr ⟨hu.pc,sp,by
      change [DataAccess.mk true (s.reg 2 + ((4#6).append (0#3)).zeroExtend 64) 8] = _
      rw [loc],rfl⟩)
  exact ⟨v,t,⟨hv,sp,fun k hk ne => eq _ (distinct hk ne 2 (by decide)),mem⟩,
    (eq 10 (by decide)).trans (h.argRegs 0 (by simp [argsList])),
    (eq 11 (by decide)).trans (h.argRegs 1 (by simp [argsList])),fun q ns =>
      store64Mem_outside _ _ _ (slotFits (e:=e) (n:=32) (by decide)) q
        (fun hq => ns (withinSlot ha (by decide : 32+8 ≤ 48) hq)),w.join w'⟩

end Lantern.Proofs.RISCV64.StateCacheInit
