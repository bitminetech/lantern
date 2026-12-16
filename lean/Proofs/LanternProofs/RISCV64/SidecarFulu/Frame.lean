import LanternProofs.RISCV64.SidecarFulu.Fetch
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
def row (base sp : Addr) (off : Nat) (accesses : List DataAccess := []) (target : Option Addr := none) : Event :=
  ⟨base+addr off, sp, accesses, target⟩

def stackRow (base : Addr) (frame off k : Nat) (w : Bool) : Event :=
  row base (addr frame) off [⟨w, addr (frame+k), 8⟩]

theorem stepSlotFits {frame k : Nat} (hf : Fits frame 128) (hk : k+8 ≤ 128) : Fits (frame+k) 8 := by
  unfold Fits at *
  omega

theorem stepSlotInside {frame k : Nat} (hk : k+8 ≤ 128) {q : Address} :
    Within (frame+k) 8 q → Within frame 128 q := by
  unfold Within
  omega

theorem frameAddr (b k : Nat) : addr b + addr k = addr (b+k) :=
  (BitVec.ofNat_add _ _).symm

theorem imageOffset {base : Addr} {n k : Nat} (h : RAMWindow base n) (hk : k < n) :
    Within base.toNat n (base + addr k) := by
  have hfit := h.2
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat+k < 2^64)]
  omega

theorem pcAdvance (pc : Addr) (off step : Nat) : (pc + addr off) + addr step = pc + addr (off+step) := by
  rw [BitVec.add_assoc]
  exact congrArg (pc + ·) (BitVec.ofNat_add off step).symm

theorem Active.windowCode {g base l sm s} (h : Active g base l sm s) : RAMWindow base (len g) :=
  ⟨h.window.1,by have := h.window.2;omega⟩

structure FrameEntry (g : Bool) (base : Addr) (l : Site) (frame : Nat) (s : CPU) : Prop where
  sp : s.reg 2#5 = addr (frame+128)
  aligned : frame % 16 = 0
  room : RAMWindow (addr frame) 128
  fits : Fits frame 128
  imageApart : ∀ q, Within frame 128 q →
    ¬Within l.callee.toNat 64 q ∧ ¬Within base.toNat (len g) q
  returnAligned : (s.reg 1#5).toNat % 2 = 0

def savedIndex (j : Fin 11) : Nat := 4+j.val
def savedRegister (j : Fin 11) : Reg :=
  BitVec.ofNat 5 (if j.val = 0 then 1 else if j.val = 1 then 9 else 16+j.val)
def saveInstr (j : Fin 11) : instruction :=
  .Make_instruction_C (.C_SDSP (BitVec.ofNat 6 (savedIndex j),.Regidx (savedRegister j)))
def restoreInstr (j : Fin 11) : instruction :=
  .Make_instruction_C (.C_LDSP (BitVec.ofNat 6 (savedIndex j),.Regidx (savedRegister j)))

def SavedFrame (orig : CPU) (f : Nat) (n : Nat) (s : CPU) : Prop :=
  ∀ j : Fin 11, j.val < n →
    read64Mem s.mem (addr (f + 8*savedIndex j)) = orig.reg (savedRegister j)


theorem saveDecoded (m : SailMachine) (b : ScalarBoard m) (g : Bool) (l : Site) (j : Fin 11) :
    (ext_decode_compressed (halfAt (linkedByte g l.hi l.lo) (2+2*j.val))).run m =
      .ok (saveInstr j) m := by
  match j with
  | ⟨0,_⟩ => exact deci2 m b g _ _
  | ⟨1,_⟩ => exact deci4 m b g _ _
  | ⟨2,_⟩ => exact deci6 m b g _ _
  | ⟨3,_⟩ => exact deci8 m b g _ _
  | ⟨4,_⟩ => exact deci10 m b g _ _
  | ⟨5,_⟩ => exact deci12 m b g _ _
  | ⟨6,_⟩ => exact deci14 m b g _ _
  | ⟨7,_⟩ => exact deci16 m b g _ _
  | ⟨8,_⟩ => exact deci18 m b g _ _
  | ⟨9,_⟩ => exact deci20 m b g _ _
  | ⟨10,_⟩ => exact deci22 m b g _ _

theorem saveWordAt (g : Bool) (l : Site) (j : Fin 11) :
    isRVC (halfAt (linkedByte g l.hi l.lo) (2+2*j.val)) = true ∧
    2+2*j.val+2 ≤ len g ∧ (2+2*j.val)%2 = 0 ∧ 8*savedIndex j+8 ≤ 128 ∧
    (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64 = addr (8*savedIndex j) := by
  match j with
  | ⟨0,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨1,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨2,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨3,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨4,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨5,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨6,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨7,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨8,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨9,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨10,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩

theorem restoreDecoded (m : SailMachine) (b : ScalarBoard m) (g : Bool) (l : Site) (j : Fin 11) :
    (ext_decode_compressed (halfAt (linkedByte g l.hi l.lo) (112+2*j.val))).run m =
      .ok (restoreInstr j) m := by
  match j with
  | ⟨0,_⟩ => exact deci112 m b g _ _
  | ⟨1,_⟩ => exact deci114 m b g _ _
  | ⟨2,_⟩ => exact deci116 m b g _ _
  | ⟨3,_⟩ => exact deci118 m b g _ _
  | ⟨4,_⟩ => exact deci120 m b g _ _
  | ⟨5,_⟩ => exact deci122 m b g _ _
  | ⟨6,_⟩ => exact deci124 m b g _ _
  | ⟨7,_⟩ => exact deci126 m b g _ _
  | ⟨8,_⟩ => exact deci128 m b g _ _
  | ⟨9,_⟩ => exact deci130 m b g _ _
  | ⟨10,_⟩ => exact deci132 m b g _ _

theorem restoreWordAt (g : Bool) (l : Site) (j : Fin 11) :
    isRVC (halfAt (linkedByte g l.hi l.lo) (112+2*j.val)) = true ∧
    112+2*j.val+2 ≤ len g ∧ (112+2*j.val)%2 = 0 ∧ 8*savedIndex j+8 ≤ 128 ∧
    (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64 = addr (8*savedIndex j) := by
  match j with
  | ⟨0,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨1,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨2,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨3,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨4,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨5,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨6,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨7,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨8,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨9,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩
  | ⟨10,_⟩ => cases g <;> exact ⟨by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte];decide +revert,by decide +revert,by decide +revert,by decide +revert,by decide +revert⟩

theorem savedIndexDistinct (i j : Fin 11) (h : i ≠ j) :
    savedIndex i + 1 ≤ savedIndex j ∨ savedIndex j + 1 ≤ savedIndex i := by
  have hn : i.val ≠ j.val := fun eq => h (Fin.ext eq)
  unfold savedIndex;omega

end Lantern.Proofs.RISCV64.SidecarFulu
