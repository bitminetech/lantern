import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def currentslotLog (e : Env) (a : Args) : List Event := [
    quiet e 180,
    quiet e 184,
    quiet e 188,
    rwEvent e 192 false (a.state+48) 8,
    quiet e 196]


theorem runCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 180 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g12 : s.reg 12 = addr (prevPick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if a.slot.toNat ≤ firstSlot a (current a) then 584 else 200) v t ∧
      Segment e u s v t (currentslotLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a) ∧
      t.reg 17 = addr (header a) ∧
      t.reg 5 = addr (firstSlot a (current a)) := by
  let s180 := s
  have h180 : Ready e a.preset 180 u s180 := h
  have k180 : Held e s180 := keep
  have b180 : s180.mem = s.mem := rfl
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 12 15 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAddi _ _ h180.agree h180.board 12 15 0) rfl 12 (by decide)
    (s180.reg 15 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 12 = addr (current a) := by rw [z180.value,g15];exact BitVec.add_zero _
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180]
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 5 12 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (lantern_store_size.retireAddi _ _ h184.agree h184.board 5 12 0) rfl 5 (by decide)
    (s184.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 5 = addr (current a) := by rw [z184.value,x180];exact BitVec.add_zero _
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : s188.mem = s.mem := by rw [m184];exact b184
  obtain ⟨u192,s192,h192,p188,z188⟩ := writeReg h188 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 5 else 3) .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (lantern_store_size.retireSll _ _ h188.agree h188.board 5 5 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 5 (by decide)
    (s188.reg 5 <<< ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have x188 : s192.reg 5 = addr (firstSlot a (current a)) := by rw [z188.value,x184,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,shiftStart]
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188];exact b188
  obtain ⟨u196,s196,h196,p192,z192⟩ := load8 h192 (by decide) (by decide)
    28 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z188.other 10 (by decide),z184.other 10 (by decide),z180.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x192 : s196.reg 28 = addr (a.slot.toNat) :=
    z192.value.trans (congrArg addr (show readLE s192.mem (a.state+48) 8 = a.slot.toNat from by rw [b192,orig];exact he.slot))
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  obtain ⟨u200,s200,h200,p196,m196,r196⟩ := jump196 h196 (a.slot.toNat ≤ firstSlot a (current a)) (by rw [z192.other 5 (by decide),x188,x192,addrVal (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _)),addrVal a.slot.toNat_lt])
  have k200 : Held e s200 := fun d hd ne => (r196 _).trans (k196 d hd ne)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  exact ⟨_,
    _,
    h200,
    ((((p180.join p184).join p188).join p192).join p196),
    b200,
    k200,
    (by rw [r196 10, z192.other 10 (by decide), z188.other 10 (by decide), z184.other 10 (by decide), z180.other 10 (by decide), g10]),
    (by rw [r196 12, z192.other 12 (by decide), z188.other 12 (by decide), z184.other 12 (by decide), x180]),
    (by rw [r196 14, z192.other 14 (by decide), z188.other 14 (by decide), z184.other 14 (by decide), z180.other 14 (by decide), g14]),
    (by rw [r196 15, z192.other 15 (by decide), z188.other 15 (by decide), z184.other 15 (by decide), z180.other 15 (by decide), g15]),
    (by rw [r196 16, z192.other 16 (by decide), z188.other 16 (by decide), z184.other 16 (by decide), z180.other 16 (by decide), g16]),
    (by rw [r196 17, z192.other 17 (by decide), z188.other 17 (by decide), z184.other 17 (by decide), z180.other 17 (by decide), g17]),
    (by rw [r196 5, z192.other 5 (by decide), x188])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
