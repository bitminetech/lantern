import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def lengthLog (e : Env) (a : Args) : List Event := [
    quiet e 164,
    quiet e 168,
    quiet e 172,
    rwEvent e 176 true (a.out+16) 8,
    quiet e 180,
    quiet e 184]


theorem runLength (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e a.preset 164 u s)
    (keep : Held e s)
    (g11 : s.reg 11 = addr (body a))
    (g12 : s.reg 12 = addr (cell a (signers a).length))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 188 v t ∧
      Segment e u s v t (lengthLog e a) ∧
      Wrote s.mem t.mem (a.out+16) 8 ((signers a).length) ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3*0)) ∧
      t.reg 12 = addr (dest a (3*0)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6-0) := by
  let s164 := s
  have h164 : Ready e a.preset 164 u s164 := h
  have k164 : Held e s164 := keep
  have b164 : s164.mem = s.mem := rfl
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 10 13 168)
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (lantern_store_size.retireAddi _ _ h164.agree h164.board 10 13 168) rfl 10 (by decide)
    (s164.reg 13 + (168 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 10 = addr (a.out+168) := by rw [z164.value,g13];exact plusAddr _ 168 _ rfl
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164]
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (alu 12 12 10 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_validator_room.retireGpr h168.agree h168.board 4 _ 12 _ (exec_RTYPE _ s168 (h168.agree.regs.next _) 10 12 12 .SUB)) rfl 12 (by decide)
    (s168.reg 12 - s168.reg 10) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 12 = addr (8*(signers a).length) := by rw [z168.value,z164.other 12 (by decide),g12,x164,lengthDiff]
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (shift 12 12 3 .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (lantern_store_size.retireSrl _ _ h172.agree h172.board 12 12 3) rfl 12 (by decide)
    (s172.reg 12 >>> (3 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 12 = addr ((signers a).length) := by rw [z172.value,x168];exact Eq.trans (show _ = addr (8*(signers a).length) >>> (3:Nat) by generalize a.preset = pr;cases pr <;> rfl) (shiftCount a)
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  obtain ⟨u180,s180,h180,p176,r176,wr176⟩ := storeOutput ha h176 (by decide) (by decide)
    12 13 16 (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board)
    (fixedSpan he en hit (off:=16) (by decide)).fit ((fixedSpan he en hit (off:=16) (by decide)).aligned) (by rw [z172.other 13 (by decide),z168.other 13 (by decide),z164.other 13 (by decide),g13];apply plusAddr (y:=16);omega)
    (fixedSpan he en hit (off:=16) (by decide)).wr (x:=(signers a).length) x172 (by have := lengthBound a;have := sizes a;omega)
  have k180 : Held e s180 := fun d hd ne => (r176 _).trans (k176 d hd ne)
  rw [b176] at wr176
  have b180 := wr176
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 12 13 24)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAddi _ _ h180.agree h180.board 12 13 24) rfl 12 (by decide)
    (s180.reg 13 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 12 = addr (dest a (3*0)) := by rw [z180.value,r176 13,z172.other 13 (by decide),z168.other 13 (by decide),z164.other 13 (by decide),g13];exact plusAddr _ 24 _ rfl
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : Wrote s.mem s184.mem (a.out+16) 8 ((signers a).length) := by rw [m180];exact b180
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 16 0 6)
    (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (lantern_store_size.retireAddi _ _ h184.agree h184.board 16 0 6) rfl 16 (by decide)
    (s184.reg 0 + (6 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 16 = addr (6) := by rw [z184.value,show s184.reg 0 = 0 from rfl];rfl
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : Wrote s.mem s188.mem (a.out+16) 8 ((signers a).length) := by rw [m184];exact b184
  exact ⟨_,
    _,
    h188,
    (((((p164.join p168).join p172).join p176).join p180).join p184),
    b188,
    k188,
    (by rw [z184.other 10 (by decide), z180.other 10 (by decide), r176 10, z172.other 10 (by decide), z168.other 10 (by decide), x164]),
    (by rw [z184.other 11 (by decide),z180.other 11 (by decide),r176 11,z172.other 11 (by decide),z168.other 11 (by decide),z164.other 11 (by decide),g11];rfl),
    (by rw [z184.other 12 (by decide), x180]),
    (by rw [z184.other 13 (by decide), z180.other 13 (by decide), r176 13, z172.other 13 (by decide), z168.other 13 (by decide), z164.other 13 (by decide), g13]),
    (by rw [x184])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
