import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def divideLog (e : Env) (a : Args) := [quiet e 24, quiet e 28, quiet e 32, quiet e 36, rwEvent e 40 true (loc a 0) 8, rwEvent e 44 true (loc a 1) 8, quiet e 48]

theorem runDivide (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e a.preset 24 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (newer : w 2 ≤ w 53) (older : w 2 ≤ w 1)
    (g10 : s.reg 10 = addr a.store)
    (g12 : s.reg 12 = addr a.verdict)
    (g13 : s.reg 13 = addr (w 53))
    (g14 : s.reg 14 = addr (w 2))
    (g15 : s.reg 15 = addr (w 1))
    (g16 : s.reg 16 = addr (w 52)) :
    ∃ v t, Ready e a.preset (if curr w ≤ prev w then 176 else 52) v t ∧
      Segment e u s v t (divideLog e a) ∧
      Bank m a t.mem (timed w) ∧
      Held e t ∧
      t.reg 10 = addr a.store ∧
      t.reg 15 = addr (prev w) ∧
      t.reg 17 = addr (curr w) := by
  let s24 := s
  have h24 : Ready e a.preset 24 u s24 := h
  have dur : addr (w 52) ≠ 0#64 := by rw [orig]; exact nz he
  have k24 : Held e s24 := keep
  have b24 : Bank m a s24.mem (w) := bank
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (alu 17 13 14 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_validator_room.retireSub _ _ h24.agree h24.board 17 13 14) rfl 17 (by decide)
    (s24.reg 13 - s24.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 17 = addr (w 53 - w 2) := by rw [z24.value,g13,g14,addrDiff newer]
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : Bank m a s28.mem (w) := by rw [m24]; exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (alu 15 15 14 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (lantern_validator_room.retireSub _ _ h28.agree h28.board 15 15 14) rfl 15 (by decide)
    (s28.reg 15 - s28.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 15 = addr (w 1 - w 2) := by rw [z28.value,z24.other 15 (by decide),g15,z24.other 14 (by decide),g14,addrDiff older]
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : Bank m a s32.mem (w) := by rw [m28]; exact b28
  obtain ⟨u36,s36,h36,p32,z32⟩ := writeReg h32 (by decide) (by decide) (quotient 17 17 16)
    (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (lantern_validator_room.retireGpr h32.agree h32.board 4 _ 17 _ (exec_DIVU _ _ (h32.agree.regs.next _) 16 17 17 (by rw [z28.other 16 (by decide),z24.other 16 (by decide),g16];exact dur))) rfl 17 (by decide)
    (addr ((s32.reg 17).toNat / (s32.reg 16).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have x32 : s36.reg 17 = addr (curr w) := by rw [z32.value,z28.other 17 (by decide),x24,z28.other 16 (by decide),z24.other 16 (by decide),g16,val (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=53) bank (by decide))),val (bound (i:=52) bank (by decide))];rfl
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : Bank m a s36.mem (w) := by rw [m32]; exact b32
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (quotient 15 15 16)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_validator_room.retireGpr h36.agree h36.board 4 _ 15 _ (exec_DIVU _ _ (h36.agree.regs.next _) 16 15 15 (by rw [z32.other 16 (by decide),z28.other 16 (by decide),z24.other 16 (by decide),g16];exact dur))) rfl 15 (by decide)
    (addr ((s36.reg 15).toNat / (s36.reg 16).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 15 = addr (prev w) := by rw [z36.value,z32.other 15 (by decide),x28,z32.other 16 (by decide),z28.other 16 (by decide),z24.other 16 (by decide),g16,val (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=1) bank (by decide))),val (bound (i:=52) bank (by decide))];rfl
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : Bank m a s40.mem (w) := by rw [m36]; exact b36
  obtain ⟨u44,s44,h44,p40,r40,wr40⟩ := storeOutput ha h40 (by decide) (by decide)
    0 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board)
    (fit he (i:=0) (by decide)) (aligned he 0) (by rw [z36.other 12 (by decide),z32.other 12 (by decide),z28.other 12 (by decide),z24.other 12 (by decide),g12];exact BitVec.add_zero _)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k44 : Held e s44 := fun d hd ne => (r40 _).trans (k40 d hd ne)
  have b44 := b40.put he (i:=0) (by decide) wr40
  obtain ⟨u48,s48,h48,p44,r44,wr44⟩ := storeOutput ha h44 (by decide) (by decide)
    13 10 8 (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board)
    (fit he (i:=1) (by decide)) (aligned he 1) (by rw [r40 10,z36.other 10 (by decide),z32.other 10 (by decide),z28.other 10 (by decide),z24.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 8).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 53) (by rw [r40 13, z36.other 13 (by decide), z32.other 13 (by decide), z28.other 13 (by decide), z24.other 13 (by decide), g13]) (bound (i:=53) bank (by decide))
  have k48 : Held e s48 := fun d hd ne => (r44 _).trans (k44 d hd ne)
  have b48 := b44.put he (i:=1) (by decide) wr44
  obtain ⟨u52,s52,h52,p48,m48,r48⟩ := jump48 h48 (curr w ≤ prev w)
    (by rw [r44 15,r40 15,x36,r44 17,r40 17,z36.other 17 (by decide),x32,val (show prev w < 2^64 by rw [orig]; exact prevSmall m a),val (show curr w < 2^64 by rw [orig]; exact currSmall m a)])
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 : Bank m a s52.mem (set (set (w) 0 0) 1 (w 53)) := by rw [m48]; exact b48
  exact ⟨_,
    _,
    h52,
    ((((((p24.join p28).join p32).join p36).join p40).join p44).join p48),
    b52,
    k52,
    (by rw [r48 10, r44 10, r40 10, z36.other 10 (by decide), z32.other 10 (by decide), z28.other 10 (by decide), z24.other 10 (by decide), g10]),
    (by rw [r48 15, r44 15, r40 15, x36]),
    (by rw [r48 17, r44 17, r40 17, z36.other 17 (by decide), x32])⟩

end Lantern.Proofs.RISCV64.OnTick
