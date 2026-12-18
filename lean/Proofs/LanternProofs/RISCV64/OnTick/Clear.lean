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
def clearLog (e : Env) (a : Args) := [rwEvent e 52 true (loc a 23) 8, rwEvent e 56 true (loc a 24) 8, rwEvent e 60 true (loc a 25) 8, rwEvent e 64 true (loc a 26) 8, quiet e 68, quiet e 72, quiet e 76]

theorem runClear (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e a.preset 52 u s) (bank : Bank m a s.mem (timed w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g15 : s.reg 15 = addr (prev w))
    (g17 : s.reg 17 = addr (curr w)) :
    ∃ v t, Ready e a.preset (if curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset then 176 else 80) v t ∧
      Segment e u s v t (clearLog e a) ∧
      Bank m a t.mem (reset (timed w)) ∧
      Held e t ∧
      t.reg 10 = addr a.store := by
  let s52 := s
  have h52 : Ready e a.preset 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : Bank m a s52.mem (timed w) := bank
  obtain ⟨u56,s56,h56,p52,r52,wr52⟩ := storeOutput ha h52 (by decide) (by decide)
    0 10 184 (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board)
    (fit he (i:=23) (by decide)) (aligned he 23) (by rw [g10];exact (BitVec.ofNat_add _ 184).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 := b52.put he (i:=23) (by decide) wr52
  obtain ⟨u60,s60,h60,p56,r56,wr56⟩ := storeOutput ha h56 (by decide) (by decide)
    0 10 192 (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board)
    (fit he (i:=24) (by decide)) (aligned he 24) (by rw [r52 10,g10];exact (BitVec.ofNat_add _ 192).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k60 : Held e s60 := fun d hd ne => (r56 _).trans (k56 d hd ne)
  have b60 := b56.put he (i:=24) (by decide) wr56
  obtain ⟨u64,s64,h64,p60,r60,wr60⟩ := storeOutput ha h60 (by decide) (by decide)
    0 10 200 (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board)
    (fit he (i:=25) (by decide)) (aligned he 25) (by rw [r56 10,r52 10,g10];exact (BitVec.ofNat_add _ 200).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k64 : Held e s64 := fun d hd ne => (r60 _).trans (k60 d hd ne)
  have b64 := b60.put he (i:=25) (by decide) wr60
  obtain ⟨u68,s68,h68,p64,r64,wr64⟩ := storeOutput ha h64 (by decide) (by decide)
    0 10 208 (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board)
    (fit he (i:=26) (by decide)) (aligned he 26) (by rw [r60 10,r56 10,r52 10,g10];exact (BitVec.ofNat_add _ 208).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k68 : Held e s68 := fun d hd ne => (r64 _).trans (k64 d hd ne)
  have b68 := b64.put he (i:=26) (by decide) wr64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (shift 15 15 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (lantern_store_size.retireSrl _ _ h68.agree h68.board 15 15 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 15 (by decide)
    (s68.reg 15 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 15 = addr (prev w / slotsPerEpoch a.preset) := by rw [z68.value,r64 15,r60 15,r56 15,r52 15,g15,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl,shiftAddr a.preset (show prev w < 2^64 by rw [orig]; exact prevSmall m a)]
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : Bank m a s72.mem (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m68]; exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (shift 17 17 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireSrl _ _ h72.agree h72.board 17 17 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 17 (by decide)
    (s72.reg 17 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 17 = addr (curr w / slotsPerEpoch a.preset) := by rw [z72.value,z68.other 17 (by decide),r64 17,r60 17,r56 17,r52 17,g17,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl,shiftAddr a.preset (show curr w < 2^64 by rw [orig]; exact currSmall m a)]
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : Bank m a s76.mem (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m72]; exact b72
  obtain ⟨u80,s80,h80,p76,m76,r76⟩ := jump76 h76 (curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset)
    (by rw [z72.other 15 (by decide),x68,x72,val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show prev w < 2^64 by rw [orig]; exact prevSmall m a)),val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show curr w < 2^64 by rw [orig]; exact currSmall m a))])
  have k80 : Held e s80 := fun d hd ne => (r76 _).trans (k76 d hd ne)
  have b80 : Bank m a s80.mem (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m76]; exact b76
  exact ⟨_,
    _,
    h80,
    ((((((p52.join p56).join p60).join p64).join p68).join p72).join p76),
    b80,
    k80,
    (by rw [r76 10, z72.other 10 (by decide), z68.other 10 (by decide), r64 10, r60 10, r56 10, r52 10, g10])⟩

end Lantern.Proofs.RISCV64.OnTick
