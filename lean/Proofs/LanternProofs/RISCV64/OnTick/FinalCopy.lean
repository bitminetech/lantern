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
def finalcopyLog (e : Env) (a : Args) := [rwEvent e 140 true (loc a 8) 8, rwEvent e 144 false (loc a 19) 8, rwEvent e 148 true (loc a 9) 8, rwEvent e 152 false (loc a 20) 8, rwEvent e 156 true (loc a 10) 8, rwEvent e 160 false (loc a 21) 8, rwEvent e 164 true (loc a 11) 8, rwEvent e 168 false (loc a 22) 8, rwEvent e 172 true (loc a 12) 8]

theorem runFinalCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 140 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g14 : s.reg 14 = addr (w 18)) :
    ∃ v t, Ready e a.preset 176 v t ∧
      Segment e u s v t (finalcopyLog e a) ∧
      Bank m a t.mem (copy w 8) ∧
      Held e t ∧
      t.reg 10 = addr a.store := by
  let s140 := s
  have h140 : Ready e a.preset 140 u s140 := h
  have k140 : Held e s140 := keep
  have b140 : Bank m a s140.mem (w) := bank
  obtain ⟨u144,s144,h144,p140,r140,wr140⟩ := storeOutput ha h140 (by decide) (by decide)
    14 10 64 (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board)
    (fit he (i:=8) (by decide)) (aligned he 8) (by rw [g10];exact (BitVec.ofNat_add _ 64).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 18) g14 (bound (i:=18) bank (by decide))
  have k144 : Held e s144 := fun d hd ne => (r140 _).trans (k140 d hd ne)
  have b144 := b140.put he (i:=8) (by decide) wr140
  obtain ⟨u148,s148,h148,p144,z144⟩ := load8 h144 (by decide) (by decide)
    14 (by decide) 10 152 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board) (loc a 19) (fit he (by decide)) (aligned he 19)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r140 10,g10];exact (BitVec.ofNat_add _ 152).symm)
  have x144 : s148.reg 14 = addr (w 19) :=
    z144.value.trans (congrArg addr (show u64At s144.mem (loc a 19) = w 19 from b144.value _ (by decide)))
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : Bank m a s148.mem (set (w) 8 (w 18)) := by rw [m144]; exact b144
  obtain ⟨u152,s152,h152,p148,r148,wr148⟩ := storeOutput ha h148 (by decide) (by decide)
    14 10 72 (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board)
    (fit he (i:=9) (by decide)) (aligned he 9) (by rw [z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 72).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 19) x144 (bound (i:=19) bank (by decide))
  have k152 : Held e s152 := fun d hd ne => (r148 _).trans (k148 d hd ne)
  have b152 := b148.put he (i:=9) (by decide) wr148
  obtain ⟨u156,s156,h156,p152,z152⟩ := load8 h152 (by decide) (by decide)
    14 (by decide) 10 160 (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (loc a 20) (fit he (by decide)) (aligned he 20)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 160).symm)
  have x152 : s156.reg 14 = addr (w 20) :=
    z152.value.trans (congrArg addr (show u64At s152.mem (loc a 20) = w 20 from b152.value _ (by decide)))
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : Bank m a s156.mem (set (set (w) 8 (w 18)) 9 (w 19)) := by rw [m152]; exact b152
  obtain ⟨u160,s160,h160,p156,r156,wr156⟩ := storeOutput ha h156 (by decide) (by decide)
    14 10 80 (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board)
    (fit he (i:=10) (by decide)) (aligned he 10) (by rw [z152.other 10 (by decide),r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 80).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 20) x152 (bound (i:=20) bank (by decide))
  have k160 : Held e s160 := fun d hd ne => (r156 _).trans (k156 d hd ne)
  have b160 := b156.put he (i:=10) (by decide) wr156
  obtain ⟨u164,s164,h164,p160,z160⟩ := load8 h160 (by decide) (by decide)
    14 (by decide) 10 168 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (loc a 21) (fit he (by decide)) (aligned he 21)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r156 10,z152.other 10 (by decide),r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 168).symm)
  have x160 : s164.reg 14 = addr (w 21) :=
    z160.value.trans (congrArg addr (show u64At s160.mem (loc a 21) = w 21 from b160.value _ (by decide)))
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : Bank m a s164.mem (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) := by rw [m160]; exact b160
  obtain ⟨u168,s168,h168,p164,r164,wr164⟩ := storeOutput ha h164 (by decide) (by decide)
    14 10 88 (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board)
    (fit he (i:=11) (by decide)) (aligned he 11) (by rw [z160.other 10 (by decide),r156 10,z152.other 10 (by decide),r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 88).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 21) x160 (bound (i:=21) bank (by decide))
  have k168 : Held e s168 := fun d hd ne => (r164 _).trans (k164 d hd ne)
  have b168 := b164.put he (i:=11) (by decide) wr164
  obtain ⟨u172,s172,h172,p168,z168⟩ := load8 h168 (by decide) (by decide)
    14 (by decide) 10 176 (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (loc a 22) (fit he (by decide)) (aligned he 22)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r164 10,z160.other 10 (by decide),r156 10,z152.other 10 (by decide),r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 176).symm)
  have x168 : s172.reg 14 = addr (w 22) :=
    z168.value.trans (congrArg addr (show u64At s168.mem (loc a 22) = w 22 from b168.value _ (by decide)))
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : Bank m a s172.mem (set (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) 11 (w 21)) := by rw [m168]; exact b168
  obtain ⟨u176,s176,h176,p172,r172,wr172⟩ := storeOutput ha h172 (by decide) (by decide)
    14 10 96 (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board)
    (fit he (i:=12) (by decide)) (aligned he 12) (by rw [z168.other 10 (by decide),r164 10,z160.other 10 (by decide),r156 10,z152.other 10 (by decide),r148 10,z144.other 10 (by decide),r140 10,g10];exact (BitVec.ofNat_add _ 96).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 22) x168 (bound (i:=22) bank (by decide))
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 := b172.put he (i:=12) (by decide) wr172
  exact ⟨_,
    _,
    h176,
    ((((((((p140.join p144).join p148).join p152).join p156).join p160).join p164).join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), r164 10, z160.other 10 (by decide), r156 10, z152.other 10 (by decide), r148 10, z144.other 10 (by decide), r140 10, g10])⟩

end Lantern.Proofs.RISCV64.OnTick
