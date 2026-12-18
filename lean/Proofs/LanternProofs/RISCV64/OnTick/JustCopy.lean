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
def justcopyLog (e : Env) (a : Args) := [rwEvent e 92 true (loc a 3) 8, rwEvent e 96 false (loc a 14) 8, rwEvent e 100 true (loc a 4) 8, rwEvent e 104 false (loc a 15) 8, rwEvent e 108 true (loc a 5) 8, rwEvent e 112 false (loc a 16) 8, rwEvent e 116 true (loc a 6) 8, rwEvent e 120 false (loc a 17) 8, rwEvent e 124 true (loc a 7) 8]

theorem runJustCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 92 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g14 : s.reg 14 = addr (w 13)) :
    ∃ v t, Ready e a.preset 128 v t ∧
      Segment e u s v t (justcopyLog e a) ∧
      Bank m a t.mem (copy w 3) ∧
      Held e t ∧
      t.reg 10 = addr a.store := by
  let s92 := s
  have h92 : Ready e a.preset 92 u s92 := h
  have k92 : Held e s92 := keep
  have b92 : Bank m a s92.mem (w) := bank
  obtain ⟨u96,s96,h96,p92,r92,wr92⟩ := storeOutput ha h92 (by decide) (by decide)
    14 10 24 (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board)
    (fit he (i:=3) (by decide)) (aligned he 3) (by rw [g10];exact (BitVec.ofNat_add _ 24).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 13) g14 (bound (i:=13) bank (by decide))
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 := b92.put he (i:=3) (by decide) wr92
  obtain ⟨u100,s100,h100,p96,z96⟩ := load8 h96 (by decide) (by decide)
    14 (by decide) 10 112 (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (loc a 14) (fit he (by decide)) (aligned he 14)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r92 10,g10];exact (BitVec.ofNat_add _ 112).symm)
  have x96 : s100.reg 14 = addr (w 14) :=
    z96.value.trans (congrArg addr (show u64At s96.mem (loc a 14) = w 14 from b96.value _ (by decide)))
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : Bank m a s100.mem (set (w) 3 (w 13)) := by rw [m96]; exact b96
  obtain ⟨u104,s104,h104,p100,r100,wr100⟩ := storeOutput ha h100 (by decide) (by decide)
    14 10 32 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board)
    (fit he (i:=4) (by decide)) (aligned he 4) (by rw [z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 32).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 14) x96 (bound (i:=14) bank (by decide))
  have k104 : Held e s104 := fun d hd ne => (r100 _).trans (k100 d hd ne)
  have b104 := b100.put he (i:=4) (by decide) wr100
  obtain ⟨u108,s108,h108,p104,z104⟩ := load8 h104 (by decide) (by decide)
    14 (by decide) 10 120 (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (loc a 15) (fit he (by decide)) (aligned he 15)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 120).symm)
  have x104 : s108.reg 14 = addr (w 15) :=
    z104.value.trans (congrArg addr (show u64At s104.mem (loc a 15) = w 15 from b104.value _ (by decide)))
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : Bank m a s108.mem (set (set (w) 3 (w 13)) 4 (w 14)) := by rw [m104]; exact b104
  obtain ⟨u112,s112,h112,p108,r108,wr108⟩ := storeOutput ha h108 (by decide) (by decide)
    14 10 40 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board)
    (fit he (i:=5) (by decide)) (aligned he 5) (by rw [z104.other 10 (by decide),r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 40).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 15) x104 (bound (i:=15) bank (by decide))
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 := b108.put he (i:=5) (by decide) wr108
  obtain ⟨u116,s116,h116,p112,z112⟩ := load8 h112 (by decide) (by decide)
    14 (by decide) 10 128 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (loc a 16) (fit he (by decide)) (aligned he 16)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r108 10,z104.other 10 (by decide),r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 128).symm)
  have x112 : s116.reg 14 = addr (w 16) :=
    z112.value.trans (congrArg addr (show u64At s112.mem (loc a 16) = w 16 from b112.value _ (by decide)))
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : Bank m a s116.mem (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) := by rw [m112]; exact b112
  obtain ⟨u120,s120,h120,p116,r116,wr116⟩ := storeOutput ha h116 (by decide) (by decide)
    14 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board)
    (fit he (i:=6) (by decide)) (aligned he 6) (by rw [z112.other 10 (by decide),r108 10,z104.other 10 (by decide),r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 48).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 16) x112 (bound (i:=16) bank (by decide))
  have k120 : Held e s120 := fun d hd ne => (r116 _).trans (k116 d hd ne)
  have b120 := b116.put he (i:=6) (by decide) wr116
  obtain ⟨u124,s124,h124,p120,z120⟩ := load8 h120 (by decide) (by decide)
    14 (by decide) 10 136 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board) (loc a 17) (fit he (by decide)) (aligned he 17)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [r116 10,z112.other 10 (by decide),r108 10,z104.other 10 (by decide),r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 136).symm)
  have x120 : s124.reg 14 = addr (w 17) :=
    z120.value.trans (congrArg addr (show u64At s120.mem (loc a 17) = w 17 from b120.value _ (by decide)))
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : Bank m a s124.mem (set (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) 6 (w 16)) := by rw [m120]; exact b120
  obtain ⟨u128,s128,h128,p124,r124,wr124⟩ := storeOutput ha h124 (by decide) (by decide)
    14 10 56 (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board)
    (fit he (i:=7) (by decide)) (aligned he 7) (by rw [z120.other 10 (by decide),r116 10,z112.other 10 (by decide),r108 10,z104.other 10 (by decide),r100 10,z96.other 10 (by decide),r92 10,g10];exact (BitVec.ofNat_add _ 56).symm)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=w 17) x120 (bound (i:=17) bank (by decide))
  have k128 : Held e s128 := fun d hd ne => (r124 _).trans (k124 d hd ne)
  have b128 := b124.put he (i:=7) (by decide) wr124
  exact ⟨_,
    _,
    h128,
    ((((((((p92.join p96).join p100).join p104).join p108).join p112).join p116).join p120).join p124),
    b128,
    k128,
    (by rw [r124 10, z120.other 10 (by decide), r116 10, z112.other 10 (by decide), r108 10, z104.other 10 (by decide), r100 10, z96.other 10 (by decide), r92 10, g10])⟩

end Lantern.Proofs.RISCV64.OnTick
