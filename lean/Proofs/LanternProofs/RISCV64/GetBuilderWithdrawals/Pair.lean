import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def pairLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 108 true (dest a idx+40) 8,
    rwEvent e 112 false (source a idx+32) 8,
    quiet e 116,
    rwEvent e 120 true (dest a idx+48) 8]


theorem runPair (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e a.preset 108 u s) (orig : Bank m a (5 + idx*6) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (a.first + idx))
    (g12 : s.reg 12 = addr (n))
    (g13 : s.reg 13 = addr (dest a idx))
    (g15 : s.reg 15 = addr (2^40)) :
    ∃ v t, Ready e a.preset 124 v t ∧
      Segment e u s v t (pairLog e a idx) ∧
      Bank m a (5 + idx*6+2) t.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (a.first + idx) ∧
      t.reg 12 = addr (n) ∧
      t.reg 13 = addr (dest a idx) ∧
      t.reg 15 = addr (2^40) := by
  let s108 := s
  have h108 : Ready e a.preset 108 u s108 := h
  have k108 : Held e s108 := keep
  have b108 : Bank m a (5 + idx*6) s108.mem := orig
  obtain ⟨u112,s112,h112,p108,r108,wr108⟩ := storeOutput ha h108 (by decide) (by decide)
    11 13 40 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board)
    (destSpan he hi (off:=40) (by decide) (by decide)).fit (destSpan he hi (off:=40) (by decide) (by decide)).aligned (by rw [g13];exact (BitVec.ofNat_add (dest a idx) 40).symm)
    (destSpan he hi (off:=40) (by decide) (by decide)).wr (x:=a.first + idx) g11 (valueLt b108.ok hi m 0)
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 := Bank.item (j:=0) b108 he hi (by decide) wr108
  obtain ⟨u116,s116,h116,p112,z112⟩ := load8 h112 (by decide) (by decide)
    14 (by decide) 10 32 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (source a idx+32) (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).rd q hq))
    (by rw [r108 10,g10];exact (BitVec.ofNat_add (source a idx) 32).symm)
  have x112 : s116.reg 14 = addr (u64At m (source a idx+32)) :=
    z112.value.trans (congrArg addr (show readLE s112.mem (source a idx+32) 8 = u64At m (source a idx+32) from b112.read he (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide))))
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : Bank m a (5 + idx*6+1) s116.mem := by rw [m112];exact b112
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (alu 14 14 15 .OR)
    (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (retireOr _ _ h116.agree h116.board 14 14 15) rfl 14 (by decide)
    (s116.reg 14 ||| s116.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 14 = addr (flagged m (source a idx+32)) := by rw [z116.value,x112,z112.other 15 (by decide),r108 15,g15];exact flag _ _
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : Bank m a (5 + idx*6+1) s120.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,r120,wr120⟩ := storeOutput ha h120 (by decide) (by decide)
    14 13 48 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board)
    (destSpan he hi (off:=48) (by decide) (by decide)).fit (destSpan he hi (off:=48) (by decide) (by decide)).aligned (by rw [z116.other 13 (by decide),z112.other 13 (by decide),r108 13,g13];exact (BitVec.ofNat_add (dest a idx) 48).symm)
    (destSpan he hi (off:=48) (by decide) (by decide)).wr (x:=flagged m (source a idx+32)) x116 (valueLt b120.ok hi m 1)
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  have b124 := Bank.item (j:=1) b120 he hi (by decide) wr120
  exact ⟨_,
    _,
    h124,
    (((p108.join p112).join p116).join p120),
    b124,
    k124,
    (by rw [r120 10, z116.other 10 (by decide), z112.other 10 (by decide), r108 10, g10]),
    (by rw [r120 11, z116.other 11 (by decide), z112.other 11 (by decide), r108 11, g11]),
    (by rw [r120 12, z116.other 12 (by decide), z112.other 12 (by decide), r108 12, g12]),
    (by rw [r120 13, z116.other 13 (by decide), z112.other 13 (by decide), r108 13, g13]),
    (by rw [r120 15, z116.other 15 (by decide), z112.other 15 (by decide), r108 15, g15])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
