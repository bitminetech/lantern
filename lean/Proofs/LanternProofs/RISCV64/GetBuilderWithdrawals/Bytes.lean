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

def bytesLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 124 false (source a idx+0) 8,
    rwEvent e 128 true (dest a idx+56) 8,
    rwEvent e 132 false (source a idx+8) 8,
    rwEvent e 136 true (dest a idx+64) 8,
    rwEvent e 140 false (source a idx+16) 4,
    rwEvent e 144 true (dest a idx+72) 8,
    rwEvent e 148 false (source a idx+24) 8,
    rwEvent e 152 true (dest a idx+80) 8]


theorem runBytes (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e a.preset 124 u s) (orig : Bank m a (5 + idx*6+2) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (a.first + idx))
    (g12 : s.reg 12 = addr (n))
    (g13 : s.reg 13 = addr (dest a idx))
    (g15 : s.reg 15 = addr (2^40)) :
    ∃ v t, Ready e a.preset 156 v t ∧
      Segment e u s v t (bytesLog e a idx) ∧
      Bank m a (5 + idx*6+6) t.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (a.first + idx) ∧
      t.reg 12 = addr (n) ∧
      t.reg 13 = addr (dest a idx) ∧
      t.reg 15 = addr (2^40) := by
  let s124 := s
  have h124 : Ready e a.preset 124 u s124 := h
  have k124 : Held e s124 := keep
  have b124 : Bank m a (5 + idx*6+2) s124.mem := orig
  obtain ⟨u128,s128,h128,p124,z124⟩ := load8 h124 (by decide) (by decide)
    14 (by decide) 10 0 (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (source a idx+0) (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [g10];exact BitVec.add_zero _)
  have x124 : s128.reg 14 = addr (u64At m (source a idx+0)) :=
    z124.value.trans (congrArg addr (show readLE s124.mem (source a idx+0) 8 = u64At m (source a idx+0) from b124.read he (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide))))
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : Bank m a (5 + idx*6+2) s128.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,r128,wr128⟩ := storeOutput ha h128 (by decide) (by decide)
    14 13 56 (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board)
    (destSpan he hi (off:=56) (by decide) (by decide)).fit (destSpan he hi (off:=56) (by decide) (by decide)).aligned (by rw [z124.other 13 (by decide),g13];exact (BitVec.ofNat_add (dest a idx) 56).symm)
    (destSpan he hi (off:=56) (by decide) (by decide)).wr (x:=u64At m (source a idx+0)) x124 (valueLt b128.ok hi m 2)
  have k132 : Held e s132 := fun d hd ne => (r128 _).trans (k128 d hd ne)
  have b132 := Bank.item (j:=2) b128 he hi (by decide) wr128
  obtain ⟨u136,s136,h136,p132,z132⟩ := load8 h132 (by decide) (by decide)
    14 (by decide) 10 8 (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (source a idx+8) (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).rd q hq))
    (by rw [r128 10,z124.other 10 (by decide),g10];exact (BitVec.ofNat_add (source a idx) 8).symm)
  have x132 : s136.reg 14 = addr (u64At m (source a idx+8)) :=
    z132.value.trans (congrArg addr (show readLE s132.mem (source a idx+8) 8 = u64At m (source a idx+8) from b132.read he (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide))))
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : Bank m a (5 + idx*6+3) s136.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,r136,wr136⟩ := storeOutput ha h136 (by decide) (by decide)
    14 13 64 (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board)
    (destSpan he hi (off:=64) (by decide) (by decide)).fit (destSpan he hi (off:=64) (by decide) (by decide)).aligned (by rw [z132.other 13 (by decide),r128 13,z124.other 13 (by decide),g13];exact (BitVec.ofNat_add (dest a idx) 64).symm)
    (destSpan he hi (off:=64) (by decide) (by decide)).wr (x:=u64At m (source a idx+8)) x132 (valueLt b136.ok hi m 3)
  have k140 : Held e s140 := fun d hd ne => (r136 _).trans (k136 d hd ne)
  have b140 := Bank.item (j:=3) b136 he hi (by decide) wr136
  obtain ⟨u144,s144,h144,p140,z140⟩ := load4 h140 (by decide) (by decide)
    14 (by decide) 10 16 (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board) (source a idx+16) (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).fit (by have := (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).aligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).rd q hq))
    (by rw [r136 10,z132.other 10 (by decide),r128 10,z124.other 10 (by decide),g10];exact (BitVec.ofNat_add (source a idx) 16).symm)
  have x140 : s144.reg 14 = addr (u32At m (source a idx+16)) :=
    z140.value.trans (congrArg addr (show readLE s140.mem (source a idx+16) 4 = u32At m (source a idx+16) from b140.read he (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide))))
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : Bank m a (5 + idx*6+4) s144.mem := by rw [m140];exact b140
  obtain ⟨u148,s148,h148,p144,r144,wr144⟩ := storeOutput ha h144 (by decide) (by decide)
    14 13 72 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board)
    (destSpan he hi (off:=72) (by decide) (by decide)).fit (destSpan he hi (off:=72) (by decide) (by decide)).aligned (by rw [z140.other 13 (by decide),r136 13,z132.other 13 (by decide),r128 13,z124.other 13 (by decide),g13];exact (BitVec.ofNat_add (dest a idx) 72).symm)
    (destSpan he hi (off:=72) (by decide) (by decide)).wr (x:=u32At m (source a idx+16)) x140 (valueLt b144.ok hi m 4)
  have k148 : Held e s148 := fun d hd ne => (r144 _).trans (k144 d hd ne)
  have b148 := Bank.item (j:=4) b144 he hi (by decide) wr144
  obtain ⟨u152,s152,h152,p148,z148⟩ := load8 h148 (by decide) (by decide)
    14 (by decide) 10 24 (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (source a idx+24) (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).rd q hq))
    (by rw [r144 10,z140.other 10 (by decide),r136 10,z132.other 10 (by decide),r128 10,z124.other 10 (by decide),g10];exact (BitVec.ofNat_add (source a idx) 24).symm)
  have x148 : s152.reg 14 = addr (u64At m (source a idx+24)) :=
    z148.value.trans (congrArg addr (show readLE s148.mem (source a idx+24) 8 = u64At m (source a idx+24) from b148.read he (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide))))
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : Bank m a (5 + idx*6+5) s152.mem := by rw [m148];exact b148
  obtain ⟨u156,s156,h156,p152,r152,wr152⟩ := storeOutput ha h152 (by decide) (by decide)
    14 13 80 (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board)
    (destSpan he hi (off:=80) (by decide) (by decide)).fit (destSpan he hi (off:=80) (by decide) (by decide)).aligned (by rw [z148.other 13 (by decide),r144 13,z140.other 13 (by decide),r136 13,z132.other 13 (by decide),r128 13,z124.other 13 (by decide),g13];exact (BitVec.ofNat_add (dest a idx) 80).symm)
    (destSpan he hi (off:=80) (by decide) (by decide)).wr (x:=u64At m (source a idx+24)) x148 (valueLt b152.ok hi m 5)
  have k156 : Held e s156 := fun d hd ne => (r152 _).trans (k152 d hd ne)
  have b156 := Bank.item (j:=5) b152 he hi (by decide) wr152
  exact ⟨_,
    _,
    h156,
    (((((((p124.join p128).join p132).join p136).join p140).join p144).join p148).join p152),
    b156,
    k156,
    (by rw [r152 10, z148.other 10 (by decide), r144 10, z140.other 10 (by decide), r136 10, z132.other 10 (by decide), r128 10, z124.other 10 (by decide), g10]),
    (by rw [r152 11, z148.other 11 (by decide), r144 11, z140.other 11 (by decide), r136 11, z132.other 11 (by decide), r128 11, z124.other 11 (by decide), g11]),
    (by rw [r152 12, z148.other 12 (by decide), r144 12, z140.other 12 (by decide), r136 12, z132.other 12 (by decide), r128 12, z124.other 12 (by decide), g12]),
    (by rw [r152 13, z148.other 13 (by decide), r144 13, z140.other 13 (by decide), r136 13, z132.other 13 (by decide), r128 13, z124.other 13 (by decide), g13]),
    (by rw [r152 15, z148.other 15 (by decide), r144 15, z140.other 15 (by decide), r136 15, z132.other 15 (by decide), r128 15, z124.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
