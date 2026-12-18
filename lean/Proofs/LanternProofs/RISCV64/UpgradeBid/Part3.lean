import LanternProofs.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeBid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.UpgradeBid

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log3 (e : Env) (a : Args) := [
    rwEvent e 92 false (header a + 496) 8,
    rwEvent e 96 true (a.bid+9*8) 8,
    rwEvent e 100 false (header a + 504) 8,
    rwEvent e 104 true (a.bid+10*8) 8,
    rwEvent e 108 false (header a + 512) 8,
    rwEvent e 112 true (a.bid+11*8) 8,
    rwEvent e 116 false (header a + 520) 8,
    rwEvent e 120 true (a.bid+12*8) 8]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 92 u s) (bank : Copied m a 9 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 124 v t ∧
      Segment e u s v t (log3 e a) ∧
      Copied m a 13 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s92 := s
  have h92 : Ready e a.preset 92 u s92 := h
  have k92 : Held e s92 := keep
  have b92 : Copied m a 9 s92.mem := bank
  have span92 : Input a (header a + 496) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u96,s96,h96,p92,z92⟩ := load8 h92 (by decide) (by decide)
    13 (by decide) 11 496 (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (header a + 496) (span92.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span92.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (496)).symm)
  have x92 : s96.reg 13 = addr (u64At m (header a + 496)) :=
    z92.value.trans (congrArg addr (show readLE s92.mem (header a + 496) 8 = u64At m (header a + 496) from (fromPre he span92 b92)))
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : Copied m a 9 s96.mem := by rw [m92]; exact b92
  obtain ⟨u100,s100,h100,p96,r96,wr96⟩ := storeOutput ha h96 (by decide) (by decide)
    13 12 72 (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board)
    (he.wordFits (d:=9*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z92.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (72)).symm)
    (output (a:=a) (j:=9) (by decide)) (x:=u64At m (header a + 496)) x92 (ComputeForkVersion.u64At_lt _ _)
  have k100 : Held e s100 := fun d hd ne => (r96 _).trans (k96 d hd ne)
  have b100 := record b96 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr96 (by rfl)
  have span100 : Input a (header a + 504) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    13 (by decide) 11 504 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (header a + 504) (span100.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span100.read q hq))
    (by rw [r96 11,z92.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (504)).symm)
  have x100 : s104.reg 13 = addr (u64At m (header a + 504)) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (header a + 504) 8 = u64At m (header a + 504) from (fromPre he span100 b100)))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : Copied m a 10 s104.mem := by rw [m100]; exact b100
  obtain ⟨u108,s108,h108,p104,r104,wr104⟩ := storeOutput ha h104 (by decide) (by decide)
    13 12 80 (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board)
    (he.wordFits (d:=10*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z100.other 12 (by decide),r96 12,z92.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (80)).symm)
    (output (a:=a) (j:=10) (by decide)) (x:=u64At m (header a + 504)) x100 (ComputeForkVersion.u64At_lt _ _)
  have k108 : Held e s108 := fun d hd ne => (r104 _).trans (k104 d hd ne)
  have b108 := record b104 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr104 (by rfl)
  have span108 : Input a (header a + 512) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u112,s112,h112,p108,z108⟩ := load8 h108 (by decide) (by decide)
    13 (by decide) 11 512 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (header a + 512) (span108.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span108.read q hq))
    (by rw [r104 11,z100.other 11 (by decide),r96 11,z92.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (512)).symm)
  have x108 : s112.reg 13 = addr (u64At m (header a + 512)) :=
    z108.value.trans (congrArg addr (show readLE s108.mem (header a + 512) 8 = u64At m (header a + 512) from (fromPre he span108 b108)))
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : Copied m a 11 s112.mem := by rw [m108]; exact b108
  obtain ⟨u116,s116,h116,p112,r112,wr112⟩ := storeOutput ha h112 (by decide) (by decide)
    13 12 88 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board)
    (he.wordFits (d:=11*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z108.other 12 (by decide),r104 12,z100.other 12 (by decide),r96 12,z92.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (88)).symm)
    (output (a:=a) (j:=11) (by decide)) (x:=u64At m (header a + 512)) x108 (ComputeForkVersion.u64At_lt _ _)
  have k116 : Held e s116 := fun d hd ne => (r112 _).trans (k112 d hd ne)
  have b116 := record b112 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr112 (by rfl)
  have span116 : Input a (header a + 520) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u120,s120,h120,p116,z116⟩ := load8 h116 (by decide) (by decide)
    13 (by decide) 11 520 (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (header a + 520) (span116.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span116.read q hq))
    (by rw [r112 11,z108.other 11 (by decide),r104 11,z100.other 11 (by decide),r96 11,z92.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (520)).symm)
  have x116 : s120.reg 13 = addr (u64At m (header a + 520)) :=
    z116.value.trans (congrArg addr (show readLE s116.mem (header a + 520) 8 = u64At m (header a + 520) from (fromPre he span116 b116)))
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : Copied m a 12 s120.mem := by rw [m116]; exact b116
  obtain ⟨u124,s124,h124,p120,r120,wr120⟩ := storeOutput ha h120 (by decide) (by decide)
    13 12 96 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board)
    (he.wordFits (d:=12*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z116.other 12 (by decide),r112 12,z108.other 12 (by decide),r104 12,z100.other 12 (by decide),r96 12,z92.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (96)).symm)
    (output (a:=a) (j:=12) (by decide)) (x:=u64At m (header a + 520)) x116 (ComputeForkVersion.u64At_lt _ _)
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  have b124 := record b120 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr120 (by rfl)
  exact ⟨_,
    _,
    h124,
    (((((((p92.join p96).join p100).join p104).join p108).join p112).join p116).join p120),
    b124,
    k124,
    (by rw [r120 10, z116.other 10 (by decide), r112 10, z108.other 10 (by decide), r104 10, z100.other 10 (by decide), r96 10, z92.other 10 (by decide), g10]),
    (by rw [r120 12, z116.other 12 (by decide), r112 12, z108.other 12 (by decide), r104 12, z100.other 12 (by decide), r96 12, z92.other 12 (by decide), g12]),
    (by rw [r120 11, z116.other 11 (by decide), r112 11, z108.other 11 (by decide), r104 11, z100.other 11 (by decide), r96 11, z92.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
