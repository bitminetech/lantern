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

def log9 (e : Env) (a : Args) := [
    rwEvent e 216 false (header a + 424) 8,
    rwEvent e 220 true (a.bid+20*8) 8]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 216 u s) (bank : Copied m a 20 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 224 v t ∧
      Segment e u s v t (log9 e a) ∧
      Copied m a 21 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s216 := s
  have h216 : Ready e a.preset 216 u s216 := h
  have k216 : Held e s216 := keep
  have b216 : Copied m a 20 s216.mem := bank
  have span216 : Input a (header a + 424) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u220,s220,h220,p216,z216⟩ := load8 h216 (by decide) (by decide)
    13 (by decide) 11 424 (by generalize a.preset = pr; cases pr <;> decide) (decode216 a.preset _ h216.board) (header a + 424) (span216.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span216.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (424)).symm)
  have x216 : s220.reg 13 = addr (u64At m (header a + 424)) :=
    z216.value.trans (congrArg addr (show readLE s216.mem (header a + 424) 8 = u64At m (header a + 424) from (fromPre he span216 b216)))
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : Copied m a 20 s220.mem := by rw [m216]; exact b216
  obtain ⟨u224,s224,h224,p220,r220,wr220⟩ := storeOutput ha h220 (by decide) (by decide)
    13 12 160 (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board)
    (he.wordFits (d:=20*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z216.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (160)).symm)
    (output (a:=a) (j:=20) (by decide)) (x:=u64At m (header a + 424)) x216 (ComputeForkVersion.u64At_lt _ _)
  have k224 : Held e s224 := fun d hd ne => (r220 _).trans (k220 d hd ne)
  have b224 := record b220 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr220 (by rfl)
  exact ⟨_,
    _,
    h224,
    (p216.join p220),
    b224,
    k224,
    (by rw [r220 10, z216.other 10 (by decide), g10]),
    (by rw [r220 12, z216.other 12 (by decide), g12]),
    (by rw [r220 11, z216.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
