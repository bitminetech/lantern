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

def log2 (e : Env) (a : Args) := [
    rwEvent e 60 false (a.pre + 88) 8,
    rwEvent e 64 true (a.bid+5*8) 8,
    rwEvent e 68 false (a.pre + 96) 8,
    rwEvent e 72 true (a.bid+6*8) 8,
    rwEvent e 76 false (a.pre + 104) 8,
    rwEvent e 80 true (a.bid+7*8) 8,
    rwEvent e 84 false (a.pre + 112) 8,
    rwEvent e 88 true (a.bid+8*8) 8]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 60 u s) (bank : Copied m a 5 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 92 v t ∧
      Segment e u s v t (log2 e a) ∧
      Copied m a 9 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s60 := s
  have h60 : Ready e a.preset 60 u s60 := h
  have k60 : Held e s60 := keep
  have b60 : Copied m a 5 s60.mem := bank
  have span60 : Input a (a.pre + 88) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u64,s64,h64,p60,z60⟩ := load8 h60 (by decide) (by decide)
    13 (by decide) 10 88 (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (a.pre + 88) (span60.fit he) (by have := he.preAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span60.read q hq))
    (by rw [g10];exact (BitVec.ofNat_add _ (88)).symm)
  have x60 : s64.reg 13 = addr (u64At m (a.pre + 88)) :=
    z60.value.trans (congrArg addr (show readLE s60.mem (a.pre + 88) 8 = u64At m (a.pre + 88) from (fromPre he span60 b60)))
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : Copied m a 5 s64.mem := by rw [m60]; exact b60
  obtain ⟨u68,s68,h68,p64,r64,wr64⟩ := storeOutput ha h64 (by decide) (by decide)
    13 12 40 (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board)
    (he.wordFits (d:=5*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z60.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (40)).symm)
    (output (a:=a) (j:=5) (by decide)) (x:=u64At m (a.pre + 88)) x60 (ComputeForkVersion.u64At_lt _ _)
  have k68 : Held e s68 := fun d hd ne => (r64 _).trans (k64 d hd ne)
  have b68 := record b64 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr64 (by rfl)
  have span68 : Input a (a.pre + 96) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u72,s72,h72,p68,z68⟩ := load8 h68 (by decide) (by decide)
    13 (by decide) 10 96 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (a.pre + 96) (span68.fit he) (by have := he.preAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span68.read q hq))
    (by rw [r64 10,z60.other 10 (by decide),g10];exact (BitVec.ofNat_add _ (96)).symm)
  have x68 : s72.reg 13 = addr (u64At m (a.pre + 96)) :=
    z68.value.trans (congrArg addr (show readLE s68.mem (a.pre + 96) 8 = u64At m (a.pre + 96) from (fromPre he span68 b68)))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : Copied m a 6 s72.mem := by rw [m68]; exact b68
  obtain ⟨u76,s76,h76,p72,r72,wr72⟩ := storeOutput ha h72 (by decide) (by decide)
    13 12 48 (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board)
    (he.wordFits (d:=6*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z68.other 12 (by decide),r64 12,z60.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (48)).symm)
    (output (a:=a) (j:=6) (by decide)) (x:=u64At m (a.pre + 96)) x68 (ComputeForkVersion.u64At_lt _ _)
  have k76 : Held e s76 := fun d hd ne => (r72 _).trans (k72 d hd ne)
  have b76 := record b72 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr72 (by rfl)
  have span76 : Input a (a.pre + 104) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u80,s80,h80,p76,z76⟩ := load8 h76 (by decide) (by decide)
    13 (by decide) 10 104 (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (a.pre + 104) (span76.fit he) (by have := he.preAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span76.read q hq))
    (by rw [r72 10,z68.other 10 (by decide),r64 10,z60.other 10 (by decide),g10];exact (BitVec.ofNat_add _ (104)).symm)
  have x76 : s80.reg 13 = addr (u64At m (a.pre + 104)) :=
    z76.value.trans (congrArg addr (show readLE s76.mem (a.pre + 104) 8 = u64At m (a.pre + 104) from (fromPre he span76 b76)))
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : Copied m a 7 s80.mem := by rw [m76]; exact b76
  obtain ⟨u84,s84,h84,p80,r80,wr80⟩ := storeOutput ha h80 (by decide) (by decide)
    13 12 56 (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board)
    (he.wordFits (d:=7*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z76.other 12 (by decide),r72 12,z68.other 12 (by decide),r64 12,z60.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (56)).symm)
    (output (a:=a) (j:=7) (by decide)) (x:=u64At m (a.pre + 104)) x76 (ComputeForkVersion.u64At_lt _ _)
  have k84 : Held e s84 := fun d hd ne => (r80 _).trans (k80 d hd ne)
  have b84 := record b80 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr80 (by rfl)
  have span84 : Input a (a.pre + 112) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u88,s88,h88,p84,z84⟩ := load8 h84 (by decide) (by decide)
    13 (by decide) 10 112 (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (a.pre + 112) (span84.fit he) (by have := he.preAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span84.read q hq))
    (by rw [r80 10,z76.other 10 (by decide),r72 10,z68.other 10 (by decide),r64 10,z60.other 10 (by decide),g10];exact (BitVec.ofNat_add _ (112)).symm)
  have x84 : s88.reg 13 = addr (u64At m (a.pre + 112)) :=
    z84.value.trans (congrArg addr (show readLE s84.mem (a.pre + 112) 8 = u64At m (a.pre + 112) from (fromPre he span84 b84)))
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : Copied m a 8 s88.mem := by rw [m84]; exact b84
  obtain ⟨u92,s92,h92,p88,r88,wr88⟩ := storeOutput ha h88 (by decide) (by decide)
    13 12 64 (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board)
    (he.wordFits (d:=8*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z84.other 12 (by decide),r80 12,z76.other 12 (by decide),r72 12,z68.other 12 (by decide),r64 12,z60.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (64)).symm)
    (output (a:=a) (j:=8) (by decide)) (x:=u64At m (a.pre + 112)) x84 (ComputeForkVersion.u64At_lt _ _)
  have k92 : Held e s92 := fun d hd ne => (r88 _).trans (k88 d hd ne)
  have b92 := record b88 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr88 (by rfl)
  exact ⟨_,
    _,
    h92,
    (((((((p60.join p64).join p68).join p72).join p76).join p80).join p84).join p88),
    b92,
    k92,
    (by rw [r88 10, z84.other 10 (by decide), r80 10, z76.other 10 (by decide), r72 10, z68.other 10 (by decide), r64 10, z60.other 10 (by decide), g10]),
    (by rw [r88 12, z84.other 12 (by decide), r80 12, z76.other 12 (by decide), r72 12, z68.other 12 (by decide), r64 12, z60.other 12 (by decide), g12]),
    (by rw [r88 11, z84.other 11 (by decide), r80 11, z76.other 11 (by decide), r72 11, z68.other 11 (by decide), r64 11, z60.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
