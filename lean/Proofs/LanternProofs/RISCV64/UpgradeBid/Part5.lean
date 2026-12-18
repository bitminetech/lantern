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

def log5 (e : Env) (a : Args) := [
    rwEvent e 144 false (header a + 388) 4,
    rwEvent e 148 false (header a + 392) 4,
    quiet e 152,
    quiet e 156,
    rwEvent e 160 true (a.bid+14*8) 8]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 144 u s) (bank : Copied m a 14 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 164 v t ∧
      Segment e u s v t (log5 e a) ∧
      Copied m a 15 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s144 := s
  have h144 : Ready e a.preset 144 u s144 := h
  have k144 : Held e s144 := keep
  have b144 : Copied m a 14 s144.mem := bank
  have span144 : Input a (header a + 388) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u148,s148,h148,p144,z144⟩ := load4 h144 (by decide) (by decide)
    13 (by decide) 11 388 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board) (header a + 388) (span144.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span144.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (388)).symm)
  have x144 : s148.reg 13 = addr (readLE m (header a + 388) 4) :=
    z144.value.trans (congrArg addr (show readLE s144.mem (header a + 388) 4 = readLE m (header a + 388) 4 from (fromPre he span144 b144)))
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : Copied m a 14 s148.mem := by rw [m144]; exact b144
  have span148 : Input a (header a + 392) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u152,s152,h152,p148,z148⟩ := load4 h148 (by decide) (by decide)
    14 (by decide) 11 392 (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (header a + 392) (span148.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span148.read q hq))
    (by rw [z144.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (392)).symm)
  have x148 : s152.reg 14 = addr (readLE m (header a + 392) 4) :=
    z148.value.trans (congrArg addr (show readLE s148.mem (header a + 392) 4 = readLE m (header a + 392) 4 from (fromPre he span148 b148)))
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : Copied m a 14 s152.mem := by rw [m148]; exact b148
  obtain ⟨u156,s156,h156,p152,z152⟩ := writeReg h152 (by decide) (by decide) (shift 14 14 0x20 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (lantern_store_size.retireSll _ _ h152.agree h152.board 14 14 32) rfl 14 (by decide)
    (s152.reg 14 <<< 32) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have x152 : s156.reg 14 = addr (readLE m (header a + 392) 4) <<< 32 := by rw [z152.value,x148]
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : Copied m a 14 s156.mem := by rw [m152]; exact b152
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (alu 13 13 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_store_size.retireAdd _ _ h156.agree h156.board 13 13 14) rfl 13 (by decide)
    (s156.reg 13 + s156.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 13 = addr (u64At m (header a + 388)) := by rw [z156.value,z152.other 13 (by decide),z148.other 13 (by decide),x144,x152];exact join32 m (header a + 388)
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : Copied m a 14 s160.mem := by rw [m156]; exact b156
  obtain ⟨u164,s164,h164,p160,r160,wr160⟩ := storeOutput ha h160 (by decide) (by decide)
    13 12 112 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board)
    (he.wordFits (d:=14*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z156.other 12 (by decide),z152.other 12 (by decide),z148.other 12 (by decide),z144.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (112)).symm)
    (output (a:=a) (j:=14) (by decide)) (x:=u64At m (header a + 388)) x156 (ComputeForkVersion.u64At_lt _ _)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  have b164 := record b160 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr160 (by rfl)
  exact ⟨_,
    _,
    h164,
    ((((p144.join p148).join p152).join p156).join p160),
    b164,
    k164,
    (by rw [r160 10, z156.other 10 (by decide), z152.other 10 (by decide), z148.other 10 (by decide), z144.other 10 (by decide), g10]),
    (by rw [r160 12, z156.other 12 (by decide), z152.other 12 (by decide), z148.other 12 (by decide), z144.other 12 (by decide), g12]),
    (by rw [r160 11, z156.other 11 (by decide), z152.other 11 (by decide), z148.other 11 (by decide), z144.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
