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

def log4 (e : Env) (a : Args) := [
    rwEvent e 124 false (header a + 380) 4,
    rwEvent e 128 false (header a + 384) 4,
    quiet e 132,
    quiet e 136,
    rwEvent e 140 true (a.bid+13*8) 8]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 124 u s) (bank : Copied m a 13 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 144 v t ∧
      Segment e u s v t (log4 e a) ∧
      Copied m a 14 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s124 := s
  have h124 : Ready e a.preset 124 u s124 := h
  have k124 : Held e s124 := keep
  have b124 : Copied m a 13 s124.mem := bank
  have span124 : Input a (header a + 380) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u128,s128,h128,p124,z124⟩ := load4 h124 (by decide) (by decide)
    13 (by decide) 11 380 (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (header a + 380) (span124.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span124.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (380)).symm)
  have x124 : s128.reg 13 = addr (readLE m (header a + 380) 4) :=
    z124.value.trans (congrArg addr (show readLE s124.mem (header a + 380) 4 = readLE m (header a + 380) 4 from (fromPre he span124 b124)))
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : Copied m a 13 s128.mem := by rw [m124]; exact b124
  have span128 : Input a (header a + 384) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u132,s132,h132,p128,z128⟩ := load4 h128 (by decide) (by decide)
    14 (by decide) 11 384 (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (header a + 384) (span128.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span128.read q hq))
    (by rw [z124.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (384)).symm)
  have x128 : s132.reg 14 = addr (readLE m (header a + 384) 4) :=
    z128.value.trans (congrArg addr (show readLE s128.mem (header a + 384) 4 = readLE m (header a + 384) 4 from (fromPre he span128 b128)))
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : Copied m a 13 s132.mem := by rw [m128]; exact b128
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (shift 14 14 0x20 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (lantern_store_size.retireSll _ _ h132.agree h132.board 14 14 32) rfl 14 (by decide)
    (s132.reg 14 <<< 32) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 14 = addr (readLE m (header a + 384) 4) <<< 32 := by rw [z132.value,x128]
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : Copied m a 13 s136.mem := by rw [m132]; exact b132
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (alu 13 13 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (lantern_store_size.retireAdd _ _ h136.agree h136.board 13 13 14) rfl 13 (by decide)
    (s136.reg 13 + s136.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 13 = addr (u64At m (header a + 380)) := by rw [z136.value,z132.other 13 (by decide),z128.other 13 (by decide),x124,x132];exact join32 m (header a + 380)
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : Copied m a 13 s140.mem := by rw [m136]; exact b136
  obtain ⟨u144,s144,h144,p140,r140,wr140⟩ := storeOutput ha h140 (by decide) (by decide)
    13 12 104 (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board)
    (he.wordFits (d:=13*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z136.other 12 (by decide),z132.other 12 (by decide),z128.other 12 (by decide),z124.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (104)).symm)
    (output (a:=a) (j:=13) (by decide)) (x:=u64At m (header a + 380)) x136 (ComputeForkVersion.u64At_lt _ _)
  have k144 : Held e s144 := fun d hd ne => (r140 _).trans (k140 d hd ne)
  have b144 := record b140 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr140 (by rfl)
  exact ⟨_,
    _,
    h144,
    ((((p124.join p128).join p132).join p136).join p140),
    b144,
    k144,
    (by rw [r140 10, z136.other 10 (by decide), z132.other 10 (by decide), z128.other 10 (by decide), z124.other 10 (by decide), g10]),
    (by rw [r140 12, z136.other 12 (by decide), z132.other 12 (by decide), z128.other 12 (by decide), z124.other 12 (by decide), g12]),
    (by rw [r140 11, z136.other 11 (by decide), z132.other 11 (by decide), z128.other 11 (by decide), z124.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
