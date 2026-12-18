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

def log6 (e : Env) (a : Args) := [
    rwEvent e 164 false (header a + 396) 4,
    rwEvent e 168 false (header a + 400) 4,
    quiet e 172,
    quiet e 176,
    rwEvent e 180 true (a.bid+15*8) 8]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 164 u s) (bank : Copied m a 15 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 184 v t ∧
      Segment e u s v t (log6 e a) ∧
      Copied m a 16 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s164 := s
  have h164 : Ready e a.preset 164 u s164 := h
  have k164 : Held e s164 := keep
  have b164 : Copied m a 15 s164.mem := bank
  have span164 : Input a (header a + 396) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u168,s168,h168,p164,z164⟩ := load4 h164 (by decide) (by decide)
    13 (by decide) 11 396 (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (header a + 396) (span164.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span164.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (396)).symm)
  have x164 : s168.reg 13 = addr (readLE m (header a + 396) 4) :=
    z164.value.trans (congrArg addr (show readLE s164.mem (header a + 396) 4 = readLE m (header a + 396) 4 from (fromPre he span164 b164)))
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : Copied m a 15 s168.mem := by rw [m164]; exact b164
  have span168 : Input a (header a + 400) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u172,s172,h172,p168,z168⟩ := load4 h168 (by decide) (by decide)
    14 (by decide) 11 400 (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (header a + 400) (span168.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span168.read q hq))
    (by rw [z164.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (400)).symm)
  have x168 : s172.reg 14 = addr (readLE m (header a + 400) 4) :=
    z168.value.trans (congrArg addr (show readLE s168.mem (header a + 400) 4 = readLE m (header a + 400) 4 from (fromPre he span168 b168)))
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : Copied m a 15 s172.mem := by rw [m168]; exact b168
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (shift 14 14 0x20 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (lantern_store_size.retireSll _ _ h172.agree h172.board 14 14 32) rfl 14 (by decide)
    (s172.reg 14 <<< 32) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 14 = addr (readLE m (header a + 400) 4) <<< 32 := by rw [z172.value,x168]
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : Copied m a 15 s176.mem := by rw [m172]; exact b172
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (alu 13 13 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (lantern_store_size.retireAdd _ _ h176.agree h176.board 13 13 14) rfl 13 (by decide)
    (s176.reg 13 + s176.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 13 = addr (u64At m (header a + 396)) := by rw [z176.value,z172.other 13 (by decide),z168.other 13 (by decide),x164,x172];exact join32 m (header a + 396)
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : Copied m a 15 s180.mem := by rw [m176]; exact b176
  obtain ⟨u184,s184,h184,p180,r180,wr180⟩ := storeOutput ha h180 (by decide) (by decide)
    13 12 120 (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board)
    (he.wordFits (d:=15*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z176.other 12 (by decide),z172.other 12 (by decide),z168.other 12 (by decide),z164.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (120)).symm)
    (output (a:=a) (j:=15) (by decide)) (x:=u64At m (header a + 396)) x176 (ComputeForkVersion.u64At_lt _ _)
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  have b184 := record b180 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr180 (by rfl)
  exact ⟨_,
    _,
    h184,
    ((((p164.join p168).join p172).join p176).join p180),
    b184,
    k184,
    (by rw [r180 10, z176.other 10 (by decide), z172.other 10 (by decide), z168.other 10 (by decide), z164.other 10 (by decide), g10]),
    (by rw [r180 12, z176.other 12 (by decide), z172.other 12 (by decide), z168.other 12 (by decide), z164.other 12 (by decide), g12]),
    (by rw [r180 11, z176.other 11 (by decide), z172.other 11 (by decide), z168.other 11 (by decide), z164.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
