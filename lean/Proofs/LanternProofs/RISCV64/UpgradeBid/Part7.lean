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

def log7 (e : Env) (a : Args) := [
    rwEvent e 184 false (header a + 404) 4,
    rwEvent e 188 false (header a + 408) 4,
    quiet e 192,
    quiet e 196,
    rwEvent e 200 true (a.bid+16*8) 8]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 184 u s) (bank : Copied m a 16 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 204 v t ∧
      Segment e u s v t (log7 e a) ∧
      Copied m a 17 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s184 := s
  have h184 : Ready e a.preset 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : Copied m a 16 s184.mem := bank
  have span184 : Input a (header a + 404) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u188,s188,h188,p184,z184⟩ := load4 h184 (by decide) (by decide)
    13 (by decide) 11 404 (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (header a + 404) (span184.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span184.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (404)).symm)
  have x184 : s188.reg 13 = addr (readLE m (header a + 404) 4) :=
    z184.value.trans (congrArg addr (show readLE s184.mem (header a + 404) 4 = readLE m (header a + 404) 4 from (fromPre he span184 b184)))
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : Copied m a 16 s188.mem := by rw [m184]; exact b184
  have span188 : Input a (header a + 408) 4 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u192,s192,h192,p188,z188⟩ := load4 h188 (by decide) (by decide)
    14 (by decide) 11 408 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (header a + 408) (span188.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span188.read q hq))
    (by rw [z184.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (408)).symm)
  have x188 : s192.reg 14 = addr (readLE m (header a + 408) 4) :=
    z188.value.trans (congrArg addr (show readLE s188.mem (header a + 408) 4 = readLE m (header a + 408) 4 from (fromPre he span188 b188)))
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : Copied m a 16 s192.mem := by rw [m188]; exact b188
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (shift 14 14 0x20 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (lantern_store_size.retireSll _ _ h192.agree h192.board 14 14 32) rfl 14 (by decide)
    (s192.reg 14 <<< 32) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 14 = addr (readLE m (header a + 408) 4) <<< 32 := by rw [z192.value,x188]
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : Copied m a 16 s196.mem := by rw [m192]; exact b192
  obtain ⟨u200,s200,h200,p196,z196⟩ := writeReg h196 (by decide) (by decide) (alu 13 13 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (lantern_store_size.retireAdd _ _ h196.agree h196.board 13 13 14) rfl 13 (by decide)
    (s196.reg 13 + s196.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have x196 : s200.reg 13 = addr (u64At m (header a + 404)) := by rw [z196.value,z192.other 13 (by decide),z188.other 13 (by decide),x184,x192];exact join32 m (header a + 404)
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : Copied m a 16 s200.mem := by rw [m196]; exact b196
  obtain ⟨u204,s204,h204,p200,r200,wr200⟩ := storeOutput ha h200 (by decide) (by decide)
    13 12 128 (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board)
    (he.wordFits (d:=16*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z196.other 12 (by decide),z192.other 12 (by decide),z188.other 12 (by decide),z184.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (128)).symm)
    (output (a:=a) (j:=16) (by decide)) (x:=u64At m (header a + 404)) x196 (ComputeForkVersion.u64At_lt _ _)
  have k204 : Held e s204 := fun d hd ne => (r200 _).trans (k200 d hd ne)
  have b204 := record b200 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr200 (by rfl)
  exact ⟨_,
    _,
    h204,
    ((((p184.join p188).join p192).join p196).join p200),
    b204,
    k204,
    (by rw [r200 10, z196.other 10 (by decide), z192.other 10 (by decide), z188.other 10 (by decide), z184.other 10 (by decide), g10]),
    (by rw [r200 12, z196.other 12 (by decide), z192.other 12 (by decide), z188.other 12 (by decide), z184.other 12 (by decide), g12]),
    (by rw [r200 11, z196.other 11 (by decide), z192.other 11 (by decide), z188.other 11 (by decide), z184.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
