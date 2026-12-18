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

def log11 (e : Env) (a : Args) := [
    rwEvent e 232 false (a.pre + 72) 8,
    rwEvent e 236 true (a.bid+22*8) 8,
    rwEvent e 240 true (a.bid+23*8) 8,
    rwEvent e 244 true (a.bid+24*8) 8,
    quiet e 248,
    rwEvent e 252 true (a.bid+25*8) 8,
    rwEvent e 256 true (a.bid+26*8) 8]

theorem run11 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 232 u s) (bank : Copied m a 22 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 260 v t ∧
      Segment e u s v t (log11 e a) ∧
      Copied m a 27 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : Copied m a 22 s232.mem := bank
  have span232 : Input a (a.pre + 72) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u236,s236,h236,p232,z232⟩ := load8 h232 (by decide) (by decide)
    13 (by decide) 10 72 (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board) (a.pre + 72) (span232.fit he) (by have := he.preAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span232.read q hq))
    (by rw [g10];exact (BitVec.ofNat_add _ (72)).symm)
  have x232 : s236.reg 13 = addr (u64At m (a.pre + 72)) :=
    z232.value.trans (congrArg addr (show readLE s232.mem (a.pre + 72) 8 = u64At m (a.pre + 72) from (fromPre he span232 b232)))
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : Copied m a 22 s236.mem := by rw [m232]; exact b232
  obtain ⟨u240,s240,h240,p236,r236,wr236⟩ := storeOutput ha h236 (by decide) (by decide)
    13 12 176 (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board)
    (he.wordFits (d:=22*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z232.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (176)).symm)
    (output (a:=a) (j:=22) (by decide)) (x:=u64At m (a.pre + 72)) x232 (ComputeForkVersion.u64At_lt _ _)
  have k240 : Held e s240 := fun d hd ne => (r236 _).trans (k236 d hd ne)
  have b240 := record b236 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr236 (by rfl)
  obtain ⟨u244,s244,h244,p240,r240,wr240⟩ := storeOutput ha h240 (by decide) (by decide)
    0 12 184 (by generalize a.preset = pr; cases pr <;> decide) (decode240 a.preset _ h240.board)
    (he.wordFits (d:=23*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [r236 12,z232.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (184)).symm)
    (output (a:=a) (j:=23) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k244 : Held e s244 := fun d hd ne => (r240 _).trans (k240 d hd ne)
  have b244 := record b240 he (by decide) (by decide) wr240 (by rfl)
  obtain ⟨u248,s248,h248,p244,r244,wr244⟩ := storeOutput ha h244 (by decide) (by decide)
    0 12 192 (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board)
    (he.wordFits (d:=24*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [r240 12,r236 12,z232.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (192)).symm)
    (output (a:=a) (j:=24) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k248 : Held e s248 := fun d hd ne => (r244 _).trans (k244 d hd ne)
  have b248 := record b244 he (by decide) (by decide) wr244 (by rfl)
  obtain ⟨u252,s252,h252,p248,z248⟩ := writeReg h248 (by decide) (by decide) (addi 13 0 248)
    (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board) (lantern_store_size.retireAddi _ _ h248.agree h248.board 13 0 248) rfl 13 (by decide)
    (s248.reg 0 + (248 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have x248 : s252.reg 13 = addr (248) := by rw [z248.value];rfl
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : Copied m a 25 s252.mem := by rw [m248]; exact b248
  obtain ⟨u256,s256,h256,p252,r252,wr252⟩ := storeOutput ha h252 (by decide) (by decide)
    13 12 200 (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board)
    (he.wordFits (d:=25*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z248.other 12 (by decide),r244 12,r240 12,r236 12,z232.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (200)).symm)
    (output (a:=a) (j:=25) (by decide)) (x:=248) x248 (by decide)
  have k256 : Held e s256 := fun d hd ne => (r252 _).trans (k252 d hd ne)
  have b256 := record b252 he (by decide) (by decide) wr252 (by rfl)
  obtain ⟨u260,s260,h260,p256,r256,wr256⟩ := storeOutput ha h256 (by decide) (by decide)
    0 12 208 (by generalize a.preset = pr; cases pr <;> decide) (decode256 a.preset _ h256.board)
    (he.wordFits (d:=26*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [r252 12,z248.other 12 (by decide),r244 12,r240 12,r236 12,z232.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (208)).symm)
    (output (a:=a) (j:=26) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k260 : Held e s260 := fun d hd ne => (r256 _).trans (k256 d hd ne)
  have b260 := record b256 he (by decide) (by decide) wr256 (by rfl)
  exact ⟨_,
    _,
    h260,
    ((((((p232.join p236).join p240).join p244).join p248).join p252).join p256),
    b260,
    k260,
    (by rw [r256 10, r252 10, z248.other 10 (by decide), r244 10, r240 10, r236 10, z232.other 10 (by decide), g10]),
    (by rw [r256 12, r252 12, z248.other 12 (by decide), r244 12, r240 12, r236 12, z232.other 12 (by decide), g12]),
    (by rw [r256 11, r252 11, z248.other 11 (by decide), r244 11, r240 11, r236 11, z232.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
