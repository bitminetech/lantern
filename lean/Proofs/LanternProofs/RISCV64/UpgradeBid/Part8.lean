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

def log8 (e : Env) (a : Args) := [
    rwEvent e 204 true (a.bid+17*8) 8,
    rwEvent e 208 true (a.bid+18*8) 8,
    rwEvent e 212 true (a.bid+19*8) 8]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 204 u s) (bank : Copied m a 17 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 216 v t ∧
      Segment e u s v t (log8 e a) ∧
      Copied m a 20 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s204 := s
  have h204 : Ready e a.preset 204 u s204 := h
  have k204 : Held e s204 := keep
  have b204 : Copied m a 17 s204.mem := bank
  obtain ⟨u208,s208,h208,p204,r204,wr204⟩ := storeOutput ha h204 (by decide) (by decide)
    0 12 136 (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board)
    (he.wordFits (d:=17*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [g12];exact (BitVec.ofNat_add _ (136)).symm)
    (output (a:=a) (j:=17) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  have b208 := record b204 he (by decide) (by decide) wr204 (by rfl)
  obtain ⟨u212,s212,h212,p208,r208,wr208⟩ := storeOutput ha h208 (by decide) (by decide)
    0 12 144 (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board)
    (he.wordFits (d:=18*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [r204 12,g12];exact (BitVec.ofNat_add _ (144)).symm)
    (output (a:=a) (j:=18) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k212 : Held e s212 := fun d hd ne => (r208 _).trans (k208 d hd ne)
  have b212 := record b208 he (by decide) (by decide) wr208 (by rfl)
  obtain ⟨u216,s216,h216,p212,r212,wr212⟩ := storeOutput ha h212 (by decide) (by decide)
    0 12 152 (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board)
    (he.wordFits (d:=19*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [r208 12,r204 12,g12];exact (BitVec.ofNat_add _ (152)).symm)
    (output (a:=a) (j:=19) (by decide)) (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k216 : Held e s216 := fun d hd ne => (r212 _).trans (k212 d hd ne)
  have b216 := record b212 he (by decide) (by decide) wr212 (by rfl)
  exact ⟨_,
    _,
    h216,
    ((p204.join p208).join p212),
    b216,
    k216,
    (by rw [r212 10, r208 10, r204 10, g10]),
    (by rw [r212 12, r208 12, r204 12, g12]),
    (by rw [r212 11, r208 11, r204 11, g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
