import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def genesisLog (e : Env) (a : Args) : List Event := [
    rwEvent e 48 false (a.state+48) 8,
    quiet e 52,
    quiet e 56]


theorem runGenesis (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.preset (if current a = 0 then 272 else 60) v t ∧
      Segment e u s v t (genesisLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.config) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) := by
  let s48 := s
  have h48 : Ready e a.preset 48 u s48 := h
  have k48 : Held e s48 := keep
  have b48 : s48.mem = s.mem := rfl
  obtain ⟨u52,s52,h52,p48,z48⟩ := load8 h48 (by decide) (by decide)
    14 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x48 : s52.reg 14 = addr (a.slot.toNat) :=
    z48.value.trans (congrArg addr (show readLE s48.mem (a.state+48) 8 = a.slot.toNat from by rw [b48];exact (read.read (Nat.zero_le _) (slotSpan he).toInput).trans he.validators.slotEq))
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48]
  obtain ⟨u56,s56,h56,p52,z52⟩ := writeReg h52 (by decide) (by decide) (shift 14 14 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (lantern_store_size.retireSrl _ _ h52.agree h52.board 14 14 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 14 (by decide)
    (s52.reg 14 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have x52 : s56.reg 14 = addr (current a) := by rw [z52.value,x48,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl,slotShift]
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52];exact b52
  obtain ⟨u60,s60,h60,p56,m56,r56⟩ := jump56 h56 (current a = 0) (by rw [x52,show s56.reg 0 = 0 from rfl];exact addrZero (currentLt a))
  have k60 : Held e s60 := fun d hd ne => (r56 _).trans (k56 d hd ne)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  exact ⟨_,
    _,
    h60,
    ((p48.join p52).join p56),
    b60,
    k60,
    (by rw [r56 10, z52.other 10 (by decide), z48.other 10 (by decide), g10]),
    (by rw [r56 11, z52.other 11 (by decide), z48.other 11 (by decide), g11]),
    (by rw [r56 13, z52.other 13 (by decide), z48.other 13 (by decide), g13]),
    (by rw [r56 17, z52.other 17 (by decide), z48.other 17 (by decide), g17]),
    (by rw [r56 7, z52.other 7 (by decide), z48.other 7 (by decide), g7]),
    (by rw [r56 14, x52])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
