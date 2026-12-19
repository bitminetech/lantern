import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def slashedLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 52 false (ticket a idx) 8,
    quiet e 56,
    rwEvent e 60 false (field a) 8,
    quiet e 64,
    quiet e 68,
    rwEvent e 72 false (record a (src a idx)+88) 1,
    quiet e 76]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (hi : idx < a.count)
    (h : Ready e a.mode 52 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode (if slashed a idx = true then 164 else 80) v t ∧
      Segment e u s v t (slashedLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (src a idx) ∧
      t.reg 5 = addr (record a (src a idx)) := by
  let s52 := s
  have h52 : Ready e a.mode 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : s52.mem = s.mem := rfl
  obtain ⟨u56,s56,h56,p52,z52⟩ := load8 h52 (by decide) (by decide)
    17 (by decide) 11 0 (by generalize a.mode = pr; cases pr <;> decide) (decode52 a.mode _ h52.board) (ticket a idx) (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((ticketSpan he hi (off:=0) (by decide)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x52 : s56.reg 17 = addr (src a idx) :=
    z52.value.trans (congrArg addr (show readLE s52.mem (ticket a idx) 8 = src a idx from by rw [b52];exact (read.read (ticketSpan he hi (off:=0) (by decide)).toInput).trans (he.queue idx hi).1))
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52]
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (shift 5 17 7 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode56 a.mode _ h56.board) (lantern_store_size.retireSll _ _ h56.agree h56.board 5 17 7) rfl 5 (by decide)
    (s56.reg 17 <<< (7:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 5 = addr (128*(src a idx)) := by rw [z56.value,x52,leftShift,Nat.mul_comm]
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,z60⟩ := load8 h60 (by decide) (by decide)
    16 (by decide) 7 0 (by generalize a.mode = pr; cases pr <;> decide) (decode60 a.mode _ h60.board) (field a) (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide)).rd q hq))
    (by rw [z56.other 7 (by decide),z52.other 7 (by decide),g7];exact BitVec.add_zero _)
  have x60 : s64.reg 16 = addr (a.offset) :=
    z60.value.trans (congrArg addr (show readLE s60.mem (field a) 8 = a.offset from by rw [b60];exact (read.read (fieldSpan he (off:=0) (by decide)).toInput).trans (readOffset he)))
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode64 a.mode _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 16 10 16) rfl 16 (by decide)
    (s64.reg 10 + s64.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 16 = addr (a.state+a.offset) := by rw [z64.value,z60.other 10 (by decide),z56.other 10 (by decide),z52.other 10 (by decide),g10,x60];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (alu 5 16 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode68 a.mode _ h68.board) (lantern_store_size.retireAdd _ _ h68.agree h68.board 5 16 5) rfl 5 (by decide)
    (s68.reg 16 + s68.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 5 = addr (record a (src a idx)) := by rw [z68.value,x64,z64.other 5 (by decide),z60.other 5 (by decide),x56];exact (BitVec.ofNat_add (a.state+a.offset) (128*(src a idx))).symm
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := load1 h72 (by decide) (by decide)
    16 (by decide) 5 88 (by generalize a.mode = pr; cases pr <;> decide) (decode72 a.mode _ h72.board) (record a (src a idx)+88) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=88) (n:=1) (by decide)).rd q hq))
    (by rw [x68];exact (BitVec.ofNat_add (record a (src a idx)) 88).symm)
  have x72 : s76.reg 16 = addr (u8At m (record a (src a idx)+88)) :=
    z72.value.trans (congrArg addr (show readLE s72.mem (record a (src a idx)+88) 1 = u8At m (record a (src a idx)+88) from by rw [b72];exact (read.read (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,m76,r76⟩ := jump76 h76 (slashed a idx = true) (by rw [x72,show s76.reg 0 = 0 from rfl];exact rowNonzero he hi)
  have k80 : Held e s80 := fun d hd ne => (r76 _).trans (k76 d hd ne)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  exact ⟨_,
    _,
    h80,
    ((((((p52.join p56).join p60).join p64).join p68).join p72).join p76),
    b80,
    k80,
    (by rw [r76 10, z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), z52.other 10 (by decide), g10]),
    (by rw [r76 11, z72.other 11 (by decide), z68.other 11 (by decide), z64.other 11 (by decide), z60.other 11 (by decide), z56.other 11 (by decide), z52.other 11 (by decide), g11]),
    (by rw [r76 12, z72.other 12 (by decide), z68.other 12 (by decide), z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), z52.other 12 (by decide), g12]),
    (by rw [r76 13, z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), z52.other 13 (by decide), g13]),
    (by rw [r76 14, z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), z56.other 14 (by decide), z52.other 14 (by decide), g14]),
    (by rw [r76 28, z72.other 28 (by decide), z68.other 28 (by decide), z64.other 28 (by decide), z60.other 28 (by decide), z56.other 28 (by decide), z52.other 28 (by decide), g28]),
    (by rw [r76 7, z72.other 7 (by decide), z68.other 7 (by decide), z64.other 7 (by decide), z60.other 7 (by decide), z56.other 7 (by decide), z52.other 7 (by decide), g7]),
    (by rw [r76 17, z72.other 17 (by decide), z68.other 17 (by decide), z64.other 17 (by decide), z60.other 17 (by decide), z56.other 17 (by decide), x52]),
    (by rw [r76 5, z72.other 5 (by decide), x68])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
