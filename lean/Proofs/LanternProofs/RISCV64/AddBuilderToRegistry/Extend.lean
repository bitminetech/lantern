import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def extendLog (e : Env) (a : Args) : List Event := [
    rwEvent e 96 false (field a+8) 8,
    quiet e 100,
    rwEvent e 104 true (field a+8) 8]


theorem runExtend (ha : admitted e m a) (he : Entry m a)
    (eq : index m a = a.count) (ok : enough m a)
    (h : Ready e a.preset 96 u s) (orig : s.mem = m)
    (keep : Held e s)
    (_g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g17 : s.reg 17 = addr (field a))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (extendLog e a) ∧
      Bank m a 0 t.mem ∧
      Held e t ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 5 = addr (target m a) := by
  let s96 := s
  have h96 : Ready e a.preset 96 u s96 := h
  have k96 : Held e s96 := keep
  have b96 : s96.mem = m := orig
  obtain ⟨u100,s100,h100,p96,z96⟩ := load8 h96 (by decide) (by decide)
    6 (by decide) 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (field a+8) (countSpan he).fit (countSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((countSpan he).rd q hq))
    (by rw [g17];exact (BitVec.ofNat_add (field a) 8).symm)
  have x96 : s100.reg 6 = addr (a.count) :=
    z96.value.trans (congrArg addr (show readLE s96.mem (field a+8) 8 = a.count from by rw [b96];exact he.length))
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = m := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (addi 6 6 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (lantern_store_size.retireAddi _ _ h100.agree h100.board 6 6 1) rfl 6 (by decide)
    (s100.reg 6 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 6 = addr (a.count+1) := by rw [z100.value,x96];exact (BitVec.ofNat_add a.count 1).symm
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = m := by rw [m100];exact b100
  obtain ⟨u108,s108,h108,p104,r104,wr104⟩ := storeOutput ha h104 (by decide) (by decide)
    6 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board)
    (countSpan he).fit (countSpan he).aligned (by rw [z100.other 17 (by decide),z96.other 17 (by decide),g17];exact (BitVec.ofNat_add (field a) 8).symm)
    (countWrite he) (x:=a.count+1) x100 (incLt he)
  have k108 : Held e s108 := fun d hd ne => (r104 _).trans (k104 d hd ne)
  rw [b104] at wr104
  have b108 := appendBank he eq ok wr104
  exact ⟨_,
    _,
    h108,
    ((p96.join p100).join p104),
    b108,
    k108,
    (by rw [r104 11, z100.other 11 (by decide), z96.other 11 (by decide), g11]),
    (by rw [r104 12, z100.other 12 (by decide), z96.other 12 (by decide), g12]),
    (by rw [r104 13, z100.other 13 (by decide), z96.other 13 (by decide), g13]),
    (by rw [r104 14, z100.other 14 (by decide), z96.other 14 (by decide), g14]),
    (by rw [r104 15, z100.other 15 (by decide), z96.other 15 (by decide), g15]),
    (by rw [r104 5, z100.other 5 (by decide), z96.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
