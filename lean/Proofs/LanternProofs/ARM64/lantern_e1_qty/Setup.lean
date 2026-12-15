import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Steps

namespace Lantern.Proofs.ARM64.lantern_e1_qty

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) :=
  [readEvent e 0 a.view,quietEvent e 1,quietEvent e 2]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 3 ∧ get t 9 = addr (value m a) ∧
      get t 11 = addr (cursor 0) ∧ get t 12 = addr (port a 0) ∧
      Framed m a t.mem.read8 ∧
      Fragment e e.state t (initialEvents e a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have ptr : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  let s1 := (put s0 9 (addr (value m a))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 : Fragment e s0 s1 [readEvent e 0 (a.view+0)] :=
    readWordStep (reg := 9) (off := 0) (i := ⟨0,by decide⟩) ha p0 rfl (ptr) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 0) (by decide) hj)))
  let s2 := (put s1 11 (addr (cursor 0))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 11) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval e.prog 1 s1 = s2 from movZStep _ _ 11 2) ⟨rfl,rfl⟩
  let s3 := (put s2 12 (addr (port a 0))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have out : get s2 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 2 s2 = s3 from by
      change e.prog.evalInst (immOp .ADD 12 1 31) s2 = _
      rw [addImmStep,out];unfold s3;rw [show addr (port a 0) = addr a.out + addr 31 from BitVec.ofNat_add ..] <;> rfl) ⟨rfl,rfl⟩
  have all := fragmentAppend (fragmentAppend w0 w1) w2
  exact ⟨s3,p3,rfl,rfl,rfl,fun q _ => ha.2.memory q,all⟩

end Lantern.Proofs.ARM64.lantern_e1_qty
