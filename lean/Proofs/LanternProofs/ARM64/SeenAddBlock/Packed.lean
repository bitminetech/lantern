import LanternProofs.ARM64.SeenAddBlock.Access

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

variable {l : Site}

def cell (e : Env) (a : Args) (d : Nat) := addr (frameBase e a + d)

theorem cellRead (d : Nat) (val : BitVec 64)
    (eq : s.mem.read64 (cell e a (48+d)) = val) :
    u64At s.mem.read8 (query e a + d) = val.toNat := by
  rw [← read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),query,Nat.add_assoc]
  exact congrArg BitVec.toNat eq

structure Packed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  seen : s.mem.read64 (cell e a 16) = addr a.seen
  root : s.mem.read64 (cell e a 24) = addr a.root
  payload : s.mem.read64 (cell e a 32) = addr (u64At m a.payload)
  slot : s.mem.read64 (cell e a 40) = addr (u64At m a.slot)
  k0 : s.mem.read64 (cell e a 48) = addr (u64At m (a.root+0))
  k8 : s.mem.read64 (cell e a 56) = addr (u64At m (a.root+8))
  k16 : s.mem.read64 (cell e a 64) = addr (u64At m (a.root+16))
  k24 : s.mem.read64 (cell e a 72) = addr (u64At m (a.root+24))
  count : s.mem.read64 (cell e a 80) = addr a.count
  stride : s.mem.read64 (cell e a 88) = 48
  tablePtr : s.mem.read64 (cell e a 104) = addr (table a)

theorem Packed.prepare (v : Admit e m a) (ent : Entry m a)
    (b : Packed e m a s) (ho : FrameMemory e m s.mem) :
    Query m s.mem.read8 a (query e a) (output e a) := by

  have hr := room v
  have := frameAlign v
  have := e.state.sp.isLt
  unfold own at hr
  refine Query.make ent (stack e) (by unfold Fits query;omega) (by unfold query;omega)
    (slotFits v (k:=96) (by decide)) (by unfold output;omega) (by unfold query output;omega)
    (slotInside v (k:=96) (by decide)) (fun x hx => (v.entry.stackApart x hx).2.1)
    ho.preserved ?_ ?_ ?_ ?_ ?_ ?_
  · exact (cellRead (s:=s) 0 _ b.k0).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) 8 _ b.k8).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) 16 _ b.k16).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) 24 _ b.k24).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) 32 _ b.count).trans (Nat.mod_eq_of_lt ent.countLt)
  · exact (cellRead (s:=s) 40 _ b.stride).trans rfl

end Lantern.Proofs.ARM64.SeenAddBlock
