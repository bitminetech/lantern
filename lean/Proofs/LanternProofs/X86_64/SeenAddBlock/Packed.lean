import LanternProofs.X86_64.SeenAddBlock.Access

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def cell (e : Contract.Env) (_a : Args) (d : Nat) := rsp e - addr (104-d)

theorem cellEq (e : Contract.Env) (a : Args) (d : Nat) (hd : d ≤ 104) :
    frame e + addr d = cell e a d := by
  unfold frame cell addr
  have hh : BitVec.ofNat 64 (104-d+d) = BitVec.ofNat 64 (104-d) + BitVec.ofNat 64 d := BitVec.ofNat_add ..
  rw [Nat.sub_add_cancel hd] at hh
  bv_omega

theorem cellRead (h : Layout e a l) (v : Valid e m a)
    (d : Nat) (hd : d+8 ≤ 48) (val : Val)
    (eq : s.mem.readSize .q (cell e a (32+d)) = val) :
    u64At s.mem.read (query e + d) = val.toNat := by
  have r := room h v
  have b : query e + d = slot e (104-(32+d)) := by
    unfold query;rw [slotNat h v 72 (by decide),slotNat h v _ (by omega)];omega
  rw [b,← readSize_q_u64At s.mem s.mem.read _ (fun _ => rfl) (slotFits h v _ (by omega))]
  simp only [slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact congrArg BitVec.toNat eq

structure Packed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : Cpu) : Prop where
  seen : s.mem.readSize .q (cell e a 0) = addr a.seen
  root : s.mem.readSize .q (cell e a 8) = addr a.root
  payload : s.mem.readSize .q (cell e a 16) = addr (u64At m a.payload)
  slot : s.mem.readSize .q (cell e a 24) = addr (u64At m a.slot)
  k0 : s.mem.readSize .q (cell e a 32) = addr (u64At m (a.root+0))
  k8 : s.mem.readSize .q (cell e a 40) = addr (u64At m (a.root+8))
  k16 : s.mem.readSize .q (cell e a 48) = addr (u64At m (a.root+16))
  k24 : s.mem.readSize .q (cell e a 56) = addr (u64At m (a.root+24))
  count : s.mem.readSize .q (cell e a 64) = addr a.count
  stride : s.mem.readSize .q (cell e a 72) = 48
  tablePtr : s.mem.readSize .q (cell e a 88) = addr (table a)

theorem Packed.prepare (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (b : Packed e m a s) (ho : Outside e s.mem) :
    Query m s.mem.read a (query e) (output e) := by

  have := room h v
  have al : (rsp e).toNat % 16 = 8 := v.aligned
  have qv : query e = (rsp e).toNat - 72 := slotNat h v 72 (by decide)
  have pv : output e = (rsp e).toNat - 24 := slotNat h v 24 (by decide)
  refine Query.make ent (stack e) (by unfold Fits;omega) (by omega)
    (slotFits h v 24 (by decide)) (by omega) (by omega)
    (slotIn h v 24 (by decide)) (fun x hx => (v.stackApart x hx).2.1)
    (fun x hx => (ho x hx).trans (v.memory x)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (cellRead (s:=s) h v 0 (by decide) _ b.k0).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) h v 8 (by decide) _ b.k8).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) h v 16 (by decide) _ b.k16).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) h v 24 (by decide) _ b.k24).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) h v 32 (by decide) _ b.count).trans (Nat.mod_eq_of_lt ent.countLt)
  · exact (cellRead (s:=s) h v 40 (by decide) _ b.stride).trans rfl

end Lantern.Proofs.X86_64.SeenAddBlock
