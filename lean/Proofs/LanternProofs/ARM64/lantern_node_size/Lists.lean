import LanternProofs.ARM64.lantern_node_size.Widths

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure BytesSite (field : Field) (i : Nat) : Prop where
  read : instrs[i]! = load 10 (addr field.offset)
  pad : instrs[i + 1]! = .addSubImm .W64 .ADDS (r 10) (r 10) 31 false
  guard : instrs[i + 2]! = .bCond .CS (addr (failureOffset - 4 * (i + 2)))
  mask : instrs[i + 3]! = mask 10 10
  sum : instrs[i + 4]! = adds 12 12 10 0
  sumGuard : instrs[i + 5]! = .bCond .CS (addr (failureOffset - 4 * (i + 5)))
  fits : i + 5 < 134

def bytesPrefix (i : Nat) : List Nat := [4 * i, 4 * (i + 1), 4 * (i + 2)]
def bytesSuffix (i : Nat) : List Nat := [4 * (i + 3)] ++ sumPrefix (i + 4)

theorem checkedBytes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {i : Nat} {field : Field} {path : List Nat}
    (chunk : BytesSite field i) (p : Point e a (4 * i) path)
    (total : Nat) (ht : total < 2^64) (hreg : value p.state 12 = addr total) :
    let raw := n (decodeRoom m a.room) field
    if raw + listFixed + 7 < 2^64 then
      if total + listBytes raw < 2^64 then
        ∃ q : Point e a (4 * (i + 5) + 4) ((path ++ bytesPrefix i) ++ bytesSuffix i),
          value q.state 12 = addr (total + listBytes raw)
      else Nonempty (Point e a failureOffset ((path ++ bytesPrefix i) ++ bytesSuffix i))
    else Nonempty (Point e a failureOffset (path ++ bytesPrefix i)) := by
  let raw := n (decodeRoom m a.room) field
  have hw : raw < 2^64 := (decodeRoom m a.room field).toNat_lt
  have hb := chunk.fits
  let p1 := loadAt he ha (i := ⟨i, by omega⟩) p 10 field (by decide) chunk.read
  let s := p1.state
  let flags := (AddWithCarry64 (value s 10) 31 false).2
  let p2 := flagAssign ha (i := ⟨i + 1, by omega⟩) p1 10 (value s 10 + 31) flags (by decide)
    chunk.pad rfl rfl rfl (addsImmStep e.prog s 10 10 31)
  have readVal : value p1.state 10 = addr raw := by
    change value (put p.state 10 (addr raw)).advancePC 10 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
  have padded : value p2.state 10 = addr (raw + listFixed + 7) := by
    change value ((put s 10 (value s 10 + 31)).setPState flags).advancePC 10 = _
    rw [value_advancePC, value_setPState, value_put_same _ _ (by decide : 10 < 31)]
    change value p1.state 10 + addr 31 = _
    rw [readVal, addrAdd, Nat.add_assoc]
  have overflow : p2.state.pstate.c = decide (2^64 ≤ raw + listFixed + 7) := by
    change (AddWithCarry64 (value p1.state 10) (addr 31) false).2.c = _
    rw [readVal, addWithCarry64_false_c, addr_exact hw,
      addr_exact (by decide : 31 < 2^64), Nat.add_assoc]
  have acc : value p2.state 12 = addr total := by
    change value ((put s 10 (value s 10 + 31)).setPState flags).advancePC 12 = _
    simp only [value_advancePC, value_setPState, value_put_ne _ _ _ (by decide : 10 < 32)
      (by decide : 12 < 32) (by decide : 12 ≠ 10)]
    change value (put p.state 10 (addr raw)).advancePC 12 = _
    simp only [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32)
      (by decide : 12 < 32) (by decide : 12 ≠ 10), hreg]
  have hd : 4 * (i + 2) ≤ failureOffset := by change 4 * (i + 2) ≤ 536; omega
  dsimp only
  split
  · rename_i fit
    let p3 := checkCarry ha (i := ⟨i + 2, by omega⟩) p2 false hd
      (overflow.trans (decide_eq_false (Nat.not_le_of_gt fit))) chunk.guard
    let word := value p3.state 10 &&& -8#64
    let p4 := assign ha (i := ⟨i + 3, by omega⟩) p3 10 word (by decide)
      chunk.mask rfl rfl rfl (maskStep e.prog p3.state 10 10)
    have hs : value p4.state 12 = addr total := by
      change value (put (p2.state.setPC (p2.state.pc + 4)) 10 word).advancePC 12 = _
      simp only [value_advancePC, value_setPC, value_put_ne _ _ _ (by decide : 10 < 32)
        (by decide : 12 < 32) (by decide : 12 ≠ 10), acc]
    have hfit : listFixed + raw + 7 < 2^64 := by rwa [Nat.add_comm listFixed raw]
    have hm : value p4.state 10 = addr (listBytes raw) := by
      change value (put p3.state 10 word).advancePC 10 = _
      rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
      change value (p2.state.setPC _ ) 10 &&& -8#64 = _
      rw [value_setPC, padded, Nat.add_comm raw listFixed]
      exact alignMask _ hfit
    have next := checkedAdd ha (i := i + 4) p4 10 total (listBytes raw) (by omega)
      (by change 4 * (i + 4 + 1) ≤ 536; omega) ht ((rounded_fits _).2 hfit) hs hm chunk.sum chunk.sumGuard
    have eqpath : ((((path ++ [4 * i]) ++ [4 * (i + 1)]) ++ [4 * (i + 2)]) ++ [4 * (i + 3)]) ++ sumPrefix (i + 4) =
        (path ++ bytesPrefix i) ++ bytesSuffix i := by
      simp only [bytesPrefix, bytesSuffix, List.append_assoc, List.cons_append, List.nil_append]
    rw [eqpath] at next
    exact next
  · rename_i overflowed
    let p3 := checkCarry ha (i := ⟨i + 2, by omega⟩) p2 true hd
      (overflow.trans (decide_eq_true (Nat.le_of_not_gt overflowed))) chunk.guard
    refine ⟨⟨p3.state, ?_, p3.frame, p3.atPC⟩⟩
    simpa only [bytesPrefix, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using p3.seg

theorem outboundSite : BytesSite .p2pOut 97 := by constructor <;> decide
theorem engineSite : BytesSite .engineBytes 103 := by constructor <;> decide

end Lantern.Proofs.ARM64.lantern_node_size
