import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.E1HexStores
import LanternProofs.X86_64.lantern_e1_hex.Steps

namespace Lantern.Proofs.X86_64.lantern_e1_hex

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder


theorem takeByte (he : Entry m a) (ha : admitted e m a) {i : Nat} (pos : At e s i)
    (op : instrAt i = some readByteInst) (hw : i+4 ≤ 86) {j : Nat} (hj : j < a.count)
    (ptr : get s .r9 = addr (a.view+j)) (fr : Framed m a s.mem.read) :
    let t := next (put s .rax (octet m a j)) 4
    At e t (i+4) ∧ Fragment e s t [i] [readAt a j] := by
  intro t
  have sem : step readByteInst s = t := by
    rw [readByteInst,Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s pos.frame.live .rax _ _ rfl]
    have loc (nr : Val) : Ea.addr {base := some .r9} s nr = addr (a.view+j) := by
      simp [Ea.addr,Ea.offset,← ptr,get]
    unfold t
    rw [loc,← sourceByte he fr hj]
  refine ⟨(pos.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 4,
    single ha pos op hw sem ?_ ⟨rfl,rfl⟩⟩
  simp [readByteInst,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,readAt,← ptr,get]

end Lantern.Proofs.X86_64.lantern_e1_hex
