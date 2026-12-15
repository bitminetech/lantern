import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Setup

namespace Lantern.Proofs.ARM64.lantern_e1_hex

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e m a j ++ loopEvents e m a k (j+1)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j : Nat} (room : k+j = a.count)
    (pos : At e s (if k = 0 then 22 else 4))
    (input : get s 13 = addr (a.view+j)) (len : get s 14 = addr k)
    (ptr : get s 12 = addr (a.out+2*j))
    (old : Done m a s.mem.read8 j) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t 22 ∧ Done m a t.mem.read8 a.count ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (loopEvents e m a k j) := by
  induction k generalizing s j with
  | zero =>
    have eq : j = a.count := by omega
    exact ⟨s,pos,eq ▸ old,fr,fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨t,p,u,l,v,data,frame,walk⟩ :=
      oneRound (j := j) (k := k) he ha pos (by omega) input len ptr  old fr
    obtain ⟨out,P,D,F,W⟩ := ih (j := j+1) (by omega) p u l v  data frame
    exact ⟨out,P,D,F,fragmentAppend walk W⟩

def prefixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  initialEvents e a ++ loopEvents e m a a.count 0

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 22 ∧ Done m a t.mem.read8 a.count ∧ Framed m a t.mem.read8 ∧
      Fragment e e.state t (prefixTrace e m a) := by
  obtain ⟨s,pos,input,len,ptr,fr,pre⟩ := setup he ha
  obtain ⟨t,p,d,f,w⟩ := spread (j := 0) he ha a.count rfl pos input len ptr
    (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  exact ⟨t,p,d,f,fragmentAppend pre w⟩

end Lantern.Proofs.ARM64.lantern_e1_hex
