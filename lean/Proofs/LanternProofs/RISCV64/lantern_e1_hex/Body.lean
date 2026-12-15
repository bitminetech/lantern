import LanternProofs.E1HexStores
import LanternProofs.RISCV64.lantern_e1_hex.Setup

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Hex


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e m a j ++ loopEvents e m a k (j+1)

theorem spread (he : Entry ref a) (ha : admitted e ref a)
    (k : Nat) {j : Nat} (room : k+j = a.count)
    (pos : At e b s (if k = 0 then 21 else 5))
    (input : get s 29 = addr (a.view+j)) (len : get s 30 = addr k)
    (ptr : get s 28 = addr (a.out+2*j)) (ten : get s 7 = 10)
    (old : Done ref a s.mem j) (fr : Framed ref a s.mem) :
    ∃ n t, At e n t 21 ∧ Done ref a t.mem a.count ∧ Framed ref a t.mem ∧
      Fragment e b s n t (loopEvents e ref a k j) := by
  induction k generalizing b s j with
  | zero =>
    have eq : j = a.count := by omega
    exact ⟨b,s,pos,eq ▸ old,fr,fun _ _ _ h => h⟩
  | succ k ih =>
    obtain ⟨n,t,p,u,l,v,ten2,data,frame,walk⟩ :=
      oneRound (j := j) (k := k) he ha pos (by omega) input len ptr ten old fr
    obtain ⟨q,out,P,D,F,W⟩ := ih (j := j+1) (by omega) p u l v ten2 data frame
    exact ⟨q,out,P,D,F,fragmentAppend walk W⟩

def prefixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  initialEvents e a ++ loopEvents e m a a.count 0

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At e n t 21 ∧ Done ref a t.mem a.count ∧ Framed ref a t.mem ∧
      Fragment e e.sail e.cpu n t (prefixTrace e ref a) := by
  obtain ⟨b,s,pos,input,len,ptr,ten,fr,pre⟩ := setup he ha
  obtain ⟨n,t,p,d,f,w⟩ := spread (j := 0) he ha a.count rfl pos input len ptr ten
    (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  exact ⟨n,t,p,d,f,fragmentAppend pre w⟩

end Lantern.Proofs.RISCV64.lantern_e1_hex
