import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.E1HexStores
import LanternProofs.X86_64.lantern_e1_hex.Setup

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

def loopRows (m : Memory) (a : Args) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, j => roundRows m a j ++ loopRows m a k (j+1)

def loopAccess (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | k+1, j => roundAccess a j ++ loopAccess a k (j+1)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j : Nat} (room : k+j = a.count)
    (pos : At e s (if k = 0 then 83 else 15))
    (input : get s .r9 = addr (a.view+j)) (len : get s .r10 = addr k)
    (ptr : get s .rcx = addr (a.out+2*j))
    (old : Done m a s.mem.read j) (fr : Framed m a s.mem.read) :
    ∃ t, At e t 83 ∧ Done m a t.mem.read a.count ∧ Framed m a t.mem.read ∧
      Fragment e s t (loopRows m a k j) (loopAccess a k j) := by
  induction k generalizing s j with
  | zero =>
    have eq : j = a.count := by omega
    exact ⟨s,pos,eq ▸ old,fr,⟨.nil _,rfl,by simp [loopRows,path,observe],by simp [loopRows,path]⟩⟩
  | succ k ih =>
    obtain ⟨t,p,u,l,v,data,frame,walk⟩ :=
      oneRound (j := j) (k := k) he ha pos (by omega) input len ptr  old fr
    obtain ⟨out,P,D,F,W⟩ := ih (j := j+1) (by omega) p u l v  data frame
    exact ⟨out,P,D,F,walk.append W⟩

def stemRows (m : Memory) (a : Args) := initialRows ++ loopRows m a a.count 0
def data (a : Args) := [sizeRead a 0] ++ loopAccess a a.count 0

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 83 ∧ Done m a t.mem.read a.count ∧ Framed m a t.mem.read ∧
      Fragment e e.cpu t (stemRows m a) (data a) := by
  obtain ⟨s,pos,input,len,ptr,fr,pre⟩ := setup he ha
  obtain ⟨t,p,d,f,w⟩ := spread (j := 0) he ha a.count rfl pos input len ptr
    (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  exact ⟨t,p,d,f,pre.append w⟩

end Lantern.Proofs.X86_64.lantern_e1_hex
