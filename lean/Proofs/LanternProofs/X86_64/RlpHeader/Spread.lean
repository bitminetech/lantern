import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Round

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def loopRows : Nat → List Nat
  | 0 => []
  | k+1 => roundRows ++ loopRows k

def loopWrites (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | k+1, j => byteAccess (port a j) :: loopWrites a k (j+1)

theorem spread (he : Entry m a) (ha : admitted forward e m a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 8) (hv : v < 2^64)
    (width : byteLength v = k) (hx : xs.length = j)
    (pos : At e s (if k = 0 then 55 else 35))
    (val : get s .rax = addr v) (tag0 : get s .rdx = addr b0)
    (count : get s .r8 = addr (cursor forward j)) (ptr : get s .rcx = addr (port a j))
    (suffix : Suffix a s.mem.read xs) (fr : Framed m a s.mem.read) :
    ∃ t, At e t 55 ∧ get t .rdx = addr (b0+k) ∧
      get t .r8 = addr (cursor forward (j+k)) ∧ get t .rcx = addr (port a (j+k)) ∧
      Suffix a t.mem.read (toBE.go k v xs) ∧ Framed m a t.mem.read ∧
      Fragment forward e s t (loopRows k) (loopWrites a k j) := by
  induction k generalizing s j v b0 xs with
  | zero =>
    refine ⟨s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact ⟨.nil _,rfl,by simp [loopRows,path,observe],by simp [loopRows,path]⟩
  | succ k ih =>
    obtain ⟨t,p,hv',hb,hc,hp,store,walk⟩ := oneRound he ha (j := j) (v := v) (b0 := b0) pos
      (by omega) hv val tag0 count ptr fr
    obtain ⟨data,frame⟩ := store.push he (by omega) hx suffix fr
    have w' := quotient width
    have iff0 : v/256 = 0 ↔ k = 0 := by
      constructor
      · intro h;rw [h,byteLength_zero] at w';exact w'.symm
      · intro h
        apply Classical.byContradiction
        intro hn
        have := byteLength_pos hn
        omega
    simp only [iff0] at p
    obtain ⟨out,done,tag',count',ptr',data',fr',walk'⟩ := ih (j := j+1) (v := v/256)
      (b0 := b0+1) (xs := UInt8.ofNat v :: xs) (by omega) (by omega) w' (by simp [hx])
      p hv' hb hc hp data frame
    rw [show b0+(k+1) = b0+1+k by omega,show j+(k+1) = j+1+k by omega,toBE.go]
    exact ⟨out,done,tag',count',ptr',data',fr',walk.append walk'⟩

end Lantern.Proofs.X86_64.RlpHeader
