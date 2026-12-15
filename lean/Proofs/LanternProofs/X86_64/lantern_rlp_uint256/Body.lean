import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Setup

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 260000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def stemRows (v : Nat) := initialRows v ++ loopRows (digits v) ++ [107]
def copyAccess (a : Args) (v : Nat) :=
  loopAccess a (digits v) 0 ++ [byteAccess (port a (digits v))]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 109 ∧
      get t .r8 = addr (cursor (digits (value m a))) ∧
      Suffix a t.mem.read (UInt8.ofNat (tag (value m a)) :: octets (value m a)) ∧
      Framed m a t.mem.read ∧ Fragment e e.cpu t (stemRows (value m a)) (scanReads a (value m a) 31 ++ copyAccess a (value m a)) := by
  obtain ⟨s,pos,val,hb,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  obtain ⟨out,P,B,C,D,X,F,W⟩ :
      ∃ t, At e t 107 ∧ get t .rdx = addr (tag (value m a)) ∧
        get t .r8 = addr (cursor (digits (value m a))) ∧ get t .rcx = addr (port a (digits (value m a))) ∧
        Suffix a t.mem.read (octets (value m a)) ∧ Framed m a t.mem.read ∧
        Fragment e s t (loopRows (digits (value m a))) (loopAccess a (digits (value m a)) 0) := by
    generalize hv : value m a = v at pos val hb hle ⊢
    by_cases h : v < 128
    · rw [ite_eq_left h] at pos hb
      rw [tag,ite_eq_left h,show digits (v) = 0 by unfold digits;exact ite_eq_left h]
      have no : octets (v) = [] := by rw [octets,digits,ite_eq_left h];rfl
      rw [no]
      exact ⟨s,pos,hb,hc,hp,by intro i hi;exact (Nat.not_lt_zero i hi).elim,
        fr,⟨.nil _,rfl,by simp [loopRows,path,observe],by simp [loopRows,path]⟩⟩
    · rw [ite_eq_right h] at pos hb
      have width : byteLength (v) = digits (v) := by unfold digits;rw [ite_eq_right h]
      have gt : digits (v) ≠ 0 := by
        rw [← width];exact Nat.ne_of_gt (byteLength_pos (x := v) (by omega))
      obtain ⟨t,done,tag',count',ptr',data,frame,walk⟩ := spread (s := s) he ha (digits (v))
        (j := 0) (xs := []) (v := v) (b0 := 128) (by rw [Nat.add_zero];exact hle) (by rw [hv];simp) rfl (by rw [ite_eq_right gt];exact pos)
        (val h).1 (val h).2 hb hc hp (by intro i hi;exact (Nat.not_lt_zero i hi).elim) fr
      rw [tag,ite_eq_right h]
      rw [Nat.zero_add] at count' ptr'
      exact ⟨t,done,tag',count',ptr',data,frame,walk⟩
  obtain ⟨t,done,regs,st,last⟩ := saveByte (j := digits (value m a)) (v := tag (value m a)) he ha P .rdx rfl (by decide) hle D B F
  obtain ⟨data,frame⟩ := st.push he hle (octets_length _) X F
  have walked := ((pre).append W).append last
  refine ⟨t,done,(regs .r8).trans C,data,frame,?_⟩
  simpa only [stemRows,copyAccess,List.append_assoc] using walked

end Lantern.Proofs.X86_64.lantern_rlp_uint256
