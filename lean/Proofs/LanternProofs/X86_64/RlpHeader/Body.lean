import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Setup

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 260000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def stemRows (v : Nat) := initialRows v ++ loopRows (digits v) ++ [55]
def writes (a : Args) (v : Nat) :=
  loopWrites a (digits v) 0 ++ [byteAccess (port a (digits v))]

theorem prepare (he : Entry m a) (ha : admitted forward e m a) :
    ∃ t, At e t 57 ∧
      get t .r8 = addr (cursor forward (digits (len m a))) ∧
      Suffix a t.mem.read (UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)) ∧
      Framed m a t.mem.read ∧ Fragment forward e e.cpu t (stemRows (len m a)) (stemAccess a ++ writes a (len m a)) := by
  obtain ⟨s,pos,val,hb,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  obtain ⟨out,P,B,C,D,X,F,W⟩ :
      ∃ t, At e t 55 ∧ get t .rdx = addr (tag (base m a) (len m a)) ∧
        get t .r8 = addr (cursor forward (digits (len m a))) ∧ get t .rcx = addr (port a (digits (len m a))) ∧
        Suffix a t.mem.read (octets (len m a)) ∧ Framed m a t.mem.read ∧
        Fragment forward e s t (loopRows (digits (len m a))) (loopWrites a (digits (len m a)) 0) := by
    generalize hv : len m a = v at pos val hb hle ⊢
    have lt : v < 2^64 := hv ▸ lenLt m a
    by_cases h : v < 56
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
        (j := 0) (xs := []) (v := v) (b0 := base m a+55) (by rw [Nat.add_zero];exact hle) lt width rfl (by rw [ite_eq_right gt];exact pos)
        val hb hc hp (by intro i hi;exact (Nat.not_lt_zero i hi).elim) fr
      rw [tag,ite_eq_right h]
      rw [Nat.zero_add] at count' ptr'
      exact ⟨t,done,tag',count',ptr',data,frame,walk⟩
  obtain ⟨t,done,regs,st,last⟩ := saveByte (j := digits (len m a)) (v := tag (base m a) (len m a)) he ha P .rdx rfl (by decide) hle D B F
  obtain ⟨data,frame⟩ := st.push he hle (octets_length _) X F
  have walked := ((pre).append W).append last
  refine ⟨t,done,(regs .r8).trans C,data,frame,?_⟩
  simpa only [stemRows,writes,List.append_assoc] using walked

end Lantern.Proofs.X86_64.RlpHeader
