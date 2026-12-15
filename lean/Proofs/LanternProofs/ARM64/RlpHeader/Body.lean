import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Setup

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 260000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def prefixTrace (e : Env) (a : Args) (v : Nat) :=
  initialEvents e a v ++ loopEvents e a (digits v) 0 ++ [byteEvent e 15 (port a (digits v))]

theorem prepare (he : Entry m a) (ha : admitted forward e m a) :
    ∃ t, At e t 16 ∧
      get t 11 = addr (cursor forward (digits (len m a))) ∧
      Suffix a t.mem.read8 (UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)) ∧
      Framed m a t.mem.read8 ∧ Fragment e e.state t (prefixTrace e a (len m a)) := by
  obtain ⟨s,pos,val,hb,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  obtain ⟨out,P,B,C,D,X,F,W⟩ :
      ∃ t, At e t 15 ∧ get t 10 = addr (tag (base m a) (len m a)) ∧
        get t 11 = addr (cursor forward (digits (len m a))) ∧ get t 12 = addr (port a (digits (len m a))) ∧
        Suffix a t.mem.read8 (octets (len m a)) ∧ Framed m a t.mem.read8 ∧
        Fragment e s t (loopEvents e a (digits (len m a)) 0) := by
    generalize hv : len m a = v at pos val hb hle ⊢
    have lt : v < 2^64 := hv ▸ lenLt m a
    by_cases h : v < 56
    · rw [ite_eq_left h] at pos hb
      rw [tag,ite_eq_left h,show digits (v) = 0 by unfold digits;exact ite_eq_left h]
      have no : octets (v) = [] := by rw [octets,digits,ite_eq_left h];rfl
      rw [no]
      exact ⟨s,pos,hb,hc,hp,by intro i hi;exact (Nat.not_lt_zero i hi).elim,
        fr,fragmentEmpty e s⟩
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
  obtain ⟨t,done,regs,st,last⟩ := saveByte (j := digits (len m a)) (v := tag (base m a) (len m a)) (i := ⟨15,by decide⟩) he ha P 10 rfl hle D B
  obtain ⟨data,frame⟩ := st.push he hle (octets_length _) X F
  have walked := fragmentAppend (fragmentAppend (pre) W) last
  refine ⟨t,done,(regs 11).trans C,data,frame,?_⟩
  exact walked

end Lantern.Proofs.ARM64.RlpHeader
