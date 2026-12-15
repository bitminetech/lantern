import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Setup

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 260000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


open EthLib.Base.ByteOrder

def prefixTrace (e : Env) (a : Args) (v : Nat) :=
  initialEvents e a v ++ loopEvents e a (digits v) 0 ++ [byteEvent e 15 (port a (digits v))]

theorem prepare {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted forward e m a) :
    ∃ n t, At forward e n t 16 ∧
      get t 7 = addr (cursor forward (digits (len m a))) ∧
      Suffix a t.mem (UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)) ∧
      Framed m a t.mem ∧ Fragment e e.sail e.cpu n t (prefixTrace e a (len m a)) := by
  obtain ⟨b,s,pos,val,hb,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  obtain ⟨u,out,P,B,C,D,X,F,W⟩ :
      ∃ n t, At forward e n t 15 ∧ get t 6 = addr (tag (base m a) (len m a)) ∧
        get t 7 = addr (cursor forward (digits (len m a))) ∧ get t 28 = addr (port a (digits (len m a))) ∧
        Suffix a t.mem (octets (len m a)) ∧ Framed m a t.mem ∧
        Fragment e b s n t (loopEvents e a (digits (len m a)) 0) := by
    generalize hv : len m a = v at pos val hb hle ⊢
    have lt : v < 2^64 := hv ▸ lenLt m a
    by_cases h : v < 56
    · rw [ite_eq_left h] at pos hb
      rw [tag,ite_eq_left h,show digits (v) = 0 by unfold digits;exact ite_eq_left h]
      have no : octets (v) = [] := by rw [octets,digits,ite_eq_left h];rfl
      rw [no]
      exact ⟨b,s,pos,hb,hc,hp,by intro i hi;exact (Nat.not_lt_zero i hi).elim,
        fr,fun _ _ _ h => h⟩
    · rw [ite_eq_right h] at pos hb
      have width : byteLength (v) = digits (v) := by unfold digits;rw [ite_eq_right h]
      have gt : digits (v) ≠ 0 := by
        rw [← width];exact Nat.ne_of_gt (byteLength_pos (x := v) (by omega))
      obtain ⟨n,t,done,tag',count',ptr',data,frame,walk⟩ := spread (s := s) he ha (digits (v))
        (j := 0) (xs := []) (v := v) (b0 := base m a+55) (by rw [Nat.add_zero];exact hle) lt width rfl (by rw [ite_eq_right gt];exact pos)
        val hb hc hp (by intro i hi;exact (Nat.not_lt_zero i hi).elim) fr
      rw [tag,ite_eq_right h]
      rw [Nat.zero_add] at count' ptr'
      exact ⟨n,t,done,tag',count',ptr',data,frame,walk⟩
  obtain ⟨n,t,done,regs,st,last⟩ := saveByte (j := digits (len m a)) (v := tag (base m a) (len m a)) (i := ⟨15,by decide⟩) he ha P 6 rfl hle D B
  obtain ⟨data,frame⟩ := st.push he hle (octets_length _) X F
  have walked := fragmentAppend (fragmentAppend (pre) W) last
  refine ⟨n,t,done,(regs 7).trans C,data,frame,?_⟩
  exact walked

end Lantern.Proofs.RISCV64.RlpHeader
