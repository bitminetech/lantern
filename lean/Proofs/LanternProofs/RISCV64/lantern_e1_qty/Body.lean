import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Spread

namespace Lantern.Proofs.RISCV64.lantern_e1_qty

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Qty


open EthLib.Base.ByteOrder

def prefixTrace (e : Env) (a : Args) (v : Nat) :=
  initialEvents e a ++ loopEvents e a (digits v) 0 v ++
    [quietEvent e 13,byteEvent e 14 (port a (digits v)),quietEvent e 15,
     quietEvent e 16,byteEvent e 17 (port a (digits v+1))]

theorem prepare {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    ∃ n t, At e n t 18 ∧
      get t 7 = addr (cursor (digits (value m a))) ∧
      Suffix a t.mem (48 :: 120 :: octets (value m a)) ∧
      Framed m a t.mem ∧ Fragment e e.sail e.cpu n t (prefixTrace e a (value m a)) := by
  obtain ⟨b,s,pos,val,hc,hp,ten,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  let v := value m a
  have h : digits v ≤ 16 := hle
  obtain ⟨b0,s0,p0,c0,o0,d0,f0,w⟩ :=
    spread (j := 0) (xs := []) he ha (digits v) hle (valueLt m a) rfl rfl pos val hc hp ten
      (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  rw [Nat.zero_add] at c0 o0
  rw [List.append_nil] at d0
  let s1 := aluCpu s0 6 (addr 120)
  obtain ⟨b1,p1,w1⟩ := addImm (i := ⟨13,by decide⟩) p0 6 0 120 rfl (by decide) (addr 120) rfl
  obtain ⟨b2,s2,p2,r2,st2,w2⟩ :=
    saveByte (i := ⟨14,by decide⟩) (j := digits v) (v := 120) he ha p1 6 rfl  (by omega) o0 rfl
  obtain ⟨d2,f2⟩ := st2.push he (by omega) (octets_length v) d0 f0
  have o2 : get s2 28 = addr (port a (digits v)) := (r2 28).trans o0
  have c2 : get s2 7 = addr (cursor (digits v)) := (r2 7).trans c0
  let s3 := aluCpu s2 28 (addr (port a (digits v+1)))
  obtain ⟨b3,p3,w3⟩ := addImm (i := ⟨15,by decide⟩) p2 28 28 4095 rfl (by decide)
    (addr (port a (digits v+1))) (by rw [o2,← portNext a (by omega),BitVec.sub_eq_add_neg];rfl)
  have o3 : get s3 28 = addr (port a (digits v+1)) := rfl
  let s4 := aluCpu s3 6 (addr 48)
  obtain ⟨b4,p4,w4⟩ := addImm (i := ⟨16,by decide⟩) p3 6 0 48 rfl (by decide) (addr 48) rfl
  obtain ⟨b5,s5,p5,r5,st5,w5⟩ :=
    saveByte (i := ⟨17,by decide⟩) (j := digits v+1) (v := 48) he ha p4 6 rfl  (by omega) o3 rfl
  obtain ⟨d5,f5⟩ := st5.push he (by omega) (by rw [List.length_cons,octets_length]) d2 f2
  have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (pre) w) w1) w2) w3) w4) w5
  refine ⟨b5,s5,p5,(r5 7).trans c2,d5,f5,?_⟩
  simpa only [prefixTrace,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using all

end Lantern.Proofs.RISCV64.lantern_e1_qty
