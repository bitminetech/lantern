import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Spread

namespace Lantern.Proofs.ARM64.lantern_e1_qty

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def prefixTrace (e : Env) (a : Args) (v : Nat) :=
  initialEvents e a ++ loopEvents e a (digits v) 0 v ++
    [quietEvent e 13,byteEvent e 14 (port a (digits v)),quietEvent e 15,
     quietEvent e 16,byteEvent e 17 (port a (digits v+1))]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 18 ∧
      get t 11 = addr (cursor (digits (value m a))) ∧
      Suffix a t.mem.read8 (48 :: 120 :: octets (value m a)) ∧
      Framed m a t.mem.read8 ∧ Fragment e e.state t (prefixTrace e a (value m a)) := by
  obtain ⟨s,pos,val,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  let v := value m a
  have h : digits v ≤ 16 := hle
  obtain ⟨s0,p0,c0,o0,d0,f0,w⟩ :=
    spread (j := 0) (xs := []) he ha (digits v) hle (valueLt m a) rfl rfl pos val hc hp
      (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  rw [Nat.zero_add] at c0 o0
  rw [List.append_nil] at d0
  let s1 := (put s0 10 (addr 120)).advancePC
  have p1 : At e s1 14 := (p0.write (d := 10) (by decide) _).next
  have w1 := quietStep (i := ⟨13,by decide⟩) ha p0.frame p0.pc rfl rfl
    (show eval e.prog 13 s0 = s1 from movZStep _ _ 10 120) ⟨rfl,rfl⟩
  obtain ⟨s2,p2,r2,st2,w2⟩ :=
    saveByte (i := ⟨14,by decide⟩) (j := digits v) (v := 120) he ha p1 10 rfl  (by omega) o0 rfl
  obtain ⟨d2,f2⟩ := st2.push he (by omega) (octets_length v) d0 f0
  have o2 : get s2 12 = addr (port a (digits v)) := (r2 12).trans o0
  have c2 : get s2 11 = addr (cursor (digits v)) := (r2 11).trans c0
  let s3 := (put s2 12 (addr (port a (digits v+1)))).advancePC
  have p3 : At e s3 16 := (p2.write (d := 12) (by decide) _).next
  have w3 := quietStep (i := ⟨15,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 15 s2 = s3 from by
      change e.prog.evalInst (immOp .SUB 12 12 1) s2 = _
      rw [minusOne,o2,portNext a (by omega)]) ⟨rfl,rfl⟩
  have o3 : get s3 12 = addr (port a (digits v+1)) := rfl
  let s4 := (put s3 10 (addr 48)).advancePC
  have p4 : At e s4 17 := (p3.write (d := 10) (by decide) _).next
  have w4 := quietStep (i := ⟨16,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 16 s3 = s4 from movZStep _ _ 10 48) ⟨rfl,rfl⟩
  obtain ⟨s5,p5,r5,st5,w5⟩ :=
    saveByte (i := ⟨17,by decide⟩) (j := digits v+1) (v := 48) he ha p4 10 rfl  (by omega) o3 rfl
  obtain ⟨d5,f5⟩ := st5.push he (by omega) (by rw [List.length_cons,octets_length]) d2 f2
  have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (pre) w) w1) w2) w3) w4) w5
  refine ⟨s5,p5,(r5 11).trans c2,d5,f5,?_⟩
  simpa only [prefixTrace,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using all

end Lantern.Proofs.ARM64.lantern_e1_qty
