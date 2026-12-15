import LanternProofs.E1QtyStores
import LanternProofs.X86_64.lantern_e1_qty.Spread

namespace Lantern.Proofs.X86_64.lantern_e1_qty

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def stemRows (v : Nat) := initialRows ++ loopRows (digits v) v ++ [53,58,60,64,69]
def stemAccess (a : Args) := [readAt a 0]
def writes (a : Args) (v : Nat) :=
  loopWrites a (digits v) 0 ++ [byteAccess (port a (digits v)),byteAccess (port a (digits v+1))]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 71 ∧
      get t .r8 = addr (cursor (digits (value m a))) ∧
      Suffix a t.mem.read (48 :: 120 :: octets (value m a)) ∧
      Framed m a t.mem.read ∧ Fragment e e.cpu t (stemRows (value m a)) (stemAccess a ++ writes a (value m a)) := by
  obtain ⟨s,pos,val,hc,hp,fr,pre⟩ := setup he ha
  have hle := digitsLe m a
  let v := value m a
  have h : digits v ≤ 16 := hle
  obtain ⟨s0,p0,c0,o0,d0,f0,w⟩ :=
    spread (j := 0) (xs := []) he ha (digits v) hle (valueLt m a) rfl rfl pos val hc hp
      (fun i hi => (Nat.not_lt_zero i hi).elim) fr
  rw [Nat.zero_add] at c0 o0
  rw [List.append_nil] at d0
  let s1 := next (put s0 .rdx (addr 120)) 5
  have p1 : At e s1 58 := (p0.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w1 := single (acs := []) (i := literal 120) ha p0 rfl (by decide)
    (show step (literal 120) s0 = s1 from by
      rw [literal,step_mov_reg_imm .d .rdx _ p0.frame.live];rfl) rfl ⟨rfl,rfl⟩
  obtain ⟨s2,p2,r2,st2,w2⟩ :=
    saveByte  (j := digits v) (v := 120) he ha p1 .rdx rfl (by decide) (by omega) o0 rfl f0
  obtain ⟨d2,f2⟩ := st2.push he (by omega) (octets_length v) d0 f0
  have o2 : get s2 .rcx = addr (port a (digits v)) := (r2 .rcx).trans o0
  have c2 : get s2 .r8 = addr (cursor (digits v)) := (r2 .r8).trans c0
  let s3 := subResult s2 .rcx 1 4
  have p3 : At e s3 64 := p2.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w3 := single (acs := []) (i := binImm .sub .rcx 1) ha p2 rfl (by decide)
    (show step (binImm .sub .rcx 1) s2 = s3 from subImmStep _ _ _ p2.frame.live) rfl ⟨rfl,rfl⟩
  have o3 : get s3 .rcx = addr (port a (digits v+1)) := by
    change get s2 .rcx - 1 = _
    rw [o2,portNext a (by omega)]
  let s4 := next (put s3 .rdx (addr 48)) 5
  have p4 : At e s4 69 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w4 := single (acs := []) (i := literal 48) ha p3 rfl (by decide)
    (show step (literal 48) s3 = s4 from by
      rw [literal,step_mov_reg_imm .d .rdx _ p3.frame.live];rfl) rfl ⟨rfl,rfl⟩
  obtain ⟨s5,p5,r5,st5,w5⟩ :=
    saveByte  (j := digits v+1) (v := 48) he ha p4 .rdx rfl (by decide) (by omega) o3 rfl f2
  obtain ⟨d5,f5⟩ := st5.push he (by omega) (by rw [List.length_cons,octets_length]) d2 f2
  have all := ((((((pre).append w).append w1).append w2).append w3).append w4).append w5
  refine ⟨s5,p5,(r5 .r8).trans c2,d5,f5,?_⟩
  simpa only [stemRows,stemAccess,writes,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using all

end Lantern.Proofs.X86_64.lantern_e1_qty
