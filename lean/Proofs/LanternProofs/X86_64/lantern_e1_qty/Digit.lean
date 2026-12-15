import LanternProofs.E1QtyStores
import LanternProofs.X86_64.lantern_e1_qty.Setup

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

def ascii (x : Lantern.Reference.Address) := (if x.toNat < 10 then x else x+39) + 48
def nibble (v : Nat) := addr v &&& 15

theorem encode (v : Nat) (hv : v < 2^64) : ascii (nibble v) = addr (digit v) := by
  have low : nibble v = addr (v%16) := by
    change addr v &&& (15#64) = _
    rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change v &&& 15 = v % 16
    exact Nat.and_two_pow_sub_one_eq_mod v 4
  rw [ascii,low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),digit]
  split <;> simp only [BitVec.ofNat_add] <;> rfl

theorem At.compare {i : Nat} (p : At e s i) (g : GPR) (x : Word) (n : Nat) :
    At e (lantern_e1_qty.next {s with flags := Flags.sub .q (get s g) x s.flags} n) (i+n) :=
  (p.flags (f := Flags.sub .q (get s g) x s.flags) rfl).next n

def digitHigh (v : Lantern.Reference.Address) :=
  [23,27] ++ (if v.toNat < 10 then [] else [29]) ++
    [33,37]

theorem emitHigh (he : Entry m a) (ha : admitted e m a) (ps : At e s 23)
    {k : Nat} {v : Lantern.Reference.Address} {code : Nat} (hk : k ≤ 17) (enc : ascii v = addr code)
    (value : get s .rdx = v) (out : get s .rcx = addr (port a k))
    (fr : Framed m a s.mem.read)  :
    ∃ t, At e t 39 ∧
      get t .rax = get s .rax ∧ get t .r8 = get s .r8 ∧ get t .rcx = get s .rcx ∧
      ByteStore s.mem.read t.mem.read (port a k) (UInt8.ofNat code) ∧
      Fragment e s t (digitHigh v) [byteAccess (port a k)] := by
  let u := next {s with flags := Flags.sub .q (get s .rdx) 10 s.flags} 4
  have pu : At e u 27 := ps.compare .rdx 10 4
  have w0 := single (acs := []) (i := binImm .cmp .rdx 10) ha ps rfl (by decide)
    (show step (binImm .cmp .rdx 10) s = u from by rw [step_cmp_reg_imm _ _ _ ps.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have cond : Cc.b.eval u.flags = true ↔ v.toNat < 10 := by
    change Cc.b.eval (Flags.sub .q (get s .rdx) 10 s.flags) = true ↔ _
    rw [carryFlag,value,decide_eq_true_eq];rfl
  have ev := branchTo (c := .b) (target := 33) ha pu 4 (by decide) (by decide)
  simp only [cond] at ev
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := {u with rip := e.base + addr 33}
    have pq : At e q 33 := pu.jump 33
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let g := addResult q .rdx 48 4
    have pg : At e g 37 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha pq rfl (by decide)
      (show step (binImm .add .rdx 48) q = g from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out (val.trans enc) fr
    rw [digitHigh,ite_eq_left small]
    have all := (((w0).append w1).append w3).append w4
    exact ⟨h,ph,regs .rax,regs .r8,regs .rcx,st,all⟩
  · rw [ite_eq_right small] at ev
    let q := {u with rip := u.rip + 2}
    have pq : At e q 29 := pu.next 2
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let y := addResult q .rdx 39 4
    have py : At e y 33 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 39 4
    have w2 := single (acs := []) (i := binImm .add .rdx 39) ha pq rfl (by decide)
      (show step (binImm .add .rdx 39) q = y from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    let g := addResult y .rdx 48 4
    have pg : At e g 37 := py.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha py rfl (by decide)
      (show step (binImm .add .rdx 48) y = g from addImmStep _ _ _ py.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out (val.trans enc) fr
    rw [digitHigh,ite_eq_right small]
    have all := ((((w0).append w1).append w2).append w3).append w4
    exact ⟨h,ph,regs .rax,regs .r8,regs .rcx,st,all⟩

end Lantern.Proofs.X86_64.lantern_e1_qty
