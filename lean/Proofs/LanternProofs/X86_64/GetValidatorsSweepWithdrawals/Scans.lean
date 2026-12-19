import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Logs

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

theorem scanP (ha : admitted e m a) (he : Entry m a)
    (scan : Scan true idx j xs sum res path)
    (tail : (prior m a).toList.drop j = xs)
    (fit : xs.length < 2^64)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 148)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (xs.length)) :
    ∃ t, Ready e a t (if res.isSome then 185 else 503) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Published m a t.mem.read ws next k ∧
      (∀ v0, res = some v0 →
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (v0.toNat)) := by
  induction scan generalizing s with
  | stop =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runPT ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨s1,h1,p1,pub1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runPN ha he pub2 small h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub2
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    exact ⟨s5,h5,p1.join (p2.join (p4.join (p5))),b5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runPA ha he pub2 small row h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_rsi
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runPN ha he pub3 small h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runPA ha he pub2 small row h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,by simp⟩

theorem scanW (ha : admitted e m a) (he : Entry m a)
    (scan : Scan false idx j xs sum res path)
    (tail : ws.toList.drop j = xs)
    (fit : xs.length < 2^64)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 192)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (xs.length)) :
    ∃ t, Ready e a t (if res.isSome then 229 else 503) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Published m a t.mem.read ws next k ∧
      (∀ v0, res = some v0 →
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (v0.toNat)) := by
  induction scan generalizing s with
  | stop =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runWT ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨s1,h1,p1,pub1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runWN ha he pub2 small h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub2
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    exact ⟨s5,h5,p1.join (p2.join (p4.join (p5))),b5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runWA ha he pub2 small row h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_rsi
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runWN ha he pub3 small h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_r10⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_r10
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runWA ha he pub2 small row h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,by simp⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
