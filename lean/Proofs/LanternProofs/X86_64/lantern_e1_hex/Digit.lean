import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.E1HexStores
import LanternProofs.X86_64.lantern_e1_hex.Read

namespace Lantern.Proofs.X86_64.lantern_e1_hex

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

theorem At.compare {i : Nat} (p : At e s i) (g : GPR) (x : Word) (n : Nat) :
    At e (lantern_e1_hex.next {s with flags := Flags.sub .q (get s g) x s.flags} n) (i+n) :=
  (p.flags (f := Flags.sub .q (get s g) x s.flags) rfl).next n

def digitHigh (v : Lantern.Reference.Address) :=
  [26,30] ++ (if v.toNat < 10 then [] else [32]) ++
    [36,40,42]

theorem emitHigh (he : Entry m a) (ha : admitted e m a) (ps : At e s 26)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s .rdx = v) (out : get s .rcx = addr (a.out+k))
    (fr : Framed m a s.mem.read)  :
    ∃ t, At e t 46 ∧ get t .rcx = addr (a.out+(k+1)) ∧
      get t .rax = get s .rax ∧ get t .r9 = get s .r9 ∧ get t .r10 = get s .r10 ∧
      ByteStore s.mem.read t.mem.read (a.out+k) (ascii v) ∧
      Framed m a t.mem.read ∧ Fragment e s t (digitHigh v) [byteAccess (a.out+k)] := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  let u := next {s with flags := Flags.sub .q (get s .rdx) 10 s.flags} 4
  have pu : At e u 30 := ps.compare .rdx 10 4
  have w0 := single (acs := []) (i := binImm .cmp .rdx 10) ha ps rfl (by decide)
    (show step (binImm .cmp .rdx 10) s = u from by rw [step_cmp_reg_imm _ _ _ ps.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have cond : Cc.b.eval u.flags = true ↔ v.toNat < 10 := by
    change Cc.b.eval (Flags.sub .q (get s .rdx) 10 s.flags) = true ↔ _
    rw [carryFlag,value,decide_eq_true_eq];rfl
  have ev := branchTo (c := .b) (target := 36) ha pu 4 (by decide) (by decide)
  simp only [cond] at ev
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := {u with rip := e.base + addr 36}
    have pq : At e q 36 := pu.jump 36
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let g := addResult q .rdx 48 4
    have pg : At e g 40 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha pq rfl (by decide)
      (show step (binImm .add .rdx 48) q = g from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out val fr
    let t := addResult h .rcx 1 4
    have pt : At e t 46 := ph.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
    have w5 := single (acs := []) (i := binImm .add .rcx 1) ha ph rfl (by decide)
      (show step (binImm .add .rcx 1) h = t from addImmStep _ _ _ ph.frame.live) rfl ⟨rfl,rfl⟩
    have ptr : get t .rcx = addr (a.out+(k+1)) := by
      change get h .rcx+1 = _
      rw [regs,show get g .rcx = get s .rcx from rfl,out,plus]
    rw [digitHigh,ite_eq_left small]
    have all := ((((w0).append w1).append w3).append w4).append w5
    exact ⟨t,pt,ptr,regs .rax,regs .r9,regs .r10,st,st.frame he hk fr,all⟩
  · rw [ite_eq_right small] at ev
    let q := {u with rip := u.rip + 2}
    have pq : At e q 32 := pu.next 2
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let y := addResult q .rdx 39 4
    have py : At e y 36 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 39 4
    have w2 := single (acs := []) (i := binImm .add .rdx 39) ha pq rfl (by decide)
      (show step (binImm .add .rdx 39) q = y from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    let g := addResult y .rdx 48 4
    have pg : At e g 40 := py.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha py rfl (by decide)
      (show step (binImm .add .rdx 48) y = g from addImmStep _ _ _ py.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out val fr
    let t := addResult h .rcx 1 4
    have pt : At e t 46 := ph.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
    have w5 := single (acs := []) (i := binImm .add .rcx 1) ha ph rfl (by decide)
      (show step (binImm .add .rcx 1) h = t from addImmStep _ _ _ ph.frame.live) rfl ⟨rfl,rfl⟩
    have ptr : get t .rcx = addr (a.out+(k+1)) := by
      change get h .rcx+1 = _
      rw [regs,show get g .rcx = get s .rcx from rfl,out,plus]
    rw [digitHigh,ite_eq_right small]
    have all := (((((w0).append w1).append w2).append w3).append w4).append w5
    exact ⟨t,pt,ptr,regs .rax,regs .r9,regs .r10,st,st.frame he hk fr,all⟩

def digitLow (v : Lantern.Reference.Address) :=
  [53,57] ++ (if v.toNat < 10 then [] else [59]) ++
    [63,67,69]

theorem emitLow (he : Entry m a) (ha : admitted e m a) (ps : At e s 53)
    {k : Nat} {v : Lantern.Reference.Address} (hk : k < 2*a.count)
    (value : get s .rdx = v) (out : get s .rcx = addr (a.out+k))
    (fr : Framed m a s.mem.read)  :
    ∃ t, At e t 73 ∧ get t .rcx = addr (a.out+(k+1)) ∧
      get t .rax = get s .rax ∧ get t .r9 = get s .r9 ∧ get t .r10 = get s .r10 ∧
      ByteStore s.mem.read t.mem.read (a.out+k) (ascii v) ∧
      Framed m a t.mem.read ∧ Fragment e s t (digitLow v) [byteAccess (a.out+k)] := by
  have plus : addr (a.out+k)+1 = addr (a.out+(k+1)) := by
    rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm
  let u := next {s with flags := Flags.sub .q (get s .rdx) 10 s.flags} 4
  have pu : At e u 57 := ps.compare .rdx 10 4
  have w0 := single (acs := []) (i := binImm .cmp .rdx 10) ha ps rfl (by decide)
    (show step (binImm .cmp .rdx 10) s = u from by rw [step_cmp_reg_imm _ _ _ ps.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have cond : Cc.b.eval u.flags = true ↔ v.toNat < 10 := by
    change Cc.b.eval (Flags.sub .q (get s .rdx) 10 s.flags) = true ↔ _
    rw [carryFlag,value,decide_eq_true_eq];rfl
  have ev := branchTo (c := .b) (target := 63) ha pu 4 (by decide) (by decide)
  simp only [cond] at ev
  by_cases small : v.toNat < 10
  · rw [ite_eq_left small] at ev
    let q := {u with rip := e.base + addr 63}
    have pq : At e q 63 := pu.jump 63
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let g := addResult q .rdx 48 4
    have pg : At e g 67 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha pq rfl (by decide)
      (show step (binImm .add .rdx 48) q = g from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+48 = _
      rw [value,ascii,ite_eq_left small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out val fr
    let t := addResult h .rcx 1 4
    have pt : At e t 73 := ph.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
    have w5 := single (acs := []) (i := binImm .add .rcx 1) ha ph rfl (by decide)
      (show step (binImm .add .rcx 1) h = t from addImmStep _ _ _ ph.frame.live) rfl ⟨rfl,rfl⟩
    have ptr : get t .rcx = addr (a.out+(k+1)) := by
      change get h .rcx+1 = _
      rw [regs,show get g .rcx = get s .rcx from rfl,out,plus]
    rw [digitLow,ite_eq_left small]
    have all := ((((w0).append w1).append w3).append w4).append w5
    exact ⟨t,pt,ptr,regs .rax,regs .r9,regs .r10,st,st.frame he hk fr,all⟩
  · rw [ite_eq_right small] at ev
    let q := {u with rip := u.rip + 2}
    have pq : At e q 59 := pu.next 2
    have w1 := single (acs := []) (i := branch .b 4) ha pu rfl (by decide) ev rfl ⟨rfl,rfl⟩
    let y := addResult q .rdx 39 4
    have py : At e y 63 := pq.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 39 4
    have w2 := single (acs := []) (i := binImm .add .rdx 39) ha pq rfl (by decide)
      (show step (binImm .add .rdx 39) q = y from addImmStep _ _ _ pq.frame.live) rfl ⟨rfl,rfl⟩
    let g := addResult y .rdx 48 4
    have pg : At e g 67 := py.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 48 4
    have w3 := single (acs := []) (i := binImm .add .rdx 48) ha py rfl (by decide)
      (show step (binImm .add .rdx 48) y = g from addImmStep _ _ _ py.frame.live) rfl ⟨rfl,rfl⟩
    have val : get g .rdx = ascii v := by
      change get s .rdx+39+48 = _
      rw [value,ascii,ite_eq_right small]
    obtain ⟨h,ph,regs,st,w4⟩ := saveByte  he ha pg .rdx rfl (by decide) hk out val fr
    let t := addResult h .rcx 1 4
    have pt : At e t 73 := ph.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
    have w5 := single (acs := []) (i := binImm .add .rcx 1) ha ph rfl (by decide)
      (show step (binImm .add .rcx 1) h = t from addImmStep _ _ _ ph.frame.live) rfl ⟨rfl,rfl⟩
    have ptr : get t .rcx = addr (a.out+(k+1)) := by
      change get h .rcx+1 = _
      rw [regs,show get g .rcx = get s .rcx from rfl,out,plus]
    rw [digitLow,ite_eq_right small]
    have all := (((((w0).append w1).append w2).append w3).append w4).append w5
    exact ⟨t,pt,ptr,regs .rax,regs .r9,regs .r10,st,st.frame he hk fr,all⟩

end Lantern.Proofs.X86_64.lantern_e1_hex
