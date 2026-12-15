import LanternProofs.AppDbRecordStores
import LanternProofs.X86_64.lantern_app_db_record.Length

namespace Lantern.Proofs.X86_64.lantern_app_db_record

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def checkRows : List Nat := [39, 43, 47, 50, 54, 58, 61]

def hitRows : List Nat := [63, 66]

theorem nonzero (s : Cpu) :
    Cc.ne.eval (combined s).flags = !((get s .r9 ||| get s .r11) == 0) := by
  change (!(Value.isZero .q (get s .r9 ||| get s .r11))) = _
  simp [Value.isZero,trunc_q]

theorem inspectFields (he : Entry m a) (ha : admitted e m a) (ok : a.stop ≤ a.bytes)
    {sz part n : Nat} (szEq : u64At m (a.base+56) = sz) (partEq : u64At m (a.base+64) = part)
    (ps : At e s 39) (same : s.mem = e.cpu.mem)
    (base : get s .rax = addr a.base) (count : get s .r10 = addr n) :
    ∃ t, At e t
      (if (addr sz - addr n - 24) ||| (addr part - 24) = 0 then 63 else 70) ∧
      t.mem = e.cpu.mem ∧ get t .rcx = get s .rcx ∧ get t .r8 = get s .r8 ∧
      Fragment e s t checkRows [recordRead a 56,recordRead a 64] := by
  let s39 := s
  have p39 := ps
  let v := (addr sz - addr n - 24) ||| (addr part - 24)
  let s43 := next (put s39 .r9 (addr sz)) 4
  obtain ⟨p43,w39⟩ := fromRecord he ha p39 same ok base 56 .r9 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  rw [szEq] at p43 w39
  have p43 : At e s43 43 := p43
  let s47 := next (put s43 .r11 (addr part)) 4
  obtain ⟨p47,w43⟩ := fromRecord he ha p43 same ok base 64 .r11 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  rw [partEq] at p47 w43
  have p47 : At e s47 47 := p47
  let s50 := subResult s47 .r9 (get s47 .r10) 3
  have p50 : At e s50 50 := p47.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s47 .r10) 3
  have w47 := single (acs := []) (i := binReg .sub .r9 .r10) ha p47 rfl (by decide)
    (show step (binReg .sub .r9 .r10) s47 = s50 from subStep _ _ _ p47.frame.live) rfl ⟨rfl,rfl⟩
  let s54 := subResult s50 .r9 24 4
  have p54 : At e s54 54 := p50.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) 24 4
  have w50 := single (acs := []) (i := binImm .sub .r9 24) ha p50 rfl (by decide)
    (show step (binImm .sub .r9 24) s50 = s54 from subImmStep _ _ _ p50.frame.live) rfl ⟨rfl,rfl⟩
  let s58 := subResult s54 .r11 24 4
  have p58 : At e s58 58 := p54.sub (d := .r11) (by simp [kept,sysvCalleeSaved]) 24 4
  have w54 := single (acs := []) (i := binImm .sub .r11 24) ha p54 rfl (by decide)
    (show step (binImm .sub .r11 24) s54 = s58 from subImmStep _ _ _ p54.frame.live) rfl ⟨rfl,rfl⟩
  let s61 := combined s58
  have p61 : At e s61 61 := p58.combine
  have w58 := single (acs := []) (i := binReg .or .r9 .r11) ha p58 rfl (by decide)
    (show step (binReg .or .r9 .r11) s58 = s61 from combineStep _ p58.frame.live) rfl ⟨rfl,rfl⟩
  have test : Cc.ne.eval s61.flags = true ↔ v ≠ 0 := by
    rw [show s61 = combined s58 from rfl,nonzero]
    simp (disch := decide) only [s58,s54,s50,s47,s43,s39,readSub,readNext,readPutSame,readPutOther,count]
    simp [v]
  let t := {s61 with rip := e.base + addr (if v = 0 then 63 else 70)}
  have sem : step (branch .ne 7) s61 = t := by
    have inc : s61.rip + 2 = e.base + addr 63 := nextRip p61.pc 2
    rw [branchTo (target := 70) (c := .ne) ha p61 7 (by decide) (by decide),inc]
    by_cases h : v = 0 <;> simp only [test,t,ne_eq,h,ite_true,ite_false,not_false_eq_true,not_true_eq_false]
  have pt : At e t (if v = 0 then 63 else 70) := p61.jump _
  have w61 := single (acs := []) (i := branch .ne 7) ha p61 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := ((((((w39.append w43).append w47).append w50).append w54).append w58).append w61)
  refine ⟨t,pt,same,?_,?_,all⟩
  · change get (put s58 .r9 (get s58 .r9 ||| get s58 .r11)) .rcx = _
    simp (disch := decide) only [s58,s54,s50,s47,s43,s39,readSub,readNext,readPutOther]
  · change get (put s58 .r9 (get s58 .r9 ||| get s58 .r11)) .r8 = _
    simp (disch := decide) only [s58,s54,s50,s47,s43,s39,readSub,readNext,readPutOther]

theorem found (ha : admitted e m a) (ps : At e s 63) (off : get s .r8 = addr a.offset) :
    ∃ t, At e t 70 ∧ t.mem = s.mem ∧ get t .rcx = addr (a.offset+56) ∧
      Fragment e s t hitRows [] := by
  let s63 := s
  have p63 := ps
  let s66 := next (put s63 .rcx (get s63 .r8)) 3
  have p66 : At e s66 66 := (p63.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w63 := single (acs := []) (i := copyReg .rcx .r8) ha p63 rfl (by decide)
    (show step (copyReg .rcx .r8) s63 = s66 from movStep _ _ _ p63.frame.live) rfl ⟨rfl,rfl⟩
  let s70 := addResult s66 .rcx 56 4
  have p70 : At e s70 70 := p66.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 56 4
  have w66 := single (acs := []) (i := binImm .add .rcx 56) ha p66 rfl (by decide)
    (show step (binImm .add .rcx 56) s66 = s70 from addImmStep _ _ _ p66.frame.live) rfl ⟨rfl,rfl⟩
  have all := (w63.append w66)
  refine ⟨s70,p70,rfl,?_,all⟩
  change get s .r8 + 56 = _
  rw [off];exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.X86_64.lantern_app_db_record
