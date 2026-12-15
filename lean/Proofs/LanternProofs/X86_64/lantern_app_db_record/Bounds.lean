import LanternProofs.AppDbRecordStores
import LanternProofs.X86_64.lantern_app_db_record.Steps

namespace Lantern.Proofs.X86_64.lantern_app_db_record

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 630000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def boundsRows : List Nat := [0, 3, 7, 9, 12, 16, 19]

theorem At.compare {i : Nat} (p : At e s i) (d q : GPR) :
    At e (lantern_app_db_record.next {s with flags := Flags.sub .q (get s d) (get s q) s.flags} 3) (i+3) :=
  (p.flags (f := Flags.sub .q (get s d) (get s q) s.flags) rfl).next 3

theorem compareStep (s : Cpu) (d q : GPR) (h : Live s) :
    step (binReg .cmp d q) s = next {s with flags := Flags.sub .q (get s d) (get s q) s.flags} 3 := by
  rw [step_cmp_reg_reg _ _ _ h,getReg_q,getReg_q]

theorem inspect (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if a.bytes < a.stop then 70 else 21) ∧ t.mem = e.cpu.mem ∧
      get t .rcx = 0 ∧ get t .r8 = addr a.offset ∧ get t .r9 = addr a.bytes ∧
      get t .rax = addr a.stop ∧ get t .rsi = addr a.segment ∧
      Fragment e e.cpu t boundsRows [readAt a 0,readAt a 8] := by
  let s0 := e.cpu
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .r8 (addr a.offset)) 3
  obtain ⟨p3,w0⟩ := loadField he ha p0 rfl 0 .r8 3 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  rw [show u64At m (a.view+0) = a.offset from he.off] at p3 w0
  have p3 : At e s3 3 := p3
  let s7 := next (put s3 .r9 (addr a.bytes)) 4
  obtain ⟨p7,w3⟩ := loadField he ha p3 rfl 8 .r9 4 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  rw [he.size] at p7 w3
  have p7 : At e s7 7 := p7
  let s9 := xorZero s7 .rcx
  have p9 : At e s9 9 := p7.zero (d := .rcx) (by simp [kept,sysvCalleeSaved])
  have w7 := single (acs := []) (i := zero .rcx) ha p7 rfl (by decide)
    (show step (zero .rcx) s7 = s9 from zeroStep _ _ p7.frame.live) rfl ⟨rfl,rfl⟩
  let s12 := next (put s9 .rax (get s9 .r8)) 3
  have p12 : At e s12 12 := (p9.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w9 := single (acs := []) (i := copyReg .rax .r8) ha p9 rfl (by decide)
    (show step (copyReg .rax .r8) s9 = s12 from movStep _ _ _ p9.frame.live) rfl ⟨rfl,rfl⟩
  let s16 := addResult s12 .rax 80 4
  have p16 : At e s16 16 := p12.add (d := .rax) (by simp [kept,sysvCalleeSaved]) 80 4
  have w12 := single (acs := []) (i := binImm .add .rax 80) ha p12 rfl (by decide)
    (show step (binImm .add .rax 80) s12 = s16 from addImmStep _ _ _ p12.frame.live) rfl ⟨rfl,rfl⟩
  have off : get s16 .r8 = addr a.offset := rfl
  have left : get s16 .r9 = addr a.bytes := rfl
  have right : get s16 .rax = addr a.stop := by
    have saved : get s9 .r8 = addr a.offset := rfl
    simp only [s16,s12,readAdd,readPutSame,readNext,saved]
    exact (BitVec.ofNat_add ..).symm
  have segment : get s16 .rsi = addr a.segment := by
    exact (p16.frame.regs _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans (ha.2.argValues 1 (by simp [argsList]))
  let s19 := next {s16 with flags := Flags.sub .q (get s16 .r9) (get s16 .rax) s16.flags} 3
  have p19 : At e s19 19 := p16.compare .r9 .rax
  have w16 := single (acs := []) (i := binReg .cmp .r9 .rax) ha p16 rfl (by decide)
    (show step (binReg .cmp .r9 .rax) s16 = s19 from compareStep _ _ _ p16.frame.live) rfl ⟨rfl,rfl⟩
  have castL : (addr (a.bytes)).toNat = a.bytes := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeLt he)]
  have castR : (addr (a.stop)).toNat = a.stop := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (stopLt he)]
  have test : Cc.b.eval s19.flags = true ↔ a.bytes < a.stop := by
    change Cc.b.eval (Flags.sub .q (get s16 .r9) (get s16 .rax) s16.flags) = true ↔ _
    rw [carryFlag,left,right,castL,castR,decide_eq_true_eq]
  let t := {s19 with rip := e.base + addr (if a.bytes < a.stop then 70 else 21)}
  have sem : step (branch .b 49) s19 = t := by
    have inc : s19.rip + 2 = e.base + addr 21 := nextRip p19.pc 2
    rw [branchTo (target := 70) (c := .b) ha p19 49 (by decide) (by decide),inc]
    simp only [test,t]
    split <;> rfl
  have pt : At e t (if a.bytes < a.stop then 70 else 21) := p19.jump _
  have w19 := single (acs := []) (i := branch .b 49) ha p19 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := ((((((w0.append w3).append w7).append w9).append w12).append w16).append w19)
  exact ⟨t,pt,rfl,rfl,off,left,right,segment,all⟩

end Lantern.Proofs.X86_64.lantern_app_db_record
