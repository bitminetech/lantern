import LanternProofs.E1AbiCheckStores
import LanternProofs.X86_64.lantern_e1_abi_check.Setup

namespace Lantern.Proofs.X86_64.lantern_e1_abi_check

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def tailRows (v : Word) := [563,565,569] ++ (if v = 0 then [571] else [])

theorem finish (ha : admitted e m a) {v : Word} (p : At e s 563) (val : get s .rcx = v) :
    ∃ t, At e t 575 ∧ t.mem = s.mem ∧ get t .rdx = addr (if v = 0 then 1 else 0) ∧
      Fragment e s t (tailRows v) [] := by
  let u := xorZero s .rdx
  have pu : At e u 565 := p.zero (d := .rdx) (by simp [kept,sysvCalleeSaved])
  have w := single (acs := []) (i := zero .rdx) ha p rfl (by decide)
    (zeroStep _ _ p.frame.live) rfl ⟨rfl,rfl⟩
  let c := next {u with flags := Flags.sub .q (get u .rcx) 0 u.flags} 4
  have pc : At e c 569 := (pu.flags (f := Flags.sub .q (get u .rcx) 0 u.flags) rfl).next 4
  have wc := single (acs := []) (i := binImm .cmp .rcx 0) ha pu rfl (by decide)
    (show step (binImm .cmp .rcx 0) u = c from by rw [step_cmp_reg_imm _ _ _ pu.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have jump := branchTo (c := .ne) (target := 575) ha pc 4 (by decide) (by decide)
  let t := {c with rip := e.base + addr (if v = 0 then 571 else 575)}
  have sem : step (branch .ne 4) c = t := by
    have test : Cc.ne.eval c.flags = true ↔ v ≠ 0 := by
      change Cc.ne.eval (Flags.sub .q (get s .rcx) 0 u.flags) = true ↔ _
      rw [notZeroFlag,val];simp
    rw [jump]
    have inc : c.rip + 2 = e.base + addr 571 := nextRip pc.pc 2
    by_cases h : v = 0 <;> simp only [test,inc,h,t,ite_true,ite_false,ne_eq,not_true_eq_false,
      not_false_eq_true]
  have wb := single (acs := []) (i := branch .ne 4) ha pc rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have pt : At e t (if v = 0 then 571 else 575) := pc.jump _
  by_cases h : v = 0
  · rw [ite_eq_left h] at pt
    have pa := pt.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 1 4
    have wa := single (acs := []) (i := binImm .add .rdx 1) ha pt rfl (by decide)
      (addImmStep _ _ _ pt.frame.live) rfl ⟨rfl,rfl⟩
    rw [tailRows,ite_eq_left h,ite_eq_left h]
    exact ⟨_,pa,rfl,rfl,((w.append wc).append wb).append wa⟩
  · rw [ite_eq_right h] at pt
    rw [tailRows,ite_eq_right h,ite_eq_right h]
    exact ⟨_,pt,rfl,rfl,(w.append wc).append wb⟩

def stemRows (v : Word) := scanRows ++ tailRows v

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 575 ∧ get t .rdx = addr (ref m a) ∧ Framed m a t.mem.read ∧
      Fragment e e.cpu t (stemRows (total m a)) (stemAccess a) := by
  obtain ⟨s,p,mem,val,w⟩ := scan he ha
  obtain ⟨t,pt,mt,vt,wt⟩ := finish ha p val
  refine ⟨t,pt,by rw [ref_eq];exact vt,?_,by simpa only [stemRows,List.append_nil] using w.append wt⟩
  rw [mt,mem];exact fun q _ => ha.2.memory q

end Lantern.Proofs.X86_64.lantern_e1_abi_check
