import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Child

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

noncomputable section

def sortTrace (e : Env) (a : Args) :=
  SortU64.footprint (child e a e.sail e.cpu) (sortArgs a)

def suffix (e : Env) (a : Args) : EndAt → List Event
  | .sort => quiet e 232 :: sortTrace e a
  | last => [quiet e (returnAt last)]

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ suffix e a last

theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule a last path) :
    (trace e a last path).length ≤ 16*1600+1+Reference.SortU64.budget (sortArgs a) := by
  have h := sched.bounds.2
  have w := eventBound e a path
  have childLen : (sortTrace e a).length ≤ Reference.SortU64.budget (sortArgs a) := by
    rw [sortTrace,SortU64.footprint,List.length_map]
    exact (Reference.SortU64.scheduleOk (sortArgs a) .rv).1
  rw [trace,List.length_append]
  cases last <;> simp only [suffix,List.length_cons,List.length_nil] <;> omega

theorem sameRow (e d : Env) (a : Args) (u v : SailMachine) (s t : CPU) (base : e.base = d.base)
    (sp : s.reg 2 = t.reg 2) (r : Reference.SortU64.Row) :
    SortU64.observe (child e a u s) (sortArgs a) r =
      SortU64.observe (child d a v t) (sortArgs a) r := by
  obtain ⟨i,touch⟩ := r
  cases touch <;> simp only [SortU64.observe,SortU64.quiet,
    SortU64.rd,SortU64.wr,SortU64.pcAt,child,childBase,base,target] <;> exact (Event.mk.injEq ..).mpr ⟨rfl,sp,rfl,rfl⟩

theorem runSort (ha : admitted e m a) (he : Entry m a) (h : Ready e a.preset 232 u s)
    (keep : Held e s) (ready : Exit m a s .sort) :
    ∃ f : Final, Walk u s f.sail f.cpu (suffix e a .sort) ∧
      (Returned e f ∧ SystemRegistersAgree u f.sail) ∧
      Result m a (f.cpu.reg 10).toNat f.cpu.mem ∧ Unchanged m a f.cpu.mem := by
  obtain ⟨en,hit,pre,ptr,num⟩ := ready
  obtain ⟨v,bd,ag,sys,go⟩ := transfer (a:=a) h
  have adm := startSort ha he en hit h keep pre ptr num bd ag
  obtain ⟨rp⟩ := SortU64.replay (child e a v s) s.mem (sortArgs a) adm (fullEntry he en pre)
  have link : s.reg 1 = e.cpu.reg 1 := keep 1 (by simp) (by decide)
  have done : Returned e rp.final := by
    refine ⟨rp.returnAbi.1.1.trans link,?_⟩
    intro j hj
    apply (rp.returnAbi.1.2 j hj).trans
    by_cases two : j = 2
    · subst j;exact h.sp
    exact keep j (List.mem_cons_of_mem 1 hj) two
  obtain ⟨frame,result⟩ := Lantern.Proofs.GetIndexedPayloadAttestation.finish he en hit pre
    (n:=(rp.final.cpu.reg 10).toNat) (c:=rp.final.cpu.mem) rp.written rp.frame
  have eq : sortTrace e a = SortU64.footprint (child e a v s) (sortArgs a) := by
    apply List.map_congr_left
    exact fun r _ => sameRow e e a e.sail v e.cpu s rfl h.sp.symm r
  rw [suffix,eq]
  exact ⟨rp.final,go _ _ _ rp.walk,⟨done,sys.trans rp.returnAbi.2⟩,result,frame⟩

theorem safeRow (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (r : Reference.SortU64.Row) (ok : Reference.SortU64.Allowed (sortArgs a) r.2) :
    Safe e a [SortU64.observe (child e a e.sail e.cpu) (sortArgs a) r] := by
  obtain ⟨i,touch⟩ := r
  apply localSafe ha
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    cases touch <;> rfl
  · intro d hd
    cases touch <;> simp only [SortU64.observe,SortU64.quiet,
      SortU64.rd,SortU64.wr,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_singleton,List.not_mem_nil] at hd
    · subst d
      exact readPerm (fixedSpan he en hit (off:=16) (by decide)).fit (fun q r => childRead en hit q (.inr r))
    · subst d
      have hi : _ < (signers a).length := ok
      apply readPerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childRead en hit q
      left
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
    · subst d
      have hi : _ < (signers a).length := ok
      apply writePerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childWrite en hit q
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
  · cases touch <;> simp [calls,SortU64.observe,SortU64.quiet,
      SortU64.rd,SortU64.wr]

theorem safe (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path) : Safe e a (trace e a last path) := by
  refine (safeRoute ha he sched.bounds.1).join ?_
  cases sched with
  | sort en hit =>
    have first : Safe e a [quiet e 232] := by apply localSafe ha <;> simp [quiet,row,atSP,calls]
    refine first.join (r:=(sortTrace e a)) ?_
    have ok := (Reference.SortU64.scheduleOk (sortArgs a) .rv).2
    unfold sortTrace SortU64.footprint
    generalize Reference.SortU64.schedule (sortArgs a) .rv = rows at ok ⊢
    induction rows with
    | nil => apply localSafe ha <;> simp [calls]
    | cons x xs ih => exact (safeRow ha he en hit x (ok x (.head _))).join (ih (fun y hy => ok y (.tail _ hy)))
  | _ => apply localSafe ha <;> simp [suffix,quiet,row,atSP,calls]

end

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
