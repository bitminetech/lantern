import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Return

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

open Lantern.X86_64
open Lantern.Reference.SortU64 (scheduleOk)

theorem startSort (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Ready e a t 248) (_pre : Copied m a t.mem.read 18)
    (ptr : t.regs.get .rdi = addr (a.out+168)) (num : t.regs.get .rsi = addr (a.out+16))
    (pc : b.rip = childBase e) (live : b.ms = none) (df : b.flags.df = false)
    (same : b.mem = t.mem) (regs : b.regs = t.regs) :
    Lantern.X86_64.SortU64.admitted (child e b) t.mem.read (sortArgs a) ∧
    b.regs.get .rsp = e.cpu.regs.get .rsp ∧
    b.mem.readSize .q (b.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have top : b.regs.get .rsp = e.cpu.regs.get .rsp := by rw [regs];exact h.slot
  have stackEq : ∀ q, stack (child e b) q = stack e q := by
    intro q
    simp only [stack,stackLow,child,top,ha.2.2]
  have ret : b.mem.readSize .q (b.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [top,same]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact h.frame _ (ha.2.1.stackApart _ (returnByte ha j hj)).2.2
  have code : bytesLoaded Lantern.X86_64.SortU64.imageBytes (childBase e) b.mem := by
    rw [same]
    apply Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree ha.1.sorted
    intro j
    apply h.frame
    refine (ha.1.separate _ ?_).1
    exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (n:=115) (by decide) j.isLt
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,code,live,?_,?_,by change 2 ≤ 6;decide,?_,?_,df,?_,?_,?_,?_,?_,
    ha.1.codePerm,?_,fun q r => ha.2.1.readPerm q (childRead en hit q r),
    fun q w => ha.2.1.writePerm q (childWrite en hit q w)⟩,top,ret⟩
  · trivial
  · change b.rip = childBase e + 0#64
    rw [BitVec.add_zero,pc]
  · intro q;rw [show (child e b).cpu = b from rfl,same]
  · have := bounds he
    have : 168 < a.capacity := Nat.lt_of_lt_of_le (by unfold need;cases a.preset <;> decide) en
    intro x hx
    simp only [Reference.SortU64.argsList,sortArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> omega
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact (congrArg (fun r : Regs => r.get .rdi) regs).trans ptr
    | 1 => exact (congrArg (fun r : Regs => r.get .rsi) regs).trans num
    | i+2 => omega
  · change (b.regs.get .rsp).toNat % 16 = 8
    rw [top];exact ha.2.1.aligned
  · simpa only [child,top,ha.2.2] using ha.2.1.stackFits
  · change canonical (b.mem.readSize .q (b.regs.get .rsp)) = true
    rw [ret];exact ha.2.1.returnCanonical
  · intro q sq
    rw [stackEq] at sq
    have apart := ha.2.1.stackApart q sq
    exact ⟨fun c => (ha.1.separate q c).2 sq,fun r => apart.2.1 (childRead en hit q r),
      fun w => apart.2.2 (childWrite en hit q w)⟩
  · exact fun q w c => (ha.1.separate q c).1 (childWrite en hit q w)
  · intro q sq
    rw [stackEq] at sq
    exact ha.2.1.stackPerm q sq

noncomputable def sortTrace (e : Env) (a : Args) := Lantern.X86_64.SortU64.trace (child e e.cpu) (sortArgs a)
noncomputable def sortAccess (e : Env) (a : Args) := Lantern.X86_64.SortU64.accesses (child e e.cpu) (sortArgs a)

theorem safeChild (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) :
    All e a (sortAccess e a) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨⟨i,t⟩,hr,hx⟩ := List.mem_flatMap.mp hx
    have ok := (scheduleOk (sortArgs a) .amd).2 _ hr
    cases t <;> simp only [Lantern.X86_64.SortU64.dataRow,List.mem_singleton,List.not_mem_nil] at hx
    · subst x
      exact readPerm (fixedSpan he en hit (off:=16) (by decide)).fit (fun q r => childRead en hit q (.inr r))
    · subst x
      have hi : _ < (signers a).length := ok
      apply readPerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childRead en hit q
      left
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
    · subst x
      have hi : _ < (signers a).length := ok
      apply writePerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childWrite en hit q
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
  · obtain rfl := List.mem_singleton.mp hx
    intro q hq ns
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact (ns (returnByte ha i (List.mem_range.mp hi))).elim

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
