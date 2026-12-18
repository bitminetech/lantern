import LanternProofs.X86_64.ConsolidationUpdate.Enter

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {l : Site}
def disp (a : Args) : Val := if later a then 185 else 185
def before (e : Env) (a : Args) := prep e ++ [entry e 34 (i34 (later a))]
def label (a : Args) := if later a then "lantern_get_consolidation_churn_limit"
  else "lantern_get_consolidation_churn_limit"

structure Call (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = target e a
  df : s.flags.df = false
  sp : s.regs.get .rsp = addr (low e)
  kept : Keep e.cpu s
  original : Original e m s.mem.read
  saved : Saved e s.mem.read
  state : s.regs.get .rdi = addr a.state
  cfg : s.regs.get .rsi = addr a.config
  scratch : s.regs.get .rdx = addr a.scratch
  dest : s.regs.get .rcx = addr (tmp e)
  ret : s.mem.readSize .q (addr (low e)) = e.base+39#64
  run : Run e.fetch e.cpu (before e a) s
  accesses : accessList (obs e.cpu (before e a)) = prepData e ++ [wr (low e) 8]
  calls : Contract.calls e (obs e.cpu (before e a)) = [label a]
  bound : ∀ x ∈ obs e.cpu (before e a), shallow e x.1

theorem invoke (ha : admitted e m a) (hl : Layout e a l) : ∃ t, Call e m a t := by
  obtain ⟨s,h⟩ := prepare ha
  have rip : s.rip + 5#64 = e.base + 39#64 := by rw [h.ready.pc,BitVec.add_assoc];rfl
  have dest : s.rip + 5#64 + disp a = target e a := by
    rw [rip,BitVec.add_assoc]
    unfold disp target;cases later a <;> rfl
  have loc : s.regs.get .rsp - 8#64 = addr (low e) := by
    rw [h.ready.slot]
    change addr (low e+8) - addr 8 = _
    rw [addr,BitVec.ofNat_add,BitVec.add_sub_cancel]
  generalize st : step (i34 (later a)) s = t
  have facts := Lantern.Proofs.X86_64.BalanceChurn.step_call_rel s (disp a) h.ready.live (dest.symm ▸ hl.canon)
  dsimp only at facts
  change step (Lantern.Proofs.X86_64.BalanceChurn.i21 (disp a)) s = t at st
  rw [st] at facts
  obtain ⟨live,mem,ip,df,sp',regs⟩ := facts
  rw [loc,rip] at mem
  have fit : Fits (low e) 8 := lowFit ha (i:=0) (by decide)
  have same (q : Val) (hq : ¬Within (low e) 8 q) : t.mem.read q = s.mem.read q := by
    rw [mem];exact writeSize_q_unchanged _ _ _ fit q hq
  have flat := h.seg
  have hf : e.fetch s = some (i34 (later a)) :=
    getOp ha (h.ready.loaded ha) h.ready.pc rfl ⟨by decide,by change 34+5 ≤ 210;decide⟩
  have run : Run e.fetch s [entry e 34 (i34 (later a))] t := by
    unfold entry
    rw [← h.ready.pc,← st]
    exact .step h.ready.live hf (.nil _)
  refine ⟨t,live,ip.trans dest,df.trans h.ready.df,sp'.trans loc,
    h.ready.kept.update .rsp (by simp [sysvCalleeSaved]) regs,
    fun q ns => (same q (fun z => ns (localByte ha (i:=0) (by decide) z))).trans (h.original q ns),
    h.saved.keep ha (fun q hq => same q (by unfold Within at *;omega)),
    (regs _ (by decide)).trans h.state,(regs _ (by decide)).trans h.cfg,
    (regs _ (by decide)).trans h.scratch,(regs _ (by decide)).trans h.tmp,?_,
    flat.run.append run,?_,?_,?_⟩
  · rw [mem]
    apply Lantern.Proofs.X86_64.BalanceChurn.readSize_q_writeN_self
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    exact fit
  · rw [before,flat.observed,accessList,List.flatMap_append,← flat.accesses]
    change _ ++ [DataAccess.mk true (s.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · rw [before,flat.observed,calls_append,flat.silent,List.nil_append]
    change [e.calleeName (s.rip + 5#64 + disp a)] = _
    rw [dest,hl.name];rfl
  · rw [before,flat.observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|call
    · exact flat.sp x pre
    · obtain rfl := List.mem_singleton.mp call
      exact h.ready.shallow ha

theorem Call.inputs (ha : admitted e m a) (he : Entry .consolidation m a) (h : Call e m a s) :
    SameConsolidation m s.mem.read a :=
  sameConsolidation he (fun p hp => (h.original p (fun hs => (ha.2.1.stackApart p (inStack ha hs)).2.1 hp)).symm)

theorem tmpIn (ha : admitted e m a) {q : Val} (h : Within (tmp e) 8 q) : stack e q :=
  inStack ha (localByte ha (i:=40) (by decide) h)
theorem tmpSlot (ha : admitted e m a) (he : Entry .consolidation m a)
    (sep : ∀ p, argumentByte a p → ¬stack e p) :
    ActivationCall.Slot a.toLimit (tmp e) := by
  have ft : Fits (tmp e) 8 := lowFit ha (i:=40) (by decide)
  have ts : ∀ p, Within (tmp e) 8 p → stack e p :=
    fun _ h => tmpIn ha h
  have len := slotInside he
  have scr := scratchHeader he
  have align : tmp e % 8 = 0 := by have := ha.2.1.aligned;have := room ha;unfold tmp low;omega
  refine ⟨⟨align,ft,?_,?_⟩,?_⟩
  · exact Lantern.Proofs.X86_64.ActivationChurn.apart_of_not_both_within ft (stateFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inl u))) (ts p h))
  · exact Lantern.Proofs.X86_64.ActivationChurn.apart_of_not_both_within ft (scratchFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inr (.inl u)))) (ts p h))
  · exact Lantern.Proofs.X86_64.ActivationChurn.apart_of_not_both_within ft (cfgFit he) (by decide) (by decide)
      (fun p h u => sep p (.inl (.inr u)) (ts p h))


end Lantern.Proofs.X86_64.ConsolidationUpdate
