import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Route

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
def retAcc (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def retLog (e : Env) (i : Nat) : Log := [entry e i i258]

theorem returnByte (ha : admitted e m a) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  rw [stack,stackLow,ha.2.2]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64)]
  exact hj

theorem finish (ha : admitted e m a) (g : Ready e a t i) (last : i = 258 ∨ i = 264) :
    ∃ f, Run e.fetch t (retLog e i) f ∧ closes 0 (retLog e i) = true ∧ Returned e f ∧
      f.mem = t.mem ∧ f.regs.get .rax = t.regs.get .rax ∧
      accessList (obs t (retLog e i)) = retAcc e ∧ calls e (obs t (retLog e i)) = [] ∧
      ∀ x ∈ obs t (retLog e i), shallow e x.1 := by
  have top : t.regs.get .rsp = e.cpu.regs.get .rsp := g.slot
  have same : t.mem.readSize .q (t.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [top]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    have small : j < 8 := hj
    exact g.frame _ (ha.2.1.stackApart _ (returnByte ha j small)).2.2
  have can : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by rw [same];exact ha.2.1.returnCanonical
  let f := step i258 t
  have last : Run e.fetch t [entry e i i258] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha (g.loaded ha) g.pc (by rcases last with rfl|rfl <;> rfl) (by rcases last with rfl|rfl <;> decide)) (.nil _)
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.BalanceChurn.step_ret_q t g.live can

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (g.kept r hr)
  refine ⟨f,last,rfl,ret,mf,gf .rax (by decide),?_,rfl,?_⟩
  · rw [retAcc,← top];rfl
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact g.shallow ha


theorem sortFetchAt (ha : admitted e m a) {op : Instr} (h : sortFetch e.base s = some op) :
    e.fetch s = some op := by
  have sz : (s.rip-(e.base-12160)).toNat ≤ 115 := by
    unfold sortFetch fetchAt at h
    dsimp only at h
    split at h
    · split at h
      · have z : Lantern.X86_64.SortU64.imageBytes.size = 115 := by decide
        rename_i ok
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans ok.1 (Nat.le_of_eq z))
      contradiction
    contradiction
  have no : ¬(s.rip-e.base).toNat < 265 := by bv_omega
  rw [ha.1.code,linkedFetch,ite_eq_right no]
  exact h

theorem embed (ha : admitted e m a) {l : Log} (w : Run (sortFetch e.base) s l t) :
    Run e.fetch s l t := by
  induction w with
  | nil => exact .nil _
  | step live op _ ih => exact .step live (sortFetchAt ha op) ih

theorem transfer (ha : admitted e m a) (h : Ready e a t 248) :
    ∃ b, Segment e t b [entry e 248 i248] [] ∧ b.rip = childBase e ∧
      b.ms = none ∧ b.flags.df = false ∧ b.mem = t.mem ∧ b.regs = t.regs := by
  refine ⟨step i248 t,single ha h _ rfl (by decide) (by decide) rfl rfl,?_⟩
  have live : t.stopped = false := by simp [Cpu.stopped,h.live]
  have can : canonical (childBase e) = true := by
    have v := bytesLoaded_canonical_at ha.1.sorted 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at v
    exact v
  have pc : e.base + addr 248 + 5#64 + 18446744073709539203#64 = childBase e := by
    unfold childBase addr
    bv_omega
  simp [X86.step,i248,live,Op.lockIllegal,h.live,h.df,h.pc,origin,pc,Cpu.setRipChecked,can]

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
