import LanternProofs.X86_64.ForkDataRoot.Guard

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1

theorem Segment.height (h : Segment e s t l xs) : stackUse e (obs s l) ≤ 528 := by
  apply stackUse_le_of_all
  intro x hx
  rw [h.sp x hx]
  bv_omega

def shortLog (e : Env) := testLog e ++ [entry e 85 i85,entry e 90 i90]

theorem shortRun (he : Entry m a) (ha : admitted e m a) (no : ¬ required ≤ a.capacity) :
    ∃ f, Run e.fetch e.cpu (shortLog e) f ∧ closes 0 (shortLog e) = true ∧
      machine.returned e f ∧ f.regs.get .rax = 1 ∧ f.mem.read = m ∧
      accessList (obs e.cpu (shortLog e)) = testAcc a ++ [⟨false,e.cpu.regs.get .rsp,8⟩] ∧
      calls e (obs e.cpu (shortLog e)) = [] ∧ stackUse e (obs e.cpu (shortLog e)) ≤ 528 := by
  obtain ⟨s,h,pre,_,mem⟩ := test he ha
  rw [ite_eq_right no] at h
  generalize ht : step i85 s = t
  obtain ⟨pc,live,fp,df,mv,val,regs⟩ := exec85 h.live ht.symm
  have g : Ready e a t 90 := h.move pc live fp df mv .rax (by decide) regs
  have path := pre.join (single ha h i85 rfl (by decide) ⟨rfl,rfl⟩ ht.symm (xs := []) rfl)
  have can : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by
    rw [mv,mem,g.sp];exact ha.2.1.returnCanonical
  let f := step i90 t
  have last : Run e.fetch t [entry e 90 i90] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha.1 (g.loaded ha).1 g.pc rfl (by decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 t g.live can
  have plat : platform f = platform t := by
    have hlive : t.stopped = false := by simp [Cpu.stopped,g.live]
    simp [f,i90,X86.step,Op.lockIllegal,Cpu.readMem,hlive,can]
    rfl
  have ret : Returned e f := by
    refine ⟨pcf.trans ?_,spf.trans (congrArg (· + 8) g.sp),?_,dff.trans g.df⟩
    · rw [mv,mem,g.sp]
    · intro r hr
      simp [sysvCalleeSaved] at hr
      refine (gf r ?_).trans (g.regs r ?_ ?_ ?_ ?_)
      all_goals rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have splitObs : obs e.cpu (shortLog e) = obs e.cpu (testLog e ++ [entry e 85 i85]) ++ [(t,i90)] :=
    path.observed [entry e 90 i90]
  have mfinal : f.mem.read = m := by
    have eq : f.mem = t.mem := mf
    rw [eq,mv,mem];exact funext ha.2.1.memory
  refine ⟨f,path.run.append last,path.close (r := [entry e 90 i90]) rfl,⟨ret,plat.trans g.fp⟩,
    (gf .rax (by decide)).trans val,mfinal,?_,?_,?_⟩
  · rw [splitObs]
    have eq := path.accesses
    rw [List.append_nil] at eq
    unfold accessList at *
    rw [List.flatMap_append,eq,← g.sp]
    rfl
  · rw [splitObs,calls_append,path.silent]
    rfl
  · rw [splitObs]
    apply stackUse_le_of_all
    intro x hx
    have sp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rcases List.mem_append.mp hx with hx | hx
      · exact path.sp _ hx
      · obtain rfl := List.mem_singleton.mp hx
        exact g.sp
    rw [sp]
    bv_omega

end Lantern.X86_64.ForkDataRoot
