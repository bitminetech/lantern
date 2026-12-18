import LanternProofs.X86_64.MerkleBranch.Local

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2


theorem observed {l : Log} (h : Run e.fetch s l t) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h]

theorem accessApp (l r : Events) : accessList (l++r) = accessList l ++ accessList r := List.flatMap_append

def passLog (e : Env) (idx : Nat) (l tail : Log) :=
  prepareLog e idx ++ (front e ++ (l ++ (advanceLog e ++ tail)))

def passAcc (e : Env) (p idx cur : Nat) (access tail : List DataAccess) :=
  prepareAcc e p idx cur ++ (frontAcc e ++ (access ++ tail))

inductive History (e : Env) (a : Args) :
    Nat → Nat → Nat → Nat → Log → List DataAccess → List String → Prop
  | stop {p idx cur : Nat} : History e a p idx 0 cur (outputLog e ++ back e)
      (outputAcc a cur ++ retAcc e) []
  | more {s t b : Cpu} {l : Log} {p idx n cur : Nat} {tail : Log} {ds : List DataAccess} {cs : List String}
      (hash : HashRun e a s t b l) (rest : History e a (p+32) (idx/2) n (low e+136) tail ds cs) :
      History e a p idx (n+1) cur (passLog e idx l tail) (passAcc e p idx cur (accessList (obs t l)) ds)
        ("lantern_sr_hash" :: (calls e (obs t l) ++ cs))

theorem History.length {idx cur : Nat} {l : Log} {ds : List DataAccess} {cs : List String}
    (h : History e a p idx n cur l ds cs) :
    l.length ≤ 50 + (100 + Crypto.X86_64.callSteps 64)*n := by
  induction h with
  | stop => exact Nat.le_trans (Nat.le_refl 32) (by omega)
  | @more s t b log p idx n cur tail ds cs hash rest ih =>
    have hl : log.length ≤ 21 + Crypto.X86_64.callSteps 64 := hash.result.steps
    have hc : (prepareLog e idx).length ≤ 26 := by
      rw [prepareLog,List.length_append,show (copies e).length = 17 by rfl]
      unfold choose;split <;> simp
    have x : (front e).length = 5 := rfl
    have y : (advanceLog e).length = 5 := rfl
    simp only [passLog,List.length_append,Nat.mul_succ]
    omega

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}

theorem runLoop (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx n cur v) :
    ∃ f l, Run e.fetch s l f ∧ closes 0 l = true ∧
      History e a p idx n cur l (accessList (obs s l)) (calls e (obs s l)) ∧ Good e a (obs s l) ∧
      machine.returned e f ∧ Frame e a f ∧ f.regs.get .rax = 0 ∧
      HoldsU64 f.mem.read a.out (ascend m p idx v n == rootAt m a.root).toNat := by
  induction n generalizing p idx cur v s with
  | zero =>
    have loc : Source e a cur := h.loc.elim (fun eq => eq.symm ▸
      (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
    obtain ⟨t,ht,path,saved,z,out⟩ := output he ha h
    obtain ⟨f,w,c,ret,frame,mem,rax,acc,names,peak⟩ := finish ha ht saved
    refine ⟨f,_,path.run.append w,path.close c,?_,?_,ret,frame,rax.trans z,?_⟩
    · rw [path.observed,accessApp,path.accesses,acc,calls_append,path.silent,names]
      exact .stop
    · rw [path.observed]
      apply (path.good (postSafe ha he loc)).join
      apply localGood peak acc (retSafe ha)
      rw [names];simp
    · rw [mem];exact out
  | succ n ih =>
    obtain ⟨u,prep,path⟩ := prepare he ha h
    obtain ⟨t,b,l,hash,resume⟩ := hashStep ha prep
    obtain ⟨d,next,after⟩ := advance ha resume h.idxFit h.range
    obtain ⟨f,tail,w,c,history,good,ret,frame,z,out⟩ := ih next
    have child := liftRun ha.1 hash.path
    have call := hash.call
    have obsEq : obs s (passLog e idx l tail) =
        obs s (prepareLog e idx) ++ (obs u (front e) ++ (obs t l ++ (obs b (advanceLog e) ++ obs d tail))) := by
      rw [passLog,path.observed,observed call.run,observed child,after.observed]
    refine ⟨f,passLog e idx l tail,path.run.append (call.run.append (child.append (after.run.append w))),
      ?_,?_,?_,ret,frame,z,out⟩
    · apply path.close
      exact closes_call_append (pc := origin e + addr 167) (ins := i167) (tr1 := l)
        (tr2 := advanceLog e ++ tail) rfl rfl hash.close (after.close c)
    · rw [obsEq]
      simp only [accessApp,calls_append,path.accesses,path.silent,call.access,call.names,
        after.accesses,after.silent,List.nil_append,List.singleton_append]
      exact .more hash history
    · rw [obsEq]
      obtain ⟨left,right,_⟩ := h.sources he
      exact (path.good (copiesSafe ha left right)).join
        (call.good ha |>.join ((hash.good ha).join ((after.good (by simp)).join good)))

end Lantern.X86_64.MerkleBranch
