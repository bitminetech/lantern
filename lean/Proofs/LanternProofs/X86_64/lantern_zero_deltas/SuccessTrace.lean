import LanternProofs.X86_64.lantern_zero_deltas.Observation

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev zeroTrace (e : Env) (m : Memory) (a : Args) (c : Val) :=
  Lantern.Proofs.X86_64.lantern_zero.fullTrace (leafEnv e m a c) (leafMem e m a) (leafArgs e a)

def zeroWrites (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  (List.range (8 * count m a)).map fun k => ⟨true, addr ((leafArgs e a).dst + k), 1⟩

abbrev zeroEvents (e : Env) (m : Memory) (a : Args) :=
  [⟨false, frameSP e, 8⟩] ++ zeroWrites e m a ++ [⟨false, callSP e, 8⟩]

attribute [local irreducible] count Zero.count

set_option maxHeartbeats 1000000 in
theorem canonicalLeaf (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent) :
    ∃ f : Cpu, Run (fetchAt zBytes zInstrAt c) (entered e m a c) (zeroTrace e m a c) f ∧
      closes 0 (zeroTrace e m a c) = true ∧
      LeafGuarantees e m a c f (zeroTrace e m a c) ∧ Returned (leafEnv e m a c) f ∧
      Lantern.Proofs.X86_64.lantern_zero.floatState f =
        Lantern.Proofs.X86_64.lantern_zero.floatState (entered e m a c) ∧
      calls (leafEnv e m a c) (leafObs e m a c (zeroTrace e m a c)) = [] ∧
      (zeroTrace e m a c).length = 8 * count m a + 5 ∧
      accessList (leafObs e m a c (zeroTrace e m a c)) = zeroEvents e m a := by
  have h1 := leavesEntry e m a he hm ha hn hcap
  obtain ⟨hfix, hargs, hbound⟩ := leafAdmissible e m a he hm ha hn hcap
  obtain ⟨f, hr, hc, hg, ⟨hret, hfp⟩, _, _, hcalls, _, hsteps, hraw⟩ :=
    Lantern.Proofs.X86_64.lantern_zero.eval_fn (leafEnv e m a c) (leafMem e m a) (leafArgs e a) h1 hfix hargs hbound
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hr
  · exact hc
  · exact hg
  · exact hret
  · exact hfp
  · exact hcalls
  · change (zeroTrace e m a c).length = Zero.count (leafMem e m a) (leafArgs e a) + 5 at hsteps
    rw [frameWord e m a hm ha hn] at hsteps
    exact hsteps
  · have hd : addr (leafArgs e a).length = frameSP e := by
      change addr (frameSP e).toNat = frameSP e
      simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hs : (leafEnv e m a c).cpu.regs.get .rsp = callSP e := by
      simp only [leafEnv, entered, put, Regs.get_set_same]
    change accessList (leafObs e m a c (zeroTrace e m a c)) = _ at hraw
    rw [hd, frameWord e m a hm ha hn, hs] at hraw
    exact hraw

theorem zeroWritesNoReads (e : Env) (m : Memory) (a : Args) :
    filterData e false (zeroWrites e m a) = [] := by
  have h : ∀ ev ∈ zeroWrites e m a, ev.write = true := by
    intro ev hev
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev
    rfl
  unfold filterData
  have hn : List.filter (fun ev : DataAccess => ev.write == false) (zeroWrites e m a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ev he
    rw [h ev he]
    decide
  rw [hn]
  rfl

theorem zeroEventReads (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c) :
    filterData e false (zeroEvents e m a) = [] := by
  simp only [filterDataAppend, zeroWritesNoReads, List.append_nil,
    filterStack e (frameSP e) false false (stagedStack hm),
    filterStack e (callSP e) false false (enteredStack hm)]

theorem zeroEventWrites (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c) :
    filterData e true (zeroEvents e m a) = filterData e true (zeroWrites e m a) := by
  simp only [filterDataAppend, List.append_nil, List.nil_append,
    filterStack e (frameSP e) true false (stagedStack hm),
    filterStack e (callSP e) true false (enteredStack hm)]

theorem zeroWriteSafe (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (hcap : required m a ≤ a.extent) (p : Val)
    (hp : p ∈ filterData e true (zeroWrites e m a)) : writable m a p := by
  simp only [filterData, List.mem_filter, List.mem_flatMap, zeroWrites, List.mem_map,
    List.mem_range] at hp
  obtain ⟨⟨ev, ⟨⟨i, hi, rfl⟩, _⟩, hp⟩, _⟩ := hp
  change p ∈ (List.range 1).map (fun j => addr ((leafArgs e a).dst + i) + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hz : j = 0 := by have := List.mem_range.mp hj; omega
  subst j
  rw [show addr ((leafArgs e a).dst + i) + addr 0 = addr ((leafArgs e a).dst + i) by
    dsimp only [addr]; bv_omega]
  have hf := he.listFits
  unfold Fits required at *
  have h24 : a.list + 24 < 2 ^ 64 := by omega
  have hd : (leafArgs e a).dst = a.list + 24 := by
    simp only [leafArgs, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24]
  have hfit : Fits (leafArgs e a).dst (8 * count m a) := by rw [hd]; unfold Fits; omega
  apply (stageDstWritable (e := e) he hcap ?_).1
  have h := within_of_add hfit hi
  rwa [← BitVec.ofNat_add] at h

def traceCall (e : Env) (x : Val × Instr) : Option String :=
  match x.2.op with
  | .call (.rel d) => some (e.calleeName (x.1 + addr x.2.len + d))
  | .call _ => some "?"
  | _ => none

theorem callsFromTrace (e : Env) {fetch : Cpu → Option Instr} {s f : Cpu}
    {t : List (Val × Instr)} (hr : Run fetch s t f) :
    calls e (observe s (t.map Prod.snd)) = t.filterMap (traceCall e) := by
  induction hr with
  | nil => rfl
  | @step s i _ _ _ _ _ ih =>
    simp only [List.map_cons, observe, calls, List.filterMap_cons] at ih ⊢
    have heq : callName e s i = traceCall e (s.rip, i) := rfl
    rw [heq, ih]

theorem successfulCalls (e : Env) (m : Memory) (a : Args) {c : Val} {f : Cpu}
    (hm : Match e c)
    (hr : Run (fetchAt zBytes zInstrAt c) (entered e m a c) (zeroTrace e m a c) f)
    (hc : calls (leafEnv e m a c) (leafObs e m a c (zeroTrace e m a c)) = [])
    {ff : Cpu} (hfull : Run e.fetch e.cpu (successPath e c (zeroTrace e m a c)) ff) :
    calls e (observe e.cpu ((successPath e c (zeroTrace e m a c)).map Prod.snd)) = ["lantern_zero"] := by
  have hsame (x : Val × Instr) : traceCall e x = traceCall (leafEnv e m a c) x := rfl
  have hz : (zeroTrace e m a c).filterMap (traceCall e) = [] := by
    rw [← show traceCall (leafEnv e m a c) = traceCall e from funext (fun x => (hsame x).symm)]
    exact (callsFromTrace (leafEnv e m a c) hr).symm.trans hc
  have htarget : e.base + 62 + addr 5 + callDisp e c = c := by
    unfold callDisp addr
    bv_omega
  rw [callsFromTrace e hfull]
  simp only [successPath, List.filterMap_append, hz, countPath, preparationPath,
    epiloguePath, List.filterMap_cons, List.filterMap_nil, traceCall, invokeZero, htarget,
    hm.calleeName, List.append_nil, List.nil_append]

theorem successfulReads (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    :
    filterData e false ((callEvents e a ++ zeroEvents e m a) ++ [⟨false, sp e, 8⟩]) =
      filterData e false ([⟨false, addr a.countPtr, 8⟩] ++
        [⟨false, addr a.list, 8⟩] ++ [⟨false, sp e, 8⟩]) := by
  simp only [filterDataAppend, zeroEventReads e m a hm, List.append_nil]
  have hsplit : callEvents e a =
      [⟨false, addr a.countPtr, 8⟩] ++ [⟨false, addr a.list, 8⟩] ++
      [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩,
       ⟨true, frameSP e, 8⟩, ⟨true, callSP e, 8⟩] := rfl
  rw [hsplit, filterDataAppend, filterDataAppend]
  have hf : filterData e false
      [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩,
       ⟨true, frameSP e, 8⟩, ⟨true, callSP e, 8⟩] = [] := rfl
  rw [hf, List.append_nil]

theorem successfulWrites (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c) :
    filterData e true ((callEvents e a ++ zeroEvents e m a) ++ [⟨false, sp e, 8⟩]) =
      filterData e true [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩] ++
      filterData e true (zeroWrites e m a) := by
  simp only [filterDataAppend, zeroEventWrites e m a hm,
    filterStack e (sp e) true false (fun _ hi => entryStackByte hm hi), List.append_nil]
  have hsplit : callEvents e a =
      [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩] ++
      [⟨true, addr (a.list + 8), 8⟩, ⟨true, addr (a.list + 16), 8⟩] ++
      [⟨true, frameSP e, 8⟩] ++ [⟨true, callSP e, 8⟩] := rfl
  rw [hsplit, filterDataAppend, filterDataAppend, filterDataAppend]
  simp only [filterStack e (frameSP e) true true (stagedStack hm),
    filterStack e (callSP e) true true (enteredStack hm), List.append_nil]
  rfl

end Lantern.Proofs.X86_64.lantern_zero_deltas
