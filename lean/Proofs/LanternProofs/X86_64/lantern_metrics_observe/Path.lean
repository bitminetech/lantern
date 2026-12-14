import LanternProofs.X86_64.lantern_metrics_observe.Steps

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev readAccess (address : Val) (bytes : Nat := 8) : DataAccess := ⟨false, address, bytes⟩
abbrev writeAccess (address : Val) (bytes : Nat := 8) : DataAccess := ⟨true, address, bytes⟩

structure Walk (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (raw : List DataAccess) : Prop where
  ran : Run e.fetch s tr t
  access : accessList (Contract.observe s (tr.map Prod.snd)) = raw
  stack : ∀ e' ∈ Contract.observe s (tr.map Prod.snd), e'.1.regs.get .rsp = e.cpu.regs.get .rsp

theorem Walk.nil (e : Env) (s : Cpu) : Walk e s s [] [] :=
  ⟨.nil _, rfl, by simp [Contract.observe]⟩

theorem Walk.append {e : Env} {s t u : Cpu} {l r : List (Val × Instr)}
    {ls rs : List DataAccess} (hl : Walk e s t l ls) (hr : Walk e t u r rs) :
    Walk e s u (l ++ r) (ls ++ rs) := by
  have ho : Contract.observe s ((l ++ r).map Prod.snd) =
      Contract.observe s (l.map Prod.snd) ++ Contract.observe t (r.map Prod.snd) := by
    rw [List.map_append, observe_append, run_foldl_eq hl.ran]
  refine ⟨hl.ran.append hr.ran, ?_, ?_⟩
  · rw [ho]
    have hleft := hl.access
    have hright := hr.access
    unfold accessList at *
    rw [List.flatMap_append, hleft, hright]
  · intro ev h
    rw [ho, List.mem_append] at h
    exact h.elim (hl.stack ev) (hr.stack ev)

theorem Walk.one {e : Env} {a : Args} {s t : Cpu} {off : Nat} {i : Instr} {acs : List DataAccess}
    (hm : Match e a) (hload : bytesLoaded (linkedCode e.base a) e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hin : instructions e.base a off = some i)
    (hsize : off + i.len ≤ fetchBytes) (hl : Live s)
    (hs : step i s = t) (ha : accessOf i s = acs) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Walk e s t [(e.base + addr off, i)] acs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpc, ← hs]
    exact .step hl (fetch hm hload hpc hin hsize) (.nil _)
  · simp [Contract.observe, accessList, ha]
  · simp [Contract.observe, hsp]

theorem Walk.add {e : Env} {a : Args} {s t : Cpu} {tr : List (Val × Instr)}
    {raw acs : List DataAccess} {off : Nat} {i : Instr}
    (hm : Match e a) (prior : Walk e e.cpu s tr raw)
    (hload : bytesLoaded (linkedCode e.base a) e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hin : instructions e.base a off = some i)
    (hsize : off + i.len ≤ fetchBytes) (hl : Live s)
    (hs : step i s = t) (ha : accessOf i s = acs) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Walk e e.cpu t (tr ++ [(e.base + addr off, i)]) (raw ++ acs) :=
  prior.append (Walk.one hm hload hpc hin hsize hl hs ha hsp)

def instrPair (base : Val) (off : Nat) (i : Instr) : Val × Instr := (base + addr off, i)

def preTrace (base : Val) (a : Args) : List (Val × Instr) :=
  [(0, loadId), (3, loadValue), (6, incCount), (9, addSum), (13, scaleId),
   (17, descriptorAddr (displacement base 24 a.descriptors)), (24, selectDescriptor),
   (27, loadCount), (29, loadFirst), (32, scaleFirst),
   (36, limitsAddr (displacement base 43 a.limits)), (43, selectLimits), (46, zeroIndex)].map
    fun (off, i) => instrPair base off i

def scanTrace (base : Val) : List (Val × Instr) :=
  [(48, cmpCount), (51, enough), (53, cmpEdge), (56, withinEdge),
   (58, nextEdge), (62, incIndex), (65, loopBack)].map fun (off, i) => instrPair base off i

def stopTrace (base : Val) (last : Bool) : List (Val × Instr) :=
  [(48, cmpCount), (51, enough)].map (fun (off, i) => instrPair base off i) ++
    if last then [] else [(53, cmpEdge), (56, withinEdge)].map (fun (off, i) => instrPair base off i)

def finishTrace (base : Val) : List (Val × Instr) :=
  [(67, incBucket), (72, zeroIndex), (74, returnInst)].map fun (off, i) => instrPair base off i

def scans (base : Val) (n : Nat) : List (Val × Instr) :=
  (List.replicate n (scanTrace base)).flatten

def path (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  let k := chosen m a
  preTrace e.base a ++ scans e.base k ++ stopTrace e.base (decide (k = a.boundSet.count)) ++ finishTrace e.base

def preFootprint (a : Args) : List DataAccess :=
  [readAccess (addr a.selector), readAccess (addr a.value),
    readAccess (addr a.histogram), writeAccess (addr a.histogram),
    readAccess (addr (a.histogram + 8)), writeAccess (addr (a.histogram + 8)),
    readAccess (addr (descriptor a)) 4, readAccess (addr (descriptor a + 8)) 4]

def scanFootprint (m : Memory) (a : Args) : List DataAccess :=
  let k := chosen m a
  (List.range (k + if k = a.boundSet.count then 0 else 1)).map
    fun i => readAccess (addr (limit a i))

def finishFootprint (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  let p := addr (bucketAddress a (chosen m a))
  [readAccess p, writeAccess p, readAccess (e.cpu.regs.get .rsp)]

def footprint (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  preFootprint a ++ scanFootprint m a ++ finishFootprint e m a

theorem returnSlot {e : Env} (hb : e.bound = 8) {i : Nat} (hi : i < 8) :
    stack e (e.cpu.regs.get .rsp + addr i) := by
  unfold stack stackLow
  rw [hb, show e.cpu.regs.get .rsp + addr i - (e.cpu.regs.get .rsp + 8 - addr 8) = addr i by bv_omega,
    addr_exact (by omega)]
  exact hi

theorem addPC {e : Env} {s : Cpu} {off len : Nat} (h : s.rip = e.base + addr off) :
    s.rip + addr len = e.base + addr (off + len) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem keptCode {e : Env} {a : Args} {m : Memory} (h : admitted e m a)
    {mem : Mem} {p : Nat} {v : UInt64} (hp : Fits p 8)
    (hreg : ∀ q, Within p 8 q → writable m a q)
    (hc : bytesLoaded (linkedCode e.base a) e.base mem) :
    bytesLoaded (linkedCode e.base a) e.base (mem.writeSize .q (addr p) v.toBitVec) := by
  apply loaded_of_same h.1 hc
  intro q hcode
  exact writeSize_q_unchanged _ _ _ hp _ (fun hin => h.2.dataApart _ (hreg q hin) hcode)

theorem branch {e : Env} {a : Args} {s : Cpu} {off d : Nat} (_hm : Match e a)
    (hc : bytesLoaded (linkedCode e.base a) e.base s.mem)
    (hl : Live s) (hpc : s.rip = e.base + addr off) (cond : Cc)
    (htarg : off + 2 + d < fetchBytes) (take : Bool) (ht : cond.eval s.flags = take) :
    step ⟨.jcc cond (addr d), 2⟩ s =
      {s with rip := e.base + addr (if take then off + 2 + d else off + 2)} := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr (off + 2 + d) := by
    rw [addPC hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcanonical := bytesLoaded_canonical_at hc (off + 2 + d) (by simpa using htarg)
  rw [step_jcc cond (addr d) hl (fun _ => by rwa [hdest]), ht]
  cases take
  · simpa using addPC (len := 2) hpc
  · simpa using hdest

end Lantern.Proofs.X86_64.lantern_metrics_observe
