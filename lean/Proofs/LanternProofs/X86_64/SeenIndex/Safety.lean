import LanternProofs.X86_64.SeenIndex.Execution

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))



variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

variable {geom : Layout}
private theorem headerAllowed (e : Env) (he : Entry m a) (j : Nat) (le : j+8 ≤ 112) :
    Allowed e a ⟨false,addr (a.seen+j),8⟩ := by
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have hf := he.geom.extentFits
  unfold Fits at hf
  exact .inr fun _ hi => he.valid.headByte le (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)



private theorem cellOK (e : Env) (hv : Valid geom a) (hi : i < geom.slots) (wr : Bool) :
    Allowed e a ⟨wr,addr (geom.cell i),4⟩ := by
  right
  intro j hj
  have g := hv.cellByte hi (inRange (hv.cellFit hi) (show j < 4 from hj))
  rw [addr,BitVec.ofNat_add] at g
  split <;> exact g

private theorem clearOK (e : Env) (hv : Valid geom a) (hi : i ≤ geom.slots) :
    ∀ x ∈ clearData geom i, Allowed e a x := by
  induction i with
  | zero => simp [clearData]
  | succ i ih =>
    intro x h
    rw [clearData,List.mem_append] at h
    rcases h with h|h
    · rw [List.mem_singleton.mp h];exact cellOK e hv hi true
    · exact ih (by omega) x h

private theorem scanOK (e : Env) (hv : Valid geom a) (h : Lantern.Reference.Address) (n : Nat) :
    ∀ x ∈ scanData geom h n, Allowed e a x := by
  induction n generalizing h with
  | zero =>
    intro x hx
    rw [scanData] at hx
    rw [List.mem_singleton.mp hx];exact cellOK e hv (hv.slotLt h) false
  | succ n ih =>
    intro x hx
    rw [scanData,List.mem_append] at hx
    rcases hx with hx|hx
    · rw [List.mem_singleton.mp hx];exact cellOK e hv (hv.slotLt h) false
    · exact ih _ x hx

private theorem fillOK (e : Env) (hv : Valid geom a) (p : Fill geom i T xs U) :
    ∀ x ∈ fillData geom i xs, Allowed e a x := by
  induction p with
  | done => simp [fillData]
  | @step idx tbl n h tail fin hi _ _ _ ih =>
    have read (j) (hj : j+8 ≤ 32) : Allowed e a ⟨false,addr (geom.row idx+j),8⟩ :=
      .inr fun _ hk => hv.rowByte hi hj (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi hj) hk)
    intro x hx
    simp only [fillData,digestData,putData,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl|rfl|rfl|rfl)|hs)|rfl)|ht
    · exact read 0 (by decide)
    · exact read 24 (by decide)
    · exact read 16 (by decide)
    · exact read 8 (by decide)
    · exact scanOK e hv _ _ x hs
    · exact cellOK e hv (hv.slotLt h) true
    · exact ih x ht

private theorem allowed (e : Env) (he : Entry m a) (p : Fill (layout m a) 0 empty xs U) :
    ∀ x ∈ footprintData e a (layout m a) xs, Allowed e a x := by
  intro x hx
  simp only [footprintData,introData,keysData,returnData,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with ((((rfl|rfl)|hc)|(rfl|rfl))|hf)|rfl
  · exact headerAllowed e he 88 (by decide)
  · exact headerAllowed e he 80 (by decide)
  · exact clearOK e he.valid (Nat.le_refl _) x hc
  · exact headerAllowed e he 16 (by decide)
  · exact headerAllowed e he 8 (by decide)
  · exact fillOK e he.valid p x hf
  · exact .inl rfl

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a)
    (p : Fill (layout m a) 0 empty xs U) (hacc : accessList obs = footprintData e a (layout m a) xs)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have j8 := List.mem_range.mp hj
  rcases allowed e he p x hraw with rfl|ok
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact ok j j8

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn







private theorem clearSize (e : Env) (n : Nat) : (clearLog e n).length ≤ 2+8*n := by
  induction n with
  | zero => change 2 ≤ 2;decide
  | succ n ih =>
    simp only [clearLog,wipeLog,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem scanSize (e : Env) (geom : Layout) (h : Lantern.Reference.Address) (n : Nat) :
    (scanLog e geom h n).length ≤ 8*(n+1) := by
  induction n generalizing h with
  | zero => change 3 ≤ 8;decide
  | succ n ih =>
    have := ih (geom.next h)
    simp only [scanLog,probeLog,advanceLog,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem fillSize (e : Env) (p : Fill geom i T xs U) :
    (fillLog e geom i xs).length ≤ 2+(32+8*geom.slots)*(geom.count - i) := by
  induction p with
  | done => simp [fillLog,testLog]
  | @step idx tbl n h tail fin hi _ lt _ ih =>
    have := scanSize e geom (geom.digest idx) n
    rw [show geom.count - idx = geom.count - (idx+1)+1 by omega,Nat.mul_succ]
    simp only [fillLog,testLog,putLog,digestLog,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem short (e : Env) (p : Fill (layout m a) 0 empty xs U) :
    (footprint e a (layout m a) xs).length ≤ stepBound m a ∧
      observe e.cpu ((footprint e a (layout m a) xs).map Prod.snd) ≠ [] := by
  constructor
  · have h := fillSize e p
    rw [Nat.sub_zero] at h
    have := clearSize e (layout m a).slots
    simp only [footprint,stepBound,introLog,keysLog,exitPath,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp [footprint,introLog,observe]

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
     (p : Fill (layout m a) 0 empty xs U)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (footprintData e a (layout m a) xs)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → contract.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he p hacc true
  have r := dataAllowed ha.1 he p hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim


theorem equal : contract.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨_,_,p⟩ := plan (show Entry m a from he).valid
  obtain ⟨hlen,hn⟩ := short e p
  exact contractAt e m a he ha p _ hlen hn (execution he ha p)

end Lantern.X86_64.SeenIndex
