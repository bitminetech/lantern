import LanternProofs.X86_64.SeenAddKey.Loop

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable .add a (x.address + addr j) else Readable a (x.address + addr j))



private theorem keyAllowed (e : Env) (he : Entry .add m a) (j : Nat) (le : j+8 ≤ 32) :
    Allowed e a ⟨false,addr (a.key+j),8⟩ :=
  .inr fun _ hi => .inr (cwWithin he.keyFit le hi)

private theorem headerAllowed (e : Env) (he : Entry .add m a) (j : Nat) (le : j+8 ≤ 112) :
    Allowed e a ⟨false,addr (a.seen+j),8⟩ := by
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have hf := he.geom.extentFits
  unfold Fits at hf
  exact .inr fun _ hi => he.header le (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)


private theorem appendAllowed (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) :
    ∀ x ∈ appendData e m a h, Allowed e a x := by
  have pair (j : Nat) (le : j+8 ≤ 32) : ∀ x ∈ pairData m a j, Allowed e a x := by
    intro x hx
    simp only [pairData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact keyAllowed e he j le
    · exact .inr fun _ hj => he.destByte le
        (by rw [← BitVec.ofNat_add];exact inRange (he.destWord le) hj)
  intro x hx
  simp only [appendData,locateData,copyData,endData,returnData,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl)|(((h0|h8)|h16)|h24)|rfl|rfl|rfl
  · exact headerAllowed e he 16 (by decide)
  · exact headerAllowed e he 8 (by decide)
  · exact pair 0 (by decide) x h0
  · exact pair 8 (by decide) x h8
  · exact pair 16 (by decide) x h16
  · exact pair 24 (by decide) x h24
  · exact .inr fun _ hj => he.counterByte
      (by rw [← BitVec.ofNat_add];exact inRange he.counterFit hj)
  · exact .inr fun _ hj => he.indexByte (h := h)
      (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  · exact .inl rfl

private theorem loopAllowed (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) (n : Nat) :
    ∀ x ∈ loopData e m a h n, Allowed e a x := by
  have rd (h : Lantern.Reference.Address) : ∀ x ∈ probeData m a h, Allowed e a x := by
    intro x hx
    rw [probeData,List.mem_singleton] at hx
    subst x
    exact .inr fun _ hj => he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  induction n generalizing h with
  | zero =>
    intro x hx
    rw [loopData,List.mem_append] at hx
    exact hx.elim (rd h x) (appendAllowed e he h x)
  | succ n ih =>
    intro x hx
    rw [loopData,List.mem_append] at hx
    exact hx.elim (rd h x) (ih _ x)

private theorem allowed (e : Env) (he : Entry .add m a) {last : Lantern.Reference.Address} {ans : Nat}
    (_p : Seek .add m a (start m a) n last ans) : ∀ x ∈ footprintData e m a n, Allowed e a x := by
  intro x hx
  rw [footprintData,List.mem_append] at hx
  rcases hx with hx|hx
  · simp only [introData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact keyAllowed e he 0 (by decide)
    · exact keyAllowed e he 24 (by decide)
    · exact keyAllowed e he 16 (by decide)
    · exact keyAllowed e he 8 (by decide)
    · exact headerAllowed e he 88 (by decide)
    · exact headerAllowed e he 80 (by decide)
  · exact loopAllowed e he _ n x hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry .add m a) {last : Lantern.Reference.Address} {ans : Nat}
    (p : Seek .add m a (start m a) n last ans) (hacc : accessList obs = footprintData e m a n)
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






private theorem pathSize (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address) (n : Nat) :
    (loopLog e m a h n).length ≤ 24*(n+1) := by
  induction n generalizing h with
  | zero => change 22 ≤ 24;decide
  | succ n ih =>
    have := ih (SeenProbe.next m a h)
    rw [loopLog]
    simp only [probeLog,advanceLog,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem short (e : Env) (m : Memory) (a : Args) (lt : n < slots m a) :
    (footprint e m a n).length ≤ stepBound m a ∧ observe e.cpu ((footprint e m a n).map Prod.snd) ≠ [] := by
  constructor
  · unfold footprint stepBound introLog
    have := pathSize e m a (start m a) n
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  · simp [footprint,introLog,observe]

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry .add m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .add m a (start m a) n last ans)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (footprintData e m a n)) :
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
  · change result .add m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim


theorem equal : contract.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨_,_,_,p,lt⟩ := seek (show Entry .add m a from he)
  obtain ⟨hlen,hn⟩ := short e m a lt
  exact contractAt e m a he ha p _ hlen hn (execution he ha p)

end Lantern.X86_64.SeenAddKey
