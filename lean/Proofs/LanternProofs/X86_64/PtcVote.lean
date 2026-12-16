import LanternProofs.X86_64.PtcVote.Loop

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))


private theorem allowedBits (e : Env) (he : Entry m a) (hi : i < size a) (hk : k < 4) :
    ∀ x ∈ rwBit a k i, Allowed e a x := by
  intro x hx
  have ok := nodeField (field he hi hk).1
  simp only [rwBit,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> right <;> intro j hj <;> change j < 1 at hj <;>
    rw [show j = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  · exact .inr ok
  · exact .inl ok

private theorem editAllowed (e : Env) (he : Entry m a) (hi : i < size a) :
    ∀ x ∈ hitData m a i, Allowed e a x := by
  intro x hx
  unfold hitData at hx
  split at hx
  · simp only [editData,data1,data3,List.mem_append] at hx
    have h (k : Nat) (hk : k < 4) (b : Nat)
        (hw : x ∈ (if b = 0 then [] else rwBit a k i)) : Allowed e a x := by
      split at hw
      · exact (List.not_mem_nil hw).elim
      · exact allowedBits e he hi hk x hw
    rcases hx with (((h0 | h2) | h1 | y1) | h3 | y3)
    · exact allowedBits e he hi (by decide : 0 < 4) _ h0
    · exact allowedBits e he hi (by decide : 2 < 4) _ h2
    · exact allowedBits e he hi (by decide : 1 < 4) _ h1
    · exact h 1 (by decide) _ y1
    · exact allowedBits e he hi (by decide : 3 < 4) _ h3
    · exact h 3 (by decide) _ y3
  · exact (List.not_mem_nil hx).elim

private theorem loopAllowed (e : Env) (he : Entry m a) (i n : Nat)
    (eq : i+n = size a) : ∀ x ∈ loopData e m a i n, Allowed e a x := by
  induction n generalizing i with
  | zero =>
    intro x hx
    simp only [loopData,returnData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr fun j hj => .inr (cwWithin he.outFit (by decide : 0+8 ≤ 8) hj)
    · exact .inl rfl
  | succ n ih =>
    intro x hx
    rw [loopData,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl | hw | hx
    · exact .inr fun j hj => .inl (.inl (cwWithin he.ptcFit (by omega : i*8+8 ≤ size a*8) hj))
    · exact editAllowed e he (by omega : i < size a) _ hw
    · exact ih _ (by omega) _ hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have h (n : Nat) (hn : n+8 ≤ 32) : Allowed e a ⟨false,addr (a.vote+n),8⟩ :=
    .inr fun j hj => .inl (.inr (cwWithin he.voteFit hn hj))
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx
  · exact h 8 (by decide)
  · exact h 16 (by decide)
  · exact h 24 (by decide)
  · exact h 0 (by decide)
  · exact loopAllowed e he 0 _ (Nat.zero_add _) x hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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
  rcases allowed e m a he x hraw with rfl|ok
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




private theorem pathSize (e : Env) (m : Memory) (a : Args) (i n : Nat) :
    (loopPath e m a i n).length ≤ 5 + 19*n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h : (hitPath e m a i).length ≤ 13 := by
      simp only [hitPath,edits,path1,path3,List.length_append,List.length_cons,List.length_nil]
      repeat' split
      all_goals simp
    have := ih (i+1)
    rw [loopPath]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · unfold trace stepBound
    have := pathSize e m a 0 (size a)
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  · simp [trace,observe]

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have h := shared _he _hm
  have same (i j : Nat) (eq : i+j = size a) : loopPath e₁ m₁ a i j = loopPath e₂ m₂ a i j := by
    induction j generalizing i with
    | zero => simp only [loopPath,exitPath,hp.1]
    | succ j ih =>
      rw [loopPath,loopPath,ih _ (by omega)]
      simp only [hitPath,edits,path1,path3,h.members i (by omega),h.keys,h.apply,h.payload,h.data,hp.1]
  have data (i j : Nat) (eq : i+j = size a) : loopData e₁ m₁ a i j = loopData e₂ m₂ a i j := by
    induction j generalizing i with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopData,loopData,ih _ (by omega)]
      simp only [hitData,editData,data1,data3,h.members i (by omega),h.keys,h.apply,h.payload,h.data]
  simp only [trace,accesses,same 0 _ (Nat.zero_add _),data 0 _ (Nat.zero_add _),hp.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.PtcVote.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal, 0x30000, 0x20038, 0x40000, 0x50000⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.node)).set .rsi (addr args.ptc)).set .rdx (addr args.vote)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have ex : extent args = 328 := by decide
  have countArgs : size args = 16 := by decide
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
  · intro p hp
    unfold StateBytes at hp; rw [ex] at hp
    change Within 0x30000 328 p at hp
    unfold Within at hp
    have low : p >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      change p.toNat / 2^47 = 0
      omega
    simp [canonical,low]
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 112 from rfl]; bv_omega

      · change ¬Readable args p
        unfold Readable Inputs StateBytes; rw [ex,countArgs]
        change ¬((Within 0x20038 128 p ∨ Within 0x40000 32 p) ∨ Within 0x30000 328 p)
        unfold Within
        omega
      · change ¬Writable args p
        unfold Writable StateBytes; rw [ex]
        change ¬(Within 0x30000 328 p ∨ Within 0x50000 8 p)
        unfold Within
        omega
    · intro p hp
      change Writable args p at hp
      unfold Writable StateBytes at hp; rw [ex] at hp
      change Within 0x30000 328 p ∨ Within 0x50000 8 p at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      unfold Within at hp
      rw [bodySize,show length .minimal = 112 from rfl];bv_omega

end Lantern.X86_64.PtcVote
