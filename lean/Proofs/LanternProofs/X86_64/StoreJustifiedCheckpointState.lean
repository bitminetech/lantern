import LanternProofs.X86_64.StoreJustifiedCheckpointState.Replay
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have st : Steps a .amd (W e m a) :=
    ⟨shortStore ha he,
     hasRoom ha he,
     startSum ha he,
     scan ha he,
     scanned ha he,
     checkFuture ha he,
     checkExited ha he,
     checkSlashed ha he,
     checkActive ha he,
     tagFuture ha he,
     tagExited ha he,
     tagSlashed ha he,
     tagActive ha he,
     skip ha he,
     includeBalance ha he,
     overflow ha he,
     advanceSum ha he,
     useFloor ha he,
     useSum ha he,
     saveTotal ha he,
     emit ha he,
     emitted ha he,
     outside ha he,
     inside ha he,
     prepare ha he,
     saveRow ha he,
     copyCheckpoint ha he,
     succeed ha he,
     failOverflow ha he,
     failShort ha he⟩
  exact scheduleRun st

private theorem lengthBound (e : Env) (m : Memory) (a : Args) (_he : Entry m a) :
    (trace e a).length ≤ stepBound m a := by
  rw [trace,List.length_map]
  exact (scheduleOk a .amd).1

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e a).length ≤ stepBound m a := lengthBound e m a he
  generalize trace e a = tr at hrun len
  obtain ⟨f,hr,hcl,habi,hs,mem,rollback,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,fnProject e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := hs
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ => mem q hq
            rollback := rollback
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · exact stackUse_le_of_all e _ 96 hsp
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : fnAccessList l₁ = fnAccessList l₂) (w : Bool) :
    fnDataBytes e₁ w l₁ = fnDataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold fnDataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl



private theorem samePath {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    trace e₁ a = trace e₂ a ∧ accesses e₁ a = accesses e₂ a := by
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  constructor
  · apply List.map_congr_left
    intro r _
    simp only [logRow,hb]
  · simp only [accesses,dataLog,hs]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath a hpub
  generalize trace e₁ a = t₁ at u ht
  generalize trace e₂ a = t₂ at v ht
  generalize accesses e₁ a = x₁ at u hd
  generalize accesses e₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.StoreJustifiedCheckpointState.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath a hpub).1

private def sampleArgs : Args :=
  ⟨.minimal,.phase0,0x2000000,0x2010000,0x900,0x2000,0x900,0x2000,0,0,0,
    fun _ => ⟨⟨Vector.replicate 48 0⟩,Vector.replicate 32 0,0,false,0,0,0,0⟩,
    fun _ => 0,fun _ => 0⟩

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000001 ∨ q = 0x2000119 then 9
  else if q = 0x2010001 ∨ q = 0x2011129 then 32 else 0

private theorem sampleRead {q : Lantern.Reference.Address} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 0x900) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 0x2000) at hr
  omega

private theorem sampleWrite {q : Lantern.Reference.Address} (hw : Writable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000900 := by
  rcases hw with hdr|⟨i,hi,_⟩
  · change 0x2000000+216 ≤ q.toNat ∧ q.toNat < 0x2000000+216+48 at hdr
    omega
  · change i < 0 at hi; omega

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]


private def witness : Mem :=
  { bytes := [(0x2000001,9),(0x2000119,9),(0x2010001,32),(0x2011129,32)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes .minimal)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes .minimal) p (by
    intro k eq
    have : k.val < 336 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize .minimal)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem sampleValid : Entry sampleData sampleArgs := by
    constructor
    case checkpoint =>
      intro i hi
      change i < 5 at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => decide +kernel
      | _+5 => omega
    case flags | balance | slashed | activation | exiting =>
      intro i hi;change i < 0 at hi;omega
    all_goals first | decide +kernel | (unfold Fits;decide) | (unfold Apart;decide) | decide

set_option maxHeartbeats 700000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.store)).set .rsi (addr args.state)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 96, 0⟩
  have ent : Entry mem.read args := by
    apply transfer (m := sampleData)
    · intro q hq
      have := sampleRead hq
      change sampleMem.read q = sampleData q
      rw [sampleAway q (by omega)]
      by_cases h1 : q = 0x2000001
      · subst q; rfl
      by_cases h2 : q = 0x2000119
      · subst q; rfl
      by_cases h3 : q = 0x2010001
      · subst q; rfl
      by_cases h4 : q = 0x2011129
      · subst q; rfl
      simp only [witness,Mem.read,sampleData,List.find?_cons,List.find?_nil,h1,h2,h3,h4,
        beq_eq_false_iff_ne.mpr (Ne.symm h1),beq_eq_false_iff_ne.mpr (Ne.symm h2),
        beq_eq_false_iff_ne.mpr (Ne.symm h3),beq_eq_false_iff_ne.mpr (Ne.symm h4)]
      <;> rfl
    exact sampleValid
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes .minimal)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 336 := Nat.lt_of_lt_of_eq k.isLt (bodySize .minimal)
    have neq (v : Val) (hv : 0x2000000 ≤ v.toNat) :
        v ≠ base + BitVec.ofNat 64 k.val := by
      intro hh
      rw [hh,BitVec.toNat_add,BitVec.toNat_ofNat] at hv
      change 0x2000000 ≤ (4096 + k.val % 2^64) % 2^64 at hv
      omega
    have eq := (h.2 k).2
    simp only [mem,sampleMem,witness,Mem.read,List.cons_append,List.nil_append,List.find?_cons,
      beq_eq_false_iff_ne.mpr (neq 0x2000001 (by decide)),
      beq_eq_false_iff_ne.mpr (neq 0x2000119 (by decide)),
      beq_eq_false_iff_ne.mpr (neq 0x2010001 (by decide)),
      beq_eq_false_iff_ne.mpr (neq 0x2011129 (by decide)),Bool.false_eq_true,ite_false]
    exact eq
  have hstack (q : Val) (h : stack e q) : 0xffb0 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 96#64)).toNat < 96 at h
    rw [show (0x10008#64 + 8 - 96#64 : Val) = 0xffb0#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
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
             returnCanonical := by
               change canonical (sampleMem.readSize .q 0x10008) = true
               have same : sampleMem.readSize .q 0x10008 = witness.readSize .q 0x10008 := by
                 unfold Mem.readSize
                 apply Mem.readN_congr; intro j hj; change j < 8 at hj
                 apply sampleAway;rw [BitVec.toNat_add,BitVec.toNat_ofNat]
                 change 8192 ≤ (65544+j%2^64)%2^64
                 omega
               rw [same];decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · intro hr;have := sampleRead hr;omega
      · intro hw;have := sampleWrite hw;omega
    · intro p hp
      have := sampleWrite hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.StoreJustifiedCheckpointState
