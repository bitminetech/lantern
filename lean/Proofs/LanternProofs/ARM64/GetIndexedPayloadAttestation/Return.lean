import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Route

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
abbrev Walk (e : Env) := DWalk e.prog e.mkEvent 0

theorem ready0 (ha : admitted e m a) : Ready e 0 e.state := by
  exact ⟨by rw [ha.2.pc,ha.1.offset],ha.2.running,rfl,fun _ _ _ => rfl,
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ hz => hz⟩⟩

theorem finish (ha : admitted e m a) (h : Ready e i s) (last : i = 61 ∨ i = 63) :
    ∃ f, Walk e s f [ev e i] ∧ Returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hf : e.prog.fetchMem s.mem s.pc = some retInst := by
    have f := fetch (s := s) ha.1 (h.loaded ha) ⟨i,by omega⟩ h.pc
    exact f.trans (by rcases last with rfl|rfl <;> rfl)
  have run : Walk e s (s.setPC (get s 30)) [ev e i] := by
    have evr : e.mkEvent retInst s = ev e i := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    rw [← evr,← retStep e.prog s]
    exact .last h.running hf rfl h.running
  exact ⟨_,run,⟨h.saved 30 (by decide) (by decide),h.sp,
    fun j lo hi => h.saved j (by omega) (by omega),h.saved 18 (by decide) (by decide)⟩,rfl,rfl⟩

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]


theorem embed (ha : admitted e m a) {l : List Event} {d : Nat} {x : State}
    (w : DWalk (child e a x).prog (child e a x).mkEvent d s t l) :
    DWalk e.prog e.mkEvent d s t l := by
  rw [ha.1.prog,ha.1.mkEvent]
  have same (b : State) : (program e a).fetchMem b.mem b.pc =
      (child e a x).prog.fetchMem b.mem b.pc := fetchMem_ofWords_eq ..
  have op (i : Instr) (b : State) : (program e a).evalInst i b = (child e a x).prog.evalInst i b := rfl
  have mk : lantern_get_total_active_balance.mkEvent = (child e a x).mkEvent := rfl
  rw [mk]
  induction w with
  | @last s i live f r ok =>
    rw [← op] at ok ⊢
    exact .last live ((same _).trans f) r ok
  | @step d s t i es live f inn _ ih =>
    rw [← op] at ih
    exact .step live ((same _).trans f) inn ih

theorem transfer (ha : admitted e m a) (h : Ready e 59 s) :
    Segment e s (child e a s).state [ev e 59] := by
  let off : BitVec 64 := if a.preset = .mainnet then -11340 else -11084
  have run : e.prog.evalInst (.b off) s = (child e a s).state := by
    change s.setPC (s.pc + off) = s.setPC (childBase e a)
    rw [h.pc]
    apply congrArg s.setPC
    unfold atPC addr off childBase
    split <;> bv_omega
  exact one ha h (by decide) (op:=.b off) rfl rfl rfl run []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)

theorem startSort (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Ready e 59 s) (pre : Copied m a s.mem.read8 18)
    (ptr : get s 0 = addr (a.out+168)) (num : get s 1 = addr (a.out+16)) :
    Lantern.ARM64.SortU64.admitted (child e a s) s.mem.read8 (sortArgs a) := by
  have stable : Stable (child e a e.state) s.mem :=
    ⟨fun q hq => (pre.frame q (ha.1.separate q hq)).trans (ha.2.memory q).symm,
      h.stable.perm,h.stable.lazy⟩
  have len : (child e a e.state).prog.code.length = 144 := by
    change (Program.ofWords (childBase e a) Lantern.ARM64.SortU64.words.toList).code.length = 144
    rw [ofWords_code_length,Array.length_toList];decide
  have fits := ha.1.sorted
  rw [Program.CodeLoaded] at fits
  have bound := fits.2.1
  rw [len] at bound
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,stable.keep (prog:=(child e a e.state).prog) ha.1.sorted (Nat.le_refl _)
    (by rw [len];exact Nat.le_refl _),bound,h.running,?_,fun _ => rfl,
    by change 2 ≤ 8;decide,?_,?_,?_,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
  · change childBase e a = childBase e a + 0#64
    rw [BitVec.add_zero]
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact ptr
    | 1 => exact num
    | i+2 => omega
  · have := bounds he
    have : 168 < a.capacity := Nat.lt_of_lt_of_le (by unfold need;cases a.preset <;> decide) en
    intro x hx
    simp only [Reference.SortU64.argsList,sortArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> omega
  · change s.sp.toNat % 16 = 0
    rw [h.sp];exact ha.2.spAligned
  · intro p hp
    exact (Nat.not_le_of_lt hp.2 hp.1).elim
  · exact fun q w c => ha.1.separate q c (childWrite en hit q w)
  · intro p hp
    exact (Nat.not_le_of_lt hp.2 hp.1).elim
  · exact fun q r => h.stable.read (ha.2.readPerm q (childRead en hit q r))
  · exact fun q w => ⟨h.stable.read (ha.2.writePerm q (childWrite en hit q w)).1,
      h.stable.write (ha.2.writePerm q (childWrite en hit q w)).2⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
