import LanternProofs.X86_64.StorePrune.TransitionOps

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runBeginCopy {f : Nat} (ha : Admitted e m a) (start : (backend e m a).marking f a.blocks s) :
    ∃ t, (backend e m a).copying f f t ∧ Block e a s t [.beginCopy] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8⟩ := start
  obtain ⟨s145,h145,l145,w145,m145⟩ := op145 ha h (True) (by
    rw [gr12,gr15];exact iff_true_intro (Nat.le_refl _))
  have b145 : s145.mem = s.mem := m145
  rw [ite_true] at h145
  obtain ⟨s213,h213,l213,v213,w213,m213⟩ := op213 ha h145
  have g213v : s213.regs.get .r15 = addr (f) := by
    rw [v213,((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13))]
  have b213 : s213.mem = s.mem := ((m213).trans (b145))
  refine ⟨s213,⟨h213,
    ((w213 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w145).trans (grbx)))),
    ((w213 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w145).trans (gr12)))),
    ((w213 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w145).trans (grbp)))),
    ((w213 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w145).trans (gr14)))),
    ((w213 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13)))),
    g213v,
    ((w213 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w145).trans (gr8))))⟩,?_,by unfold bytes;rw [b213]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l145.join l213)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    exact fun _ h => False.elim (List.not_mem_nil h)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b213]

theorem runBeginVotes {f : Nat} (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).copying f a.blocks s) (inv : Rows m (bytes s) a f a.blocks) :
    ∃ t, (backend e m a).voting f 0 t ∧ Block e a s t [.beginVotes] 6 ∧ bytes t = bytes s := by
  have hdr (p : Nat) (lim : p+8 ≤ 2224) :
      u64At (bytes s) (a.store+p) = u64At m (a.store+p) := by
    have sz := extent he
    apply wordEq (by unfold Fits;omega)
    intro q hq
    apply inv.outside
    · unfold Within at *;omega
    · unfold Within base at *;rw [show fixed = 2224 by rfl];omega
  have ro : Read a (a.store+280) := headerRead he (by decide) (by decide)
  have rn : Read a (a.store+288) := headerRead he (by decide) (by decide)
  have vo := (hdr 280 (by decide)).trans he.offset
  have vn := (hdr 288 (by decide)).trans he.votes
  unfold bytes at vo vn
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8⟩ := start
  obtain ⟨s216,h216,l216,w216,m216⟩ := op216 ha h (True) (by
    rw [gr12,gr15];exact iff_true_intro (Nat.le_refl _))
  have b216 : s216.mem = s.mem := m216
  rw [ite_true] at h216
  obtain ⟨s323,h323,l323,v323,w323,m323⟩ := op323 ha h216 rn (by rw [((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx))];exact addAddr _ 288)
  have g323v : s323.regs.get .rcx = addr (a.validators) := by
    rw [v323,b216,vn]
  have b323 : s323.mem = s.mem := ((m323).trans (b216))
  obtain ⟨s330,h330,l330,v330,w330,m330⟩ := op330 ha h323 ro (by rw [((w323 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx))))];exact addAddr _ 280)
  have g330v : s330.regs.get .rsi = addr (a.valOffset) := by
    rw [v330,b323,vo]
  have b330 : s330.mem = s.mem := ((m330).trans (b323))
  obtain ⟨s337,h337,l337,v337,w337,m337⟩ := op337 ha h330
  have g337v : s337.regs.get .rsi = addr (a.store+a.valOffset) := by
    rw [v337,((w330 .rbx (by decide)).trans (((w323 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx)))))),g330v,BitVec.add_comm,addAddr]
  have b337 : s337.mem = s.mem := ((m337).trans (b330))
  refine ⟨s337,⟨h337,
    ((w337 .rbx (by decide)).trans (((w330 .rbx (by decide)).trans (((w323 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx)))))))),
    ((w337 .r12 (by decide)).trans (((w330 .r12 (by decide)).trans (((w323 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w216).trans (gr12)))))))),
    ((w337 .rbp (by decide)).trans (((w330 .rbp (by decide)).trans (((w323 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w216).trans (grbp)))))))),
    ((w337 .r8 (by decide)).trans (((w330 .r8 (by decide)).trans (((w323 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w216).trans (gr8)))))))),
    g337v,
    ((w337 .rcx (by decide)).trans (((w330 .rcx (by decide)).trans (g323v))))⟩,?_,by unfold bytes;rw [b337]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((l216.join l323).join l330).join l337)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed ro
      | with_reducible exact readAllowed rn
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b337]

end Lantern.Proofs.X86_64.StorePrune
