import LanternProofs.X86_64.StorePrune.Positions
import LanternProofs.StorePrune.Relocation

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


theorem runPayload {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (start : Linked e m a f i j s)
    (inv : Rows m (bytes s) a f i) :
    ∃ t, Paired e m a f i j t ∧ Piece e a s t ([entry e 276 i276, entry e 283 i283, entry e 287 i287] ++ (if payloadParent m a i = missing then [] else [entry e 289 i289]) ++ [entry e 294 i294, entry e 297 i297]) ([rd (row a i+264) 8] ++ (if payloadParent m a i = missing then [] else [rd (cell a (payloadParent m a i)) 8]) ++ []) 10 ∧ bytes t = bytes s := by
  have rp : Read a (row a i+264) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have payloadWord : u64At (bytes s) (row a i+264) = payloadParent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  unfold bytes at payloadWord
  have fit : payloadParent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8,gr9,grdx,grsi,grdi⟩ := start
  obtain ⟨s276,h276,l276,v276,w276,m276⟩ := op276 ha h rp (by rw [grsi];exact addAddr _ 264)
  have g276v : s276.regs.get .r10 = addr (payloadParent m a i) := by
    rw [v276,payloadWord]
  have b276 : s276.mem = s.mem := m276
  obtain ⟨s283,h283,l283,w283,m283⟩ := op283 ha h276 (payloadParent m a i = missing) (by
    rw [g276v];exact addrEq fit (by decide))
  have b283 : s283.mem = s.mem := ((m283).trans (b276))
  by_cases miss : payloadParent m a i = missing
  · rw [ite_eq_left miss] at h283
    have fix : payloadIndex m a f i = payloadParent m a i := by
      rw [payloadIndex,miss,remap,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt (counts he).1))]
    obtain ⟨s294,h294,l294,w294,m294⟩ := op294 ha h283 (i = j) (by
      rw [((congrArg (fun x : Regs => x.get .rsi) w283).trans (((w276 .rsi (by decide)).trans (grsi)))),((congrArg (fun x : Regs => x.get .rdi) w283).trans (((w276 .rdi (by decide)).trans (grdi)))),eq_comm];exact rowEq he hi hj)
    have b294 : s294.mem = s.mem := ((m294).trans (b283))
    refine ⟨s294,⟨h294,
      ((congrArg (fun x : Regs => x.get .rbx) w294).trans (((congrArg (fun x : Regs => x.get .rbx) w283).trans (((w276 .rbx (by decide)).trans (grbx)))))),
      ((congrArg (fun x : Regs => x.get .r12) w294).trans (((congrArg (fun x : Regs => x.get .r12) w283).trans (((w276 .r12 (by decide)).trans (gr12)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w294).trans (((congrArg (fun x : Regs => x.get .rbp) w283).trans (((w276 .rbp (by decide)).trans (grbp)))))),
      ((congrArg (fun x : Regs => x.get .r14) w294).trans (((congrArg (fun x : Regs => x.get .r14) w283).trans (((w276 .r14 (by decide)).trans (gr14)))))),
      ((congrArg (fun x : Regs => x.get .r13) w294).trans (((congrArg (fun x : Regs => x.get .r13) w283).trans (((w276 .r13 (by decide)).trans (gr13)))))),
      ((congrArg (fun x : Regs => x.get .r15) w294).trans (((congrArg (fun x : Regs => x.get .r15) w283).trans (((w276 .r15 (by decide)).trans (gr15)))))),
      ((congrArg (fun x : Regs => x.get .r8) w294).trans (((congrArg (fun x : Regs => x.get .r8) w283).trans (((w276 .r8 (by decide)).trans (gr8)))))),
      ((congrArg (fun x : Regs => x.get .r9) w294).trans (((congrArg (fun x : Regs => x.get .r9) w283).trans (((w276 .r9 (by decide)).trans (gr9)))))),
      ((congrArg (fun x : Regs => x.get .rdx) w294).trans (((congrArg (fun x : Regs => x.get .rdx) w283).trans (((w276 .rdx (by decide)).trans (grdx)))))),
      ((congrArg (fun x : Regs => x.get .r10) w294).trans (((((congrArg (fun x : Regs => x.get .r10) w283).trans (g276v))).trans (congrArg addr fix.symm)))),
      ((congrArg (fun x : Regs => x.get .rsi) w294).trans (((congrArg (fun x : Regs => x.get .rsi) w283).trans (((w276 .rsi (by decide)).trans (grsi)))))),
      ((congrArg (fun x : Regs => x.get .rdi) w294).trans (((congrArg (fun x : Regs => x.get .rdi) w283).trans (((w276 .rdi (by decide)).trans (grdi))))))⟩,?_,by unfold bytes;rw [b294]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss];exact (l276.join (l283.join l294))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rp
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b294]
  rw [ite_eq_right miss] at h283
  have pi := (he.links i hi).resolve_left miss
  have pr := (cellWrite he ok pi).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s289,h289,l289,v289,w289,m289⟩ := op289 ha h283 pr (by rw [((congrArg (fun x : Regs => x.get .rbp) w283).trans (((w276 .rbp (by decide)).trans (grbp)))),((congrArg (fun x : Regs => x.get .r10) w283).trans (g276v))];exact cellAddr _ _)
  have g289v : s289.regs.get .r10 = addr (remap m a f (payloadParent m a i)) := by
    rw [v289,b283,mapped]
  have b289 : s289.mem = s.mem := ((m289).trans (b283))
  obtain ⟨s294,h294,l294,w294,m294⟩ := op294 ha h289 (i = j) (by
    rw [((w289 .rsi (by decide)).trans (((congrArg (fun x : Regs => x.get .rsi) w283).trans (((w276 .rsi (by decide)).trans (grsi)))))),((w289 .rdi (by decide)).trans (((congrArg (fun x : Regs => x.get .rdi) w283).trans (((w276 .rdi (by decide)).trans (grdi)))))),eq_comm];exact rowEq he hi hj)
  have b294 : s294.mem = s.mem := ((m294).trans (b289))
  refine ⟨s294,⟨h294,
    ((congrArg (fun x : Regs => x.get .rbx) w294).trans (((w289 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w283).trans (((w276 .rbx (by decide)).trans (grbx)))))))),
    ((congrArg (fun x : Regs => x.get .r12) w294).trans (((w289 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w283).trans (((w276 .r12 (by decide)).trans (gr12)))))))),
    ((congrArg (fun x : Regs => x.get .rbp) w294).trans (((w289 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w283).trans (((w276 .rbp (by decide)).trans (grbp)))))))),
    ((congrArg (fun x : Regs => x.get .r14) w294).trans (((w289 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w283).trans (((w276 .r14 (by decide)).trans (gr14)))))))),
    ((congrArg (fun x : Regs => x.get .r13) w294).trans (((w289 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w283).trans (((w276 .r13 (by decide)).trans (gr13)))))))),
    ((congrArg (fun x : Regs => x.get .r15) w294).trans (((w289 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w283).trans (((w276 .r15 (by decide)).trans (gr15)))))))),
    ((congrArg (fun x : Regs => x.get .r8) w294).trans (((w289 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w283).trans (((w276 .r8 (by decide)).trans (gr8)))))))),
    ((congrArg (fun x : Regs => x.get .r9) w294).trans (((w289 .r9 (by decide)).trans (((congrArg (fun x : Regs => x.get .r9) w283).trans (((w276 .r9 (by decide)).trans (gr9)))))))),
    ((congrArg (fun x : Regs => x.get .rdx) w294).trans (((w289 .rdx (by decide)).trans (((congrArg (fun x : Regs => x.get .rdx) w283).trans (((w276 .rdx (by decide)).trans (grdx)))))))),
    ((congrArg (fun x : Regs => x.get .r10) w294).trans (g289v)),
    ((congrArg (fun x : Regs => x.get .rsi) w294).trans (((w289 .rsi (by decide)).trans (((congrArg (fun x : Regs => x.get .rsi) w283).trans (((w276 .rsi (by decide)).trans (grsi)))))))),
    ((congrArg (fun x : Regs => x.get .rdi) w294).trans (((w289 .rdi (by decide)).trans (((congrArg (fun x : Regs => x.get .rdi) w283).trans (((w276 .rdi (by decide)).trans (grdi))))))))⟩,?_,by unfold bytes;rw [b294]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss];exact (l276.join (l283.join (l289.join l294)))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b294]

end Lantern.Proofs.X86_64.StorePrune
