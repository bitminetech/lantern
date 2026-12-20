import LanternProofs.X86_64.StorePrune.ScanOps
import LanternProofs.StorePrune.Match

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


theorem runScan (ha : Admitted e m a) (he : Entry m a) (hi : i < a.blocks)
    (start : (backend e m a).scan (i+1) s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (if root m a i = finalized m a then (backend e m a).hit i t else (backend e m a).scan i t) ∧
      Block e a s t [.scan i (matched m a i)] 18 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,grsi⟩ := start
  obtain ⟨s79,h79,l79,w79,m79⟩ := op79 ha h (False) (by
    rw [gr13];exact iff_false_intro (nonzeroIndex he hi))
  have b79 : s79.mem = s.mem := m79
  rw [ite_false] at h79
  obtain ⟨s88,h88,l88,v88,w88,m88⟩ := op88 ha h79
  have g88v : s88.regs.get .r13 = addr (i) := by
    rw [v88,((congrArg (fun x : Regs => x.get .r13) w79).trans (gr13)),prevIndex]
  have b88 : s88.mem = s.mem := ((m88).trans (b79))
  have strd : (if e.pr = .mainnet then (576 : Val) else 328) = addr (stride a.preset) := by
    rw [ha.preset];cases a.preset <;> rfl
  obtain ⟨s91,h91,l91,v91,w91,m91⟩ := op91 ha h88
  have g91v : s91.regs.get .rdi = addr (i*stride a.preset) := by
    rw [v91,g88v,strd,multAddr]
  have b91 : s91.mem = s.mem := ((m91).trans (b88))
  obtain ⟨s98,h98,l98,v98,w98,m98⟩ := op98 ha h91
  have g98v : s98.regs.get .rdi = addr (row a i) := by
    rw [v98,g91v,((w91 .r14 (by decide)).trans (((w88 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w79).trans (gr14)))))),BitVec.add_comm,addAddr,row]
  have b98 : s98.mem = s.mem := ((m98).trans (b91))
  have prior0 : 0 ≤ matched m a i := Nat.zero_le _
  have krbx_s98 := ((w98 .rbx (by decide)).trans (((w91 .rbx (by decide)).trans (((w88 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w79).trans (grbx))))))))
  have kr12_s98 := ((w98 .r12 (by decide)).trans (((w91 .r12 (by decide)).trans (((w88 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w79).trans (gr12))))))))
  have krbp_s98 := ((w98 .rbp (by decide)).trans (((w91 .rbp (by decide)).trans (((w88 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w79).trans (grbp))))))))
  have kr14_s98 := ((w98 .r14 (by decide)).trans (((w91 .r14 (by decide)).trans (((w88 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w79).trans (gr14))))))))
  have kr13_s98 := ((w98 .r13 (by decide)).trans (((w91 .r13 (by decide)).trans (g88v))))
  have krsi_s98 := ((w98 .rsi (by decide)).trans (((w91 .rsi (by decide)).trans (((w88 .rsi (by decide)).trans (((congrArg (fun x : Regs => x.get .rsi) w79).trans (grsi))))))))
  have r0w : Read a (row a i+0) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z0w : u64At (bytes s) (row a i+0) = u64At m (row a i+0) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z0w
  obtain ⟨s101,h101,l101,v101,w101,m101⟩ := op101 ha h98 r0w g98v
  have g101v : s101.regs.get .rax = addr (u64At m (row a i+0)) := by
    rw [v101,b98,z0w]
  have b101 : s101.mem = s.mem := ((m101).trans (b98))
  have ref0 : Read a (a.store+72) := headerRead he (by decide) (by decide)
  have val0 : u64At (bytes s) (a.store+72) = u64At m (a.store+72) := mem.header he (by decide)
  unfold bytes at val0
  obtain ⟨s104,h104,l104,w104,m104⟩ := op104 ha h101 ref0 ((w101 .rsi (by decide)).trans (krsi_s98)) (matched m a i < 1) (by
    rw [g101v,b101,val0];exact limb1_0 prior0)
  have b104 : s104.mem = s.mem := ((m104).trans (b101))
  by_cases stop1 : matched m a i < 1
  · rw [ite_eq_left stop1] at h104
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 0 := by omega
    refine ⟨s104,⟨h104,
      ((congrArg (fun x : Regs => x.get .rbx) w104).trans (((w101 .rbx (by decide)).trans (krbx_s98)))),
      ((congrArg (fun x : Regs => x.get .r12) w104).trans (((w101 .r12 (by decide)).trans (kr12_s98)))),
      ((congrArg (fun x : Regs => x.get .rbp) w104).trans (((w101 .rbp (by decide)).trans (krbp_s98)))),
      ((congrArg (fun x : Regs => x.get .r14) w104).trans (((w101 .r14 (by decide)).trans (kr14_s98)))),
      ((congrArg (fun x : Regs => x.get .r13) w104).trans (((w101 .r13 (by decide)).trans (kr13_s98)))),
      ((congrArg (fun x : Regs => x.get .rsi) w104).trans (((w101 .rsi (by decide)).trans (krsi_s98))))⟩,?_,by unfold bytes;rw [b104]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((l79.join l88).join l91).join l98).join l101).join l104)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed ref0
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b104]
  rw [ite_eq_right stop1] at h104
  have prior1 := Nat.le_of_not_gt stop1
  have krbx_s104 := ((congrArg (fun x : Regs => x.get .rbx) w104).trans (((w101 .rbx (by decide)).trans (krbx_s98))))
  have kr12_s104 := ((congrArg (fun x : Regs => x.get .r12) w104).trans (((w101 .r12 (by decide)).trans (kr12_s98))))
  have krbp_s104 := ((congrArg (fun x : Regs => x.get .rbp) w104).trans (((w101 .rbp (by decide)).trans (krbp_s98))))
  have kr14_s104 := ((congrArg (fun x : Regs => x.get .r14) w104).trans (((w101 .r14 (by decide)).trans (kr14_s98))))
  have kr13_s104 := ((congrArg (fun x : Regs => x.get .r13) w104).trans (((w101 .r13 (by decide)).trans (kr13_s98))))
  have krsi_s104 := ((congrArg (fun x : Regs => x.get .rsi) w104).trans (((w101 .rsi (by decide)).trans (krsi_s98))))
  have krdi_s104 := ((congrArg (fun x : Regs => x.get .rdi) w104).trans (((w101 .rdi (by decide)).trans (g98v))))
  have r1w : Read a (row a i+8) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z1w : u64At (bytes s) (row a i+8) = u64At m (row a i+8) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z1w
  obtain ⟨s109,h109,l109,v109,w109,m109⟩ := op109 ha h104 r1w (by rw [krdi_s104];exact addAddr _ 8)
  have g109v : s109.regs.get .rax = addr (u64At m (row a i+8)) := by
    rw [v109,b104,z1w]
  have b109 : s109.mem = s.mem := ((m109).trans (b104))
  have ref1 : Read a (a.store+80) := headerRead he (by decide) (by decide)
  have val1 : u64At (bytes s) (a.store+80) = u64At m (a.store+80) := mem.header he (by decide)
  unfold bytes at val1
  obtain ⟨s113,h113,l113,w113,m113⟩ := op113 ha h109 ref1 (by rw [((w109 .rsi (by decide)).trans (krsi_s104))];exact addAddr _ 8) (matched m a i < 2) (by
    rw [g109v,b109,val1];exact limb1_1 prior1)
  have b113 : s113.mem = s.mem := ((m113).trans (b109))
  by_cases stop2 : matched m a i < 2
  · rw [ite_eq_left stop2] at h113
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 1 := by omega
    refine ⟨s113,⟨h113,
      ((congrArg (fun x : Regs => x.get .rbx) w113).trans (((w109 .rbx (by decide)).trans (krbx_s104)))),
      ((congrArg (fun x : Regs => x.get .r12) w113).trans (((w109 .r12 (by decide)).trans (kr12_s104)))),
      ((congrArg (fun x : Regs => x.get .rbp) w113).trans (((w109 .rbp (by decide)).trans (krbp_s104)))),
      ((congrArg (fun x : Regs => x.get .r14) w113).trans (((w109 .r14 (by decide)).trans (kr14_s104)))),
      ((congrArg (fun x : Regs => x.get .r13) w113).trans (((w109 .r13 (by decide)).trans (kr13_s104)))),
      ((congrArg (fun x : Regs => x.get .rsi) w113).trans (((w109 .rsi (by decide)).trans (krsi_s104))))⟩,?_,by unfold bytes;rw [b113]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((l79.join l88).join l91).join l98).join l101).join l104).join l109).join l113)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed ref0
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed ref1
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b113]
  rw [ite_eq_right stop2] at h113
  have prior2 := Nat.le_of_not_gt stop2
  have krbx_s113 := ((congrArg (fun x : Regs => x.get .rbx) w113).trans (((w109 .rbx (by decide)).trans (krbx_s104))))
  have kr12_s113 := ((congrArg (fun x : Regs => x.get .r12) w113).trans (((w109 .r12 (by decide)).trans (kr12_s104))))
  have krbp_s113 := ((congrArg (fun x : Regs => x.get .rbp) w113).trans (((w109 .rbp (by decide)).trans (krbp_s104))))
  have kr14_s113 := ((congrArg (fun x : Regs => x.get .r14) w113).trans (((w109 .r14 (by decide)).trans (kr14_s104))))
  have kr13_s113 := ((congrArg (fun x : Regs => x.get .r13) w113).trans (((w109 .r13 (by decide)).trans (kr13_s104))))
  have krsi_s113 := ((congrArg (fun x : Regs => x.get .rsi) w113).trans (((w109 .rsi (by decide)).trans (krsi_s104))))
  have krdi_s113 := ((congrArg (fun x : Regs => x.get .rdi) w113).trans (((w109 .rdi (by decide)).trans (krdi_s104))))
  have r2w : Read a (row a i+16) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z2w : u64At (bytes s) (row a i+16) = u64At m (row a i+16) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z2w
  obtain ⟨s119,h119,l119,v119,w119,m119⟩ := op119 ha h113 r2w (by rw [krdi_s113];exact addAddr _ 16)
  have g119v : s119.regs.get .rax = addr (u64At m (row a i+16)) := by
    rw [v119,b113,z2w]
  have b119 : s119.mem = s.mem := ((m119).trans (b113))
  have ref2 : Read a (a.store+88) := headerRead he (by decide) (by decide)
  have val2 : u64At (bytes s) (a.store+88) = u64At m (a.store+88) := mem.header he (by decide)
  unfold bytes at val2
  obtain ⟨s123,h123,l123,w123,m123⟩ := op123 ha h119 ref2 (by rw [((w119 .rsi (by decide)).trans (krsi_s113))];exact addAddr _ 16) (matched m a i < 3) (by
    rw [g119v,b119,val2];exact limb1_2 prior2)
  have b123 : s123.mem = s.mem := ((m123).trans (b119))
  by_cases stop3 : matched m a i < 3
  · rw [ite_eq_left stop3] at h123
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 2 := by omega
    refine ⟨s123,⟨h123,
      ((congrArg (fun x : Regs => x.get .rbx) w123).trans (((w119 .rbx (by decide)).trans (krbx_s113)))),
      ((congrArg (fun x : Regs => x.get .r12) w123).trans (((w119 .r12 (by decide)).trans (kr12_s113)))),
      ((congrArg (fun x : Regs => x.get .rbp) w123).trans (((w119 .rbp (by decide)).trans (krbp_s113)))),
      ((congrArg (fun x : Regs => x.get .r14) w123).trans (((w119 .r14 (by decide)).trans (kr14_s113)))),
      ((congrArg (fun x : Regs => x.get .r13) w123).trans (((w119 .r13 (by decide)).trans (kr13_s113)))),
      ((congrArg (fun x : Regs => x.get .rsi) w123).trans (((w119 .rsi (by decide)).trans (krsi_s113))))⟩,?_,by unfold bytes;rw [b123]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((((l79.join l88).join l91).join l98).join l101).join l104).join l109).join l113).join l119).join l123)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed ref0
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed ref1
        | with_reducible exact readAllowed r2w
        | with_reducible exact readAllowed ref2
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b123]
  rw [ite_eq_right stop3] at h123
  have prior3 := Nat.le_of_not_gt stop3
  have krbx_s123 := ((congrArg (fun x : Regs => x.get .rbx) w123).trans (((w119 .rbx (by decide)).trans (krbx_s113))))
  have kr12_s123 := ((congrArg (fun x : Regs => x.get .r12) w123).trans (((w119 .r12 (by decide)).trans (kr12_s113))))
  have krbp_s123 := ((congrArg (fun x : Regs => x.get .rbp) w123).trans (((w119 .rbp (by decide)).trans (krbp_s113))))
  have kr14_s123 := ((congrArg (fun x : Regs => x.get .r14) w123).trans (((w119 .r14 (by decide)).trans (kr14_s113))))
  have kr13_s123 := ((congrArg (fun x : Regs => x.get .r13) w123).trans (((w119 .r13 (by decide)).trans (kr13_s113))))
  have krsi_s123 := ((congrArg (fun x : Regs => x.get .rsi) w123).trans (((w119 .rsi (by decide)).trans (krsi_s113))))
  have krdi_s123 := ((congrArg (fun x : Regs => x.get .rdi) w123).trans (((w119 .rdi (by decide)).trans (krdi_s113))))
  have r3w : Read a (row a i+24) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z3w : u64At (bytes s) (row a i+24) = u64At m (row a i+24) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z3w
  obtain ⟨s129,h129,l129,v129,w129,m129⟩ := op129 ha h123 r3w (by rw [krdi_s123];exact addAddr _ 24)
  have g129v : s129.regs.get .rax = addr (u64At m (row a i+24)) := by
    rw [v129,b123,z3w]
  have b129 : s129.mem = s.mem := ((m129).trans (b123))
  have ref3 : Read a (a.store+96) := headerRead he (by decide) (by decide)
  have val3 : u64At (bytes s) (a.store+96) = u64At m (a.store+96) := mem.header he (by decide)
  unfold bytes at val3
  obtain ⟨s133,h133,l133,w133,m133⟩ := op133 ha h129 ref3 (by rw [((w129 .rsi (by decide)).trans (krsi_s123))];exact addAddr _ 24) (matched m a i < 4) (by
    rw [g129v,b129,val3];exact limb1_3 prior3)
  have b133 : s133.mem = s.mem := ((m133).trans (b129))
  by_cases stop4 : matched m a i < 4
  · rw [ite_eq_left stop4] at h133
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 3 := by omega
    refine ⟨s133,⟨h133,
      ((congrArg (fun x : Regs => x.get .rbx) w133).trans (((w129 .rbx (by decide)).trans (krbx_s123)))),
      ((congrArg (fun x : Regs => x.get .r12) w133).trans (((w129 .r12 (by decide)).trans (kr12_s123)))),
      ((congrArg (fun x : Regs => x.get .rbp) w133).trans (((w129 .rbp (by decide)).trans (krbp_s123)))),
      ((congrArg (fun x : Regs => x.get .r14) w133).trans (((w129 .r14 (by decide)).trans (kr14_s123)))),
      ((congrArg (fun x : Regs => x.get .r13) w133).trans (((w129 .r13 (by decide)).trans (kr13_s123)))),
      ((congrArg (fun x : Regs => x.get .rsi) w133).trans (((w129 .rsi (by decide)).trans (krsi_s123))))⟩,?_,by unfold bytes;rw [b133]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((((((l79.join l88).join l91).join l98).join l101).join l104).join l109).join l113).join l119).join l123).join l129).join l133)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed ref0
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed ref1
        | with_reducible exact readAllowed r2w
        | with_reducible exact readAllowed ref2
        | with_reducible exact readAllowed r3w
        | with_reducible exact readAllowed ref3
    · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b133]
  rw [ite_eq_right stop4] at h133
  have prior4 := Nat.le_of_not_gt stop4
  have found : matched m a i = 4 := Nat.le_antisymm (matched_le _ _ _) prior4
  simp only [ite_eq_left (matches_root.mp found)]
  refine ⟨s133,⟨h133,
    ((congrArg (fun x : Regs => x.get .rbx) w133).trans (((w129 .rbx (by decide)).trans (krbx_s123)))),
    ((congrArg (fun x : Regs => x.get .r12) w133).trans (((w129 .r12 (by decide)).trans (kr12_s123)))),
    ((congrArg (fun x : Regs => x.get .rbp) w133).trans (((w129 .rbp (by decide)).trans (krbp_s123)))),
    ((congrArg (fun x : Regs => x.get .r14) w133).trans (((w129 .r14 (by decide)).trans (kr14_s123)))),
    ((congrArg (fun x : Regs => x.get .r13) w133).trans (((w129 .r13 (by decide)).trans (kr13_s123))))⟩,?_,by unfold bytes;rw [b133]⟩
  constructor
  · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte];exact (((((((((((l79.join l88).join l91).join l98).join l101).join l104).join l109).join l113).join l119).join l123).join l129).join l133)
  · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed r0w
      | with_reducible exact readAllowed ref0
      | with_reducible exact readAllowed r1w
      | with_reducible exact readAllowed ref1
      | with_reducible exact readAllowed r2w
      | with_reducible exact readAllowed ref2
      | with_reducible exact readAllowed r3w
      | with_reducible exact readAllowed ref3
  · simp (config := {decide := true}) only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte,List.length_cons,List.length_nil]
  · intro x _;unfold bytes;rw [b133]

end Lantern.Proofs.X86_64.StorePrune
