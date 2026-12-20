import LanternProofs.X86_64.StorePrune.Piece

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


theorem runPositions {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f ≤ i) (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (live : keep m a f i) :
    ∃ t, Linked e m a f i (rank m a f i) t ∧
      Piece e a s t ([entry e 216 i216, entry e 219 i219, entry e 221 i221, entry e 226 i226, entry e 230 i230, entry e 232 (i232 e.pr), entry e 239 i239, entry e 242 (i242 e.pr), entry e 249 i249, entry e 252 i252, entry e 255 i255, entry e 262 i262, entry e 265 i265] ++ (if i = f then [] else [entry e 267 i267, entry e 271 i271])) ([rd (cell a i) 8] ++ (if i = f then [] else [rd (row a i+80) 8, rd (cell a (parent m a i)) 8])) 16 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8⟩ := start
  obtain ⟨s216,h216,l216,w216,m216⟩ := op216 ha h (False) (by
    rw [gr12,gr15,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b216 : s216.mem = s.mem := m216
  rw [ite_false] at h216
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  rw [remap,ite_eq_left hi,ite_eq_left live] at val
  unfold bytes at val
  obtain ⟨s221,h221,l221,v221,w221,m221⟩ := op221 ha h216 read (by rw [((congrArg (fun x : Regs => x.get .rbp) w216).trans (grbp)),((congrArg (fun x : Regs => x.get .r15) w216).trans (gr15))];exact cellAddr _ _)
  have g221v : s221.regs.get .rax = addr (rank m a f i) := by
    rw [v221,b216,val]
  have b221 : s221.mem = s.mem := ((m221).trans (b216))
  have sm : rank m a f i < missing := Nat.lt_of_le_of_lt (rank_le _ _ _ _) (Nat.lt_trans hi (counts he).1)
  obtain ⟨s226,h226,l226,w226,m226⟩ := op226 ha h221 (False) (by
    rw [g221v];exact iff_false_intro (fun bad => Nat.ne_of_lt sm ((addrEq (x:=rank m a f i) (p:=missing) (Nat.lt_trans sm (by decide)) (by decide)).mp bad)))
  have b226 : s226.mem = s.mem := ((m226).trans (b221))
  rw [ite_false] at h226
  have krbx_s226 := ((congrArg (fun x : Regs => x.get .rbx) w226).trans (((w221 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx))))))
  have kr12_s226 := ((congrArg (fun x : Regs => x.get .r12) w226).trans (((w221 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w216).trans (gr12))))))
  have krbp_s226 := ((congrArg (fun x : Regs => x.get .rbp) w226).trans (((w221 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w216).trans (grbp))))))
  have kr14_s226 := ((congrArg (fun x : Regs => x.get .r14) w226).trans (((w221 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w216).trans (gr14))))))
  have kr13_s226 := ((congrArg (fun x : Regs => x.get .r13) w226).trans (((w221 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w216).trans (gr13))))))
  have kr15_s226 := ((congrArg (fun x : Regs => x.get .r15) w226).trans (((w221 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w216).trans (gr15))))))
  have kr8_s226 := ((congrArg (fun x : Regs => x.get .r8) w226).trans (((w221 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w216).trans (gr8))))))
  have krax_s226 := ((congrArg (fun x : Regs => x.get .rax) w226).trans (g221v))
  have strd232 : (if e.pr = .mainnet then (576 : Val) else 328) = addr (stride a.preset) := by
    rw [ha.preset];cases a.preset <;> rfl
  obtain ⟨s232,h232,l232,v232,w232,m232⟩ := op232 ha h226
  have g232v : s232.regs.get .rsi = addr ((i) * stride a.preset) := by
    rw [v232,kr15_s226,strd232,multAddr]
  have b232 : s232.mem = s.mem := ((m232).trans (b226))
  obtain ⟨s239,h239,l239,v239,w239,m239⟩ := op239 ha h232
  have g239v : s239.regs.get .rsi = addr (row a (i)) := by
    rw [v239,g232v,((w232 .r14 (by decide)).trans (kr14_s226)),BitVec.add_comm,addAddr,row]
  have b239 : s239.mem = s.mem := ((m239).trans (b232))
  have strd242 : (if e.pr = .mainnet then (576 : Val) else 328) = addr (stride a.preset) := by
    rw [ha.preset];cases a.preset <;> rfl
  obtain ⟨s242,h242,l242,v242,w242,m242⟩ := op242 ha h239
  have g242v : s242.regs.get .rdi = addr ((rank m a f i) * stride a.preset) := by
    rw [v242,((w239 .rax (by decide)).trans (((w232 .rax (by decide)).trans (krax_s226)))),strd242,multAddr]
  have b242 : s242.mem = s.mem := ((m242).trans (b239))
  obtain ⟨s249,h249,l249,v249,w249,m249⟩ := op249 ha h242
  have g249v : s249.regs.get .rdi = addr (row a (rank m a f i)) := by
    rw [v249,g242v,((w242 .r14 (by decide)).trans (((w239 .r14 (by decide)).trans (((w232 .r14 (by decide)).trans (kr14_s226)))))),BitVec.add_comm,addAddr,row]
  have b249 : s249.mem = s.mem := ((m249).trans (b242))
  obtain ⟨s252,h252,l252,v252,w252,m252⟩ := op252 ha h249
  have g252v : s252.regs.get .r9 = addr (row a (rank m a f i)) := by
    rw [v252,g249v]
  have b252 : s252.mem = s.mem := ((m252).trans (b249))
  obtain ⟨s255,h255,l255,v255,w255,m255⟩ := op255 ha h252
  have b255 : s255.mem = s.mem := ((m255).trans (b252))
  have lt := Nat.lt_trans hi (blocksFit he)
  obtain ⟨s262,h262,l262,w262,m262⟩ := op262 ha h255 (i = f) (by
    rw [((w255 .r15 (by decide)).trans (((w252 .r15 (by decide)).trans (((w249 .r15 (by decide)).trans (((w242 .r15 (by decide)).trans (((w239 .r15 (by decide)).trans (((w232 .r15 (by decide)).trans (kr15_s226)))))))))))),((w255 .r13 (by decide)).trans (((w252 .r13 (by decide)).trans (((w249 .r13 (by decide)).trans (((w242 .r13 (by decide)).trans (((w239 .r13 (by decide)).trans (((w232 .r13 (by decide)).trans (kr13_s226))))))))))))];exact addrEq lt (Nat.lt_of_le_of_lt hf lt))
  have b262 : s262.mem = s.mem := ((m262).trans (b255))
  by_cases same : i = f
  · rw [ite_eq_left same] at h262
    have parentReg : s262.regs.get .rdx = addr (parentIndex m a f i) := by
      rw [parentIndex,ite_eq_left same];exact ((congrArg (fun x : Regs => x.get .rdx) w262).trans (v255))
    refine ⟨s262,⟨h262,
      ((congrArg (fun x : Regs => x.get .rbx) w262).trans (((w255 .rbx (by decide)).trans (((w252 .rbx (by decide)).trans (((w249 .rbx (by decide)).trans (((w242 .rbx (by decide)).trans (((w239 .rbx (by decide)).trans (((w232 .rbx (by decide)).trans (krbx_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r12) w262).trans (((w255 .r12 (by decide)).trans (((w252 .r12 (by decide)).trans (((w249 .r12 (by decide)).trans (((w242 .r12 (by decide)).trans (((w239 .r12 (by decide)).trans (((w232 .r12 (by decide)).trans (kr12_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .rbp) w262).trans (((w255 .rbp (by decide)).trans (((w252 .rbp (by decide)).trans (((w249 .rbp (by decide)).trans (((w242 .rbp (by decide)).trans (((w239 .rbp (by decide)).trans (((w232 .rbp (by decide)).trans (krbp_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r14) w262).trans (((w255 .r14 (by decide)).trans (((w252 .r14 (by decide)).trans (((w249 .r14 (by decide)).trans (((w242 .r14 (by decide)).trans (((w239 .r14 (by decide)).trans (((w232 .r14 (by decide)).trans (kr14_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r13) w262).trans (((w255 .r13 (by decide)).trans (((w252 .r13 (by decide)).trans (((w249 .r13 (by decide)).trans (((w242 .r13 (by decide)).trans (((w239 .r13 (by decide)).trans (((w232 .r13 (by decide)).trans (kr13_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r15) w262).trans (((w255 .r15 (by decide)).trans (((w252 .r15 (by decide)).trans (((w249 .r15 (by decide)).trans (((w242 .r15 (by decide)).trans (((w239 .r15 (by decide)).trans (((w232 .r15 (by decide)).trans (kr15_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r8) w262).trans (((w255 .r8 (by decide)).trans (((w252 .r8 (by decide)).trans (((w249 .r8 (by decide)).trans (((w242 .r8 (by decide)).trans (((w239 .r8 (by decide)).trans (((w232 .r8 (by decide)).trans (kr8_s226)))))))))))))),
      ((congrArg (fun x : Regs => x.get .r9) w262).trans (((w255 .r9 (by decide)).trans (g252v)))),
      parentReg,
      ((congrArg (fun x : Regs => x.get .rsi) w262).trans (((w255 .rsi (by decide)).trans (((w252 .rsi (by decide)).trans (((w249 .rsi (by decide)).trans (((w242 .rsi (by decide)).trans (g239v)))))))))),
      ((congrArg (fun x : Regs => x.get .rdi) w262).trans (((w255 .rdi (by decide)).trans (((w252 .rdi (by decide)).trans (g249v))))))⟩,?_,by unfold bytes;rw [b262]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same];exact (l216.join (l221.join (l226.join (l232.join (l239.join (l242.join (l249.join (l252.join (l255.join l262)))))))))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed read
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b262]
  rw [ite_eq_right same] at h262
  have pi := (parentLive he hi same live).2.1
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have pr := (cellWrite he ok (Nat.lt_trans pi hi)).toRead
  have parentWord : u64At (bytes s) (row a i+80) = parent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  have mapped := inv.entries _ (Nat.lt_trans pi hi)
  unfold bytes at parentWord mapped
  obtain ⟨s267,h267,l267,v267,w267,m267⟩ := op267 ha h262 rp (by rw [((congrArg (fun x : Regs => x.get .rsi) w262).trans (((w255 .rsi (by decide)).trans (((w252 .rsi (by decide)).trans (((w249 .rsi (by decide)).trans (((w242 .rsi (by decide)).trans (g239v))))))))))];exact addAddr _ 80)
  have g267v : s267.regs.get .rcx = addr (parent m a i) := by
    rw [v267,b262,parentWord]
  have b267 : s267.mem = s.mem := ((m267).trans (b262))
  obtain ⟨s271,h271,l271,v271,w271,m271⟩ := op271 ha h267 pr (by rw [((w267 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w262).trans (((w255 .rbp (by decide)).trans (((w252 .rbp (by decide)).trans (((w249 .rbp (by decide)).trans (((w242 .rbp (by decide)).trans (((w239 .rbp (by decide)).trans (((w232 .rbp (by decide)).trans (krbp_s226)))))))))))))))),g267v];exact cellAddr _ _)
  have g271v : s271.regs.get .rdx = addr (remap m a f (parent m a i)) := by
    rw [v271,b267,mapped]
  have b271 : s271.mem = s.mem := ((m271).trans (b267))
  have parentReg : s271.regs.get .rdx = addr (parentIndex m a f i) := by
    rw [parentIndex,ite_eq_right same];exact g271v
  refine ⟨s271,⟨h271,
    ((w271 .rbx (by decide)).trans (((w267 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w262).trans (((w255 .rbx (by decide)).trans (((w252 .rbx (by decide)).trans (((w249 .rbx (by decide)).trans (((w242 .rbx (by decide)).trans (((w239 .rbx (by decide)).trans (((w232 .rbx (by decide)).trans (krbx_s226)))))))))))))))))),
    ((w271 .r12 (by decide)).trans (((w267 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w262).trans (((w255 .r12 (by decide)).trans (((w252 .r12 (by decide)).trans (((w249 .r12 (by decide)).trans (((w242 .r12 (by decide)).trans (((w239 .r12 (by decide)).trans (((w232 .r12 (by decide)).trans (kr12_s226)))))))))))))))))),
    ((w271 .rbp (by decide)).trans (((w267 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w262).trans (((w255 .rbp (by decide)).trans (((w252 .rbp (by decide)).trans (((w249 .rbp (by decide)).trans (((w242 .rbp (by decide)).trans (((w239 .rbp (by decide)).trans (((w232 .rbp (by decide)).trans (krbp_s226)))))))))))))))))),
    ((w271 .r14 (by decide)).trans (((w267 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w262).trans (((w255 .r14 (by decide)).trans (((w252 .r14 (by decide)).trans (((w249 .r14 (by decide)).trans (((w242 .r14 (by decide)).trans (((w239 .r14 (by decide)).trans (((w232 .r14 (by decide)).trans (kr14_s226)))))))))))))))))),
    ((w271 .r13 (by decide)).trans (((w267 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w262).trans (((w255 .r13 (by decide)).trans (((w252 .r13 (by decide)).trans (((w249 .r13 (by decide)).trans (((w242 .r13 (by decide)).trans (((w239 .r13 (by decide)).trans (((w232 .r13 (by decide)).trans (kr13_s226)))))))))))))))))),
    ((w271 .r15 (by decide)).trans (((w267 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w262).trans (((w255 .r15 (by decide)).trans (((w252 .r15 (by decide)).trans (((w249 .r15 (by decide)).trans (((w242 .r15 (by decide)).trans (((w239 .r15 (by decide)).trans (((w232 .r15 (by decide)).trans (kr15_s226)))))))))))))))))),
    ((w271 .r8 (by decide)).trans (((w267 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w262).trans (((w255 .r8 (by decide)).trans (((w252 .r8 (by decide)).trans (((w249 .r8 (by decide)).trans (((w242 .r8 (by decide)).trans (((w239 .r8 (by decide)).trans (((w232 .r8 (by decide)).trans (kr8_s226)))))))))))))))))),
    ((w271 .r9 (by decide)).trans (((w267 .r9 (by decide)).trans (((congrArg (fun x : Regs => x.get .r9) w262).trans (((w255 .r9 (by decide)).trans (g252v)))))))),
    parentReg,
    ((w271 .rsi (by decide)).trans (((w267 .rsi (by decide)).trans (((congrArg (fun x : Regs => x.get .rsi) w262).trans (((w255 .rsi (by decide)).trans (((w252 .rsi (by decide)).trans (((w249 .rsi (by decide)).trans (((w242 .rsi (by decide)).trans (g239v)))))))))))))),
    ((w271 .rdi (by decide)).trans (((w267 .rdi (by decide)).trans (((congrArg (fun x : Regs => x.get .rdi) w262).trans (((w255 .rdi (by decide)).trans (((w252 .rdi (by decide)).trans (g249v))))))))))⟩,?_,by unfold bytes;rw [b271]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same];exact (l216.join (l221.join (l226.join (l232.join (l239.join (l242.join (l249.join (l252.join (l255.join (l262.join (l267.join l271)))))))))))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed read
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b271]

end Lantern.Proofs.X86_64.StorePrune
