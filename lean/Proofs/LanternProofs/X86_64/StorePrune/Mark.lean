import LanternProofs.X86_64.StorePrune.Compare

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
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runMark {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f < a.blocks) (hi : i < a.blocks) (start : (backend e m a).marking f i s)
    (inv : Mapping m (bytes s) a f i) :
    ∃ t, (backend e m a).marking f (i+1) t ∧ Block e a s t [mark m a f i] 25 ∧
      Stored (bytes s) (bytes t) (cell a i) 8 (remap m a f i) := by
  have ri := cellWrite he ok hi
  have lt := Nat.lt_trans hi (blocksFit he)
  have ft := Nat.lt_trans hf (blocksFit he)
  have bound := remapFit (f:=f) he hi
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8⟩ := start
  obtain ⟨s145,h145,l145,w145,m145⟩ := op145 ha h (False) (by
    rw [gr12,gr15,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b145 : s145.mem = s.mem := m145
  rw [ite_false] at h145
  obtain ⟨s150,h150,l150,v150,w150,m150⟩ := op150 ha h145
  have b150 : s150.mem = s.mem := ((m150).trans (b145))
  obtain ⟨s157,h157,l157,w157,m157,same⟩ := op157 ha h150 (i < f) (by
    rw [((w150 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w145).trans (gr15)))),((w150 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13)))),asNat lt,asNat ft])
  have b157 : s157.mem = s.mem := ((m157).trans (b150))
  by_cases early : i < f
  · rw [ite_eq_left early] at h157
    have live : keep m a f i = false := by
      exact earlier he hi early
    have krbx_s157 := ((congrArg (fun x : Regs => x.get .rbx) w157).trans (((w150 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w145).trans (grbx))))))
    have kr12_s157 := ((congrArg (fun x : Regs => x.get .r12) w157).trans (((w150 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w145).trans (gr12))))))
    have krbp_s157 := ((congrArg (fun x : Regs => x.get .rbp) w157).trans (((w150 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w145).trans (grbp))))))
    have kr14_s157 := ((congrArg (fun x : Regs => x.get .r14) w157).trans (((w150 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w145).trans (gr14))))))
    have kr13_s157 := ((congrArg (fun x : Regs => x.get .r13) w157).trans (((w150 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13))))))
    have kr15_s157 := ((congrArg (fun x : Regs => x.get .r15) w157).trans (((w150 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w145).trans (gr15))))))
    have kr8_s157 := ((congrArg (fun x : Regs => x.get .r8) w157).trans (((w150 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w145).trans (gr8))))))
    have krax_s157 := ((congrArg (fun x : Regs => x.get .rax) w157).trans (v150))
    obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h157 ri (by rw [krbp_s157,kr15_s157];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact krax_s157)
    unfold bytes at write;rw [b157] at write
    obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
    have g208v : s208.regs.get .r15 = addr (i+1) := by
      rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (kr15_s157)),incAddr]
    have b208 : s208.mem = s203.mem := m208
    obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
    have b211 : s211.mem = s203.mem := ((m211).trans (b208))
    have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (kr8_s157))))))
    have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b211];exact write
    refine ⟨s211,⟨h211,
      ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (krbx_s157)))))),
      ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (kr12_s157)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (krbp_s157)))))),
      ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (kr14_s157)))))),
      ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (kr13_s157)))))),
      ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early];exact (l145.join (l150.join (l157.join (l203.join (l208.join l211)))))
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right early] at h157
  obtain ⟨s162,h162,l162,w162,m162⟩ := op162 ha h157 (i = f) (by
    rw [same,((w150 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w145).trans (gr15)))),((w150 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13))))];exact addrEq lt ft)
  have b162 : s162.mem = s.mem := ((m162).trans (b157))
  by_cases eqf : i = f
  · rw [ite_eq_left eqf] at h162
    have live : keep m a f i = true := by
      rw [keep_step he hi,ite_eq_left eqf]
    have krbx_s162 := ((congrArg (fun x : Regs => x.get .rbx) w162).trans (((congrArg (fun x : Regs => x.get .rbx) w157).trans (((w150 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w145).trans (grbx))))))))
    have kr12_s162 := ((congrArg (fun x : Regs => x.get .r12) w162).trans (((congrArg (fun x : Regs => x.get .r12) w157).trans (((w150 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w145).trans (gr12))))))))
    have krbp_s162 := ((congrArg (fun x : Regs => x.get .rbp) w162).trans (((congrArg (fun x : Regs => x.get .rbp) w157).trans (((w150 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w145).trans (grbp))))))))
    have kr14_s162 := ((congrArg (fun x : Regs => x.get .r14) w162).trans (((congrArg (fun x : Regs => x.get .r14) w157).trans (((w150 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w145).trans (gr14))))))))
    have kr13_s162 := ((congrArg (fun x : Regs => x.get .r13) w162).trans (((congrArg (fun x : Regs => x.get .r13) w157).trans (((w150 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13))))))))
    have kr15_s162 := ((congrArg (fun x : Regs => x.get .r15) w162).trans (((congrArg (fun x : Regs => x.get .r15) w157).trans (((w150 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w145).trans (gr15))))))))
    have kr8_s162 := ((congrArg (fun x : Regs => x.get .r8) w162).trans (((congrArg (fun x : Regs => x.get .r8) w157).trans (((w150 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w145).trans (gr8))))))))
    have krax_s162 := ((congrArg (fun x : Regs => x.get .rax) w162).trans (((congrArg (fun x : Regs => x.get .rax) w157).trans (v150))))
    obtain ⟨s197,h197,l197,v197,w197,m197⟩ := op197 ha h162
    have g197v : s197.regs.get .rax = addr (rank m a f i) := by
      rw [v197,kr8_s162]
    have b197 : s197.mem = s.mem := ((m197).trans (b162))
    obtain ⟨s200,h200,l200,v200,w200,m200⟩ := op200 ha h197
    have g200v : s200.regs.get .r8 = addr (rank m a f i+1) := by
      rw [v200,((w197 .r8 (by decide)).trans (kr8_s162)),incAddr]
    have b200 : s200.mem = s.mem := ((m200).trans (b197))
    obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h200 ri (by rw [((w200 .rbp (by decide)).trans (((w197 .rbp (by decide)).trans (krbp_s162)))),((w200 .r15 (by decide)).trans (((w197 .r15 (by decide)).trans (kr15_s162))))];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200 .rax (by decide)).trans (g197v)))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
    have g208v : s208.regs.get .r15 = addr (i+1) := by
      rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (((w200 .r15 (by decide)).trans (((w197 .r15 (by decide)).trans (kr15_s162)))))),incAddr]
    have b208 : s208.mem = s203.mem := m208
    obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
    have b211 : s211.mem = s203.mem := ((m211).trans (b208))
    have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (g200v))))))
    have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b211];exact write
    refine ⟨s211,⟨h211,
      ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (((w200 .rbx (by decide)).trans (((w197 .rbx (by decide)).trans (krbx_s162)))))))))),
      ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (((w200 .r12 (by decide)).trans (((w197 .r12 (by decide)).trans (kr12_s162)))))))))),
      ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (((w200 .rbp (by decide)).trans (((w197 .rbp (by decide)).trans (krbp_s162)))))))))),
      ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (((w200 .r14 (by decide)).trans (((w197 .r14 (by decide)).trans (kr14_s162)))))))))),
      ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (((w200 .r13 (by decide)).trans (((w197 .r13 (by decide)).trans (kr13_s162)))))))))),
      ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf];exact (l145.join (l150.join (l157.join (l162.join (l197.join (l200.join (l203.join (l208.join l211))))))))
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right eqf] at h162
  have krbx_s162 := ((congrArg (fun x : Regs => x.get .rbx) w162).trans (((congrArg (fun x : Regs => x.get .rbx) w157).trans (((w150 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w145).trans (grbx))))))))
  have kr12_s162 := ((congrArg (fun x : Regs => x.get .r12) w162).trans (((congrArg (fun x : Regs => x.get .r12) w157).trans (((w150 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w145).trans (gr12))))))))
  have krbp_s162 := ((congrArg (fun x : Regs => x.get .rbp) w162).trans (((congrArg (fun x : Regs => x.get .rbp) w157).trans (((w150 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w145).trans (grbp))))))))
  have kr14_s162 := ((congrArg (fun x : Regs => x.get .r14) w162).trans (((congrArg (fun x : Regs => x.get .r14) w157).trans (((w150 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w145).trans (gr14))))))))
  have kr13_s162 := ((congrArg (fun x : Regs => x.get .r13) w162).trans (((congrArg (fun x : Regs => x.get .r13) w157).trans (((w150 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w145).trans (gr13))))))))
  have kr15_s162 := ((congrArg (fun x : Regs => x.get .r15) w162).trans (((congrArg (fun x : Regs => x.get .r15) w157).trans (((w150 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w145).trans (gr15))))))))
  have kr8_s162 := ((congrArg (fun x : Regs => x.get .r8) w162).trans (((congrArg (fun x : Regs => x.get .r8) w157).trans (((w150 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w145).trans (gr8))))))))
  have krax_s162 := ((congrArg (fun x : Regs => x.get .rax) w162).trans (((congrArg (fun x : Regs => x.get .rax) w157).trans (v150))))
  have strd164 : (if e.pr = .mainnet then (576 : Val) else 328) = addr (stride a.preset) := by
    rw [ha.preset];cases a.preset <;> rfl
  obtain ⟨s164,h164,l164,v164,w164,m164⟩ := op164 ha h162
  have g164v : s164.regs.get .rdi = addr ((i) * stride a.preset) := by
    rw [v164,kr15_s162,strd164,multAddr]
  have b164 : s164.mem = s.mem := ((m164).trans (b162))
  obtain ⟨s171,h171,l171,v171,w171,m171⟩ := op171 ha h164
  have g171v : s171.regs.get .rdi = addr (row a (i)) := by
    rw [v171,g164v,((w164 .r14 (by decide)).trans (kr14_s162)),BitVec.add_comm,addAddr,row]
  have b171 : s171.mem = s.mem := ((m171).trans (b164))
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have val : u64At (bytes s) (row a i+80) = parent m a i :=
    wordEq rp.fit (fun q hq => inv.store _ ((rowWord he hi (p:=80) (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)).2.2 _ hq))
  unfold bytes at val
  obtain ⟨s174,h174,l174,v174,w174,m174⟩ := op174 ha h171 rp (by rw [g171v];exact addAddr _ 80)
  have g174v : s174.regs.get .rcx = addr (parent m a i) := by
    rw [v174,b171,val]
  have b174 : s174.mem = s.mem := ((m174).trans (b171))
  have plt : parent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨s178,h178,l178,w178,m178⟩ := op178 ha h174 (parent m a i = missing) (by
    rw [g174v];exact addrEq plt (by decide))
  have b178 : s178.mem = s.mem := ((m178).trans (b174))
  by_cases miss : parent m a i = missing
  · rw [ite_eq_left miss] at h178
    have live : keep m a f i = false := by
      rw [keep_step he hi,ite_eq_right eqf,ite_eq_left miss]
    have krbx_s178 := ((congrArg (fun x : Regs => x.get .rbx) w178).trans (((w174 .rbx (by decide)).trans (((w171 .rbx (by decide)).trans (((w164 .rbx (by decide)).trans (krbx_s162))))))))
    have kr12_s178 := ((congrArg (fun x : Regs => x.get .r12) w178).trans (((w174 .r12 (by decide)).trans (((w171 .r12 (by decide)).trans (((w164 .r12 (by decide)).trans (kr12_s162))))))))
    have krbp_s178 := ((congrArg (fun x : Regs => x.get .rbp) w178).trans (((w174 .rbp (by decide)).trans (((w171 .rbp (by decide)).trans (((w164 .rbp (by decide)).trans (krbp_s162))))))))
    have kr14_s178 := ((congrArg (fun x : Regs => x.get .r14) w178).trans (((w174 .r14 (by decide)).trans (((w171 .r14 (by decide)).trans (((w164 .r14 (by decide)).trans (kr14_s162))))))))
    have kr13_s178 := ((congrArg (fun x : Regs => x.get .r13) w178).trans (((w174 .r13 (by decide)).trans (((w171 .r13 (by decide)).trans (((w164 .r13 (by decide)).trans (kr13_s162))))))))
    have kr15_s178 := ((congrArg (fun x : Regs => x.get .r15) w178).trans (((w174 .r15 (by decide)).trans (((w171 .r15 (by decide)).trans (((w164 .r15 (by decide)).trans (kr15_s162))))))))
    have kr8_s178 := ((congrArg (fun x : Regs => x.get .r8) w178).trans (((w174 .r8 (by decide)).trans (((w171 .r8 (by decide)).trans (((w164 .r8 (by decide)).trans (kr8_s162))))))))
    have krax_s178 := ((congrArg (fun x : Regs => x.get .rax) w178).trans (((w174 .rax (by decide)).trans (((w171 .rax (by decide)).trans (((w164 .rax (by decide)).trans (krax_s162))))))))
    obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h178 ri (by rw [krbp_s178,kr15_s178];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact krax_s178)
    unfold bytes at write;rw [b178] at write
    obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
    have g208v : s208.regs.get .r15 = addr (i+1) := by
      rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (kr15_s178)),incAddr]
    have b208 : s208.mem = s203.mem := m208
    obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
    have b211 : s211.mem = s203.mem := ((m211).trans (b208))
    have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (kr8_s178))))))
    have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b211];exact write
    refine ⟨s211,⟨h211,
      ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (krbx_s178)))))),
      ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (kr12_s178)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (krbp_s178)))))),
      ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (kr14_s178)))))),
      ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (kr13_s178)))))),
      ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss];exact (l145.join (l150.join (l157.join (l162.join (l164.join (l171.join (l174.join (l178.join (l203.join (l208.join l211))))))))))
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right miss] at h178
  have pi := (he.order i hi).resolve_left miss
  have pn := Nat.lt_trans pi hi
  have recur : keep m a f i = keep m a f (parent m a i) := by rw [keep_step he hi,ite_eq_right eqf,ite_eq_right miss]
  obtain ⟨s184,h184,l184,w184,m184⟩ := op184 ha h178 (parent m a i < f) (by
    rw [((congrArg (fun x : Regs => x.get .rcx) w178).trans (g174v)),((congrArg (fun x : Regs => x.get .r13) w178).trans (((w174 .r13 (by decide)).trans (((w171 .r13 (by decide)).trans (((w164 .r13 (by decide)).trans (kr13_s162)))))))),asNat plt,asNat ft])
  have b184 : s184.mem = s.mem := ((m184).trans (b178))
  by_cases low : parent m a i < f
  · rw [ite_eq_left low] at h184
    have live : keep m a f i = false := by
      rw [recur,earlier he pn low]
    have krbx_s184 := ((congrArg (fun x : Regs => x.get .rbx) w184).trans (((congrArg (fun x : Regs => x.get .rbx) w178).trans (((w174 .rbx (by decide)).trans (((w171 .rbx (by decide)).trans (((w164 .rbx (by decide)).trans (krbx_s162))))))))))
    have kr12_s184 := ((congrArg (fun x : Regs => x.get .r12) w184).trans (((congrArg (fun x : Regs => x.get .r12) w178).trans (((w174 .r12 (by decide)).trans (((w171 .r12 (by decide)).trans (((w164 .r12 (by decide)).trans (kr12_s162))))))))))
    have krbp_s184 := ((congrArg (fun x : Regs => x.get .rbp) w184).trans (((congrArg (fun x : Regs => x.get .rbp) w178).trans (((w174 .rbp (by decide)).trans (((w171 .rbp (by decide)).trans (((w164 .rbp (by decide)).trans (krbp_s162))))))))))
    have kr14_s184 := ((congrArg (fun x : Regs => x.get .r14) w184).trans (((congrArg (fun x : Regs => x.get .r14) w178).trans (((w174 .r14 (by decide)).trans (((w171 .r14 (by decide)).trans (((w164 .r14 (by decide)).trans (kr14_s162))))))))))
    have kr13_s184 := ((congrArg (fun x : Regs => x.get .r13) w184).trans (((congrArg (fun x : Regs => x.get .r13) w178).trans (((w174 .r13 (by decide)).trans (((w171 .r13 (by decide)).trans (((w164 .r13 (by decide)).trans (kr13_s162))))))))))
    have kr15_s184 := ((congrArg (fun x : Regs => x.get .r15) w184).trans (((congrArg (fun x : Regs => x.get .r15) w178).trans (((w174 .r15 (by decide)).trans (((w171 .r15 (by decide)).trans (((w164 .r15 (by decide)).trans (kr15_s162))))))))))
    have kr8_s184 := ((congrArg (fun x : Regs => x.get .r8) w184).trans (((congrArg (fun x : Regs => x.get .r8) w178).trans (((w174 .r8 (by decide)).trans (((w171 .r8 (by decide)).trans (((w164 .r8 (by decide)).trans (kr8_s162))))))))))
    have krax_s184 := ((congrArg (fun x : Regs => x.get .rax) w184).trans (((congrArg (fun x : Regs => x.get .rax) w178).trans (((w174 .rax (by decide)).trans (((w171 .rax (by decide)).trans (((w164 .rax (by decide)).trans (krax_s162))))))))))
    obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h184 ri (by rw [krbp_s184,kr15_s184];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact krax_s184)
    unfold bytes at write;rw [b184] at write
    obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
    have g208v : s208.regs.get .r15 = addr (i+1) := by
      rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (kr15_s184)),incAddr]
    have b208 : s208.mem = s203.mem := m208
    obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
    have b211 : s211.mem = s203.mem := ((m211).trans (b208))
    have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (kr8_s184))))))
    have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b211];exact write
    refine ⟨s211,⟨h211,
      ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (krbx_s184)))))),
      ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (kr12_s184)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (krbp_s184)))))),
      ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (kr14_s184)))))),
      ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (kr13_s184)))))),
      ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low];exact (l145.join (l150.join (l157.join (l162.join (l164.join (l171.join (l174.join (l178.join (l184.join (l203.join (l208.join l211)))))))))))
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right low] at h184
  have krbx_s184 := ((congrArg (fun x : Regs => x.get .rbx) w184).trans (((congrArg (fun x : Regs => x.get .rbx) w178).trans (((w174 .rbx (by decide)).trans (((w171 .rbx (by decide)).trans (((w164 .rbx (by decide)).trans (krbx_s162))))))))))
  have kr12_s184 := ((congrArg (fun x : Regs => x.get .r12) w184).trans (((congrArg (fun x : Regs => x.get .r12) w178).trans (((w174 .r12 (by decide)).trans (((w171 .r12 (by decide)).trans (((w164 .r12 (by decide)).trans (kr12_s162))))))))))
  have krbp_s184 := ((congrArg (fun x : Regs => x.get .rbp) w184).trans (((congrArg (fun x : Regs => x.get .rbp) w178).trans (((w174 .rbp (by decide)).trans (((w171 .rbp (by decide)).trans (((w164 .rbp (by decide)).trans (krbp_s162))))))))))
  have kr14_s184 := ((congrArg (fun x : Regs => x.get .r14) w184).trans (((congrArg (fun x : Regs => x.get .r14) w178).trans (((w174 .r14 (by decide)).trans (((w171 .r14 (by decide)).trans (((w164 .r14 (by decide)).trans (kr14_s162))))))))))
  have kr13_s184 := ((congrArg (fun x : Regs => x.get .r13) w184).trans (((congrArg (fun x : Regs => x.get .r13) w178).trans (((w174 .r13 (by decide)).trans (((w171 .r13 (by decide)).trans (((w164 .r13 (by decide)).trans (kr13_s162))))))))))
  have kr15_s184 := ((congrArg (fun x : Regs => x.get .r15) w184).trans (((congrArg (fun x : Regs => x.get .r15) w178).trans (((w174 .r15 (by decide)).trans (((w171 .r15 (by decide)).trans (((w164 .r15 (by decide)).trans (kr15_s162))))))))))
  have kr8_s184 := ((congrArg (fun x : Regs => x.get .r8) w184).trans (((congrArg (fun x : Regs => x.get .r8) w178).trans (((w174 .r8 (by decide)).trans (((w171 .r8 (by decide)).trans (((w164 .r8 (by decide)).trans (kr8_s162))))))))))
  have krax_s184 := ((congrArg (fun x : Regs => x.get .rax) w184).trans (((congrArg (fun x : Regs => x.get .rax) w178).trans (((w174 .rax (by decide)).trans (((w171 .rax (by decide)).trans (((w164 .rax (by decide)).trans (krax_s162))))))))))
  have krcx_s184 := ((congrArg (fun x : Regs => x.get .rcx) w184).trans (((congrArg (fun x : Regs => x.get .rcx) w178).trans (g174v))))
  have pr := (cellWrite he ok pn).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s189,h189,l189,w189,m189⟩ := op189 ha h184 pr (by rw [krbp_s184,krcx_s184];exact cellAddr _ _) (remap m a f (parent m a i) = missing) (by
    rw [b184,mapped];exact addrEq (remapFit he pn) (by decide))
  have b189 : s189.mem = s.mem := ((m189).trans (b184))
  by_cases gone : remap m a f (parent m a i) = missing
  · rw [ite_eq_left gone] at h189
    have live : keep m a f i = false := by
      rw [recur];exact Bool.eq_false_iff.mpr (fun hl => (remap_live he pn).mpr hl gone)
    have krbx_s189 := ((congrArg (fun x : Regs => x.get .rbx) w189).trans (krbx_s184))
    have kr12_s189 := ((congrArg (fun x : Regs => x.get .r12) w189).trans (kr12_s184))
    have krbp_s189 := ((congrArg (fun x : Regs => x.get .rbp) w189).trans (krbp_s184))
    have kr14_s189 := ((congrArg (fun x : Regs => x.get .r14) w189).trans (kr14_s184))
    have kr13_s189 := ((congrArg (fun x : Regs => x.get .r13) w189).trans (kr13_s184))
    have kr15_s189 := ((congrArg (fun x : Regs => x.get .r15) w189).trans (kr15_s184))
    have kr8_s189 := ((congrArg (fun x : Regs => x.get .r8) w189).trans (kr8_s184))
    have krax_s189 := ((congrArg (fun x : Regs => x.get .rax) w189).trans (krax_s184))
    obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h189 ri (by rw [krbp_s189,kr15_s189];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact krax_s189)
    unfold bytes at write;rw [b189] at write
    obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
    have g208v : s208.regs.get .r15 = addr (i+1) := by
      rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (kr15_s189)),incAddr]
    have b208 : s208.mem = s203.mem := m208
    obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
    have b211 : s211.mem = s203.mem := ((m211).trans (b208))
    have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (kr8_s189))))))
    have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b211];exact write
    refine ⟨s211,⟨h211,
      ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (krbx_s189)))))),
      ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (kr12_s189)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (krbp_s189)))))),
      ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (kr14_s189)))))),
      ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (kr13_s189)))))),
      ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l145.join (l150.join (l157.join (l162.join (l164.join (l171.join (l174.join (l178.join (l184.join (l189.join (l203.join (l208.join l211))))))))))))
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rp
        | with_reducible exact readAllowed pr
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right gone] at h189
  have live : keep m a f i = true := by
    rw [recur];exact (remap_live he pn).mp gone
  have krbx_s189 := ((congrArg (fun x : Regs => x.get .rbx) w189).trans (krbx_s184))
  have kr12_s189 := ((congrArg (fun x : Regs => x.get .r12) w189).trans (kr12_s184))
  have krbp_s189 := ((congrArg (fun x : Regs => x.get .rbp) w189).trans (krbp_s184))
  have kr14_s189 := ((congrArg (fun x : Regs => x.get .r14) w189).trans (kr14_s184))
  have kr13_s189 := ((congrArg (fun x : Regs => x.get .r13) w189).trans (kr13_s184))
  have kr15_s189 := ((congrArg (fun x : Regs => x.get .r15) w189).trans (kr15_s184))
  have kr8_s189 := ((congrArg (fun x : Regs => x.get .r8) w189).trans (kr8_s184))
  have krax_s189 := ((congrArg (fun x : Regs => x.get .rax) w189).trans (krax_s184))
  obtain ⟨s197,h197,l197,v197,w197,m197⟩ := op197 ha h189
  have g197v : s197.regs.get .rax = addr (rank m a f i) := by
    rw [v197,kr8_s189]
  have b197 : s197.mem = s.mem := ((m197).trans (b189))
  obtain ⟨s200,h200,l200,v200,w200,m200⟩ := op200 ha h197
  have g200v : s200.regs.get .r8 = addr (rank m a f i+1) := by
    rw [v200,((w197 .r8 (by decide)).trans (kr8_s189)),incAddr]
  have b200 : s200.mem = s.mem := ((m200).trans (b197))
  obtain ⟨s203,h203,l203,w203,write⟩ := op203 ha h200 ri (by rw [((w200 .rbp (by decide)).trans (((w197 .rbp (by decide)).trans (krbp_s189)))),((w200 .r15 (by decide)).trans (((w197 .r15 (by decide)).trans (kr15_s189))))];exact cellAddr _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200 .rax (by decide)).trans (g197v)))
  unfold bytes at write;rw [b200] at write
  obtain ⟨s208,h208,l208,v208,w208,m208⟩ := op208 ha h203
  have g208v : s208.regs.get .r15 = addr (i+1) := by
    rw [v208,((congrArg (fun x : Regs => x.get .r15) w203).trans (((w200 .r15 (by decide)).trans (((w197 .r15 (by decide)).trans (kr15_s189)))))),incAddr]
  have b208 : s208.mem = s203.mem := m208
  obtain ⟨s211,h211,l211,w211,m211⟩ := op211 ha h208
  have b211 : s211.mem = s203.mem := ((m211).trans (b208))
  have nextRank : s211.regs.get .r8 = addr (rank m a f (i+1)) := by
    rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((congrArg (fun x : Regs => x.get .r8) w211).trans (((w208 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w203).trans (g200v))))))
  have wrote : Stored (bytes s) (bytes s211) (cell a i) 8 (remap m a f i) := by
    unfold bytes;rw [b211];exact write
  refine ⟨s211,⟨h211,
    ((congrArg (fun x : Regs => x.get .rbx) w211).trans (((w208 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w203).trans (((w200 .rbx (by decide)).trans (((w197 .rbx (by decide)).trans (krbx_s189)))))))))),
    ((congrArg (fun x : Regs => x.get .r12) w211).trans (((w208 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w203).trans (((w200 .r12 (by decide)).trans (((w197 .r12 (by decide)).trans (kr12_s189)))))))))),
    ((congrArg (fun x : Regs => x.get .rbp) w211).trans (((w208 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w203).trans (((w200 .rbp (by decide)).trans (((w197 .rbp (by decide)).trans (krbp_s189)))))))))),
    ((congrArg (fun x : Regs => x.get .r14) w211).trans (((w208 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w203).trans (((w200 .r14 (by decide)).trans (((w197 .r14 (by decide)).trans (kr14_s189)))))))))),
    ((congrArg (fun x : Regs => x.get .r13) w211).trans (((w208 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w203).trans (((w200 .r13 (by decide)).trans (((w197 .r13 (by decide)).trans (kr13_s189)))))))))),
    ((congrArg (fun x : Regs => x.get .r15) w211).trans (g208v)),
    nextRank⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l145.join (l150.join (l157.join (l162.join (l164.join (l171.join (l174.join (l178.join (l184.join (l189.join (l197.join (l200.join (l203.join (l208.join l211))))))))))))))
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
      | with_reducible exact writeAllowed ri
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low,List.length_cons,List.length_nil];decide
  · exact keepBytes ri wrote

end Lantern.Proofs.X86_64.StorePrune
