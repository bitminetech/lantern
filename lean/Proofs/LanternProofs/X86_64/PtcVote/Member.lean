import LanternProofs.X86_64.PtcVote.Edits

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}

def hitPath (e : Env) (m : Memory) (a : Args) (i : Nat) :=
  if member m a i = key m a then
    [(e.base+addr (off a.preset 35), op35), (e.base+addr (off a.preset 38), op38), (e.base+addr (off a.preset 41), op41)] ++ (if record m a = 0 then [] else edits e m a)
  else []

def hitData (m : Memory) (a : Args) (i : Nat) :=
  if member m a i = key m a ∧ record m a ≠ 0 then editData m a i else []

theorem hit (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Ready e m a i (count m a i) s (off a.preset 35)) (prog : Progress m a s.mem.read i)
    (same : member m a i = key m a) :
    ∃ t, Ready e m a i (count m a (i+1)) t (off a.preset 101) ∧ Progress m a t.mem.read (i+1) ∧
      Chain e m a s t (hitPath e m a i) (hitData m a i) := by
  obtain ⟨u,eq⟩ : ∃ u, u = step op35 s := ⟨_,rfl⟩
  obtain ⟨H,val,reg⟩ := incStep .rax h.live eq (.inl rfl)
  have hu : Ready e m a i (count m a (i+1)) u (off a.preset 38) := by
    refine ⟨?_,H.self,by rw [H.memory];exact h.code⟩
    have cnt : u.regs.get .rax = addr (count m a (i+1)) := by
      rw [val,h.total,countStep _ _ hi,ite_eq_left same];exact (BitVec.ofNat_add ..).symm
    constructor <;> simp (config := {decide := true}) only [cnt,reg,h.node,h.ptc,h.validator,h.present,h.available,h.record,h.ix,h.total,h.out]

  obtain ⟨v,hv,mem,pre⟩ := testZero (k := off a.preset 101) ha hu .r9 (record m a)
    (GetBalanceAfterWithdrawals.u64At_lt _ _) hu.record 58 (enc38 _) (enc41 _)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have pv : Progress m a v.mem.read i := by rw [mem,H.memory];exact prog
  have first : Chain e m a s v [(e.base+addr (off a.preset 35),op35),
      (e.base+addr (off a.preset 38),op38),(e.base+addr (off a.preset 41),op41)] [] := by
    intro l xs tail
    exact prepend ha h.live h.code (enc35 _).1 (enc35 _).2 eq rfl rfl rfl (items := []) rfl (pre _ _ tail)
  by_cases no : record m a = 0
  · rw [ite_eq_left no] at hv
    simp only [hitPath,hitData,same,no,↓reduceIte,ne_eq,not_true_eq_false,and_false,List.append_nil]
    exact ⟨v,hv,pv.skip (.inr no),first⟩
  · rw [ite_eq_right no] at hv
    obtain ⟨t,ht,pt,c⟩ := updateFields he ha hi hv pv same no
    simp only [hitPath,hitData,same,no,↓reduceIte,ne_eq,not_false_eq_true,and_self]
    exact ⟨t,ht,pt,fun _ _ tail => first _ _ (c _ _ tail)⟩

theorem memberRun (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Ready e m a i (count m a i) s (off a.preset 29)) (prog : Progress m a s.mem.read i) :
    ∃ t, Ready e m a i (count m a (i+1)) t (off a.preset 101) ∧ Progress m a t.mem.read (i+1) ∧
      Chain e m a s t ([(e.base+addr (off a.preset 29), op29), (e.base+addr (off a.preset 33), op33)] ++ hitPath e m a i)
        (⟨false,addr (a.ptc+i*8),8⟩ :: hitData m a i) := by
  obtain ⟨u,eq⟩ : ∃ u, u = step op29 s := ⟨_,rfl⟩
  obtain ⟨H,reg,flag,acc⟩ := compareMember he hi h prog eq
  obtain ⟨v,ev⟩ : ∃ v, v = step op33 u := ⟨_,rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [H.memory];exact h.code
  obtain ⟨V,regs⟩ := jump (j := off a.preset 101) H.self code .ne 66 ev
    (member m a i ≠ key m a) flag (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have hv : Ready e m a i (count m a i) v
      (if member m a i ≠ key m a then off a.preset 101 else off a.preset 35) :=
    ⟨h.toValues.ofRegs (regs.trans reg),V.self,by rw [V.memory];exact code⟩
  have pv : Progress m a v.mem.read i := by rw [V.memory,H.memory];exact prog
  have first : Chain e m a s v [(e.base+addr (off a.preset 29), op29), (e.base+addr (off a.preset 33), op33)] [⟨false,addr (a.ptc+i*8),8⟩] := by
    intro l xs tail
    have c := prepend ha H code (enc33 _).1 (enc33 _).2 ev rfl rfl rfl (items := []) rfl tail
    exact prepend ha h.live h.code (enc29 _).1 (enc29 _).2 eq rfl rfl rfl acc c
  by_cases same : member m a i = key m a
  · rw [ite_eq_right (show ¬member m a i ≠ key m a from fun ne => ne same)] at hv
    obtain ⟨t,ht,pt,c⟩ := hit he ha hi hv pv same
    refine ⟨t,ht,pt,?_⟩
    intro l xs tail
    have run := first _ _ (c l xs tail)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using run
  · rw [ite_eq_left same] at hv
    simp only [hitPath,hitData,same,false_and,↓reduceIte,countStep _ _ hi,Nat.add_zero,List.append_nil]
    exact ⟨v,hv,pv.skip (.inl same),first⟩

end Lantern.X86_64.PtcVote
