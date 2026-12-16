import LanternProofs.X86_64.SeenSuperset.Compare

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def pairData (m : Memory) (a : Args) (n j p : Nat) : List DataAccess :=
  [⟨false,addr p,8⟩,⟨false,addr (row m a n+j),8⟩]

def pairLog20 (e : Env) := [(e.base+addr 20,op20),(e.base+addr 23,op23),(e.base+addr 26,op26)]
attribute [local irreducible] u64At readLE in
theorem checkWord20 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s20 : Cpu} (b : Row e a m n s20 20) :
    ∃ t, Row e a m n t (if same m a n 0 (a.selector+0) then 28 else 136) ∧ Path e m a s20 t
      (pairLog20 e) (pairData m a n 0 (a.selector+0)) := by
  have H20 := b.live
  obtain ⟨s23,e20⟩ : ∃ t, t = step op20 s20 := ⟨_,rfl⟩
  have ptr : s20.regs.get .rsi + addr 0 = addr (a.selector+0) := by
    rw [b.sel,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H23,v23,r23⟩ := read20 H20 e20 _ (u64At m (a.selector+0)) ptr
    (by have := he.selFit;unfold Fits at *;omega) (by rw [mem])
  have acc20 : accessOf op20 s20 = [⟨false,addr (a.selector+0),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op20,Ea.addr,Ea.offset] <;> rfl
  have loc' : s23.regs.get .r9 + addr 0 = addr (row m a n+0) := by
    rw [r23 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s26,e23⟩ : ∃ t, t = step op23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,r26,flag,acc23⟩ := compare23 he ha hn H23 e23 loc' v23
  obtain ⟨s28,e26⟩ : ∃ t, t = step op26 s26 := ⟨_,rfl⟩
  obtain ⟨H28,r28⟩ := jumpTo (j := 136) ha H26 .ne 108 e26 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H28
  refine ⟨s28,⟨H28,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r28,r26,r23,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H26 (loaded ha H26) (enc26 _).1 (enc26 _).2 e26 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H23 (loaded ha H23) (enc23 _).1 (enc23 _).2 e23 rfl rfl rfl acc23 run
  have run := prepend ha H20 (loaded ha H20) (enc20 _).1 (enc20 _).2 e20 rfl rfl rfl acc20 run
  exact run

def pairLog28 (e : Env) := [(e.base+addr 28,op28),(e.base+addr 32,op32),(e.base+addr 36,op36)]
attribute [local irreducible] u64At readLE in
theorem checkWord28 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s28 : Cpu} (b : Row e a m n s28 28) :
    ∃ t, Row e a m n t (if same m a n 40 (a.selector+8) then 38 else 136) ∧ Path e m a s28 t
      (pairLog28 e) (pairData m a n 40 (a.selector+8)) := by
  have H28 := b.live
  obtain ⟨s32,e28⟩ : ∃ t, t = step op28 s28 := ⟨_,rfl⟩
  have ptr : s28.regs.get .rsi + addr 8 = addr (a.selector+8) := by
    rw [b.sel,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H32,v32,r32⟩ := read28 H28 e28 _ (u64At m (a.selector+8)) ptr
    (by have := he.selFit;unfold Fits at *;omega) (by rw [mem])
  have acc28 : accessOf op28 s28 = [⟨false,addr (a.selector+8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op28,Ea.addr,Ea.offset] <;> rfl
  have loc' : s32.regs.get .r9 + addr 40 = addr (row m a n+40) := by
    rw [r32 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s36,e32⟩ : ∃ t, t = step op32 s32 := ⟨_,rfl⟩
  obtain ⟨H36,r36,flag,acc32⟩ := compare32 he ha hn H32 e32 loc' v32
  obtain ⟨s38,e36⟩ : ∃ t, t = step op36 s36 := ⟨_,rfl⟩
  obtain ⟨H38,r38⟩ := jumpTo (j := 136) ha H36 .ne 98 e36 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H38
  refine ⟨s38,⟨H38,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r38,r36,r32,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H36 (loaded ha H36) (enc36 _).1 (enc36 _).2 e36 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H32 (loaded ha H32) (enc32 _).1 (enc32 _).2 e32 rfl rfl rfl acc32 run
  have run := prepend ha H28 (loaded ha H28) (enc28 _).1 (enc28 _).2 e28 rfl rfl rfl acc28 run
  exact run

def pairLog38 (e : Env) := [(e.base+addr 38,op38),(e.base+addr 42,op42),(e.base+addr 46,op46)]
attribute [local irreducible] u64At readLE in
theorem checkWord38 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s38 : Cpu} (b : Row e a m n s38 38) :
    ∃ t, Row e a m n t (if same m a n 48 (a.selector+16) then 48 else 136) ∧ Path e m a s38 t
      (pairLog38 e) (pairData m a n 48 (a.selector+16)) := by
  have H38 := b.live
  obtain ⟨s42,e38⟩ : ∃ t, t = step op38 s38 := ⟨_,rfl⟩
  have ptr : s38.regs.get .rsi + addr 16 = addr (a.selector+16) := by
    rw [b.sel,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H42,v42,r42⟩ := read38 H38 e38 _ (u64At m (a.selector+16)) ptr
    (by have := he.selFit;unfold Fits at *;omega) (by rw [mem])
  have acc38 : accessOf op38 s38 = [⟨false,addr (a.selector+16),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op38,Ea.addr,Ea.offset] <;> rfl
  have loc' : s42.regs.get .r9 + addr 48 = addr (row m a n+48) := by
    rw [r42 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s46,e42⟩ : ∃ t, t = step op42 s42 := ⟨_,rfl⟩
  obtain ⟨H46,r46,flag,acc42⟩ := compare42 he ha hn H42 e42 loc' v42
  obtain ⟨s48,e46⟩ : ∃ t, t = step op46 s46 := ⟨_,rfl⟩
  obtain ⟨H48,r48⟩ := jumpTo (j := 136) ha H46 .ne 88 e46 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H48
  refine ⟨s48,⟨H48,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r48,r46,r42,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H46 (loaded ha H46) (enc46 _).1 (enc46 _).2 e46 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H42 (loaded ha H42) (enc42 _).1 (enc42 _).2 e42 rfl rfl rfl acc42 run
  have run := prepend ha H38 (loaded ha H38) (enc38 _).1 (enc38 _).2 e38 rfl rfl rfl acc38 run
  exact run

def pairLog48 (e : Env) := [(e.base+addr 48,op48),(e.base+addr 52,op52),(e.base+addr 56,op56)]
attribute [local irreducible] u64At readLE in
theorem checkWord48 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s48 : Cpu} (b : Row e a m n s48 48) :
    ∃ t, Row e a m n t (if same m a n 56 (a.selector+24) then 58 else 136) ∧ Path e m a s48 t
      (pairLog48 e) (pairData m a n 56 (a.selector+24)) := by
  have H48 := b.live
  obtain ⟨s52,e48⟩ : ∃ t, t = step op48 s48 := ⟨_,rfl⟩
  have ptr : s48.regs.get .rsi + addr 24 = addr (a.selector+24) := by
    rw [b.sel,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H52,v52,r52⟩ := read48 H48 e48 _ (u64At m (a.selector+24)) ptr
    (by have := he.selFit;unfold Fits at *;omega) (by rw [mem])
  have acc48 : accessOf op48 s48 = [⟨false,addr (a.selector+24),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op48,Ea.addr,Ea.offset] <;> rfl
  have loc' : s52.regs.get .r9 + addr 56 = addr (row m a n+56) := by
    rw [r52 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s56,e52⟩ : ∃ t, t = step op52 s52 := ⟨_,rfl⟩
  obtain ⟨H56,r56,flag,acc52⟩ := compare52 he ha hn H52 e52 loc' v52
  obtain ⟨s58,e56⟩ : ∃ t, t = step op56 s56 := ⟨_,rfl⟩
  obtain ⟨H58,r58⟩ := jumpTo (j := 136) ha H56 .ne 78 e56 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H58
  refine ⟨s58,⟨H58,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r58,r56,r52,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H56 (loaded ha H56) (enc56 _).1 (enc56 _).2 e56 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H52 (loaded ha H52) (enc52 _).1 (enc52 _).2 e52 rfl rfl rfl acc52 run
  have run := prepend ha H48 (loaded ha H48) (enc48 _).1 (enc48 _).2 e48 rfl rfl rfl acc48 run
  exact run

def pairLog58 (e : Env) := [(e.base+addr 58,op58),(e.base+addr 61,op61),(e.base+addr 65,op65)]
attribute [local irreducible] u64At readLE in
theorem checkWord58 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s58 : Cpu} (b : Row e a m n s58 58) :
    ∃ t, Row e a m n t (if same m a n 8 (a.root+0) then 67 else 136) ∧ Path e m a s58 t
      (pairLog58 e) (pairData m a n 8 (a.root+0)) := by
  have H58 := b.live
  obtain ⟨s61,e58⟩ : ∃ t, t = step op58 s58 := ⟨_,rfl⟩
  have ptr : s58.regs.get .rdx + addr 0 = addr (a.root+0) := by
    rw [b.root,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H61,v61,r61⟩ := read58 H58 e58 _ (u64At m (a.root+0)) ptr
    (by have := he.rootFit;unfold Fits at *;omega) (by rw [mem])
  have acc58 : accessOf op58 s58 = [⟨false,addr (a.root+0),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op58,Ea.addr,Ea.offset] <;> rfl
  have loc' : s61.regs.get .r9 + addr 8 = addr (row m a n+8) := by
    rw [r61 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s65,e61⟩ : ∃ t, t = step op61 s61 := ⟨_,rfl⟩
  obtain ⟨H65,r65,flag,acc61⟩ := compare61 he ha hn H61 e61 loc' v61
  obtain ⟨s67,e65⟩ : ∃ t, t = step op65 s65 := ⟨_,rfl⟩
  obtain ⟨H67,r67⟩ := jumpTo (j := 136) ha H65 .ne 69 e65 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H67
  refine ⟨s67,⟨H67,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r67,r65,r61,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H65 (loaded ha H65) (enc65 _).1 (enc65 _).2 e65 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H61 (loaded ha H61) (enc61 _).1 (enc61 _).2 e61 rfl rfl rfl acc61 run
  have run := prepend ha H58 (loaded ha H58) (enc58 _).1 (enc58 _).2 e58 rfl rfl rfl acc58 run
  exact run

def pairLog67 (e : Env) := [(e.base+addr 67,op67),(e.base+addr 71,op71),(e.base+addr 75,op75)]
attribute [local irreducible] u64At readLE in
theorem checkWord67 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s67 : Cpu} (b : Row e a m n s67 67) :
    ∃ t, Row e a m n t (if same m a n 16 (a.root+8) then 77 else 136) ∧ Path e m a s67 t
      (pairLog67 e) (pairData m a n 16 (a.root+8)) := by
  have H67 := b.live
  obtain ⟨s71,e67⟩ : ∃ t, t = step op67 s67 := ⟨_,rfl⟩
  have ptr : s67.regs.get .rdx + addr 8 = addr (a.root+8) := by
    rw [b.root,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H71,v71,r71⟩ := read67 H67 e67 _ (u64At m (a.root+8)) ptr
    (by have := he.rootFit;unfold Fits at *;omega) (by rw [mem])
  have acc67 : accessOf op67 s67 = [⟨false,addr (a.root+8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op67,Ea.addr,Ea.offset] <;> rfl
  have loc' : s71.regs.get .r9 + addr 16 = addr (row m a n+16) := by
    rw [r71 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s75,e71⟩ : ∃ t, t = step op71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,r75,flag,acc71⟩ := compare71 he ha hn H71 e71 loc' v71
  obtain ⟨s77,e75⟩ : ∃ t, t = step op75 s75 := ⟨_,rfl⟩
  obtain ⟨H77,r77⟩ := jumpTo (j := 136) ha H75 .ne 59 e75 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H77
  refine ⟨s77,⟨H77,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r77,r75,r71,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H75 (loaded ha H75) (enc75 _).1 (enc75 _).2 e75 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H71 (loaded ha H71) (enc71 _).1 (enc71 _).2 e71 rfl rfl rfl acc71 run
  have run := prepend ha H67 (loaded ha H67) (enc67 _).1 (enc67 _).2 e67 rfl rfl rfl acc67 run
  exact run

def pairLog77 (e : Env) := [(e.base+addr 77,op77),(e.base+addr 81,op81),(e.base+addr 85,op85)]
attribute [local irreducible] u64At readLE in
theorem checkWord77 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s77 : Cpu} (b : Row e a m n s77 77) :
    ∃ t, Row e a m n t (if same m a n 24 (a.root+16) then 87 else 136) ∧ Path e m a s77 t
      (pairLog77 e) (pairData m a n 24 (a.root+16)) := by
  have H77 := b.live
  obtain ⟨s81,e77⟩ : ∃ t, t = step op77 s77 := ⟨_,rfl⟩
  have ptr : s77.regs.get .rdx + addr 16 = addr (a.root+16) := by
    rw [b.root,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H81,v81,r81⟩ := read77 H77 e77 _ (u64At m (a.root+16)) ptr
    (by have := he.rootFit;unfold Fits at *;omega) (by rw [mem])
  have acc77 : accessOf op77 s77 = [⟨false,addr (a.root+16),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op77,Ea.addr,Ea.offset] <;> rfl
  have loc' : s81.regs.get .r9 + addr 24 = addr (row m a n+24) := by
    rw [r81 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s85,e81⟩ : ∃ t, t = step op81 s81 := ⟨_,rfl⟩
  obtain ⟨H85,r85,flag,acc81⟩ := compare81 he ha hn H81 e81 loc' v81
  obtain ⟨s87,e85⟩ : ∃ t, t = step op85 s85 := ⟨_,rfl⟩
  obtain ⟨H87,r87⟩ := jumpTo (j := 136) ha H85 .ne 49 e85 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H87
  refine ⟨s87,⟨H87,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r87,r85,r81,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H85 (loaded ha H85) (enc85 _).1 (enc85 _).2 e85 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H81 (loaded ha H81) (enc81 _).1 (enc81 _).2 e81 rfl rfl rfl acc81 run
  have run := prepend ha H77 (loaded ha H77) (enc77 _).1 (enc77 _).2 e77 rfl rfl rfl acc77 run
  exact run

def pairLog87 (e : Env) := [(e.base+addr 87,op87),(e.base+addr 91,op91),(e.base+addr 95,op95)]
attribute [local irreducible] u64At readLE in
theorem checkWord87 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    {s87 : Cpu} (b : Row e a m n s87 87) :
    ∃ t, Row e a m n t (if same m a n 32 (a.root+24) then 97 else 136) ∧ Path e m a s87 t
      (pairLog87 e) (pairData m a n 32 (a.root+24)) := by
  have H87 := b.live
  obtain ⟨s91,e87⟩ : ∃ t, t = step op87 s87 := ⟨_,rfl⟩
  have ptr : s87.regs.get .rdx + addr 24 = addr (a.root+24) := by
    rw [b.root,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H91,v91,r91⟩ := read87 H87 e87 _ (u64At m (a.root+24)) ptr
    (by have := he.rootFit;unfold Fits at *;omega) (by rw [mem])
  have acc87 : accessOf op87 s87 = [⟨false,addr (a.root+24),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op87,Ea.addr,Ea.offset] <;> rfl
  have loc' : s91.regs.get .r9 + addr 32 = addr (row m a n+32) := by
    rw [r91 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨s95,e91⟩ : ∃ t, t = step op91 s91 := ⟨_,rfl⟩
  obtain ⟨H95,r95,flag,acc91⟩ := compare91 he ha hn H91 e91 loc' v91
  obtain ⟨s97,e95⟩ : ∃ t, t = step op95 s95 := ⟨_,rfl⟩
  obtain ⟨H97,r97⟩ := jumpTo (j := 136) ha H95 .ne 39 e95 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H97
  refine ⟨s97,⟨H97,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r97,r95,r91,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H95 (loaded ha H95) (enc95 _).1 (enc95 _).2 e95 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H91 (loaded ha H91) (enc91 _).1 (enc91 _).2 e91 rfl rfl rfl acc91 run
  have run := prepend ha H87 (loaded ha H87) (enc87 _).1 (enc87 _).2 e87 rfl rfl rfl acc87 run
  exact run

end Lantern.X86_64.SeenSuperset
