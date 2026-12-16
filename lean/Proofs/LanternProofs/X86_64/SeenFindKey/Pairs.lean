import LanternProofs.X86_64.SeenFindKey.Compare

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def pairData (m : Memory) (a : Args) (h : Lantern.Reference.Address) (j : Nat) : List DataAccess :=
  [⟨false,addr (a.key+j),8⟩,⟨false,addr (item m a h+j),8⟩]

def pairLog79 (e : Env) := [(e.base+addr 79,op79),(e.base+addr 82,op82),(e.base+addr 87,op87)]
theorem checkWord79 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s79 : Cpu} (b : Row e a m (slot m a h) s79 79) (p : ∀ j, loc s79 j = addr (item m a h+j)) :
    ∃ t, Row e a m (slot m a h) t (if same m a h 0 then 89 else 122) ∧
      (∀ j, loc t j = addr (item m a h+j)) ∧ Path e m a s79 t
      (pairLog79 e) (pairData m a h 0) := by
  have H79 := b.live
  obtain ⟨s82,e79⟩ : ∃ t, t = step op79 s79 := ⟨_,rfl⟩
  have ptr : s79.regs.get .rsi + addr 0 = addr (a.key+0) := by
    rw [b.key,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H82,v82,r82⟩ := read79 H79 e79 _ (u64At m (a.key+0)) ptr
    (by have := he.keyFit;unfold Fits at *;omega) (by rw [mem])
  have acc79 : accessOf op79 s79 = [⟨false,addr (a.key+0),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op79,Ea.addr,Ea.offset] <;> rfl
  have loc' : ∀ j, loc s82 j = addr (item m a h+j) := by
    intro j;rw [← p,loc,loc,r82 _ (by decide),r82 _ (by decide)]
  obtain ⟨s87,e82⟩ : ∃ t, t = step op82 s82 := ⟨_,rfl⟩
  obtain ⟨H87,r87,flag,acc82⟩ := compare82 he ha hn H82 e82 (loc' 0) v82
  obtain ⟨s89,e87⟩ : ∃ t, t = step op87 s87 := ⟨_,rfl⟩
  obtain ⟨H89,r89⟩ := jumpTo (j := 122) ha H87 .ne 33 e87 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H89
  refine ⟨s89,⟨H89,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r89,r87,r82,
    b.ix,b.mask,b.key,b.out,b.seen,b.table]
  · intro j;rw [← loc',loc,loc,r89,r87]
  intro _ _ run
  have run := prepend ha H87 (loaded ha H87) (enc87 _).1 (enc87 _).2 e87 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H82 (loaded ha H82) (enc82 _).1 (enc82 _).2 e82 rfl rfl rfl acc82 run
  have run := prepend ha H79 (loaded ha H79) (enc79 _).1 (enc79 _).2 e79 rfl rfl rfl acc79 run
  exact run

def pairLog89 (e : Env) := [(e.base+addr 89,op89),(e.base+addr 93,op93),(e.base+addr 98,op98)]
theorem checkWord89 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s89 : Cpu} (b : Row e a m (slot m a h) s89 89) (p : ∀ j, loc s89 j = addr (item m a h+j)) :
    ∃ t, Row e a m (slot m a h) t (if same m a h 8 then 100 else 122) ∧
      (∀ j, loc t j = addr (item m a h+j)) ∧ Path e m a s89 t
      (pairLog89 e) (pairData m a h 8) := by
  have H89 := b.live
  obtain ⟨s93,e89⟩ : ∃ t, t = step op89 s89 := ⟨_,rfl⟩
  have ptr : s89.regs.get .rsi + addr 8 = addr (a.key+8) := by
    rw [b.key,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H93,v93,r93⟩ := read89 H89 e89 _ (u64At m (a.key+8)) ptr
    (by have := he.keyFit;unfold Fits at *;omega) (by rw [mem])
  have acc89 : accessOf op89 s89 = [⟨false,addr (a.key+8),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op89,Ea.addr,Ea.offset] <;> rfl
  have loc' : ∀ j, loc s93 j = addr (item m a h+j) := by
    intro j;rw [← p,loc,loc,r93 _ (by decide),r93 _ (by decide)]
  obtain ⟨s98,e93⟩ : ∃ t, t = step op93 s93 := ⟨_,rfl⟩
  obtain ⟨H98,r98,flag,acc93⟩ := compare93 he ha hn H93 e93 (loc' 8) v93
  obtain ⟨s100,e98⟩ : ∃ t, t = step op98 s98 := ⟨_,rfl⟩
  obtain ⟨H100,r100⟩ := jumpTo (j := 122) ha H98 .ne 22 e98 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H100
  refine ⟨s100,⟨H100,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r100,r98,r93,
    b.ix,b.mask,b.key,b.out,b.seen,b.table]
  · intro j;rw [← loc',loc,loc,r100,r98]
  intro _ _ run
  have run := prepend ha H98 (loaded ha H98) (enc98 _).1 (enc98 _).2 e98 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H93 (loaded ha H93) (enc93 _).1 (enc93 _).2 e93 rfl rfl rfl acc93 run
  have run := prepend ha H89 (loaded ha H89) (enc89 _).1 (enc89 _).2 e89 rfl rfl rfl acc89 run
  exact run

def pairLog100 (e : Env) := [(e.base+addr 100,op100),(e.base+addr 104,op104),(e.base+addr 109,op109)]
theorem checkWord100 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s100 : Cpu} (b : Row e a m (slot m a h) s100 100) (p : ∀ j, loc s100 j = addr (item m a h+j)) :
    ∃ t, Row e a m (slot m a h) t (if same m a h 16 then 111 else 122) ∧
      (∀ j, loc t j = addr (item m a h+j)) ∧ Path e m a s100 t
      (pairLog100 e) (pairData m a h 16) := by
  have H100 := b.live
  obtain ⟨s104,e100⟩ : ∃ t, t = step op100 s100 := ⟨_,rfl⟩
  have ptr : s100.regs.get .rsi + addr 16 = addr (a.key+16) := by
    rw [b.key,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H104,v104,r104⟩ := read100 H100 e100 _ (u64At m (a.key+16)) ptr
    (by have := he.keyFit;unfold Fits at *;omega) (by rw [mem])
  have acc100 : accessOf op100 s100 = [⟨false,addr (a.key+16),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op100,Ea.addr,Ea.offset] <;> rfl
  have loc' : ∀ j, loc s104 j = addr (item m a h+j) := by
    intro j;rw [← p,loc,loc,r104 _ (by decide),r104 _ (by decide)]
  obtain ⟨s109,e104⟩ : ∃ t, t = step op104 s104 := ⟨_,rfl⟩
  obtain ⟨H109,r109,flag,acc104⟩ := compare104 he ha hn H104 e104 (loc' 16) v104
  obtain ⟨s111,e109⟩ : ∃ t, t = step op109 s109 := ⟨_,rfl⟩
  obtain ⟨H111,r111⟩ := jumpTo (j := 122) ha H109 .ne 11 e109 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [ite_not] at H111
  refine ⟨s111,⟨H111,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r111,r109,r104,
    b.ix,b.mask,b.key,b.out,b.seen,b.table]
  · intro j;rw [← loc',loc,loc,r111,r109]
  intro _ _ run
  have run := prepend ha H109 (loaded ha H109) (enc109 _).1 (enc109 _).2 e109 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H104 (loaded ha H104) (enc104 _).1 (enc104 _).2 e104 rfl rfl rfl acc104 run
  have run := prepend ha H100 (loaded ha H100) (enc100 _).1 (enc100 _).2 e100 rfl rfl rfl acc100 run
  exact run

def pairLog111 (e : Env) := [(e.base+addr 111,op111),(e.base+addr 115,op115),(e.base+addr 120,op120)]
theorem checkWord111 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    {s111 : Cpu} (b : Row e a m (slot m a h) s111 111) (p : ∀ j, loc s111 j = addr (item m a h+j)) :
    ∃ t, Row e a m (slot m a h) t (if same m a h 24 then 131 else 122) ∧
      (∀ j, loc t j = addr (item m a h+j)) ∧ Path e m a s111 t
      (pairLog111 e) (pairData m a h 24) := by
  have H111 := b.live
  obtain ⟨s115,e111⟩ : ∃ t, t = step op111 s111 := ⟨_,rfl⟩
  have ptr : s111.regs.get .rsi + addr 24 = addr (a.key+24) := by
    rw [b.key,← BitVec.ofNat_add]
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨H115,v115,r115⟩ := read111 H111 e111 _ (u64At m (a.key+24)) ptr
    (by have := he.keyFit;unfold Fits at *;omega) (by rw [mem])
  have acc111 : accessOf op111 s111 = [⟨false,addr (a.key+24),8⟩] := by
    rw [← ptr];simp [accessOf,dataAccesses,operandAccess,op111,Ea.addr,Ea.offset] <;> rfl
  have loc' : ∀ j, loc s115 j = addr (item m a h+j) := by
    intro j;rw [← p,loc,loc,r115 _ (by decide),r115 _ (by decide)]
  obtain ⟨s120,e115⟩ : ∃ t, t = step op115 s115 := ⟨_,rfl⟩
  obtain ⟨H120,r120,flag,acc115⟩ := compare115 he ha hn H115 e115 (loc' 24) v115
  obtain ⟨s122,e120⟩ : ∃ t, t = step op120 s120 := ⟨_,rfl⟩
  obtain ⟨H122,r122⟩ := jumpTo (j := 131) ha H120 .e 9 e120 _ flag
    (by decide) (by cases a.preset <;> decide)
  refine ⟨s122,⟨H122,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r122,r120,r115,
    b.ix,b.mask,b.key,b.out,b.seen,b.table]
  · intro j;rw [← loc',loc,loc,r122,r120]
  intro _ _ run
  have run := prepend ha H120 (loaded ha H120) (enc120 _).1 (enc120 _).2 e120 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H115 (loaded ha H115) (enc115 _).1 (enc115 _).2 e115 rfl rfl rfl acc115 run
  have run := prepend ha H111 (loaded ha H111) (enc111 _).1 (enc111 _).2 e111 rfl rfl rfl acc111 run
  exact run

end Lantern.X86_64.SeenFindKey
