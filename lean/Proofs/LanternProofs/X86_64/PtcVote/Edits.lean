import LanternProofs.X86_64.PtcVote.Ready

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}

theorem testZero (ha : admitted e m a) (h : Ready e m a i n s j)
    (r : GPR) (v : Nat) (hv : v < 2^64) (val : s.regs.get r = addr v)
    (d : Val) (te : Enc a.preset j ⟨.bin .test .q (.reg r) (.reg r),3⟩)
    (je : Enc a.preset (j+3) ⟨.jcc .e d,2⟩)
    (dest : addr (j+3+2) + d = addr k) (bound : k < length a.preset) :
    ∃ t, Ready e m a i n t (if v = 0 then k else j+3+2) ∧ t.mem = s.mem ∧
      Chain e m a s t [(e.base+addr j,⟨.bin .test .q (.reg r) (.reg r),3⟩),
        (e.base+addr (j+3),⟨.jcc .e d,2⟩)] [] := by
  obtain ⟨u,hu⟩ : ∃ u, u = step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s := ⟨_,rfl⟩
  obtain ⟨H,regs,z⟩ := testStep r h.live hu hv val
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := H.memory.symm ▸ h.code
  obtain ⟨t,ht⟩ : ∃ t, t = step ⟨.jcc .e d,2⟩ u := ⟨_,rfl⟩
  obtain ⟨T,reg⟩ := jump H.self code .e d ht (v=0) z dest bound
  refine ⟨t,⟨h.toValues.ofRegs (reg.trans regs),T.self,?_⟩,T.memory.trans H.memory,?_⟩
  · rw [T.memory];exact code
  intro l xs tail
  have after := prepend ha H code je.1 je.2 ht rfl rfl rfl (items := []) rfl tail
  exact prepend ha h.live h.code te.1 te.2 hu rfl rfl rfl (items := []) rfl after


def path1 (e : Env) (m : Memory) (a : Args) :=
  [(e.base+addr (off a.preset 59), op59 a.preset), (e.base+addr (off a.preset 67), op67), (e.base+addr (off a.preset 70), op70)] ++
  if present m a = 0 then [] else [(e.base+addr (off a.preset 72), op72 a.preset)]

def data1 (m : Memory) (a : Args) (i : Nat) :=
  rwBit a 1 i ++ if present m a = 0 then [] else rwBit a 1 i

theorem value1 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Ready e m a i n s (off a.preset 59)) :
    ∃ t, Ready e m a i n t (off a.preset 80) ∧
      Changed a 1 i (decide (present m a ≠ 0)) s.mem.read t.mem.read ∧
      Chain e m a s t (path1 e m a) (data1 m a i) := by
  obtain ⟨u,hu,w,c⟩ := putBit he ha hi (k := 1) (by decide) h false (enc59 _)
  obtain ⟨t,ht,mem,pre⟩ := testZero (k := off a.preset 80) ha hu .rcx (present m a)
    (GetBalanceAfterWithdrawals.u64At_lt _ _) hu.present 8 (enc67 _) (enc70 _)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have wc : Changed a 1 i false s.mem.read t.mem.read := by rw [mem];exact w
  unfold path1 data1
  by_cases no : present m a = 0
  · simp only [ite_eq_left no] at ht ⊢
    rw [show decide (present m a ≠ 0) = false by simp [no]]
    exact ⟨t,ht,wc,fun _ _ tail => c _ _ (pre _ _ tail)⟩
  · simp only [ite_eq_right no] at ht ⊢
    rw [show decide (present m a ≠ 0) = true by simp [no]]
    obtain ⟨b,hb,y,d⟩ := putBit he ha hi (k := 1) (by decide) ht true (enc72 _)
    exact ⟨b,hb,wc.again y,fun _ _ tail => c _ _ (pre _ _ (d _ _ tail))⟩

def path3 (e : Env) (m : Memory) (a : Args) :=
  [(e.base+addr (off a.preset 80), op80 a.preset), (e.base+addr (off a.preset 88), op88), (e.base+addr (off a.preset 91), op91)] ++
  if available m a = 0 then [] else [(e.base+addr (off a.preset 93), op93 a.preset)]

def data3 (m : Memory) (a : Args) (i : Nat) :=
  rwBit a 3 i ++ if available m a = 0 then [] else rwBit a 3 i

theorem value3 (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Ready e m a i n s (off a.preset 80)) :
    ∃ t, Ready e m a i n t (off a.preset 101) ∧
      Changed a 3 i (decide (available m a ≠ 0)) s.mem.read t.mem.read ∧
      Chain e m a s t (path3 e m a) (data3 m a i) := by
  obtain ⟨u,hu,w,c⟩ := putBit he ha hi (k := 3) (by decide) h false (enc80 _)
  obtain ⟨t,ht,mem,pre⟩ := testZero (k := off a.preset 101) ha hu .r8 (available m a)
    (GetBalanceAfterWithdrawals.u64At_lt _ _) hu.available 8 (enc88 _) (enc91 _)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have wc : Changed a 3 i false s.mem.read t.mem.read := by rw [mem];exact w
  unfold path3 data3
  by_cases no : available m a = 0
  · simp only [ite_eq_left no] at ht ⊢
    rw [show decide (available m a ≠ 0) = false by simp [no]]
    exact ⟨t,ht,wc,fun _ _ tail => c _ _ (pre _ _ tail)⟩
  · simp only [ite_eq_right no] at ht ⊢
    rw [show decide (available m a ≠ 0) = true by simp [no]]
    obtain ⟨b,hb,y,d⟩ := putBit he ha hi (k := 3) (by decide) ht true (enc93 _)
    exact ⟨b,hb,wc.again y,fun _ _ tail => c _ _ (pre _ _ (d _ _ tail))⟩

def edits (e : Env) (m : Memory) (a : Args) :=
  [(e.base+addr (off a.preset 43), op43 a.preset), (e.base+addr (off a.preset 51), op51 a.preset)] ++ path1 e m a ++ path3 e m a

def editData (m : Memory) (a : Args) (i : Nat) :=
  rwBit a 0 i ++ rwBit a 2 i ++ data1 m a i ++ data3 m a i

theorem updateFields (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Ready e m a i n s (off a.preset 43)) (prog : Progress m a s.mem.read i)
    (same : member m a i = key m a) (yes : record m a ≠ 0) :
    ∃ t, Ready e m a i n t (off a.preset 101) ∧ Progress m a t.mem.read (i+1) ∧
      Chain e m a s t (edits e m a) (editData m a i) := by
  obtain ⟨u,hu,w0,c0⟩ := putBit he ha hi (k := 0) (by decide) h true (enc43 _)
  obtain ⟨v,hv,w2,c2⟩ := putBit he ha hi (k := 2) (by decide) hu true (enc51 _)
  obtain ⟨w,hw,w1,c1⟩ := value1 he ha hi hv
  obtain ⟨t,ht,w3,c3⟩ := value3 he ha hi hw
  refine ⟨t,ht,Progress.applyVote he prog hi same yes w0 w2 w1 w3,?_⟩
  intro l xs tail
  simp only [edits,editData,List.append_assoc]
  exact c0 _ _ (c2 _ _ (c1 _ _ (c3 _ _ tail)))

end Lantern.X86_64.PtcVote
