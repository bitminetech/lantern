import LanternProofs.X86_64.SeenAddBlock.Commit

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)


def tailTrace (e : Contract.Env) (m : Memory) (a : Args) :=
  [word e 109 i109,word e 114 i114,word e 118 i118] ++
    ((if found m a = missing then [word e 131 i131] else [word e 120 i120,word e 124 i124,word e 129 i129]) ++
    ([word e 133 i133,word e 136 i136] ++
    (if found m a = missing then
      limitTrace e ++ ([word e 169 i169,word e 172 i172] ++ (if a.count < capacity a then
        countTrace e ++ (copyTrace e ++ goodTrace e) else fullTrace e))
    else goodTrace e)))

def tailReads (e : Contract.Env) (m : Memory) (a : Args) :=
  if found m a = missing then limitReads e a ++ (if a.count < capacity a then
    visible e (addr (a.seen+40)) ++ keyAccess e a.root else []) else []

def tailWrites (e : Contract.Env) (m : Memory) (a : Args) :=
  if found m a = missing then (if a.count < capacity a then
    visible e (addr (countPtr a)) ++ (keyAccess e (dest m a) ++ goodWrites e (dest m a)) else [])
  else goodWrites e (dest m a)

theorem afterCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a s) :
    ∃ f, Chunk e e s f (tailTrace e m a) (tailReads e m a) (tailWrites e m a) [] ∧
      Returned e f ∧ Post e m a f := by
  have loc : Locals e m a s := ⟨r.caller,r.payload,r.slot⟩
  have incl : ∀ q, stack e q → stack e q := fun _ => id
  obtain ⟨u,p,c,mem,idx⟩ := getIndex h v ent r incl
  have select : ∃ t, Chunk e e u t
      (if found m a = missing then [word e 131 i131] else [word e 120 i120,word e 124 i124,word e 129 i129])
      [] [] [] ∧ Cursor e l t 133 ∧ t.mem = u.mem ∧ t.regs.get .rax = choose m a := by
    unfold choose
    by_cases miss : found m a = missing
    · simp only [ite_eq_left miss] at c ⊢
      obtain ⟨t,ct,pt,mt,vt,_⟩ := advance (viewer:=e) (d:=.rax) (rd:=[]) (x:=i131)
        h v c rfl (by decide) (by simp [sysvCalleeSaved]) (by decide) rfl rfl rfl
        (BaseReward.c_step_xor_d_self u .rax 2 c.live)
      exact ⟨t,pt,ct,mt,vt⟩
    simp only [ite_eq_right miss] at c ⊢
    exact hitPath h v ent miss c (by rw [mem,r.tablePtr]) idx incl
  obtain ⟨t,q,ct,mt,vt⟩ := select
  obtain ⟨s1,p1,c1,m1,d1⟩ := chooseNext (viewer:=e) h v ent ct vt
  have mem1 := m1.trans (mt.trans mem)
  have pre := p.join (q.join p1)
  unfold pathPC at c1
  by_cases miss : found m a = missing
  · rw [ite_eq_left miss] at c1
    obtain ⟨s2,c2,p2,m2,cap,cnt,seen,key⟩ := limit h v ent c1 (by rw [mem1];exact r.outside)
      (by rw [mem1,r.seen]) (by rw [mem1,r.root]) incl
    obtain ⟨s3,p3,c3,m3,r3⟩ := checkSpace (viewer:=e) h v ent c2 cnt cap
    have mem3 := m3.trans (m2.trans mem1)
    have out : Outside e s3.mem := by rw [mem3];exact r.outside
    unfold capPC at c3
    by_cases ok : a.count < capacity a
    · rw [ite_eq_left ok] at c3
      obtain ⟨s4,c4,p4,k4,g4,d4,x4⟩ := increment (viewer:=e) h v ent c3 (loc.same mem3) out miss (.inr ok)
        (by rw [r3,cnt]) (by rw [r3,seen]) (by rw [r3,key])
      obtain ⟨s5,c5,p5,k5,g5,d5⟩ := copy (viewer:=e) h v ent c4 k4 g4 miss d4 x4
      obtain ⟨f,w,ret,res⟩ := commit h v ent c5 k5 g5 d5
      refine ⟨f,?_,ret,res⟩
      simpa only [branchTrace,tailTrace,tailReads,tailWrites,ite_eq_left miss,ite_eq_left ok,List.append_assoc,
        List.nil_append,List.append_nil] using (pre.join (p2.join (p3.join (p4.join (p5.join w)))))
    · rw [ite_eq_right ok] at c3
      obtain ⟨f,w,ret,res⟩ := full h v (by simp [sufficient,miss,ok]) c3 (loc.same mem3) out
      refine ⟨f,?_,ret,res⟩
      simpa only [branchTrace,tailTrace,tailReads,tailWrites,ite_eq_left miss,ite_eq_right ok,List.append_assoc,
        List.nil_append,List.append_nil] using (pre.join (p2.join (p3.join w)))
  · rw [ite_eq_right miss] at c1
    rw [choose,ite_eq_right miss] at d1
    have same : Unchanged (stack e) m a s.mem.read := fun q ns _ => (r.outside q ns).trans (v.memory q)
    have pr := startHit ent miss (fun q rd =>
      (r.outside q (fun st => (v.stackApart q st).2.1 rd)).trans (v.memory q)) same
    obtain ⟨f,w,ret,res⟩ := commit h v ent c1 (loc.same mem1) (by rw [mem1];exact pr) d1
    refine ⟨f,?_,ret,res⟩
    simpa only [branchTrace,tailTrace,tailReads,tailWrites,ite_eq_right miss,List.append_assoc,
      List.nil_append,List.append_nil] using (pre.join w)

theorem fullClose {xs : Trace} (e : Contract.Env) (l : Site) (m : Memory) (a : Args)
    (closed : closes 0 xs = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e m a)) = true := by
  have post : closes 0 (tailTrace e m a) = true := by
    by_cases miss : found m a = missing
    · simp only [tailTrace,ite_eq_left miss];split <;> rfl
    · simp only [tailTrace,ite_eq_right miss];rfl
  let before : Trace := [(e.base + addr 0,i0),
    (e.base + addr 4,i4),
    (e.base + addr 7,i7),
    (e.base + addr 10,i10),
    (e.base + addr 14,i14),
    (e.base + addr 19,i19),
    (e.base + addr 24,i24),
    (e.base + addr 29,i29),
    (e.base + addr 33,i33),
    (e.base + addr 37,i37),
    (e.base + addr 40,i40),
    (e.base + addr 45,i45),
    (e.base + addr 50,i50),
    (e.base + addr 59,i59),
    (e.base + addr 62,i62),
    (e.base + addr 67,i67),
    (e.base + addr 71,i71),
    (e.base + addr 76,i76),
    (e.base + addr 80,i80),
    (e.base + addr 85,i85),
    (e.base + addr 89,i89),
    (e.base + addr 94,i94),
    (e.base + addr 99,i99)]
  let call := (e.base + addr 104,i104 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact BaseReward.closes_call_compose (tC:=xs) (tPost:=tailTrace e m a) (pCall:=call) no rfl rfl closed post

end Lantern.Proofs.X86_64.SeenAddBlock
