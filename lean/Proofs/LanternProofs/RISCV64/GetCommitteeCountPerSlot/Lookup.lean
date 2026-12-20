import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.SelectBranch


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset

open ForkDataRoot (Put)



attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row

def lookupLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  [quiet e (pc278 e),rwEvent e (pc282 e) false (area e+216) 8,rwEvent e (pc286 e) false (area e+224) 8,
    rwEvent e (pc290 e) false (area e+232) 8,quiet e (pc294 e),quiet e (pc298 e),quiet e (pc302 e),
    quiet e (pc304 e),quiet e (pc308 e),quiet e (pc312 e),quiet e (pc316 e)] ++
  if i = CommitteeFind.missing then fallbackLog e m a else
    [rwEvent e (pc318 e) false (Lantern.Reference.GetCommitteeCountPerSlot.row a i+16) 8,quiet e (pc322 e)] ++
    resultLog e a.preset (u64At m (Lantern.Reference.GetCommitteeCountPerSlot.row a i+16))

theorem lookupPath (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (pc278 e) u s) (before : Before (stack e.env) m s.mem)
    (sp : s.reg 2 = addr (frame e)) (state : s.reg 9 = addr a.state) (ep : s.reg 18 = addr a.epoch)
    (pick : Selection m s.mem a (area e) i) :
    ∃ v t, Ready e (finalPos e 12) v t ∧ Segment e u s v t (lookupLog e m a i) ∧
      Fixed e s t ∧ t.reg 5 = addr (answer m a) := by
  have temp := space ha
  have ft := temp.fit
  have al := temp.aligned
  unfold Fits at ft
  have can (k : Nat) (hk : k+8 ≤ 240) (p : Addr) (hp : Within (area e+k) 8 p) :
      ramWindowPred p 1 = true :=
    (ha.entry.stackPerm p (temp.temp p (by unfold Within at *;omega))).1
  obtain ⟨u1,s1,h1,p1,x1⟩ := exec278 ha h sp
  have sp1 := (x1.other 2 (by decide)).trans sp
  obtain ⟨u2,s2,h2,p2,x2⟩ := exec282 ha h1 sp1 (n := stride a)
    (by unfold Fits;omega) (by omega) (can 216 (by decide))
    (by rw [x1.value,sp]
        simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl)
    (by rw [x1.mem];exact pick.width)
  have sp2 := (x2.other 2 (by decide)).trans sp1
  obtain ⟨u3,s3,h3,p3,x3⟩ := exec286 ha h2 sp2 (n := i)
    (by unfold Fits;omega) (by omega) (can 224 (by decide))
    (by rw [x2.other _ (by decide),x1.value,sp]
        simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl)
    (by rw [x2.mem,x1.mem];exact pick.index)
  have sp3 := (x3.other 2 (by decide)).trans sp2
  obtain ⟨u4,s4,h4,p4,x4⟩ := exec290 ha h3 sp3 (n := a.cache+24)
    (by unfold Fits;omega) (by omega) (can 232 (by decide))
    (by rw [x3.other _ (by decide),x2.other _ (by decide),x1.value,sp]
        simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl)
    (by rw [x3.mem,x2.mem,x1.mem];exact pick.table)
  have sp4 := (x4.other 2 (by decide)).trans sp3
  obtain ⟨u5,s5,h5,p5,x5⟩ := exec294 ha h4 sp4
  have sp5 := (x5.other 2 (by decide)).trans sp4
  obtain ⟨u6,s6,h6,p6,x6⟩ := exec298 ha h5 sp5
  have sp6 := (x6.other 2 (by decide)).trans sp5
  obtain ⟨u7,s7,h7,p7,x7⟩ := exec302 ha h6 sp6
  have sp7 := (x7.other 2 (by decide)).trans sp6
  obtain ⟨u8,s8,h8,p8,x8⟩ := exec304 ha h7 sp7
  have sp8 := (x8.other 2 (by decide)).trans sp7
  obtain ⟨u9,s9,h9,p9,x9⟩ := exec308 ha h8 sp8
  have sp9 := (x9.other 2 (by decide)).trans sp8
  obtain ⟨u10,s10,h10,p10,x10⟩ := exec312 ha h9 sp9
  have sp10 := (x10.other 2 (by decide)).trans sp9

  have value : s10.reg 10 = addr (selected a i) := by
    have ix : s6.reg 7 = addr i := by rw [x6.other _ (by decide),x5.other _ (by decide),
      x4.other _ (by decide),x3.value]
    have sum : s6.reg 10 = addr (a.cache+24) + addr (stride a)*addr i := by
      rw [x6.value,x5.other _ (by decide),x4.value,x5.value,x4.other 6 (by decide),x3.other 6 (by decide),
        x2.value,x4.other 7 (by decide),x3.value]
    rw [x10.value,x9.other _ (by decide),x8.other _ (by decide),x7.other _ (by decide),sum,x9.value,
      x8.value,x7.value,ix,show s8.reg 0 = 0 from rfl,show (s7.reg 0).toNat = 0 from rfl,
      mask,masked,BitVec.add_comm,BitVec.mul_comm]
    exact pick.address
  obtain ⟨u11,s11,h11,p11,mem,regs⟩ := jump316 ha h10 sp10 (i = CommitteeFind.missing)
    (by rw [value,pick.zero])
  have same : s11.mem = s.mem := by
    rw [mem,x10.mem,x9.mem,x8.mem,x7.mem,x6.mem,x5.mem,x4.mem,x3.mem,x2.mem,x1.mem]
  have keep (r : Reg) (d5 : r ≠ 5) (d6 : r ≠ 6) (d7 : r ≠ 7) (d10 : r ≠ 10) (d28 : r ≠ 28) :
      s11.reg r = s.reg r := by
    rw [regs,x10.other _ d10,x9.other _ d7,x8.other _ d7,x7.other _ d7,x6.other _ d10,x5.other _ d6,
      x4.other _ d28,x3.other _ d7,x2.other _ d6,x1.other _ d5]
  have path := p1.join (p2.join (p3.join (p4.join (p5.join (p6.join
    (p7.join (p8.join (p9.join (p10.join p11)))))))))
  have sp11 := (regs 2).trans sp10
  have orig : Before (stack e.env) m s11.mem := by rw [same];exact before
  unfold lookupLog
  by_cases miss : i = CommitteeFind.missing
  · rw [ite_eq_left miss] at h11
    rw [ite_eq_left miss]
    obtain ⟨v,t,ht,w,f,res⟩ := fallback ha he h11 orig sp11
      ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans state) ((keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ep)
    refine ⟨_,_,ht,path.join w,⟨f.mem.trans same,f.sp,?_,?_,?_,?_,?_⟩,res⟩
    · exact f.k3.trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact f.k4.trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact f.k8.trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact f.k20.trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact f.k27.trans (keep _ (by decide) (by decide) (by decide) (by decide) (by decide))

  rw [ite_eq_right miss] at h11
  rw [ite_eq_right miss]
  have input := pick.input miss
  obtain ⟨u12,s12,h12,p12,x12⟩ := exec318 ha h11 sp11 input.fit input.align
    (fun q hq => ha.entry.readPerm q (input.readable q hq))
    (by rw [regs,value,selected,ite_eq_right miss,addr,addr,BitVec.ofNat_add];rfl)
    (input.agree temp orig)
  obtain ⟨u13,s13,h13,p13,m13,r13⟩ := jump322 ha h12 ((x12.other _ (by decide)).trans sp11)
  obtain ⟨v,t,ht,fin,mf,res,other⟩ := finishCount ha (pick.hit miss).2 h13
    (by rw [r13,x12.other _ (by decide),sp11]) ((r13 _).trans x12.value)
  refine ⟨_,_,ht,path.join (p12.join (p13.join fin)),⟨by rw [mf,m13,x12.mem,same],?_,?_,?_,?_,?_,?_⟩,res⟩
  · rw [other _ (by decide) (by decide),r13,x12.other _ (by decide),sp11]
  all_goals rw [other _ (by decide) (by decide),r13,x12.other _ (by decide),keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
