import LanternProofs.X86_64.NodeDbEnvelope.Row

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}


def stopLog (e : Env) (a : Args) :=
  (e.base+17,i17) :: (e.base+21,i21) :: (e.base+24,i24) :: if a.stop ≤ a.slot then endLog e else rowLog e a

def stopData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.table+16),8⟩ :: if a.stop ≤ a.slot then exitData e a else rowData e a

theorem checkStop (he : Entry m a) (ha : admitted e m a)
    (h : At e s 17 e.cpu.mem)
    (tab : s.regs.get .rdi = addr a.table)
    (queryVal : s.regs.get .r8 = addr a.slot) (firstVal : s.regs.get .r9 = addr a.first)
    (zero : s.regs.get .rax = addr 0) (ok : ¬ a.slot < a.first) :
    Runs e a s (ref m a) (stopLog e a) (stopData e a) := by
  have bounds := he.bounds
  have header := he.header
  unfold stopLog stopData
  have fits17 : Fits (a.table+16) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr0 : s.regs.get .rdi + 16#64 = addr (a.table+16) := by
    rw [show s.regs.get .rdi = _ from tab,← show addr 16 = 16#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h i17 rfl (by decide) rfl rfl rfl .r10 (addr a.stop) [⟨false,addr (a.table+16),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op17 h.live]
    refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s.mem.readSize .q (s.regs.get .rdi + 16#64) = _
      rw [ptr0,h.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits17,he.stopEq]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,Scale.toVal,ptr0]
  intro s1 h1 val1 keep1
  refine cmpBranch ha h1 i21 rfl (by decide) rfl rfl rfl rfl (a.slot) (a.stop) ?_
    .ae (57) 83 (if a.stop ≤ a.slot then 83 else 26) (by decide) rfl rfl (by decide) ?_ _ _ ?_
  · rw [op21 h1.live,show s1.regs.get .r8 = _ from ((keep1 .r8 (by decide)).trans queryVal),show s1.regs.get .r10 = _ from val1] <;> rfl
  · rw [aboveEq _ _ (by omega) (by omega)]
    simp only [decide_eq_true_eq] <;>
      split <;> first | rfl | omega
  intro s2 h2 same2
  by_cases past : a.stop ≤ a.slot
  · rw [ite_eq_left past] at h2
    simp only [past,ite_true]
    refine finish he ha _ h2 _ (((congrArg (fun z => z.get .rax) same2).trans ((keep1 .rax (by decide)).trans zero)).trans ?_)
    rw [reference he,ite_eq_right ok,ite_eq_left past]
  · rw [ite_eq_right past] at h2
    simp only [past,ite_false]
    exact readRow he ha h2 ((congrArg (fun z => z.get .rdi) same2).trans ((keep1 .rdi (by decide)).trans tab)) ((congrArg (fun z => z.get .r8) same2).trans ((keep1 .r8 (by decide)).trans queryVal)) ((congrArg (fun z => z.get .r9) same2).trans ((keep1 .r9 (by decide)).trans firstVal)) ⟨by omega,by omega⟩

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+0,i0) :: (e.base+5,i5) :: (e.base+8,i8) :: (e.base+12,i12) :: (e.base+15,i15) :: if a.slot < a.first then endLog e else stopLog e a

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.query,8⟩ :: ⟨false,addr (a.table+8),8⟩ ::
  if a.slot < a.first then exitData e a else stopData e a

theorem setup (he : Entry m a) (ha : admitted e m a)
    (h : At e s 0 e.cpu.mem)
    (tab : s.regs.get .rdi = addr a.table) (query : s.regs.get .rsi = addr a.query) :
    Runs e a s (ref m a) (trace e m a) (accesses e m a) := by
  have bounds := he.bounds
  have header := he.header
  unfold trace accesses
  refine putStep ha h i0 rfl (by decide) rfl rfl rfl .rax (0) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op0 h.live]
    refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s1 h1 val1 keep1
  refine putStep ha h1 i5 rfl (by decide) rfl rfl rfl .r8 (addr a.slot) [⟨false,addr (a.query),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op5 h1.live]
    refine ⟨h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s1.mem.readSize .q (s1.regs.get .rsi) = _
      rw [((keep1 .rsi (by decide)).trans query),h1.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.queryFit,he.slotEq]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · simp [accessOf,dataAccesses,operandAccess,i5,Ea.addr,Ea.offset,Scale.toVal,((keep1 .rsi (by decide)).trans query)]
  intro s2 h2 val2 keep2
  have fits8 : Fits (a.table+8) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr2 : s2.regs.get .rdi + 8#64 = addr (a.table+8) := by
    rw [show s2.regs.get .rdi = _ from ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans tab)),← show addr 8 = 8#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h2 i8 rfl (by decide) rfl rfl rfl .r9 (addr a.first) [⟨false,addr (a.table+8),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op8 h2.live]
    refine ⟨h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s2.mem.readSize .q (s2.regs.get .rdi + 8#64) = _
      rw [ptr2,h2.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits8,he.firstEq]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,Scale.toVal,ptr2]
  intro s3 h3 val3 keep3
  refine cmpBranch ha h3 i12 rfl (by decide) rfl rfl rfl rfl (a.slot) (a.first) ?_
    .b (66) 83 (if a.slot < a.first then 83 else 17) (by decide) rfl rfl (by decide) ?_ _ _ ?_
  · rw [op12 h3.live,show s3.regs.get .r8 = _ from ((keep3 .r8 (by decide)).trans val2),show s3.regs.get .r9 = _ from val3] <;> rfl
  · rw [below _ _ (by omega) (by omega)]
    simp only [decide_eq_true_eq] <;>
      split <;> first | rfl | omega
  intro s4 h4 same4
  by_cases early : a.slot < a.first
  · rw [ite_eq_left early] at h4
    simp only [early,ite_true]
    refine finish he ha _ h4 _ (((congrArg (fun z => z.get .rax) same4).trans ((keep3 .rax (by decide)).trans ((keep2 .rax (by decide)).trans val1))).trans ?_)
    rw [reference he,ite_eq_left early];rfl
  · rw [ite_eq_right early] at h4
    simp only [early,ite_false]
    exact checkStop he ha h4 ((congrArg (fun z => z.get .rdi) same4).trans ((keep3 .rdi (by decide)).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans tab)))) ((congrArg (fun z => z.get .r8) same4).trans ((keep3 .r8 (by decide)).trans val2)) ((congrArg (fun z => z.get .r9) same4).trans val3) ((congrArg (fun z => z.get .rax) same4).trans ((keep3 .rax (by decide)).trans ((keep2 .rax (by decide)).trans val1))) early

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s := e.cpu
  have h : At e s 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ => rfl, ha.2.direction, rfl⟩
  exact setup he ha h (ha.2.argValues 0 (by simp [argsList])) (ha.2.argValues 1 (by simp [argsList]))

end Lantern.X86_64.NodeDbEnvelope
