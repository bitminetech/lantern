import LanternProofs.X86_64.AppendPendingDeposit.Capacity

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000



variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def guardLog (e : Env) (a : Args) : Log :=
  if (shape a).capped then
    (e.base+addr 21,checkLimit) :: (e.base+addr 28,rejectLimit) ::
      if a.count < 134217728 then roomLog e a else failLog e a
  else roomLog e a

def guardData (e : Env) (a : Args) :=
  if (shape a).capped then
    if a.count < 134217728 then roomData e a else [⟨false,e.cpu.regs.get .rsp,8⟩]
  else roomData e a

theorem guard (ha : admitted e m a) (he : Entry m a)
    (h : At e s 21 e.cpu.mem) (ptr : s.regs.get .rdi = addr a.state)
    (src : s.regs.get .rsi = addr a.deposit) (cx : s.regs.get .rcx = addr a.count)
    (start : s.regs.get .rax = addr a.start) (next : s.regs.get .rdx = addr a.next) :
    Runs e m a s (guardLog e a) (guardData e a) := by
  by_cases cap : (shape a).capped = true
  · have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    let b := step checkLimit s
    have hb : At e b 28 e.cpu.mem := by
      unfold b;rw [checkLimitStep h.live]
      exact h.same 7 h.live rfl rfl (fun _ _ => rfl) rfl rfl rfl
    have flag : Cc.eval .ae b.flags = decide (134217728 ≤ a.count) := by
      unfold b;rw [checkLimitStep h.live]
      change Cc.eval .ae (Flags.sub .q _ _ _) = _
      rw [flagAE,cx,he.countNat];rfl
    let t := step rejectLimit b
    have cutEq : cut (shape a) = 30 := by simp [cut,cap]
    obtain ⟨ht,regs⟩ := jump (t := t) ha hb .ae 46 (cut (shape a)+46)
      (by unfold bodyLen;omega) (by omega) rfl
    simp only [flag,decide_eq_true_eq] at ht
    rw [guardLog,guardData,ite_eq_left cap,ite_eq_left cap]
    refine prepend ha h (h.memory.symm ▸ bytes) (op := checkLimit)
      (by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction) (by cases shape a <;> decide)
      rfl rfl rfl rfl (items := []) rfl ?_
    refine prepend ha hb (hb.memory.symm ▸ bytes) (op := rejectLimit)
      (by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction) (by cases shape a <;> decide)
      rfl rfl rfl rfl (items := []) rfl ?_
    change Runs e m a t (if a.count < 134217728 then roomLog e a else failLog e a)
      (if a.count < 134217728 then roomData e a else [⟨false,e.cpu.regs.get .rsp,8⟩])
    by_cases good : a.count < 134217728
    · rw [ite_eq_right (by omega)] at ht
      rw [ite_eq_left good,ite_eq_left good]
      apply checkCapacity ha he ((shape_allowed a).mpr (.inr good)) (s := t) (by rw [cutEq];exact ht)
      all_goals rw [regs];unfold b;rw [checkLimitStep h.live]
      · exact ptr
      · exact src
      · exact cx
      · exact start
      · exact next
    · rw [ite_eq_left (by omega)] at ht
      rw [ite_eq_right good,ite_eq_right good]
      exact reject ha (fun ok => by have := (shape_allowed a).mp ok.1;simp [cap,good] at this) ht
  · simp only [guardLog,guardData,ite_eq_right cap]
    exact checkCapacity ha he ((shape_allowed a).mpr (.inl (by simp [cap])))
      (by simp only [cut,ite_eq_right cap];exact h) ptr src cx start next

def trace (e : Env) (a : Args) : Log :=
  (e.base+addr 0,load .rax (shape a).offset) :: (e.base+addr 7,load .rcx ((shape a).offset+8)) ::
    (e.base+addr 14,load .rdx ((shape a).offset+16)) :: guardLog e a

def accesses (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (header a),8⟩ :: ⟨false,addr (header a+8),8⟩ :: ⟨false,addr (header a+16),8⟩ :: guardData e a

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ => rfl,rfl,ha.2.direction,rfl⟩
  have ptr0 : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have src0 : s0.regs.get .rsi = addr a.deposit := ha.2.argValues 1 (by simp [argsList])
  let s1 := step (load .rax ((shape a).offset+0)) s0
  have h1 : At e s1 7 e.cpu.mem := by
    unfold s1;rw [readStep h0.live]
    refine h0.same 7 h0.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ptr1 : s1.regs.get .rdi = addr a.state := by unfold s1;rw [readStep h0.live];exact ptr0
  have loc0 : s0.regs.get .rdi + addr ((shape a).offset+0) = addr (header a+0) := by
    rw [ptr0,shape_offset,← BitVec.ofNat_add,← Nat.add_assoc];rfl
  have start : s1.regs.get .rax = addr a.start := by
    unfold s1;rw [readStep h0.live,Cpu.setRip_regs,setReg_q_same,loc0,h0.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.headerFit (by decide : 0+8 ≤ 24)),Nat.add_zero,he.startEq]
  refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := load .rax ((shape a).offset+0)) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl
    (items := [⟨false,addr (header a+0),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,load,Ea.addr,Ea.offset,ptr0,shape_offset,header,← BitVec.ofNat_add]
    <;> rfl
  let s2 := step (load .rcx ((shape a).offset+8)) s1
  have h2 : At e s2 14 e.cpu.mem := by
    unfold s2;rw [readStep h1.live]
    refine h1.same 7 h1.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ptr2 : s2.regs.get .rdi = addr a.state := by unfold s2;rw [readStep h1.live];exact ptr1
  have loc1 : s1.regs.get .rdi + addr ((shape a).offset+8) = addr (header a+8) := by
    rw [ptr1,shape_offset,← BitVec.ofNat_add,← Nat.add_assoc];rfl
  have count : s2.regs.get .rcx = addr a.count := by
    unfold s2;rw [readStep h1.live,Cpu.setRip_regs,setReg_q_same,loc1,h1.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.headerFit (by decide : 8+8 ≤ 24)),he.countEq]
  refine prepend ha h1 (h1.memory.symm ▸ bytes) (op := load .rcx ((shape a).offset+8)) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl
    (items := [⟨false,addr (header a+8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,load,Ea.addr,Ea.offset,loc1]
    <;> rfl
  let s3 := step (load .rdx ((shape a).offset+16)) s2
  have h3 : At e s3 21 e.cpu.mem := by
    unfold s3;rw [readStep h2.live]
    refine h2.same 7 h2.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ptr3 : s3.regs.get .rdi = addr a.state := by unfold s3;rw [readStep h2.live];exact ptr2
  have loc2 : s2.regs.get .rdi + addr ((shape a).offset+16) = addr (header a+16) := by
    rw [ptr2,shape_offset,← BitVec.ofNat_add,← Nat.add_assoc];rfl
  have next : s3.regs.get .rdx = addr a.next := by
    unfold s3;rw [readStep h2.live,Cpu.setRip_regs,setReg_q_same,loc2,h2.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.headerFit (by decide : 16+8 ≤ 24)),he.nextEq]
  refine prepend ha h2 (h2.memory.symm ▸ bytes) (op := load .rdx ((shape a).offset+16)) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl
    (items := [⟨false,addr (header a+16),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,load,Ea.addr,Ea.offset,loc2]
    <;> rfl

  apply guard ha he h3 ptr3 _ _ _ next
  · unfold s3;rw [readStep h2.live];change s2.regs.get .rsi = _
    unfold s2;rw [readStep h1.live];change s1.regs.get .rsi = _
    unfold s1;rw [readStep h0.live];exact src0
  · unfold s3;rw [readStep h2.live];exact count
  · unfold s3;rw [readStep h2.live];change s2.regs.get .rax = _
    unfold s2;rw [readStep h1.live];exact start

end Lantern.X86_64.AppendPendingDeposit
