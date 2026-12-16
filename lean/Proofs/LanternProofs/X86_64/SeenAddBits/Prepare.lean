import LanternProofs.X86_64.SeenAddBits.Math

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem storeStep_r9 {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r9 i (.reg .r11) n) s =
      (s.writeMem .q (s.regs.get .r9 + addr i) (s.regs.get .r11)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


theorem storeStep_rdi {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .rdi i (.reg .r10) n) s =
      (s.writeMem .q (s.regs.get .rdi + addr i) (s.regs.get .r10)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl




structure Moving (e : Env) (m : Memory) (a : Args) (s : Cpu) (i j : Nat) : Prop where
  live : At e s i s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  copy : Header m a s.mem.read j
  sel : s.regs.get .rsi = addr a.selector
  root : s.regs.get .rdx = addr a.root
  bits : s.regs.get .rcx = addr a.bits
  ptr : s.regs.get .r9 = addr (dest m a)

def Path (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Log) (acc : List DataAccess) : Prop :=
  ∀ l' acc', Runs e m a t l' acc' → Runs e m a s (l ++ l') (acc ++ acc')

def introLog (e : Env) :=
  [(e.base+addr 0,op0),(e.base+addr 4,op4),(e.base+addr 8,op8),(e.base+addr 11,op11),
    (e.base+addr 18,op18),(e.base+addr 21,op21),(e.base+addr 24,op24)]
def introData (a : Args) : List DataAccess :=
  [⟨false,addr (a.seen+32),8⟩,
   ⟨false,addr (a.seen+24),8⟩,⟨true,addr (a.seen+32),8⟩]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u, Moving e m a u 28 0 ∧ Path e m a e.cpu u (introLog e) (introData a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.2.live,by simpa [s0,ha.1.offset] using ha.2.2.pc,rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl,ha.2.2.direction,rfl⟩
  have seen : s0.regs.get .rdi = addr a.seen := ha.2.2.argValues 0 (by simp [argsList])
  have selector : s0.regs.get .rsi = addr a.selector := ha.2.2.argValues 1 (by simp [argsList])
  have root : s0.regs.get .rdx = addr a.root := ha.2.2.argValues 2 (by simp [argsList])

  have bits : s0.regs.get .rcx = addr a.bits := ha.2.2.argValues 3 (by simp [argsList])
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  obtain ⟨s4,e0⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  have ptr0 : s0.regs.get .rdi + addr 32 = addr (a.seen+32) := by
    simp (config := {decide := true}) only [seen] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H4,v4,r4⟩ := read0 H0 e0 _ (u64At m (a.seen+32)) ptr0
    (by unfold Fits;omega) (by rw [mem])
  have acc0 : accessOf op0 s0 = [⟨false,addr (a.seen+32),8⟩] := by
    rw [← ptr0];simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s8,e4⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
  have ptr4 : s4.regs.get .rdi + addr 24 = addr (a.seen+24) := by
    simp (config := {decide := true}) only [v4,r4,seen] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H8,v8,r8⟩ := read4 H4 e4 _ (u64At m (a.seen+24)) ptr4
    (by unfold Fits;omega) (by rw [mem])
  have acc4 : accessOf op4 s4 = [⟨false,addr (a.seen+24),8⟩] := by
    rw [← ptr4];simp [accessOf,dataAccesses,operandAccess,op4,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s11,e8⟩ : ∃ t, t = step op8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,v11,r11⟩ := step8 H8 e8
  obtain ⟨s18,e11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H18,v18,r18⟩ := step11 H11 e11
  obtain ⟨s21,e18⟩ : ∃ t, t = step op18 s18 := ⟨_,rfl⟩
  obtain ⟨H21,v21,r21⟩ := step18 H18 e18
  obtain ⟨s24,e21⟩ : ∃ t, t = step op21 s21 := ⟨_,rfl⟩
  obtain ⟨H24,v24,r24⟩ := step21 H21 e21

  have val : s24.regs.get .r10 = addr (count m a+1) := by
    simp (config := {decide := true}) only [v24,r24,v21,r21,v18,r18,v11,r11,v8,r8,v4,r4,count,addr,BitVec.ofNat_add] <;> rfl
  have loc : s24.regs.get .rdi + addr 32 = addr (a.seen+32) := by
    simp (config := {decide := true}) only [v24,r24,v21,r21,v18,r18,v11,r11,v8,r8,v4,r4,seen,addr,BitVec.ofNat_add]
  have destPtr : s24.regs.get .r9 = addr (dest m a) := by
    have lt : count m a < 2^63 := by have := he.destFit;unfold Fits dest at *;omega
    have im : (Value.imulPair .q (addr (count m a)) 320).1 = addr (count m a * 320) :=
      imulPair_q_of_small _ 320 lt (by decide)
    simp (config := {decide := true}) only [v24,r24,v21,r21,v18,r18,v11,r11,v8,r8,v4,r4,seen]
    change addr (u64At m (a.seen+24)) + addr a.seen + (Value.imulPair .q (addr (count m a)) 320).1 = _
    rw [im,BitVec.add_comm _ (addr a.seen)]
    simp only [dest,table,addr,BitVec.ofNat_add]
  have acc24 : accessOf op24 s24 = [⟨true,addr (a.seen+32),8⟩] := by
    rw [← loc];simp [accessOf,dataAccesses,operandAccess,op24,storeAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s28,e24⟩ : ∃ u, u = step op24 s24 := ⟨_,rfl⟩
  let buf := s24.mem.writeSize .q (addr (a.seen+32)) (addr (count m a+1))
  have K : At e s28 28 buf ∧ s28.regs = s24.regs := by
    rw [e24,storeStep_rdi _ _ H24.live,loc,val]
    refine ⟨⟨H24.live,?_,rfl,H24.regs,H24.direction,H24.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,H24.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨K,r⟩ := K
  obtain ⟨code,w⟩ := writeWord ha (loaded ha H24) _ _ he.counterFit he.countBound (fun _ => he.counterByte)
  have wr : Write m (a.seen+32) (count m a+1) s28.mem.read := by
    rw [H24.memory,mem] at w
    rw [K.memory];unfold buf;rw [H24.memory];exact w
  refine ⟨s28,⟨K.self,by rw [K.memory];exact code,Header.start wr,?_,?_,?_,by rw [r,destPtr]⟩,?_⟩
  all_goals try solve | rw [r]; simp (config := {decide := true}) only [v24,r24,v21,r21,v18,r18,v11,r11,v8,r8,v4,r4,selector,root,bits]
  intro _ _ run
  have run := prepend ha H24 (loaded ha H24) (enc24 _).1 (enc24 _).2 e24 rfl rfl rfl acc24 run
  have run := prepend ha H21 (loaded ha H21) (enc21 _).1 (enc21 _).2 e21 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H18 (loaded ha H18) (enc18 _).1 (enc18 _).2 e18 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H11 (loaded ha H11) (enc11 _).1 (enc11 _).2 e11 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H8 (loaded ha H8) (enc8 _).1 (enc8 _).2 e8 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H4 (loaded ha H4) (enc4 _).1 (enc4 _).2 e4 rfl rfl rfl acc4 run
  have run := prepend ha H0 (loaded ha H0) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 run
  exact run

end Lantern.X86_64.SeenAddBits
