import LanternProofs.X86_64.SeenSuperset.Math

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

structure Row (e : Env) (a : Args) (m : Memory) (idx : Nat) (s : Cpu) (i : Nat) : Prop where
  live : At e s i e.cpu.mem
  ptr : s.regs.get .r9 = addr (row m a idx)
  rem : s.regs.get .r10 = addr (count m a-idx)
  sel : s.regs.get .rsi = addr a.selector
  root : s.regs.get .rdx = addr a.root
  bits : s.regs.get .rcx = addr a.bits
  out : s.regs.get .r8 = addr a.out

def Path (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Log) (acc : List DataAccess) : Prop :=
  ∀ l' acc', Runs e m a t l' acc' → Runs e m a s (l ++ l') (acc ++ acc')

def introLog (e : Env) :=
  [(e.base+addr 0,op0),(e.base+addr 4,op4),(e.base+addr 8,op8)]
def introData (a : Args) : List DataAccess :=
  [⟨false,addr (a.seen+32),8⟩,
   ⟨false,addr (a.seen+24),8⟩]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u, Row e a m 0 u 11 ∧ Path e m a e.cpu u (introLog e) (introData a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.2.live,by simpa [s0,ha.1.offset] using ha.2.2.pc,rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl,ha.2.2.direction,rfl⟩
  have seen : s0.regs.get .rdi = addr a.seen := ha.2.2.argValues 0 (by simp [argsList])
  have selector : s0.regs.get .rsi = addr a.selector := ha.2.2.argValues 1 (by simp [argsList])
  have root : s0.regs.get .rdx = addr a.root := ha.2.2.argValues 2 (by simp [argsList])

  have bits : s0.regs.get .rcx = addr a.bits := ha.2.2.argValues 3 (by simp [argsList])
  have out : s0.regs.get .r8 = addr a.out := ha.2.2.argValues 4 (by simp [argsList])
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
  have row : Row e a m 0 s11 11 := by
    refine ⟨H11,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [v11,r11,v8,r8,v4,r4,seen,selector,root,bits,out,row,count,table,Nat.sub_zero,Nat.zero_mul,Nat.add_zero] <;> simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _
  refine ⟨s11,row,?_⟩
  intro _ _ run
  have run := prepend ha H8 (loaded ha H8) (enc8 _).1 (enc8 _).2 e8 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H4 (loaded ha H4) (enc4 _).1 (enc4 _).2 e4 rfl rfl rfl acc4 run
  have run := prepend ha H0 (loaded ha H0) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 run
  exact run

end Lantern.X86_64.SeenSuperset
