import LanternProofs.X86_64.SeenFindKey.Math

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

structure Row (e : Env) (a : Args) (m : Memory) (h : Lantern.Reference.Address) (s : Cpu) (i : Nat) : Prop where
  live : At e s i e.cpu.mem
  seen : s.regs.get .rdi = addr a.seen
  key : s.regs.get .rsi = addr a.key
  out : s.regs.get .rdx = addr a.out
  ix : s.regs.get .r9 = h
  mask : s.regs.get .r10 = SeenProbe.mask m a
  table : s.regs.get .r11 = addr (SeenProbe.table m a)

def Path (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Log) (acc : List DataAccess) : Prop :=
  ∀ l' acc', Runs e m a t l' acc' → Runs e m a s (l ++ l') (acc ++ acc')

def introLog (e : Env) :=
  [(e.base+addr 0,op0),(e.base+addr 3,op3),(e.base+addr 10,op10),(e.base+addr 14,op14),
    (e.base+addr 21,op21),(e.base+addr 25,op25),(e.base+addr 32,op32),(e.base+addr 36,op36),
    (e.base+addr 39,op39),(e.base+addr 43,op43),(e.base+addr 46,op46),(e.base+addr 50,op50),
    (e.base+addr 53,op53),(e.base+addr 57,op57)]
def introData (a : Args) : List DataAccess :=
  [⟨false,addr (a.key+0),8⟩,
   ⟨false,addr (a.key+24),8⟩,
   ⟨false,addr (a.key+16),8⟩,
   ⟨false,addr (a.key+8),8⟩,
   ⟨false,addr (a.seen+88),8⟩,
   ⟨false,addr (a.seen+80),8⟩]

theorem prepare (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u, Row e a m (start m a) u 60 ∧ Path e m a e.cpu u (introLog e) (introData a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.2.live,by simpa [s0,ha.1.offset] using ha.2.2.pc,rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl,ha.2.2.direction,rfl⟩
  have seen : s0.regs.get .rdi = addr a.seen := ha.2.2.argValues 0 (by simp [argsList])
  have key : s0.regs.get .rsi = addr a.key := ha.2.2.argValues 1 (by simp [argsList])
  have out : s0.regs.get .rdx = addr a.out := ha.2.2.argValues 2 (by simp [argsList])

  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  have hf := he.geom.extentFits
  have hk := he.keyFit
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf hk
  obtain ⟨s3,e0⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  have ptr0 : s0.regs.get .rsi + addr 0 = addr (a.key+0) := by
    simp (config := {decide := true}) only [key] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 _ (u64At m (a.key+0)) ptr0
    (by unfold Fits;omega) (by rw [mem])
  have acc0 : accessOf op0 s0 = [⟨false,addr (a.key+0),8⟩] := by
    rw [← ptr0];simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s10,e3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
  obtain ⟨H10,v10,r10⟩ := op3Write H3 e3
  obtain ⟨s14,e10⟩ : ∃ t, t = step op10 s10 := ⟨_,rfl⟩
  have ptr10 : s10.regs.get .rsi + addr 24 = addr (a.key+24) := by
    simp (config := {decide := true}) only [v10,r10,v3,r3,key] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H14,v14,r14⟩ := step10 H10 e10 _ (u64At m (a.key+24)) ptr10
    (by unfold Fits;omega) (by rw [mem])
  have acc10 : accessOf op10 s10 = [⟨false,addr (a.key+24),8⟩] := by
    rw [← ptr10];simp [accessOf,dataAccesses,operandAccess,op10,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s21,e14⟩ : ∃ t, t = step op14 s14 := ⟨_,rfl⟩
  obtain ⟨H21,v21,r21⟩ := op3Write H14 e14
  obtain ⟨s25,e21⟩ : ∃ t, t = step op21 s21 := ⟨_,rfl⟩
  have ptr21 : s21.regs.get .rsi + addr 16 = addr (a.key+16) := by
    simp (config := {decide := true}) only [v21,r21,v14,r14,v10,r10,v3,r3,key] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H25,v25,r25⟩ := step21 H21 e21 _ (u64At m (a.key+16)) ptr21
    (by unfold Fits;omega) (by rw [mem])
  have acc21 : accessOf op21 s21 = [⟨false,addr (a.key+16),8⟩] := by
    rw [← ptr21];simp [accessOf,dataAccesses,operandAccess,op21,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s32,e25⟩ : ∃ t, t = step op25 s25 := ⟨_,rfl⟩
  obtain ⟨H32,v32,r32⟩ := op3Write H25 e25
  obtain ⟨s36,e32⟩ : ∃ t, t = step op32 s32 := ⟨_,rfl⟩
  have ptr32 : s32.regs.get .rsi + addr 8 = addr (a.key+8) := by
    simp (config := {decide := true}) only [v32,r32,v25,r25,v21,r21,v14,r14,v10,r10,v3,r3,key] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H36,v36,r36⟩ := step32 H32 e32 _ (u64At m (a.key+8)) ptr32
    (by unfold Fits;omega) (by rw [mem])
  have acc32 : accessOf op32 s32 = [⟨false,addr (a.key+8),8⟩] := by
    rw [← ptr32];simp [accessOf,dataAccesses,operandAccess,op32,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s39,e36⟩ : ∃ t, t = step op36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,v39,r39⟩ := step36 H36 e36
  obtain ⟨s43,e39⟩ : ∃ t, t = step op39 s39 := ⟨_,rfl⟩
  obtain ⟨H43,v43,r43⟩ := step39 H39 e39
  obtain ⟨s46,e43⟩ : ∃ t, t = step op43 s43 := ⟨_,rfl⟩
  obtain ⟨H46,v46,r46⟩ := step43 H43 e43
  obtain ⟨s50,e46⟩ : ∃ t, t = step op46 s46 := ⟨_,rfl⟩
  have ptr46 : s46.regs.get .rdi + addr 88 = addr (a.seen+88) := by
    simp (config := {decide := true}) only [v46,r46,v43,r43,v39,r39,v36,r36,v32,r32,v25,r25,v21,r21,v14,r14,v10,r10,v3,r3,seen] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H50,v50,r50⟩ := read46 H46 e46 _ (u64At m (a.seen+88)) ptr46
    (by unfold Fits;omega) (by rw [mem])
  have acc46 : accessOf op46 s46 = [⟨false,addr (a.seen+88),8⟩] := by
    rw [← ptr46];simp [accessOf,dataAccesses,operandAccess,op46,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s53,e50⟩ : ∃ t, t = step op50 s50 := ⟨_,rfl⟩
  obtain ⟨H53,v53,r53⟩ := step50 H50 e50
  obtain ⟨s57,e53⟩ : ∃ t, t = step op53 s53 := ⟨_,rfl⟩
  have ptr53 : s53.regs.get .rdi + addr 80 = addr (a.seen+80) := by
    simp (config := {decide := true}) only [v53,r53,v50,r50,v46,r46,v43,r43,v39,r39,v36,r36,v32,r32,v25,r25,v21,r21,v14,r14,v10,r10,v3,r3,seen] <;> exact (BitVec.ofNat_add ..).symm
  obtain ⟨H57,v57,r57⟩ := read53 H53 e53 _ (u64At m (a.seen+80)) ptr53
    (by unfold Fits;omega) (by rw [mem])
  have acc53 : accessOf op53 s53 = [⟨false,addr (a.seen+80),8⟩] := by
    rw [← ptr53];simp [accessOf,dataAccesses,operandAccess,op53,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s60,e57⟩ : ∃ t, t = step op57 s57 := ⟨_,rfl⟩
  obtain ⟨H60,v60,r60⟩ := step57 H57 e57
  have row : Row e a m (start m a) s60 60 := by
    refine ⟨H60,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [v60,r60,v57,r57,v53,r53,v50,r50,v46,r46,v43,r43,v39,r39,v36,r36,v32,r32,v25,r25,v21,r21,v14,r14,v10,r10,v3,r3,seen,key,out,start_eq,mix,mask,slots,table,Nat.add_zero] <;> simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _
  refine ⟨s60,row,?_⟩
  intro _ _ run
  have run := prepend ha H57 (loaded ha H57) (enc57 _).1 (enc57 _).2 e57 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H53 (loaded ha H53) (enc53 _).1 (enc53 _).2 e53 rfl rfl rfl acc53 run
  have run := prepend ha H50 (loaded ha H50) (enc50 _).1 (enc50 _).2 e50 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H46 (loaded ha H46) (enc46 _).1 (enc46 _).2 e46 rfl rfl rfl acc46 run
  have run := prepend ha H43 (loaded ha H43) (enc43 _).1 (enc43 _).2 e43 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H39 (loaded ha H39) (enc39 _).1 (enc39 _).2 e39 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H36 (loaded ha H36) (enc36 _).1 (enc36 _).2 e36 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H32 (loaded ha H32) (enc32 _).1 (enc32 _).2 e32 rfl rfl rfl acc32 run
  have run := prepend ha H25 (loaded ha H25) (enc25 _).1 (enc25 _).2 e25 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H21 (loaded ha H21) (enc21 _).1 (enc21 _).2 e21 rfl rfl rfl acc21 run
  have run := prepend ha H14 (loaded ha H14) (enc14 _).1 (enc14 _).2 e14 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H10 (loaded ha H10) (enc10 _).1 (enc10 _).2 e10 rfl rfl rfl acc10 run
  have run := prepend ha H3 (loaded ha H3) (enc3 _).1 (enc3 _).2 e3 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H0 (loaded ha H0) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 run
  exact run

end Lantern.X86_64.SeenFindKey
