import LanternProofs.X86_64.SeenIndex.Put

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}

theorem test14 (ha : admitted e m a) (hn : i < 2^64)
    {s14 : Cpu} (b : Clear e a l i s14 14) :
    ∃ u, Clear e a l i u (if i = 0 then 32 else 19) ∧ u.mem = s14.mem ∧
      Path e m a s14 u [(e.base+addr 14,op14),(e.base+addr 17,op17)] [] := by
  have H14 := b.live
  obtain ⟨s17,e14⟩ : ∃ t, t = step op14 s14 := ⟨_,rfl⟩
  obtain ⟨H17,r17,fl⟩ := flags14 H14 e14 hn b.num
  obtain ⟨s19,e17⟩ : ∃ t, t = step op17 s17 := ⟨_,rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base s17.mem := by rw [H17.memory];exact b.code
  obtain ⟨H19,r19⟩ := jump (j := 32) H17.self code .e 13 e17 _ fl (by decide)
    (by cases a.preset <;> decide)
  refine ⟨s19,⟨H19.self,?_,?_,?_,?_,?_⟩,H19.memory.trans H17.memory,?_⟩
  · rw [H19.memory];exact code
  all_goals try solve | rw [r19,r17];exact b.tab | rw [r19,r17];exact b.num | rw [r19,r17];exact b.lim | rw [r19,r17];exact b.seen
  intro _ _ run
  have run := prepend ha H17 (by rw [H17.memory];exact b.code) (enc17 _).1 (enc17 _).2 e17 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H14 (by rw [H14.memory];exact b.code) (enc14 _).1 (enc14 _).2 e14 rfl rfl rfl (items := []) rfl run
  exact run

theorem test49 (ha : admitted e m a) (hn : (l.count-i) < 2^64)
    {s49 : Cpu} (b : Row e a l i s49 49) :
    ∃ u, Row e a l i u (if (l.count-i) = 0 then 131 else 54) ∧ u.mem = s49.mem ∧
      Path e m a s49 u [(e.base+addr 49,op49),(e.base+addr 52,op52)] [] := by
  have H49 := b.live
  obtain ⟨s52,e49⟩ : ∃ t, t = step op49 s49 := ⟨_,rfl⟩
  obtain ⟨H52,r52,fl⟩ := flags49 H49 e49 hn b.lim
  obtain ⟨s54,e52⟩ : ∃ t, t = step op52 s52 := ⟨_,rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base s52.mem := by rw [H52.memory];exact b.code
  obtain ⟨H54,r54⟩ := jump (j := 131) H52.self code .e 77 e52 _ fl (by decide)
    (by cases a.preset <;> decide)
  refine ⟨s54,⟨H54.self,?_,?_,?_,?_,?_,?_⟩,H54.memory.trans H52.memory,?_⟩
  · rw [H54.memory];exact code
  all_goals try solve | rw [r54,r52];exact b.tab | rw [r54,r52];exact b.num | rw [r54,r52];exact b.lim | rw [r54,r52];exact b.mask | rw [r54,r52];exact b.ptr
  intro _ _ run
  have run := prepend ha H52 (by rw [H52.memory];exact b.code) (enc52 _).1 (enc52 _).2 e52 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H49 (by rw [H49.memory];exact b.code) (enc49 _).1 (enc49 _).2 e49 rfl rfl rfl (items := []) rfl run
  exact run

def introLog (e : Env) := [(e.base+addr 0,op0),(e.base+addr 4,op4),(e.base+addr 8,op8),(e.base+addr 11,op11)]
def introData (a : Args) : List DataAccess :=
  [⟨false,addr (a.seen+88),8⟩,⟨false,addr (a.seen+80),8⟩]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Clear e a (layout m a) (layout m a).slots s 14 ∧ s.mem.read = m ∧
      Path e m a e.cpu s (introLog e) (introData a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.2.live,by simpa [s0,ha.1.offset] using ha.2.2.pc,rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl,ha.2.2.direction,rfl⟩
  have seen : s0.regs.get .rdi = addr a.seen := ha.2.2.argValues 0 (by simp [argsList])

  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  obtain ⟨s4,e0⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  have ptr0 : s0.regs.get .rdi + addr 88 = addr (a.seen+88) := by
    rw [seen,← BitVec.ofNat_add]
  obtain ⟨H4,v4,r4⟩ := read0 H0 e0 _ (u64At m (a.seen+88)) ptr0
    (by unfold Fits;omega) (by rw [mem])
  have acc0 : accessOf op0 s0 = [⟨false,addr (a.seen+88),8⟩] := by
    rw [← ptr0];simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s8,e4⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
  have ptr4 : s4.regs.get .rdi + addr 80 = addr (a.seen+80) := by
    rw [r4 _ (by decide),seen,← BitVec.ofNat_add]
  obtain ⟨H8,v8,r8⟩ := read4 H4 e4 _ (u64At m (a.seen+80)) ptr4
    (by unfold Fits;omega) (by rw [mem])
  have acc4 : accessOf op4 s4 = [⟨false,addr (a.seen+80),8⟩] := by
    rw [← ptr4];simp [accessOf,dataAccesses,operandAccess,op4,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s11,e8⟩ : ∃ t, t = step op8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,v11,r11⟩ := step8 H8 e8
  obtain ⟨s14,e11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,v14,r14⟩ := step11 H11 e11
  refine ⟨s14,⟨H14.self,loaded ha H14,?_,?_,?_,?_⟩,by rw [H14.memory,mem],?_⟩
  all_goals try solve | simp (config := {decide := true}) only [v14,r14,v11,r11,v8,r8,v4,r4,seen,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base] <;> simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _
  intro _ _ run
  have run := prepend ha H11 (loaded ha H11) (enc11 _).1 (enc11 _).2 e11 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H8 (loaded ha H8) (enc8 _).1 (enc8 _).2 e8 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H4 (loaded ha H4) (enc4 _).1 (enc4 _).2 e4 rfl rfl rfl acc4 run
  have run := prepend ha H0 (loaded ha H0) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl acc0 run
  exact run

end Lantern.X86_64.SeenIndex
