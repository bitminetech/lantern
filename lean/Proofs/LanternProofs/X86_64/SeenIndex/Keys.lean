import LanternProofs.X86_64.SeenIndex.Clear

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
theorem step46 {mem : Mem} (h : At e s i mem) (ht : t = step op46 s) :
    At e t (i+3) mem ∧ t.regs.get .r8 = 0 ∧
      ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op46,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setReg,Regs.get_set_same,Value.writeView,Cpu.getReg] <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def keysLog (e : Env) := [(e.base+addr 32,op32),(e.base+addr 35,op35),(e.base+addr 39,op39),(e.base+addr 43,op43),
    (e.base+addr 46,op46)]
def keysData (a : Args) : List DataAccess := [⟨false,addr (a.seen+16),8⟩,⟨false,addr (a.seen+8),8⟩]

theorem beginKeys (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    {s32 : Cpu} (b : Clear e a l 0 s32 32) (c : Installed m l s32.mem.read empty) :
    ∃ t, Row e a l 0 t 49 ∧ Installed m l t.mem.read empty ∧ Path e m a s32 t (keysLog e) (keysData a) := by
  have H32 := b.live
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have hv : Valid l a := eq.symm ▸ he.valid
  unfold Fits at hf
  obtain ⟨s35,e32⟩ : ∃ t, t = step op32 s32 := ⟨_,rfl⟩
  obtain ⟨H35,v35,r35⟩ := step32 H32 e32
  obtain ⟨s39,e35⟩ : ∃ t, t = step op35 s35 := ⟨_,rfl⟩
  have ptr35 : s35.regs.get .rdi + addr 16 = addr (a.seen+16) := by
    rw [r35 _ (by decide),b.seen,← BitVec.ofNat_add]
  obtain ⟨H39,v39,r39⟩ := read35 H35 e35 _ (u64At m (a.seen+16)) ptr35
    (by unfold Fits;omega) (c.keep.head hv (i := 16) (by decide))
  have acc35 : accessOf op35 s35 = [⟨false,addr (a.seen+16),8⟩] := by
    rw [← ptr35];simp [accessOf,dataAccesses,operandAccess,op35,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s43,e39⟩ : ∃ t, t = step op39 s39 := ⟨_,rfl⟩
  have ptr39 : s39.regs.get .rdi + addr 8 = addr (a.seen+8) := by
    rw [r39 _ (by decide),r35 _ (by decide),b.seen,← BitVec.ofNat_add]
  obtain ⟨H43,v43,r43⟩ := read39 H39 e39 _ (u64At m (a.seen+8)) ptr39
    (by unfold Fits;omega) (c.keep.head hv (i := 8) (by decide))
  have acc39 : accessOf op39 s39 = [⟨false,addr (a.seen+8),8⟩] := by
    rw [← ptr39];simp [accessOf,dataAccesses,operandAccess,op39,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s46,e43⟩ : ∃ t, t = step op43 s43 := ⟨_,rfl⟩
  obtain ⟨H46,v46,r46⟩ := step43 H43 e43
  obtain ⟨s49,e46⟩ : ∃ t, t = step op46 s46 := ⟨_,rfl⟩
  obtain ⟨H49,v49,r49⟩ := step46 H46 e46
  refine ⟨s49,⟨H49.self,by rw [H49.memory];exact b.code,?_,?_,?_,?_,?_⟩,by rw [H49.memory];exact c,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [v49,r49,v46,r46,v43,r43,v39,r39,v35,r35,b.seen,b.lim,b.tab,Layout.mask,Layout.row,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;>
    simp only [eq,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base,addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _
  intro _ _ run
  have run := prepend ha H46 (by rw [H46.memory];exact b.code) (enc46 _).1 (enc46 _).2 e46 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H43 (by rw [H43.memory];exact b.code) (enc43 _).1 (enc43 _).2 e43 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H39 (by rw [H39.memory];exact b.code) (enc39 _).1 (enc39 _).2 e39 rfl rfl rfl acc39 run
  have run := prepend ha H35 (by rw [H35.memory];exact b.code) (enc35 _).1 (enc35 _).2 e35 rfl rfl rfl acc35 run
  have run := prepend ha H32 (by rw [H32.memory];exact b.code) (enc32 _).1 (enc32 _).2 e32 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenIndex
