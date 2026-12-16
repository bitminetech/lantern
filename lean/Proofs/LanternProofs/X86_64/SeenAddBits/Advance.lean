import LanternProofs.X86_64.SeenAddBits.Store

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

theorem compareEnd {b : Cpu} {mem : Mem} (h : At e s 120 mem) (hb : b = step op120 s)
    (hi : i < 256) (x : s.regs.get .r10 = addr (i+1)) :
    At e b 127 mem ∧ b.regs = s.regs ∧ Cc.eval .b b.flags = decide (i+1 < 256) := by
  have hh : step op120 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) 256 s.flags)).setRip (s.rip+addr 7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,x,Flags.fromResult,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
  <;> rfl

def tailLog (e : Env) := [(e.base+addr 112,op112),(e.base+addr 117,op117),(e.base+addr 120,op120),(e.base+addr 127,op127)]

theorem advance (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    (b : Cursor e m a i s 112) (val : (s.regs.get .rax).setWidth 8 = payload m a i) :
    ∃ t, Cursor e m a (i+1) t (if i+1 < 256 then 100 else 129) ∧
      Path e m a s t (tailLog e) [⟨true,addr (dest m a+64+i),1⟩] := by
  obtain ⟨s117,H117,code,post,r117,walk⟩ := storeByte he ha hi b val
  obtain ⟨s120,e117⟩ : ∃ t, t = step op117 s117 := ⟨_,rfl⟩
  obtain ⟨H120,v120,r120⟩ := step117 H117 e117
  have num : s120.regs.get .r10 = addr (i+1) := by
    rw [v120,r117,b.num];unfold addr;rw [BitVec.ofNat_add];rfl
  obtain ⟨s127,e120⟩ : ∃ t, t = step op120 s120 := ⟨_,rfl⟩
  obtain ⟨H127,r127,flag⟩ := compareEnd H120 e120 hi num
  obtain ⟨s129,e127⟩ : ∃ t, t = step op127 s127 := ⟨_,rfl⟩
  obtain ⟨H129,r129⟩ := jump (j := 100) H127.self (by rw [H127.memory];exact code) .b (-29) e127 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [H127.memory] at H129
  refine ⟨s129,⟨H129.self,by rw [H129.memory];exact code,by rw [H129.memory];exact post,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r129,r127,num,r120,r117,b.ptr,b.lim,b.bits]
  intro _ _ run
  apply walk
  have run := prepend ha H127 (by rw [H127.memory];exact code) (enc127 _).1 (enc127 _).2 e127 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H120 (by rw [H120.memory];exact code) (enc120 _).1 (enc120 _).2 e120 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H117 code (enc117 _).1 (enc117 _).2 e117 rfl rfl rfl (items := []) rfl run
  exact run

theorem exitRun (he : Entry m a) (ha : admitted e m a) (b : Cursor e m a 256 s 129) :
    Runs e m a s (exitPath e 129) (returnData e) :=
  finish he ha b.live b.code (enc129 _) (enc131 _) (b.progress.finish he)

end Lantern.X86_64.SeenAddBits
