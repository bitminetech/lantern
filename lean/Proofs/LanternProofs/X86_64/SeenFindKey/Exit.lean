import LanternProofs.X86_64.SeenFindKey.Words

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .rdx i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .rdx + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl



def advanceLog (e : Env) := [(e.base+addr 122,op122),(e.base+addr 125,op125)]
def publishLog (e : Env) := (e.base+addr 136,op136) :: exitPath e 139
def publishData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e
def emptyLog (e : Env) := [(e.base+addr 127,op127),(e.base+addr 129,op129)] ++ publishLog e
def foundLog (e : Env) := [(e.base+addr 131,op131)] ++ publishLog e

theorem emitResult (he : Entry .find m a) (ha : admitted e m a)
    (b : At e s 136 e.cpu.mem) (out : s.regs.get .rdx = addr a.out)
    (value : s.regs.get .rax = addr n) (bound : n < 2^64) (hit : lookup m a = n) :
    Runs e m a s (publishLog e) (publishData e a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = step op136 s := ⟨_,rfl⟩
  let buf := s.mem.writeSize .q (addr a.out) (addr n)
  have H : At e u 139 buf := by
    rw [eq,storeStep _ _ b.live,out,value,show addr 0 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨b.live,?_,rfl,b.regs,b.direction,b.fp⟩
    rw [Cpu.setRip_rip,b.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have acc : accessOf op136 s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op136,storeAt,Ea.addr,Ea.offset,out]
  obtain ⟨img,w⟩ := writeWord ha (loaded ha b) a.out _ (he.output rfl).1 bound (fun _ => id)
  have ok : Post .find m a 0 u.mem.read := by
    rw [H.memory]
    have mem : s.mem.read = m := by rw [b.memory]; exact funext ha.2.2.memory
    have wr : Write s.mem.read a.out n buf.read := w
    rw [mem] at wr
    refine ⟨⟨rfl,?_⟩,wr.frame⟩
    change HoldsU64 _ _ (lookup m a)
    rw [hit];exact wr.holds
  have run := finish he ha H.self (by rw [H.memory];exact img) (enc139 _) (enc141 _) ok
  exact prepend ha b (loaded ha b) (enc136 _).1 (enc136 _).2 eq rfl rfl rfl acc run

theorem emptyRun (he : Entry .find m a) (ha : admitted e m a) {s127 : Cpu}
    (b : Row e a m h s127 127) (eq : lookup m a = 0) :
    Runs e m a s127 (emptyLog e) (publishData e a) := by
  have H127 := b.live
  obtain ⟨s129,e127⟩ : ∃ t, t = step op127 s127 := ⟨_,rfl⟩
  obtain ⟨H129,v129,r129⟩ := i66Write H127 e127
  obtain ⟨s136,e129⟩ : ∃ t, t = step op129 s129 := ⟨_,rfl⟩
  obtain ⟨H136,r136⟩ := always (j := 136) ha H129 5 e129
    (by decide) (by cases a.preset <;> decide)
  have run := emitResult he ha H136 (by rw [r136,r129 _ (by decide),b.out])
    (by rw [r136,v129];rfl) (by decide) eq
  have run := prepend ha H129 (loaded ha H129) (enc129 _).1 (enc129 _).2 e129 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H127 (loaded ha H127) (enc127 _).1 (enc127 _).2 e127 rfl rfl rfl (items := []) rfl run
  exact run

theorem foundRun (he : Entry .find m a) (ha : admitted e m a) {s131 : Cpu}
    (b : Row e a m h s131 131) (eq : lookup m a = 1) :
    Runs e m a s131 (foundLog e) (publishData e a) := by
  have H131 := b.live
  obtain ⟨s136,e131⟩ : ∃ t, t = step op131 s131 := ⟨_,rfl⟩
  obtain ⟨H136,v136,r136⟩ := step131 H131 e131
  have run := emitResult he ha H136 (by rw [r136 _ (by decide),b.out])
    (by rw [v136];rfl) (by decide) eq
  have run := prepend ha H131 (loaded ha H131) (enc131 _).1 (enc131 _).2 e131 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenFindKey
