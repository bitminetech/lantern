import LanternProofs.X86_64.SeenAddKey.Store

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def endLog (e : Env) := [(e.base+addr 124,op124),(e.base+addr 127,op127),(e.base+addr 131,op131)] ++ exitPath e 135
def endData (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address) :=
  ⟨true,addr (a.seen+16),8⟩ :: ⟨true,addr (cell m a h),4⟩ :: returnData e

theorem saveIndex (he : Entry .add m a) (ha : admitted e m a)
    (b : At e s 131 s.mem) (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (ptr : s.regs.get .r11 + s.regs.get .r9 * 4 = addr (cell m a h))
    (value : s.regs.get .rax = addr (count m a + 1))
    (eq : t = step op131 s) :
    At e t 135 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧
    WriteIndex s.mem.read (cell m a h) (count m a+1) t.mem.read ∧
    accessOf op131 s = [⟨true,addr (cell m a h),4⟩] := by
  have x := indexWrite s.mem _ _ (he.cellFit h) he.countBound
  rw [eq,writeCell b.live _ value he.countBound,ptr]
  refine ⟨⟨b.live,?_,rfl,b.regs,b.direction,b.fp⟩,⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩,x,?_⟩
  · rw [Cpu.setRip_rip,b.pc,BitVec.add_assoc];rfl
  · have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    exact (x.frame _ (fun w => ha.2.2.dataApart _ (he.indexByte w) inCode)).trans (code.2 j).2
  · rw [← ptr]
    simp [accessOf,dataAccesses,operandAccess,op131,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl] <;> rfl

theorem publishCount (he : Entry .add m a) (ha : admitted e m a) {s124 : Cpu} {ans : Nat}
    (p : Seek .add m a (start m a) n h ans) (H124 : At e s124 124 s124.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s124.mem)
    (seen : s124.regs.get .rdi = addr a.seen) (value : s124.regs.get .rax = addr (count m a))
    (ptr : s124.regs.get .r11 + s124.regs.get .r9 * 4 = addr (cell m a h))
    (prog : Copy m a s124.mem.read 32) :
    Runs e m a s124 (endLog e) (endData e m a h) := by
  obtain ⟨s127,e124⟩ : ∃ t, t = step op124 s124 := ⟨_,rfl⟩
  obtain ⟨H127,v127,r127⟩ := step124 H124 e124
  have img : bytesLoaded (imageBytes a.preset) e.base s127.mem := by rw [H127.memory];exact code
  have bound := he.countBound
  have val : s127.regs.get .rax = addr (count m a+1) := by
    rw [v127,value];unfold addr;rw [BitVec.ofNat_add];rfl
  have out : s127.regs.get .rdi + addr 16 = addr (a.seen+16) := by
    rw [r127 _ (by decide),seen,← BitVec.ofNat_add]
  obtain ⟨s131,e127⟩ : ∃ t, t = step op127 s127 := ⟨_,rfl⟩
  have acc127 : accessOf op127 s127 = [⟨true,addr (a.seen+16),8⟩] := by
    rw [← out];simp [accessOf,dataAccesses,operandAccess,op127,storeAt,Ea.addr,Ea.offset] <;> rfl
  let buf := s127.mem.writeSize .q (addr (a.seen+16)) (addr (count m a+1))
  have H131 : At e s131 131 buf ∧ s131.regs = s127.regs := by
    rw [e127,storeStep_rdi _ _ H127.live,out,val]
    refine ⟨⟨H127.live,?_,rfl,H127.regs,H127.direction,H127.fp⟩,rfl⟩
    rw [Cpu.setRip_rip,H127.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨H131,r131⟩ := H131
  obtain ⟨img',w⟩ := writeWord ha img (a.seen+16) (count m a+1) he.counterFit (by omega)
    (fun _ => he.counterByte)
  have img131 : bytesLoaded (imageBytes a.preset) e.base s131.mem := by rw [H131.memory];exact img'
  have wr : Write s124.mem.read (a.seen+16) (count m a+1) s131.mem.read := by
    rw [H131.memory,← H127.memory]; exact w
  obtain ⟨s135,e131⟩ : ∃ t, t = step op131 s131 := ⟨_,rfl⟩
  obtain ⟨H135,img135,x,acc131⟩ := saveIndex (h := h) he ha H131.self img131
    (by rw [r131,r127 _ (by decide),r127 _ (by decide),ptr]) (by rw [r131,val]) e131
  have run := finish he ha H135 img135 (enc135 _) (enc137 _) (finishInsert he p prog wr x)
  have run := prepend ha H131 img131 (enc131 _).1 (enc131 _).2 e131 rfl rfl rfl acc131 run
  have run := prepend ha H127 img (enc127 _).1 (enc127 _).2 e127 rfl rfl rfl acc127 run
  exact prepend ha H124 code (enc124 _).1 (enc124 _).2 e124 rfl rfl rfl (items := []) rfl run

end Lantern.X86_64.SeenAddKey
