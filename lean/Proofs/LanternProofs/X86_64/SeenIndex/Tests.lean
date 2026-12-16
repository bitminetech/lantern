import LanternProofs.X86_64.SeenIndex.Store

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
def Path (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Log) (acc : List DataAccess) : Prop :=
  ∀ l' acc', Runs e m a t l' acc' → Runs e m a s (l ++ l') (acc ++ acc')


variable {l : Layout} {T : Index}
structure Clear (e : Env) (a : Args) (l : Layout) (i : Nat) (s : Cpu) (k : Nat) : Prop where
  live : At e s k s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  seen : s.regs.get .rdi = addr a.seen
  lim : s.regs.get .r10 = addr l.slots
  tab : s.regs.get .r11 = addr l.table
  num : s.regs.get .rcx = addr i

structure Row (e : Env) (a : Args) (l : Layout) (i : Nat) (s : Cpu) (k : Nat) : Prop where
  live : At e s k s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  mask : s.regs.get .r10 = l.mask
  tab : s.regs.get .r11 = addr l.table
  ptr : s.regs.get .rsi = addr (l.row i)
  lim : s.regs.get .rdx = addr (l.count-i)
  num : s.regs.get .r8 = addr i
theorem always {mem : Mem} (code : bytesLoaded (imageBytes a.preset) e.base mem) (_ha : admitted e m a) (h : At e s i mem)
    (off : Val) (ht : t = step ⟨.jmp (.rel off),2⟩ s)
    (dist : addr (i+2) + off = addr j) (bound : j < length a.preset) :
    At e t j mem ∧ t.regs = s.regs := by
  have bytes : bytesLoaded (imageBytes a.preset) e.base s.mem := by rw [h.memory];exact code
  have dest : s.rip + addr 2 + off = e.base + addr j := by
    have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 2 + off) = true := by
    rw [dest]
    exact (bytes.2 ⟨j,by rw [bodySize];exact bound⟩).1
  rw [ht,step_jmp_rel _ _ _ h.live canon]
  exact ⟨⟨h.live,dest,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩

end Lantern.X86_64.SeenIndex
