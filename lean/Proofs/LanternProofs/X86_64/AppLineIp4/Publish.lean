import LanternProofs.X86_64.AppLineIp4.Branch

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

theorem publishSize (he : Entry m a) (ha : admitted e m a) (h : LiveAt e 95 s)
    (loc : s.regs.get .rsi = addr a.line) (val : s.regs.get .r8 = addr (a.used+n))
    (pr : Progress m a s.mem.read n bs) (stop : bs = [] ∨ 512 ≤ a.used+n) :
    Play e m a s (lastLog e a) := by
  have fit : Fits a.line 8 := by have := bounds he;unfold Fits;omega
  have bound : a.used+n < 2^64 := by have := bounds he;have := pr.le;unfold total at *;omega
  obtain ⟨b,hb⟩ : ∃ b, b = step i95 s := ⟨_,rfl⟩
  obtain ⟨code,w⟩ := writeWord ha h.code a.line (a.used+n) fit bound (fun _ hq => .inl hq)
  have bm : b.mem = s.mem.writeSize .q (addr a.line) (addr (a.used+n)) := by
    rw [hb,wordStep h.atPC.live,loc,val];rfl
  have B : At e b 98 b.mem := by
    rw [hb,wordStep h.atPC.live]
    exact ⟨h.atPC.live,by rw [Cpu.setRip_rip,h.atPC.pc,BitVec.add_assoc];rfl,rfl,
      h.atPC.regs,h.atPC.direction,h.atPC.fp⟩
  have obs : accessOf i95 s = [⟨true,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i95,Ea.addr,Ea.offset,loc]
  exact pre ha h enc95 hb rfl rfl rfl _ obs _
    (finish he ha B (bm.symm ▸ code) enc98 enc100 (by rw [bm];exact pr.finish he (pr.done stop) w))

end Lantern.X86_64.AppLineIp4
