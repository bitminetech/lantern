import LanternProofs.X86_64.SidecarGloas.Steps


namespace Lantern.X86_64.SidecarGloas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192



variable {e : Env} {m : Memory} {a : Args}

theorem finish (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {v : Nat} (h : At e s 48 (output e a v)) :
    Runs e a s v [(e.base+48,zeroStatus),(e.base+50,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨D,z⟩ := zeroed h hd
  have last := done he ha v 50 rfl (by decide) d D z
  exact prepend ha h (h.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last

theorem accept (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (p : At e s 41 (output e a 0)) :
    Runs e a s 1 [(e.base+41,op10),(e.base+48,zeroStatus),(e.base+50,returnInstr)]
      [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have outArg : s.regs.get .rdx = addr a.out :=
    (p.regs .rdx (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨b,hb⟩ : ∃ b, b = step op10 s := ⟨_,rfl⟩
  have ht : At e b 48 (output e a 1) := by
    rw [hb,setStep p.live]
    refine ⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩
    · change s.rip + addr 7 = _
      rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change s.mem.writeSize .q _ _ = _
      rw [p.memory,outArg]; rfl
  have acc : accessOf op10 s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op10,Ea.addr,Ea.offset,outArg]
  exact prepend ha p (p.memory.symm ▸ afterStore he ha 0) rfl (by decide) hb rfl rfl rfl acc (finish he ha ht)

end Lantern.X86_64.SidecarGloas
