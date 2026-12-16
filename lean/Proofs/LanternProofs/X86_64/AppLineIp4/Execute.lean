import LanternProofs.X86_64.AppLineIp4.Loop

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

theorem setup (he : Entry m a) (ha : admitted e m a) (h : LiveAt e 0 s)
    (memory : s.mem.read = m) (src : s.regs.get .rdi = addr a.value) (dst : s.regs.get .rsi = addr a.line) :
    Play e m a s (trace e a) := by
  unfold trace
  have obs : accessOf i0 s = [⟨false,addr a.line,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,dst]
  have fit : Fits a.line 8 := by have := bounds he;unfold Fits;omega
  obtain ⟨s1,eq1⟩ : ∃ t, t = step i0 s := ⟨_,rfl⟩
  obtain ⟨B1,v1,r1⟩ := read3 h.atPC eq1 a.line a.used ((BitVec.add_zero _).trans dst) fit (by rw [memory];exact he.usedEq)
  have h1 := h.next B1
  have m1 := B1.memory
  refine pre ha h enc0 eq1 rfl rfl rfl [⟨false,addr a.line,8⟩] obs _ ?_
  obtain ⟨s2,eq2⟩ : ∃ t, t = step i3 s1 := ⟨_,rfl⟩
  obtain ⟨B2,v2,r2⟩ := step3 h1.atPC eq2
  have h2 := h1.next B2
  have m2 := B2.memory
  refine pre ha h1 enc3 eq2 rfl rfl rfl [] rfl _ ?_
  obtain ⟨s3,eq3⟩ : ∃ t, t = step i8 s2 := ⟨_,rfl⟩
  obtain ⟨B3,v3,r3⟩ := step8 h2.atPC eq3
  have h3 := h2.next B3
  have m3 := B3.memory
  refine pre ha h2 enc8 eq3 rfl rfl rfl [] rfl _ ?_
  refine groups he ha 4 0 0 rfl ⟨h3,
    ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans ((r1 .rdi (by decide)).trans src))),
    ((r3 .rsi (by decide)).trans ((r2 .rsi (by decide)).trans ((r1 .rsi (by decide)).trans dst))),
    ((r3 .rcx (by decide)).trans v2),
    ((r3 .r8 (by decide)).trans ((r2 .r8 (by decide)).trans v1)),
    v3⟩ ?_
  rw [(m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))),memory]
  exact start m a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Play e m a e.cpu (trace e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory


  have value : e.cpu.regs.get .rdi = addr a.value := ha.2.argValues 0 (by simp [argsList])
  have line : e.cpu.regs.get .rsi = addr a.line := ha.2.argValues 1 (by simp [argsList])
  exact setup he ha ⟨H0,code⟩ mem value line

end Lantern.X86_64.AppLineIp4
