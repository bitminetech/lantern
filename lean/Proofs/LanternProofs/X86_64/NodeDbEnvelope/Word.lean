import LanternProofs.X86_64.NodeDbEnvelope.Tag

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}

theorem step50 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step i50 s) :
    At e b (k+3) mem ∧ b.regs = s.regs ∧ Cc.eval .e b.flags = decide (s.regs.get .rax = 0#64) := by
  rw [hb,op50 h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp



def wordLog (e : Env) (a : Args) :=
  (e.base+50,i50) :: (e.base+53,i53) :: if a.value = 0 then endLog e else tagLog e a

theorem selectWord (he : Entry m a) (ha : admitted e m a)
    (h : At e s 50 e.cpu.mem)
    (queryVal : s.regs.get .r8 = addr a.slot) (wordVal : s.regs.get .rax = addr a.value)
    (live : a.live) :
    Runs e a s (ref m a) (wordLog e a) (exitData e a) := by
  have hv := (he.inside live).2.2

  obtain ⟨b,hb⟩ : ∃ b, b = step i50 s := ⟨_,rfl⟩
  obtain ⟨B,breg,flag⟩ := step50 h hb
  obtain ⟨c,hc⟩ : ∃ c, c = step i53 b := ⟨_,rfl⟩
  obtain ⟨C,creg⟩ := jump ha B .e 28 83 (by decide) rfl hc
  have eq : (s.regs.get .rax = 0#64) ↔ a.value = 0 := by
    rw [wordVal,← BitVec.toNat_inj]
    simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
  simp only [flag,decide_eq_true_eq,eq] at C
  unfold wordLog
  refine prepend ha h (loaded ha h) (op := i50) rfl (by decide) hb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha B (loaded ha B) (op := i53) rfl (by decide) hc rfl rfl rfl (items := []) rfl ?_
  have val : c.regs.get .rax = addr a.value := by rw [creg,breg,wordVal]
  by_cases nz : a.value = 0
  · simp only [nz,ite_true] at C ⊢
    exact finish he ha c C _ (by rw [val,reference he,ite_eq_right (Nat.not_lt.mpr live.1),
      ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_left nz,nz])
  · simp only [nz,ite_false] at C ⊢
    exact encode he ha C (by rw [creg,breg,queryVal]) val live nz

end Lantern.X86_64.NodeDbEnvelope
