import LanternProofs.X86_64.StateCacheInit.Memory
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

open Lantern.Proofs.X86_64.lantern_node_eth1_check (putRegSame putRegOther)

def start (e : Env) (a : Args) : Log :=
  [(e.base+addr 0,i0),
    (e.base+addr 4,i1),
    (e.base+addr 8,i2),
    (e.base+addr 13,i3 (displacement e a)),
    (e.base+addr 20,i4),
    (e.base+addr 25,i5)]

def saves (e : Env) : List DataAccess := [⟨true,slot e 40,8⟩,⟨true,slot e 32,8⟩]

theorem beginPath (ha : admitted e m a) :
    ∃ s, At e s 27 s.mem ∧ s.mem = buf e a ∧ Frame e a s.mem ∧ Saved e s ∧
      s.regs.get .rdi = addr a.validators ∧ s.regs.get .rsi = addr a.table ∧
      s.regs.get .rdx = slot e 24 ∧ s.regs.get .rcx = 0 ∧
      advance e m a e.cpu (start e a) (saves e) [] s := by
  let s1 := adjust e.cpu false (sp e)
  have eq : step i0 e.cpu = s1 := reserveStep _ ha.2.live
  have pc : e.cpu.rip = e.base + addr 0 := by simpa using pcStart ha
  have h1 : At e s1 4 e.cpu.mem :=
    ⟨by change e.cpu.rip + addr 4 = _;rw [pcStart ha],putRegSame _ _ _ _,ha.2.live,rfl,rfl,rfl⟩
  have k0 (g : GPR) (hg : g ≠ .rsp) : s1.regs.get g = e.cpu.regs.get g := putRegOther _ _ _ _ _ hg
  have w0 := prepend ha ha.2.live pc (loadBytes ha) (op:=i0) rfl (by decide) eq.symm rfl rfl rfl
    (items:=[]) rfl (heightAt (n:=0) (by simp [slot,sp]) (by decide))
  have fr0 : Frame e a e.cpu.mem := ⟨fun _ _ _ => rfl,rfl⟩
  have idx : s1.regs.get .rdi = addr a.validators :=
    (k0 _ (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have out : s1.regs.get .rsi = addr a.cache :=
    (k0 _ (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s2,E1⟩ : ∃ t, t = step (i1) s1 := ⟨_,rfl⟩
  have A1 : accessOf i1 s1 = [⟨true,slot e 40,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i1,Ea.addr,Ea.offset]
    rw [h1.sp] <;> unfold slot <;> bv_omega
  have w1 := prepend ha h1.live h1.pc (loaded ha h1 fr0) (op:=i1) rfl
    (by change 8 ≤ 102;decide) E1 rfl rfl rfl A1 (heightAt h1.sp (by decide))
  obtain ⟨h2,k1⟩ := i1Write h1 E1
  rw [h1.sp,h1.memory,idx] at h2
  have fr1 := savedFrame (n:=40) (v:=addr a.validators) ha fr0 (by decide) (by decide)
  obtain ⟨s3,E2⟩ : ∃ t, t = step (i2) s2 := ⟨_,rfl⟩
  have A2 : accessOf i2 s2 = [⟨true,slot e 32,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i2,Ea.addr,Ea.offset]
    rw [h2.sp] <;> unfold slot <;> bv_omega
  have w2 := prepend ha h2.live h2.pc (loaded ha h2 fr1) (op:=i2) rfl
    (by change 13 ≤ 102;decide) E2 rfl rfl rfl A2 (heightAt h2.sp (by decide))
  obtain ⟨h3,k2⟩ := i2Write h2 E2
  rw [h2.sp,h2.memory,k1,out,show slot e 40 + 8 = slot e 32 by unfold slot;bv_omega] at h3
  have fr2 : Frame e a (buf e a) := savedFrame (n:=32) ha fr1 (by decide) (by decide)
  obtain ⟨s4,E3⟩ : ∃ t, t = step (i3 (displacement e a)) s3 := ⟨_,rfl⟩
  have w3 := prepend ha h3.live h3.pc (loaded ha h3 fr2) (op:=i3 (displacement e a)) rfl
    (by change 20 ≤ 102;decide) E3 rfl rfl rfl (items:=[]) rfl (heightAt h3.sp (by decide))
  obtain ⟨h4,v3,k3⟩ := i3Write a h3 E3
  obtain ⟨s5,E4⟩ : ∃ t, t = step (i4) s4 := ⟨_,rfl⟩
  have w4 := prepend ha h4.live h4.pc (loaded ha h4 fr2) (op:=i4) rfl
    (by change 25 ≤ 102;decide) E4 rfl rfl rfl (items:=[]) rfl (heightAt h4.sp (by decide))
  obtain ⟨h5,v4,k4⟩ := i4Write h4 E4
  obtain ⟨s6,E5⟩ : ∃ t, t = step (i5) s5 := ⟨_,rfl⟩
  have w5 := prepend ha h5.live h5.pc (loaded ha h5 fr2) (op:=i5) rfl
    (by change 27 ≤ 102;decide) E5 rfl rfl rfl (items:=[]) rfl (heightAt h5.sp (by decide))
  obtain ⟨h6,v5,k5⟩ := i5Write h5 E5
  refine ⟨s6,⟨h6.pc,h6.sp,h6.live,rfl,h6.fp,h6.df⟩,h6.memory,h6.memory.symm ▸ fr2,?_,?_,?_,?_,v5,?_⟩
  ·
    intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide),
      k2, k1, k0 _ (by decide)]
  · rw [k5 _ (by decide),k4 _ (by decide),k3 _ (by decide),k2,k1,idx]
  · rw [k5 _ (by decide),k4 _ (by decide),v3]
  · rw [k5 _ (by decide),v4,h4.sp];unfold slot;bv_omega
  · intro tr xs ns tail
    exact w0 (w1 (w2 (w3 (w4 (w5 (tail))))))

end Lantern.X86_64.StateCacheInit
