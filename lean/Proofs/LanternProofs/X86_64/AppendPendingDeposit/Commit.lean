import LanternProofs.X86_64.AppendPendingDeposit.Arithmetic

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000



variable {e : Env} {m : Memory} {a : Args} {s : Cpu} {i : Nat} {mem : Mem}

def failLog (e : Env) (a : Args) := [mark e a 46 failStatus,mark e a 51 returnInstr]

def publishLog (e : Env) (a : Args) :=
  mark e a 22 inc :: mark e a 26 (publish (shape a)) :: mark e a 33 target ::
    mark e a 36 length :: copyLog e a 192

def publishData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (header a+8),8⟩ :: copyAccess e a 0 192

theorem reject (ha : admitted e m a) (bad : ¬sufficient a)
    (h : At e s (cut (shape a)+46) e.cpu.mem) :
    Runs e m a s (failLog e a) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let t := step failStatus s
  have ht : At e t (cut (shape a)+51) e.cpu.mem := by
    unfold t;rw [failStatusStep h.live]
    refine h.same 5 h.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine prepend ha h (h.memory.symm ▸ bytes) (op := failStatus) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  apply done ha _ (by cases shape a <;> rfl) (by cases shape a <;> decide) t ht 1
  · unfold t;rw [failStatusStep h.live];rfl
  · exact failed bad ha.2.memory

theorem commitRow (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (h : At e s (cut (shape a)+22) e.cpu.mem) (ptr : s.regs.get .rdi = addr a.state)
    (src : s.regs.get .rsi = addr a.deposit) (cx : s.regs.get .rcx = addr a.count)
    (cur : s.regs.get .rax = addr (a.start+a.count*192)) :
    Runs e m a s (publishLog e a) (publishData e a) := by
  have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let b := step inc s
  have hb : At e b (cut (shape a)+26) e.cpu.mem := by
    unfold b;rw [incStep h.live]
    refine h.same 4 h.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have loc : b.regs.get .rdi + addr ((shape a).offset+8) = addr (header a+8) := by
    unfold b;rw [incStep h.live]
    change s.regs.get .rdi + _ = _
    rw [ptr,shape_offset,← BitVec.ofNat_add,← Nat.add_assoc];rfl
  have value : b.regs.get .rcx = addr (a.count+1) := by
    unfold b;rw [incStep h.live,Cpu.setRip_regs,setReg_q_same,cx]
    exact (BitVec.ofNat_add ..).symm
  let c := step (publish (shape a)) b
  let post := e.cpu.mem.writeSize .q (addr (header a+8)) (addr (a.count+1))
  have hc : At e c (cut (shape a)+33) post := by
    unfold c;rw [publishStep hb.live,loc,value]
    refine ⟨hb.live,?_,?_,hb.saved,hb.sp,hb.direction,hb.fp⟩
    · change b.rip + addr 7 = _
      rw [hb.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      rw [hb.memory]
  have fit := he.headerFit (by decide : 8+8 ≤ 24)
  have filled : Filled m a 0 post.read := by
    refine ⟨?_,⟨he.bounds.2.2.2.2.2.2,?_⟩,fun _ hj => by omega⟩
    · intro q nq
      exact (writeSize_q_unchanged _ _ _ fit q (fun hw => nq ⟨ok,.inl hw⟩)).trans (ha.2.memory _)
    · exact (readLE_write8 e.cpu.mem _ (addr (a.count+1)) fit).trans (Nat.mod_eq_of_lt he.bounds.2.2.2.2.2.2)
  let d := step target c
  have hd : At e d (cut (shape a)+36) post := by
    unfold d;rw [targetStep hc.live]
    refine hc.same 3 hc.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  let t := step length d
  have ht : At e t (cut (shape a)+41) post := by
    unfold t;rw [lengthStep hd.live]
    refine hd.same 5 hd.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have cx' : t.regs.get .rcx = addr 192 := by unfold t;rw [lengthStep hd.live];rfl
  have src' : t.regs.get .rsi = addr a.deposit := by
    unfold t;rw [lengthStep hd.live]
    change d.regs.get .rsi = _
    unfold d;rw [targetStep hc.live]
    change c.regs.get .rsi = _
    unfold c;rw [publishStep hb.live]
    change b.regs.get .rsi = _
    unfold b;rw [incStep h.live];exact src
  have dst' : t.regs.get .rdi = addr (dst a) := by
    unfold t;rw [lengthStep hd.live]
    change d.regs.get .rdi = _
    unfold d;rw [targetStep hc.live,Cpu.setRip_regs,setReg_q_same]
    unfold c;rw [publishStep hb.live]
    change b.regs.get .rdi + b.regs.get .rax = _
    unfold b;rw [incStep h.live]
    change s.regs.get .rdi + s.regs.get .rax = _
    rw [ptr,cur,← BitVec.ofNat_add];rfl
  have placed := loaded ha filled.frame
  refine prepend ha h (h.memory.symm ▸ bytes) (op := inc) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hb (hb.memory.symm ▸ bytes) (op := publish (shape a)) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl
    (items := [⟨true,addr (header a+8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,loc]
  refine prepend ha hc (hc.memory.symm ▸ placed) (op := target) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hd (hd.memory.symm ▸ placed) (op := length) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  exact copy ha he ok 192 0 rfl t (by rw [ht.memory];exact ht) (by rw [ht.memory];exact filled) cx' src' dst'

end Lantern.X86_64.AppendPendingDeposit
