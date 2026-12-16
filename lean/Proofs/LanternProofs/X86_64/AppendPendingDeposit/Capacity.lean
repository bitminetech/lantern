import LanternProofs.X86_64.AppendPendingDeposit.Commit

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000



variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def roomLog (e : Env) (a : Args) :=
  mark e a 0 scale :: mark e a 7 cursor :: mark e a 10 capacityLeft ::
    mark e a 13 checkRoom :: mark e a 20 rejectRoom ::
    if 192 ≤ room a then publishLog e a else failLog e a

def roomData (e : Env) (a : Args) :=
  if 192 ≤ room a then publishData e a else [⟨false,e.cpu.regs.get .rsp,8⟩]

theorem checkCapacity (ha : admitted e m a) (he : Entry m a) (valid : allowed a = true)
    (h : At e s (cut (shape a)) e.cpu.mem) (ptr : s.regs.get .rdi = addr a.state)
    (src : s.regs.get .rsi = addr a.deposit) (cx : s.regs.get .rcx = addr a.count)
    (start : s.regs.get .rax = addr a.start) (next : s.regs.get .rdx = addr a.next) :
    Runs e m a s (roomLog e a) (roomData e a) := by
  have bytes : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let b := step scale s
  obtain ⟨hb,prod,keep⟩ := scaled (t := b) h rfl
  have prodEq : b.regs.get .r8 = addr (a.count * 192) := by
    rw [prod,cx]
    have := he.bounds
    exact imulPair_q_of_small a.count 192 (by omega) (by decide)
  let c := step cursor b
  have hc : At e c (cut (shape a)+10) e.cpu.mem := by
    unfold c;rw [cursorStep hb.live]
    refine hb.same 3 hb.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have cur : c.regs.get .rax = addr (a.start+a.count*192) := by
    unfold c;rw [cursorStep hb.live,Cpu.setRip_regs,setReg_q_same,prodEq,keep .rax (by decide),start,← BitVec.ofNat_add]
  let d := step capacityLeft c
  have hd : At e d (cut (shape a)+13) e.cpu.mem := by
    unfold d;rw [capacityLeftStep hc.live]
    refine hc.same 3 hc.live rfl rfl ?_ rfl rfl rfl
    intro g hg; simp [sysvCalleeSaved] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have space : d.regs.get .rdx = addr (room a) := by
    have nx : c.regs.get .rdx = addr a.next := by
      unfold c;rw [cursorStep hb.live];exact (keep _ (by decide)).trans next
    unfold d;rw [capacityLeftStep hc.live,Cpu.setRip_regs,setReg_q_same,cur,nx,he.roomEq]
  let q := step checkRoom d
  have hq : At e q (cut (shape a)+20) e.cpu.mem := by
    unfold q;rw [checkRoomStep hd.live]
    exact hd.same 7 hd.live rfl rfl (fun _ _ => rfl) rfl rfl rfl
  have flag : Cc.eval .b q.flags = decide (room a < 192) := by
    unfold q;rw [checkRoomStep hd.live]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [flagB,space,he.roomNat];rfl
  let t := step rejectRoom q
  obtain ⟨ht,regs⟩ := jump (t := t) ha hq .b 24 (cut (shape a)+46) (by unfold bodyLen;omega) rfl rfl
  simp only [flag,decide_eq_true_eq] at ht
  refine prepend ha h (h.memory.symm ▸ bytes) (op := scale) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hb (hb.memory.symm ▸ bytes) (op := cursor) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hc (hc.memory.symm ▸ bytes) (op := capacityLeft) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hd (hd.memory.symm ▸ bytes) (op := checkRoom) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hq (hq.memory.symm ▸ bytes) (op := rejectRoom) (by cases shape a <;> rfl) (by cases shape a <;> decide) rfl rfl rfl rfl (items := []) rfl ?_

  change Runs e m a t (if 192 ≤ room a then publishLog e a else failLog e a) (roomData e a)
  by_cases ok : 192 ≤ room a
  · rw [ite_eq_right (by omega)] at ht
    rw [roomData,ite_eq_left ok,ite_eq_left ok]
    apply commitRow ha he ⟨valid,ok⟩ ht
    all_goals rw [regs];unfold q;rw [checkRoomStep hd.live]
    all_goals change d.regs.get _ = _
    all_goals unfold d;rw [capacityLeftStep hc.live]
    · change c.regs.get .rdi = _
      unfold c;rw [cursorStep hb.live];exact (keep _ (by decide)).trans ptr
    · change c.regs.get .rsi = _
      unfold c;rw [cursorStep hb.live];exact (keep _ (by decide)).trans src
    · change c.regs.get .rcx = _
      unfold c;rw [cursorStep hb.live];exact (keep _ (by decide)).trans cx
    · exact cur
  · rw [ite_eq_left (by omega)] at ht
    rw [roomData,ite_eq_right ok,ite_eq_right ok]
    exact reject ha (fun hs => ok hs.2) ht

end Lantern.X86_64.AppendPendingDeposit
