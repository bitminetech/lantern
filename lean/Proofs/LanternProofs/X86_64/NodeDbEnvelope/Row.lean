import LanternProofs.X86_64.NodeDbEnvelope.Word

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}


def rowLog (e : Env) (a : Args) :=
  (e.base+26,i26) :: (e.base+29,i29) :: (e.base+32,i32) :: (e.base+36,i36) :: (e.base+40,i40) :: (e.base+43,i43) :: (e.base+46,i46) :: wordLog e a

def rowData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.table+24),8⟩ :: ⟨false,addr (a.row+96),8⟩ :: exitData e a

theorem readRow (he : Entry m a) (ha : admitted e m a)
    (h : At e s 26 e.cpu.mem)
    (tab : s.regs.get .rdi = addr a.table)
    (queryVal : s.regs.get .r8 = addr a.slot) (firstVal : s.regs.get .r9 = addr a.first)
    (live : a.live) : Runs e a s (ref m a) (rowLog e a) (rowData e a) := by
  have header := he.header
  obtain ⟨room,aligned,_⟩ := he.inside live
  refine putStep ha h i26 rfl (by decide) rfl rfl rfl .r10 (addr a.slot) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op26 h.live]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · exact queryVal
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s1 h1 val1 keep1
  refine putStep ha h1 i29 rfl (by decide) rfl rfl rfl .r10 (addr (a.slot-a.first)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op29 h1.live]
    refine ⟨h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s1.regs.get .r10 - s1.regs.get .r9 = _;rw [show s1.regs.get .r10 = _ from val1,show s1.regs.get .r9 = _ from ((keep1 .r9 (by decide)).trans firstVal),minusNat _ _ live.1]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s2 h2 val2 keep2
  refine putStep ha h2 i32 rfl (by decide) rfl rfl rfl .r10 (addr ((a.slot-a.first)*104)) [] ?_ _ _ ?_
  · intro t ht
    obtain ⟨H,V,K⟩ := i32Write h2 ht
    refine ⟨H,?_,K,rfl⟩
    rw [V,show s2.regs.get .r10 = _ from val2];unfold addr;rw [BitVec.ofNat_mul];rfl
  intro s3 h3 val3 keep3
  have fits36 : Fits (a.table+24) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;omega
  have ptr3 : s3.regs.get .rdi + 24#64 = addr (a.table+24) := by
    rw [show s3.regs.get .rdi = _ from ((keep3 .rdi (by decide)).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans tab))),← show addr 24 = 24#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h3 i36 rfl (by decide) rfl rfl rfl .r9 (addr a.slots) [⟨false,addr (a.table+24),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op36 h3.live]
    refine ⟨h3.same (len := 4) h3.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s3.mem.readSize .q (s3.regs.get .rdi + 24#64) = _
      rw [ptr3,h3.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits36,he.slotsEq]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,Scale.toVal,ptr3]
  intro s4 h4 val4 keep4
  refine putStep ha h4 i40 rfl (by decide) rfl rfl rfl .r9 (addr (a.table+a.slots)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op40 h4.live]
    refine ⟨h4.same (len := 3) h4.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s4.regs.get .r9 + s4.regs.get .rdi = _;rw [show s4.regs.get .r9 = _ from val4,show s4.regs.get .rdi = _ from ((keep4 .rdi (by decide)).trans ((keep3 .rdi (by decide)).trans ((keep2 .rdi (by decide)).trans ((keep1 .rdi (by decide)).trans tab)))),BitVec.add_comm,← BitVec.ofNat_add]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s5 h5 val5 keep5
  refine putStep ha h5 i43 rfl (by decide) rfl rfl rfl .r9 (addr a.row) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op43 h5.live]
    refine ⟨h5.same (len := 3) h5.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s5.regs.get .r9 + s5.regs.get .r10 = _;rw [show s5.regs.get .r9 = _ from val5,show s5.regs.get .r10 = _ from ((keep5 .r10 (by decide)).trans ((keep4 .r10 (by decide)).trans val3)),← BitVec.ofNat_add,Nat.add_assoc];rfl
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s6 h6 val6 keep6
  have fits46 : Fits (a.row+96) 8 := by have hf := he.tableFit;unfold Fits at hf ⊢;unfold Args.row;omega
  have ptr6 : s6.regs.get .r9 + 96#64 = addr (a.row+96) := by
    rw [show s6.regs.get .r9 = _ from val6,← show addr 96 = 96#64 from rfl,← BitVec.ofNat_add]
  refine putStep ha h6 i46 rfl (by decide) rfl rfl rfl .rax (addr a.value) [⟨false,addr (a.row+96),8⟩] ?_ _ _ ?_
  · intro t ht
    rw [ht,op46 h6.live]
    refine ⟨h6.same (len := 4) h6.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s6.mem.readSize .q (s6.regs.get .r9 + 96#64) = _
      rw [ptr6,h6.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fits46,he.valueEq live]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,Scale.toVal,ptr6]
  intro s7 h7 val7 keep7
  exact selectWord he ha h7 ((keep7 .r8 (by decide)).trans ((keep6 .r8 (by decide)).trans ((keep5 .r8 (by decide)).trans ((keep4 .r8 (by decide)).trans ((keep3 .r8 (by decide)).trans ((keep2 .r8 (by decide)).trans ((keep1 .r8 (by decide)).trans queryVal))))))) val7 live

end Lantern.X86_64.NodeDbEnvelope
