import LanternProofs.X86_64.BuilderPaymentQuorum.Steps

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem visibleOne {i : Instr} {w : Bool} {b : Val}
    (access : accessOf i s = [⟨w,b,8⟩]) :
    dataBytes e w [(s,i)] = visible e b := by
  simp only [dataBytes,accessList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    access,List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil]
  rfl



theorem depthSlot {s : Cpu} {e : Contract.Env} {d : Nat} (hd : d ≤ 224)
    (h : s.regs.get .rsp = rsp e - BitVec.ofNat 64 d) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 232 := by
  rw [h,show rsp e + 8 - (rsp e - BitVec.ofNat 64 d) = BitVec.ofNat 64 d + 8#64 by bv_omega]
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d < 2^64)]
  change (d + 8) % 2^64 ≤ 232
  omega

theorem deltaSub (v : Val) (a b d : Nat) (h : a+b = d) :
    v - BitVec.ofNat 64 a - BitVec.ofNat 64 b = v - BitVec.ofNat 64 d := by
  rw [← h,BitVec.ofNat_add];bv_omega

theorem targetAdd (b c : Val) : b + (c - b) = c := by bv_omega
theorem tmpAdd (b : Val) : b - 104#64 + 32#64 = b - 72#64 := by bv_omega

structure Spills (e : Contract.Env) (mem : Mem) : Prop where
  rbx : mem.readSize .q (rsp e - 8#64) = e.cpu.regs.get .rbx
  rbp : mem.readSize .q (rsp e - 16#64) = e.cpu.regs.get .rbp
  r12 : mem.readSize .q (rsp e - 24#64) = e.cpu.regs.get .r12
  r13 : mem.readSize .q (rsp e - 32#64) = e.cpu.regs.get .r13
  r14 : mem.readSize .q (rsp e - 40#64) = e.cpu.regs.get .r14
  r15 : mem.readSize .q (rsp e - 48#64) = e.cpu.regs.get .r15

def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + 0#64, i0),
   (e.base + 1#64, i1),
   (e.base + 2#64, i2),
   (e.base + 4#64, i4),
   (e.base + 6#64, i6),
   (e.base + 8#64, i8),
   (e.base + 10#64, i10),
   (e.base + 14#64, i14),
   (e.base + 17#64, i17),
   (e.base + 22#64, (i22 (disp e l)))]

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] ["lantern_get_total_active_balance"]
  live : s.ms = none
  pc : s.rip = l.callee
  df : s.flags.df = false
  sp : s.regs.get .rsp = rsp e - 112#64
  spills : Spills e s.mem
  state : s.regs.get .rdi = addr a.state
  scratch : s.regs.get .rsi = addr a.scratch
  dest : s.regs.get .rdx = addr (tmp e)
  outside : Outside e s.mem
  out : s.regs.get .rbx = addr a.out
  ret : s.mem.readSize .q (rsp e - 112#64) = e.base + 27#64
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

set_option maxHeartbeats 1400000 in
theorem beginCall (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have cl0 : Clean e s0.mem := fun _ _ => rfl
  have state : s0.regs.get .rdi = addr a.state := v.argValues 0 (by simp [argsList])
  have scr : s0.regs.get .rsi = addr a.scratch := v.argValues 1 (by simp [argsList])
  have dst : s0.regs.get .rdx = addr a.out := v.argValues 2 (by simp [argsList])

  have outside0 : Outside e s0.mem := fun _ _ => rfl
  have d0 := depth0 (e := e) (s := s0) sp0
  obtain ⟨s1,eq0⟩ : ∃ t, t = X86.step i0 s0 := ⟨_,rfl⟩
  have facts0 := step_push_q s0 .rbx 1 live0
  try dsimp only at facts0
  have st0 := eq0.symm
  dsimp only [i0] at st0
  erw [st0] at facts0
  obtain ⟨live1,mem1,ip1,df1,val1,reg1⟩ := facts0
  have pc1 : s1.rip = e.base + 1#64 := by rw [ip1,pc0,BitVec.add_assoc] <;> rfl
  have adr0 : s0.regs.get .rsp - 8#64 = rsp e - 8#64 := by rw [sp0] <;> exact deltaSub _ 0 8 8 rfl
  have sp1 := val1.trans adr0
  have d1 := depthSlot (s := s1) (e := e) (d := 8) (by decide) sp1
  have c0 := single (viewer := viewer) (off := 0) (i := i0) h v cl0 pc0 rfl (by decide)
    live0 eq0 d0 [] [] [] rfl (by
      rw [visibleOne (b := s0.regs.get .rsp - 8#64) (by rfl),adr0]
      exact masked h v incl 8 (by decide)) rfl
  rw [adr0] at mem1
  have outside1 : Outside e s1.mem := by rw [mem1];exact store h v outside0 8 (by decide) _
  have cl1 := cleanStack v outside1
  obtain ⟨s2,eq1⟩ : ∃ t, t = X86.step i1 s1 := ⟨_,rfl⟩
  have facts1 := step_push_q s1 .rbp 1 live1
  try dsimp only at facts1
  have st1 := eq1.symm
  dsimp only [i1] at st1
  erw [st1] at facts1
  obtain ⟨live2,mem2,ip2,df2,val2,reg2⟩ := facts1
  have pc2 : s2.rip = e.base + 2#64 := by rw [ip2,pc1,BitVec.add_assoc] <;> rfl
  have adr1 : s1.regs.get .rsp - 8#64 = rsp e - 16#64 := by rw [sp1] <;> exact deltaSub _ 8 8 16 rfl
  have sp2 := val2.trans adr1
  have d2 := depthSlot (s := s2) (e := e) (d := 16) (by decide) sp2
  have c1 := single (viewer := viewer) (off := 1) (i := i1) h v cl1 pc1 rfl (by decide)
    live1 eq1 d1 [] [] [] rfl (by
      rw [visibleOne (b := s1.regs.get .rsp - 8#64) (by rfl),adr1]
      exact masked h v incl 16 (by decide)) rfl
  rw [adr1,reg1 _ (by decide)] at mem2
  have outside2 : Outside e s2.mem := by rw [mem2];exact store h v outside1 16 (by decide) _
  have cl2 := cleanStack v outside2
  obtain ⟨s4,eq2⟩ : ∃ t, t = X86.step i2 s2 := ⟨_,rfl⟩
  have facts2 := step_push_q s2 .r12 2 live2
  try dsimp only at facts2
  have st2 := eq2.symm
  dsimp only [i2] at st2
  erw [st2] at facts2
  obtain ⟨live4,mem4,ip4,df4,val4,reg4⟩ := facts2
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc2,BitVec.add_assoc] <;> rfl
  have adr2 : s2.regs.get .rsp - 8#64 = rsp e - 24#64 := by rw [sp2] <;> exact deltaSub _ 16 8 24 rfl
  have sp4 := val4.trans adr2
  have d4 := depthSlot (s := s4) (e := e) (d := 24) (by decide) sp4
  have c2 := single (viewer := viewer) (off := 2) (i := i2) h v cl2 pc2 rfl (by decide)
    live2 eq2 d2 [] [] [] rfl (by
      rw [visibleOne (b := s2.regs.get .rsp - 8#64) (by rfl),adr2]
      exact masked h v incl 24 (by decide)) rfl
  rw [adr2,reg2 _ (by decide),reg1 _ (by decide)] at mem4
  have outside4 : Outside e s4.mem := by rw [mem4];exact store h v outside2 24 (by decide) _
  have cl4 := cleanStack v outside4
  obtain ⟨s6,eq4⟩ : ∃ t, t = X86.step i4 s4 := ⟨_,rfl⟩
  have facts4 := step_push_q s4 .r13 2 live4
  try dsimp only at facts4
  have st4 := eq4.symm
  dsimp only [i4] at st4
  erw [st4] at facts4
  obtain ⟨live6,mem6,ip6,df6,val6,reg6⟩ := facts4
  have pc6 : s6.rip = e.base + 6#64 := by rw [ip6,pc4,BitVec.add_assoc] <;> rfl
  have adr4 : s4.regs.get .rsp - 8#64 = rsp e - 32#64 := by rw [sp4] <;> exact deltaSub _ 24 8 32 rfl
  have sp6 := val6.trans adr4
  have d6 := depthSlot (s := s6) (e := e) (d := 32) (by decide) sp6
  have c4 := single (viewer := viewer) (off := 4) (i := i4) h v cl4 pc4 rfl (by decide)
    live4 eq4 d4 [] [] [] rfl (by
      rw [visibleOne (b := s4.regs.get .rsp - 8#64) (by rfl),adr4]
      exact masked h v incl 32 (by decide)) rfl
  rw [adr4,reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide)] at mem6
  have outside6 : Outside e s6.mem := by rw [mem6];exact store h v outside4 32 (by decide) _
  have cl6 := cleanStack v outside6
  obtain ⟨s8,eq6⟩ : ∃ t, t = X86.step i6 s6 := ⟨_,rfl⟩
  have facts6 := step_push_q s6 .r14 2 live6
  try dsimp only at facts6
  have st6 := eq6.symm
  dsimp only [i6] at st6
  erw [st6] at facts6
  obtain ⟨live8,mem8,ip8,df8,val8,reg8⟩ := facts6
  have pc8 : s8.rip = e.base + 8#64 := by rw [ip8,pc6,BitVec.add_assoc] <;> rfl
  have adr6 : s6.regs.get .rsp - 8#64 = rsp e - 40#64 := by rw [sp6] <;> exact deltaSub _ 32 8 40 rfl
  have sp8 := val8.trans adr6
  have d8 := depthSlot (s := s8) (e := e) (d := 40) (by decide) sp8
  have c6 := single (viewer := viewer) (off := 6) (i := i6) h v cl6 pc6 rfl (by decide)
    live6 eq6 d6 [] [] [] rfl (by
      rw [visibleOne (b := s6.regs.get .rsp - 8#64) (by rfl),adr6]
      exact masked h v incl 40 (by decide)) rfl
  rw [adr6,reg6 _ (by decide),reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide)] at mem8
  have outside8 : Outside e s8.mem := by rw [mem8];exact store h v outside6 40 (by decide) _
  have cl8 := cleanStack v outside8
  obtain ⟨s10,eq8⟩ : ∃ t, t = X86.step i8 s8 := ⟨_,rfl⟩
  have facts8 := step_push_q s8 .r15 2 live8
  try dsimp only at facts8
  have st8 := eq8.symm
  dsimp only [i8] at st8
  erw [st8] at facts8
  obtain ⟨live10,mem10,ip10,df10,val10,reg10⟩ := facts8
  have pc10 : s10.rip = e.base + 10#64 := by rw [ip10,pc8,BitVec.add_assoc] <;> rfl
  have adr8 : s8.regs.get .rsp - 8#64 = rsp e - 48#64 := by rw [sp8] <;> exact deltaSub _ 40 8 48 rfl
  have sp10 := val10.trans adr8
  have d10 := depthSlot (s := s10) (e := e) (d := 48) (by decide) sp10
  have c8 := single (viewer := viewer) (off := 8) (i := i8) h v cl8 pc8 rfl (by decide)
    live8 eq8 d8 [] [] [] rfl (by
      rw [visibleOne (b := s8.regs.get .rsp - 8#64) (by rfl),adr8]
      exact masked h v incl 48 (by decide)) rfl
  rw [adr8,reg8 _ (by decide),reg6 _ (by decide),reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide)] at mem10
  have outside10 : Outside e s10.mem := by rw [mem10];exact store h v outside8 48 (by decide) _
  have cl10 := cleanStack v outside10
  obtain ⟨s14,eq10⟩ : ∃ t, t = X86.step i10 s10 := ⟨_,rfl⟩
  have facts10 := step_sub_rsp s10 live10
  try dsimp only at facts10
  have st10 := eq10.symm
  dsimp only [i10] at st10
  erw [st10] at facts10
  obtain ⟨live14,mem14,ip14,df14,val14,reg14⟩ := facts10
  have pc14 : s14.rip = e.base + 14#64 := by rw [ip14,pc10,BitVec.add_assoc] <;> rfl
  have c10 := single (viewer := viewer) (off := 10) (i := i10) h v cl10 pc10 rfl (by change 10 + 4 ≤ 102; decide)
    live10 eq10 (d10) [] [] [] rfl rfl rfl

  have sp14 : s14.regs.get .rsp = rsp e - 104#64 := by rw [val14,sp10]; exact deltaSub _ 48 56 104 rfl
  have cl14 : Clean e s14.mem := mem14.symm ▸ cl10
  obtain ⟨s17,eq14⟩ : ∃ t, t = X86.step i14 s14 := ⟨_,rfl⟩
  have mov := eq14.trans (c_step_mov_reg_reg_q s14 .rbx .rdx 3 live14)
  have live17 : s17.ms = none := by rw [mov]; exact live14
  have mem17 : s17.mem = s14.mem := by rw [mov]
  have pc17 : s17.rip = e.base + 17#64 := by
    rw [mov]; change s14.rip + 3#64 = _; rw [pc14,BitVec.add_assoc]; rfl
  have df17 : s17.flags.df = s14.flags.df := by rw [mov]
  have val17 : s17.regs.get .rbx = addr a.out := by
    rw [mov]; dsimp only; rw [regs_set_same,reg14 _ (by decide),reg10 _ (by decide),reg8 _ (by decide),reg6 _ (by decide),reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide),dst]
  have reg17 : ∀ g, g ≠ .rbx → s17.regs.get g = s14.regs.get g := by
    intro g ng; rw [mov]; exact regs_set_ne _ _ _ (Ne.symm ng) _
  have sp17 : s17.regs.get .rsp = rsp e - 104#64 := by rw [reg17 _ (by decide),sp14]
  have cl17 : Clean e s17.mem := mem17.symm ▸ cl14
  have c14 := single (viewer := viewer) (off := 14) (i := i14) h v cl14 pc14 rfl (by change 14 + 3 ≤ 102; decide)
    live14 eq14 (depth104 sp14) [] [] [] rfl rfl rfl
  obtain ⟨s22,eq17⟩ : ∃ t, t = X86.step i17 s17 := ⟨_,rfl⟩
  have facts17 := step_lea_rdx_rsp32 s17 live17
  try dsimp only at facts17
  have st17 := eq17.symm
  dsimp only [i17] at st17
  erw [st17] at facts17
  obtain ⟨live22,mem22,ip22,df22,val22,reg22⟩ := facts17
  have pc22 : s22.rip = e.base + 22#64 := by rw [ip22,pc17,BitVec.add_assoc] <;> rfl
  have c17 := single (viewer := viewer) (off := 17) (i := i17) h v cl17 pc17 rfl (by change 17 + 5 ≤ 102; decide)
    live17 eq17 (depth104 sp17) [] [] [] rfl rfl rfl

  have sp22 : s22.regs.get .rsp = rsp e - 104#64 := by rw [reg22 _ (by decide),sp17]
  have cl22 : Clean e s22.mem := mem22.symm ▸ cl17
  have ret : s22.rip + 5#64 = e.base + 27#64 := by rw [pc22,BitVec.add_assoc]; rfl
  have target : s22.rip + 5#64 + disp e l = l.callee := by rw [ret]; exact targetAdd _ _
  have callAddr : s22.regs.get .rsp - 8#64 = rsp e - 112#64 := by rw [sp22]; exact deltaSub _ 104 8 112 rfl
  obtain ⟨s27,eq22⟩ : ∃ t, t = X86.step (i22 (disp e l)) s22 := ⟨_,rfl⟩
  have facts22 := step_call_rel s22 (disp e l) live22 (by rw [target]; exact h.canon)
  try dsimp only at facts22
  have st22 := eq22.symm
  dsimp only [i22] at st22
  erw [st22] at facts22
  obtain ⟨live27,mem27,ip27,df27,val27,reg27⟩ := facts22
  have c22 := single (viewer := viewer) (off := 22) (i := (i22 (disp e l))) h v cl22 pc22 rfl (by change 22 + 5 ≤ 102; decide)
    live22 eq22 (depth104 sp22) [] [] ["lantern_get_total_active_balance"] rfl (by
      rw [visibleOne (b := s22.regs.get .rsp - 8#64) (by rfl)]
      rw [callAddr]; exact masked h v incl 112 (by decide)) (by
      change [e.calleeName (s22.rip + 5#64 + disp e l)] = _
      rw [target,h.name])

  rw [callAddr,ret] at mem27
  refine ⟨s27,(((((((((c0.join c1).join c2).join c4).join c6).join c8).join c10).join c14).join c17).join c22),live27,ip27.trans target,?_,val27.trans callAddr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [df27,df22,df17,df14,df10,df8,df6,df4,df2,df1];exact v.direction
  · constructor
    · rw [mem27,
        other h v _ 112 8 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 8 (by decide) (by decide) (by decide),
        mem8,
        other h v _ 40 8 (by decide) (by decide) (by decide),
        mem6,
        other h v _ 32 8 (by decide) (by decide) (by decide),
        mem4,
        other h v _ 24 8 (by decide) (by decide) (by decide),
        mem2,
        other h v _ 16 8 (by decide) (by decide) (by decide),
        mem1,
        readSize_q_writeN_self _ _ _ (slotFits h v 8 (by decide))]
    · rw [mem27,
        other h v _ 112 16 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 16 (by decide) (by decide) (by decide),
        mem8,
        other h v _ 40 16 (by decide) (by decide) (by decide),
        mem6,
        other h v _ 32 16 (by decide) (by decide) (by decide),
        mem4,
        other h v _ 24 16 (by decide) (by decide) (by decide),
        mem2,
        readSize_q_writeN_self _ _ _ (slotFits h v 16 (by decide))]
    · rw [mem27,
        other h v _ 112 24 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 24 (by decide) (by decide) (by decide),
        mem8,
        other h v _ 40 24 (by decide) (by decide) (by decide),
        mem6,
        other h v _ 32 24 (by decide) (by decide) (by decide),
        mem4,
        readSize_q_writeN_self _ _ _ (slotFits h v 24 (by decide))]
    · rw [mem27,
        other h v _ 112 32 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 32 (by decide) (by decide) (by decide),
        mem8,
        other h v _ 40 32 (by decide) (by decide) (by decide),
        mem6,
        readSize_q_writeN_self _ _ _ (slotFits h v 32 (by decide))]
    · rw [mem27,
        other h v _ 112 40 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 40 (by decide) (by decide) (by decide),
        mem8,
        readSize_q_writeN_self _ _ _ (slotFits h v 40 (by decide))]
    · rw [mem27,
        other h v _ 112 48 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · rw [reg27 _ (by decide),reg22 _ (by decide),reg17 _ (by decide),reg14 _ (by decide),reg10 _ (by decide),reg8 _ (by decide),reg6 _ (by decide),reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide),state]
  · rw [reg27 _ (by decide),reg22 _ (by decide),reg17 _ (by decide),reg14 _ (by decide),reg10 _ (by decide),reg8 _ (by decide),reg6 _ (by decide),reg4 _ (by decide),reg2 _ (by decide),reg1 _ (by decide),scr]

  · rw [reg27 _ (by decide),val22,sp17]
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact tmpAdd _
  · rw [mem27,mem22,mem17,mem14]; exact store h v outside10 112 (by decide) _
  · rw [reg27 _ (by decide),reg22 _ (by decide),val17]
  · rw [mem27,readSize_q_writeN_self _ _ _ (slotFits h v 112 (by decide))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem27,
        other h v _ 112 0 (by decide) (by decide) (by decide),
        mem22,
        mem17,
        mem14,
        mem10,
        other h v _ 48 0 (by decide) (by decide) (by decide),
        mem8,
        other h v _ 40 0 (by decide) (by decide) (by decide),
        mem6,
        other h v _ 32 0 (by decide) (by decide) (by decide),
        mem4,
        other h v _ 24 0 (by decide) (by decide) (by decide),
        mem2,
        other h v _ 16 0 (by decide) (by decide) (by decide),
        mem1,
        other h v _ 8 0 (by decide) (by decide) (by decide),BitVec.sub_zero] <;> rfl

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
