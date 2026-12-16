import LanternProofs.X86_64.SidecarGloas.Finish


namespace Lantern.X86_64.SidecarGloas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192



def trace (e : Env) : Route → Log
  | .indexHigh => [(e.base+0,op0),(e.base+7,op1),(e.base+15,op2),
      (e.base+48,zeroStatus),(e.base+50,returnInstr)]
  | .empty => [(e.base+0,op0),(e.base+7,op1),(e.base+15,op2),
      (e.base+17,op3),(e.base+21,op4),(e.base+24,op5),
      (e.base+48,zeroStatus),(e.base+50,returnInstr)]
  | .mismatch => [(e.base+0,op0),(e.base+7,op1),(e.base+15,op2),
      (e.base+17,op3),(e.base+21,op4),(e.base+24,op5),
      (e.base+26,op6),(e.base+33,op7),(e.base+48,zeroStatus),
      (e.base+50,returnInstr)]
  | .badProofs => [(e.base+0,op0),(e.base+7,op1),(e.base+15,op2),
      (e.base+17,op3),(e.base+21,op4),(e.base+24,op5),
      (e.base+26,op6),(e.base+33,op7),(e.base+35,op8),
      (e.base+39,op9),(e.base+48,zeroStatus),(e.base+50,returnInstr)]
  | .valid => [(e.base+0,op0),(e.base+7,op1),(e.base+15,op2),
      (e.base+17,op3),(e.base+21,op4),(e.base+24,op5),
      (e.base+26,op6),(e.base+33,op7),(e.base+35,op8),
      (e.base+39,op9),(e.base+41,op10),(e.base+48,zeroStatus),
      (e.base+50,returnInstr)]

def accesses (e : Env) (a : Args) : Route → List DataAccess
  | .indexHigh => [⟨true,addr a.out,8⟩,⟨false,addr (a.sidecar+8),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]
  | .empty => [⟨true,addr a.out,8⟩,⟨false,addr (a.sidecar+8),8⟩,⟨false,addr (a.sidecar+24),8⟩,
      ⟨false,e.cpu.regs.get .rsp,8⟩]
  | .mismatch => [⟨true,addr a.out,8⟩,⟨false,addr (a.sidecar+8),8⟩,⟨false,addr (a.sidecar+24),8⟩,
      ⟨false,addr (a.source+208),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]
  | .badProofs => [⟨true,addr a.out,8⟩,⟨false,addr (a.sidecar+8),8⟩,⟨false,addr (a.sidecar+24),8⟩,
      ⟨false,addr (a.source+208),8⟩,⟨false,addr (a.sidecar+40),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]
  | .valid => [⟨true,addr a.out,8⟩,⟨false,addr (a.sidecar+8),8⟩,⟨false,addr (a.sidecar+24),8⟩,
      ⟨false,addr (a.source+208),8⟩,⟨false,addr (a.sidecar+40),8⟩,⟨true,addr a.out,8⟩,
      ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution {e : Env} {m : Memory} {a : Args} (hf : a.era = .gloas)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a).toNat (trace e (route m a)) (accesses e a (route m a)) := by
  let s0 := e.cpu
  have side : sideBytes a = 48 := by simp [sideBytes,hf]
  have src : sourceBytes a = 216 := by simp [sourceBytes,hf]
  have cb : cells m a < 2^64 := by have := he.cellsBound; omega
  rw [result_gloas he hf]
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ => rfl,ha.2.direction,rfl⟩

  have outArg : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s1,h1⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  have H1 : At e s1 7 (output e a 0) := by
    rw [h1,storeStep H0.live]
    refine ⟨H0.live,?_,?_,H0.regs,H0.direction,H0.fp⟩
    · change s0.rip + addr 7 = _
      rw [H0.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change s0.mem.writeSize .q _ _ = _
      rw [outArg]; rfl
  have obs0 : accessOf op0 s0 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,Ea.addr,Ea.offset,outArg]
  have reg1 : s1.regs.get .rdi = addr a.sidecar :=
    (H1.regs .rdi (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have read1 : s1.mem.readSize .q (s1.regs.get .rdi+8) = addr (index m a) := by
    rw [reg1]
    simpa only [index,hf,reduceCtorEq,ite_false] using!
      field he ha H1 a.sidecar _ 8 he.sideFit he.sideApart (by omega)
  have obs1 : accessOf op1 s1 = [⟨false,addr (a.sidecar+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op1,Ea.addr,Ea.offset,reg1]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s2,h2⟩ : ∃ t, t = step op1 s1 := ⟨_,rfl⟩
  have H2 : At e s2 15 (output e a 0) := by
    rw [h2,op1Step H1.live]
    exact H1.same (len := 8) H1.live rfl rfl (fun _ _ => rfl) rfl rfl
  have flag2 : Cc.eval .ae s2.flags = decide (¬index m a < 128) := by
    rw [h2,op1Step H1.live,read1]
    exact flagBelow _ (GetBlobParameters.u64At_lt m _) _
  obtain ⟨s3,h3⟩ : ∃ t, t = step op2 s2 := ⟨_,rfl⟩
  obtain ⟨H3,keep3⟩ := branch he ha H2 .ae 31 h3 48 (by decide) rfl
    (¬index m a < 128) flag2
  by_cases c0 : ¬index m a < 128
  · rw [ite_eq_left c0] at H3
    have way : route m a = .indexHigh := by unfold route; rw [ite_eq_right c0]
    simp only [way,reduceCtorEq,ite_false,ite_true,trace,accesses]
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl obs0 ?_
    refine prepend ha H1 (H1.memory.symm ▸ afterStore he ha 0) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (H2.memory.symm ▸ afterStore he ha 0) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha H3
  rw [ite_eq_right c0] at H3
  have c0 := Decidable.of_not_not c0
  have reg3 : s3.regs.get .rdi = addr a.sidecar :=
    (H3.regs .rdi (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have read3 : s3.mem.readSize .q (s3.regs.get .rdi+24) = addr (cells m a) := by
    rw [reg3]
    simpa only [cells,hf,reduceCtorEq,ite_false] using!
      field he ha H3 a.sidecar _ 24 he.sideFit he.sideApart (by omega)
  have obs3 : accessOf op3 s3 = [⟨false,addr (a.sidecar+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op3,Ea.addr,Ea.offset,reg3]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s4,h4⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
  have H4 : At e s4 21 (output e a 0) := by
    rw [h4,op3Step H3.live]
    refine H3.same (len:=4) H3.live rfl rfl ?_ rfl rfl
    intro g hg
    cases g <;> first | exact (hg rfl).elim | rfl
  have v4 : s4.regs.get .rax = addr (cells m a) := by
    rw [h4,op3Step H3.live,Cpu.setRip_regs,setReg_q_same]
    exact read3
  obtain ⟨s5,h5⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
  have H5 : At e s5 24 (output e a 0) := by
    rw [h5,statusStep H4.live]
    exact H4.same (len := 3) H4.live rfl rfl (fun _ _ => rfl) rfl rfl
  have flag5 : Cc.eval .e s5.flags = decide (cells m a = 0) := by
    rw [h5,statusStep H4.live,v4,bitFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.and_self]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cb] using this
    · intro h;rw [h];rfl
  obtain ⟨s6,h6⟩ : ∃ t, t = step op5 s5 := ⟨_,rfl⟩
  obtain ⟨H6,keep6⟩ := branch he ha H5 .e 22 h6 48 (by decide) rfl
    (cells m a = 0) flag5
  by_cases c1 : cells m a = 0
  · rw [ite_eq_left c1] at H6
    have way : route m a = .empty := by unfold route; rw [ite_eq_left c0,ite_eq_left c1]
    simp only [way,reduceCtorEq,ite_false,ite_true,trace,accesses]
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl obs0 ?_
    refine prepend ha H1 (H1.memory.symm ▸ afterStore he ha 0) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (H2.memory.symm ▸ afterStore he ha 0) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (H3.memory.symm ▸ afterStore he ha 0) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (H4.memory.symm ▸ afterStore he ha 0) rfl (by decide) h5 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H5 (H5.memory.symm ▸ afterStore he ha 0) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha H6
  rw [ite_eq_right c1] at H6
  have reg6 : s6.regs.get .rsi = addr a.source :=
    (H6.regs .rsi (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  have read6 : s6.mem.readSize .q (s6.regs.get .rsi+208) = addr (commits m a) := by
    rw [reg6]
    simpa only [commits,hf,reduceCtorEq,ite_false] using!
      field he ha H6 a.source _ 208 he.sourceFit he.sourceApart (by omega)
  have obs6 : accessOf op6 s6 = [⟨false,addr (a.source+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op6,Ea.addr,Ea.offset,reg6]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s7,h7⟩ : ∃ t, t = step op6 s6 := ⟨_,rfl⟩
  have H7 : At e s7 33 (output e a 0) := by
    rw [h7,op6Step H6.live]
    exact H6.same (len := 7) H6.live rfl rfl (fun _ _ => rfl) rfl rfl
  have v6 : s6.regs.get .rax = addr (cells m a) := by
    rw [keep6,h5,statusStep H4.live];exact v4
  have flag7 : Cc.eval .ne s7.flags = decide (¬cells m a = commits m a) := by
    rw [h7,op6Step H6.live,read6,v6]
    exact flagNe _ _ cb (by have := he.commitsBound;omega) _
  obtain ⟨s8,h8⟩ : ∃ t, t = step op7 s7 := ⟨_,rfl⟩
  obtain ⟨H8,keep8⟩ := branch he ha H7 .ne 13 h8 48 (by decide) rfl
    (¬cells m a = commits m a) flag7
  by_cases c2 : ¬cells m a = commits m a
  · rw [ite_eq_left c2] at H8
    have way : route m a = .mismatch := by unfold route; rw [ite_eq_left c0,ite_eq_right c1,ite_eq_right c2]
    simp only [way,reduceCtorEq,ite_false,ite_true,trace,accesses]
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl obs0 ?_
    refine prepend ha H1 (H1.memory.symm ▸ afterStore he ha 0) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (H2.memory.symm ▸ afterStore he ha 0) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (H3.memory.symm ▸ afterStore he ha 0) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (H4.memory.symm ▸ afterStore he ha 0) rfl (by decide) h5 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H5 (H5.memory.symm ▸ afterStore he ha 0) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H6 (H6.memory.symm ▸ afterStore he ha 0) rfl (by decide) h7 rfl rfl rfl obs6 ?_
    refine prepend ha H7 (H7.memory.symm ▸ afterStore he ha 0) rfl (by decide) h8 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha H8
  rw [ite_eq_right c2] at H8
  have c2 := Decidable.of_not_not c2
  have reg8 : s8.regs.get .rdi = addr a.sidecar :=
    (H8.regs .rdi (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have read8 : s8.mem.readSize .q (s8.regs.get .rdi+40) = addr (proofs m a) := by
    rw [reg8]
    simpa only [proofs,hf,reduceCtorEq,ite_false] using!
      field he ha H8 a.sidecar _ 40 he.sideFit he.sideApart (by omega)
  have obs8 : accessOf op8 s8 = [⟨false,addr (a.sidecar+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op8,Ea.addr,Ea.offset,reg8]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s9,h9⟩ : ∃ t, t = step op8 s8 := ⟨_,rfl⟩
  have H9 : At e s9 39 (output e a 0) := by
    rw [h9,op8Step H8.live]
    exact H8.same (len := 4) H8.live rfl rfl (fun _ _ => rfl) rfl rfl
  have v8 : s8.regs.get .rax = addr (cells m a) := by
    rw [keep8,h7,op6Step H6.live];exact v6
  have flag9 : Cc.eval .ne s9.flags = decide (¬cells m a = proofs m a) := by
    rw [h9,op8Step H8.live,read8,v8]
    exact flagNe _ _ cb (by have := he.proofsBound;omega) _
  obtain ⟨s10,h10⟩ : ∃ t, t = step op9 s9 := ⟨_,rfl⟩
  obtain ⟨H10,keep10⟩ := branch he ha H9 .ne 7 h10 48 (by decide) rfl
    (¬cells m a = proofs m a) flag9
  by_cases c3 : ¬cells m a = proofs m a
  · rw [ite_eq_left c3] at H10
    have way : route m a = .badProofs := by unfold route; rw [ite_eq_left c0,ite_eq_right c1,ite_eq_left c2,ite_eq_right c3]
    simp only [way,reduceCtorEq,ite_false,ite_true,trace,accesses]
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl obs0 ?_
    refine prepend ha H1 (H1.memory.symm ▸ afterStore he ha 0) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (H2.memory.symm ▸ afterStore he ha 0) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (H3.memory.symm ▸ afterStore he ha 0) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (H4.memory.symm ▸ afterStore he ha 0) rfl (by decide) h5 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H5 (H5.memory.symm ▸ afterStore he ha 0) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H6 (H6.memory.symm ▸ afterStore he ha 0) rfl (by decide) h7 rfl rfl rfl obs6 ?_
    refine prepend ha H7 (H7.memory.symm ▸ afterStore he ha 0) rfl (by decide) h8 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H8 (H8.memory.symm ▸ afterStore he ha 0) rfl (by decide) h9 rfl rfl rfl obs8 ?_
    refine prepend ha H9 (H9.memory.symm ▸ afterStore he ha 0) rfl (by decide) h10 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha H10
  rw [ite_eq_right c3] at H10
  have c3 := Decidable.of_not_not c3
  have way : route m a = .valid := by unfold route; rw [ite_eq_left c0,ite_eq_right c1,ite_eq_left c2,ite_eq_left c3]
  simp only [way,reduceCtorEq,ite_false,ite_true,trace,accesses]
  refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ afterStore he ha 0) rfl (by decide) h2 rfl rfl rfl obs1 ?_
  refine prepend ha H2 (H2.memory.symm ▸ afterStore he ha 0) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ afterStore he ha 0) rfl (by decide) h4 rfl rfl rfl obs3 ?_
  refine prepend ha H4 (H4.memory.symm ▸ afterStore he ha 0) rfl (by decide) h5 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ afterStore he ha 0) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ afterStore he ha 0) rfl (by decide) h7 rfl rfl rfl obs6 ?_
  refine prepend ha H7 (H7.memory.symm ▸ afterStore he ha 0) rfl (by decide) h8 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ afterStore he ha 0) rfl (by decide) h9 rfl rfl rfl obs8 ?_
  refine prepend ha H9 (H9.memory.symm ▸ afterStore he ha 0) rfl (by decide) h10 rfl rfl rfl (items := []) rfl ?_
  exact accept he ha H10

end Lantern.X86_64.SidecarGloas
