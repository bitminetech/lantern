import LanternProofs.X86_64.SeenAddBlock.Increment

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)


def packedKey (m : Memory) (a : Args) (j : Nat) :=
  (addr (u64At m (a.root+(j+8)))).setWidth 128 <<< 64 ||| (addr (u64At m (a.root+j))).setWidth 128

def copyTrace (e : Contract.Env) :=
  [word e 192 i192,word e 196 i196,word e 201 i201,word e 205 i205]

def keyAccess (viewer : Contract.Env) (p : Nat) :=
  vectorBytes viewer (addr (p+0)) ++ vectorBytes viewer (addr (p+16))

theorem copy (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c192 : Cursor e l s 192) (loc192 : Locals e m a s) (pr192 : Progress (stack e) m a 0 s.mem.read)
    (miss : found m a = missing) (dst : s.regs.get .rax = addr (dest m a)) (root : s.regs.get .rsi = addr a.root) :
    ∃ t, Cursor e l t 210 ∧ Chunk e viewer s t (copyTrace e)
      (keyAccess viewer a.root) (keyAccess viewer (dest m a)) [] ∧
      Locals e m a t ∧ Progress (stack e) m a 4 t.mem.read ∧ t.regs.get .rax = addr (dest m a) := by
  let s192 := s
  have ea192 : Ea.addr {base:=some .rsi} s192 (s192.rip+4#64) = addr (a.root+0) := by
    have g : s192.regs.get .rsi = addr (a.root) := root
    simp [Ea.addr,Ea.offset,g,addr,BitVec.ofNat_add]
  have high192 : addr (a.root+0) + 8 = addr (a.root+8) := by
    change addr (a.root+0) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_assoc]
  have load192 : s192.readMem128 (addr (a.root+0)) = packedKey m a 0 := by
    simp only [Cpu.readMem128,Cpu.readMem,high192,packedKey]
    change ((s.mem.readSize .q (addr (a.root+8))).setWidth 128 <<< 64 ||| (s.mem.readSize .q (addr (a.root+0))).setWidth 128) = _
    rw [readKey (s:=s) v ent pr192.stable 0 (by decide) (by decide),
        readKey (s:=s) v ent pr192.stable 8 (by decide) (by decide)]
  let s196 := {s192 with xmm:=s192.xmm.set .x0 (packedKey m a 0),rip:=s192.rip+4#64}
  have st192 : s196 = X86.step i192 s192 := by
    unfold i192
    rw [step_vload_dqu .x0 _ c192.live rfl,ea192,load192]
  have p192 := single (viewer:=viewer) (off:=192) (i:=i192) h v c192.clean c192.ip rfl (by decide)
    c192.live st192 (depthLocal h c192.sp) (vectorBytes viewer (addr (a.root+0))) [] []
    (by apply visibleV;change [DataAccess.mk false (Ea.addr {base:=some .rsi} s192 (s192.rip+4#64)) 16] = _;rw [ea192]) rfl rfl
  have c196 : Cursor e l s196 196 := by
    refine ⟨c192.live,?_,c192.sp,c192.df,fun k hk => c192.saved k hk,c192.clean⟩
    change s192.rip + 4#64 = _;rw [c192.ip,BitVec.add_assoc];rfl
  have ea196 : Ea.addr {base:=some .rsi,disp:=16} s196 (s196.rip+5#64) = addr (a.root+16) := by
    have g : s196.regs.get .rsi = addr (a.root) := root
    simp [Ea.addr,Ea.offset,g,addr,BitVec.ofNat_add]
  have high196 : addr (a.root+16) + 8 = addr (a.root+24) := by
    change addr (a.root+16) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_assoc]
  have load196 : s196.readMem128 (addr (a.root+16)) = packedKey m a 16 := by
    simp only [Cpu.readMem128,Cpu.readMem,high196,packedKey]
    change ((s.mem.readSize .q (addr (a.root+24))).setWidth 128 <<< 64 ||| (s.mem.readSize .q (addr (a.root+16))).setWidth 128) = _
    rw [readKey (s:=s) v ent pr192.stable 16 (by decide) (by decide),
        readKey (s:=s) v ent pr192.stable 24 (by decide) (by decide)]
  let s201 := {s196 with xmm:=s196.xmm.set .x1 (packedKey m a 16),rip:=s196.rip+5#64}
  have st196 : s201 = X86.step i196 s196 := by
    unfold i196
    rw [step_vload_dqu .x1 _ c196.live rfl,ea196,load196]
  have p196 := single (viewer:=viewer) (off:=196) (i:=i196) h v c196.clean c196.ip rfl (by decide)
    c196.live st196 (depthLocal h c196.sp) (vectorBytes viewer (addr (a.root+16))) [] []
    (by apply visibleV;change [DataAccess.mk false (Ea.addr {base:=some .rsi,disp:=16} s196 (s196.rip+5#64)) 16] = _;rw [ea196]) rfl rfl
  have c201 : Cursor e l s201 201 := by
    refine ⟨c196.live,?_,c196.sp,c196.df,fun k hk => c196.saved k hk,c196.clean⟩
    change s196.rip + 5#64 = _;rw [c196.ip,BitVec.add_assoc];rfl
  have loc201 : Locals e m a s201 := loc192.same rfl
  have pr201 : Progress (stack e) m a 0 s201.mem.read := pr192
  have ea201 : Ea.addr {base:=some .rax} s201 (s201.rip+4#64) = addr (dest m a+0) := by
    have g : s201.regs.get .rax = addr (dest m a) := dst
    simp [Ea.addr,Ea.offset,g,addr,BitVec.ofNat_add]
  have high201 : addr (dest m a+0) + 8 = addr (dest m a+8) := by
    change addr (dest m a+0) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_assoc]
  have xmm201 : s201.getXmm .x0 = packedKey m a 0 := by
    change (s196.xmm.set .x1 (packedKey m a 16)).get .x0 = _
    rw [Xmms.get_set_ne _ _ _ _ (by decide)]; exact Xmms.get_set_same s192.xmm .x0 (packedKey m a 0)
  let low201 := s201.mem.writeSize .q (addr (dest m a+0)) (addr (u64At m (a.root+0)))
  let both201 := low201.writeSize .q (addr (dest m a+8)) (addr (u64At m (a.root+8)))
  let s205 := {s201 with mem:=both201,rip:=s201.rip+4#64}
  have st201 : s205 = X86.step i201 s201 := by
    unfold i201
    rw [step_vstore_dqu _ .x0 c201.live rfl,ea201,xmm201]
    simp only [Cpu.writeMem128,Cpu.writeMem,high201,packedKey,xmm_lo64,xmm_hi64]
    rfl
  have lo201 := ent.target (d:=0) pr201.ok (by decide) (by decide) (.inl miss)
  have hi201 := ent.target (d:=8) pr201.ok (by decide) (by decide) (.inl miss)
  have wr201 := stored s201.mem lo201 (SeenSize.u64At_lt m (a.root+0))
  have wh201 := stored low201 hi201 (SeenSize.u64At_lt m (a.root+8))
  have pr205 : Progress (stack e) m a 2 s205.mem.read :=
    (pr201.next ent (by decide) (.inl miss) wr201).next ent (by decide) (.inl miss) wh201
  have frame201 (p) (np : ¬Writable m a p) : s205.mem.read p = s201.mem.read p :=
    (wh201.frame p (fun w => np (hi201.wr p w))).trans (wr201.frame p (fun w => np (lo201.wr p w)))
  have loc205 : Locals e m a s205 := by
    apply loc201.keep
    intro j hj
    apply readSize_eq_of_agree
    intro i hi
    exact frame201 _ (v.stackApart _ (slotIn h v j hj _ (slotByte h v j hj i hi))).2.2
  have p201 := single (viewer:=viewer) (off:=201) (i:=i201) h v c201.clean c201.ip rfl (by decide)
    c201.live st201 (depthLocal h c201.sp) [] (vectorBytes viewer (addr (dest m a+0))) []
    rfl (by apply visibleV;change [DataAccess.mk true (Ea.addr {base:=some .rax} s201 (s201.rip+4#64)) 16] = _;rw [ea201]) rfl
  have c205 : Cursor e l s205 205 := by
    refine ⟨c201.live,?_,c201.sp,c201.df,fun k hk => c201.saved k hk,fun p cp => (frame201 p (fun w => v.dataApart p w cp)).trans (c201.clean p cp)⟩
    change s201.rip + 4#64 = _;rw [c201.ip,BitVec.add_assoc];rfl
  have ea205 : Ea.addr {base:=some .rax,disp:=16} s205 (s205.rip+5#64) = addr (dest m a+16) := by
    have g : s205.regs.get .rax = addr (dest m a) := dst
    simp [Ea.addr,Ea.offset,g,addr,BitVec.ofNat_add]
  have high205 : addr (dest m a+16) + 8 = addr (dest m a+24) := by
    change addr (dest m a+16) + addr 8 = _;rw [← BitVec.ofNat_add,Nat.add_assoc]
  have xmm205 : s205.getXmm .x1 = packedKey m a 16 := by
    change (s196.xmm.set .x1 (packedKey m a 16)).get .x1 = _
    exact Xmms.get_set_same ..
  let low205 := s205.mem.writeSize .q (addr (dest m a+16)) (addr (u64At m (a.root+16)))
  let both205 := low205.writeSize .q (addr (dest m a+24)) (addr (u64At m (a.root+24)))
  let s210 := {s205 with mem:=both205,rip:=s205.rip+5#64}
  have st205 : s210 = X86.step i205 s205 := by
    unfold i205
    rw [step_vstore_dqu _ .x1 c205.live rfl,ea205,xmm205]
    simp only [Cpu.writeMem128,Cpu.writeMem,high205,packedKey,xmm_lo64,xmm_hi64]
    rfl
  have lo205 := ent.target (d:=16) pr205.ok (by decide) (by decide) (.inl miss)
  have hi205 := ent.target (d:=24) pr205.ok (by decide) (by decide) (.inl miss)
  have wr205 := stored s205.mem lo205 (SeenSize.u64At_lt m (a.root+16))
  have wh205 := stored low205 hi205 (SeenSize.u64At_lt m (a.root+24))
  have pr210 : Progress (stack e) m a 4 s210.mem.read :=
    (pr205.next ent (by decide) (.inl miss) wr205).next ent (by decide) (.inl miss) wh205
  have frame205 (p) (np : ¬Writable m a p) : s210.mem.read p = s205.mem.read p :=
    (wh205.frame p (fun w => np (hi205.wr p w))).trans (wr205.frame p (fun w => np (lo205.wr p w)))
  have loc210 : Locals e m a s210 := by
    apply loc205.keep
    intro j hj
    apply readSize_eq_of_agree
    intro i hi
    exact frame205 _ (v.stackApart _ (slotIn h v j hj _ (slotByte h v j hj i hi))).2.2
  have p205 := single (viewer:=viewer) (off:=205) (i:=i205) h v c205.clean c205.ip rfl (by decide)
    c205.live st205 (depthLocal h c205.sp) [] (vectorBytes viewer (addr (dest m a+16))) []
    rfl (by apply visibleV;change [DataAccess.mk true (Ea.addr {base:=some .rax,disp:=16} s205 (s205.rip+5#64)) 16] = _;rw [ea205]) rfl
  have c210 : Cursor e l s210 210 := by
    refine ⟨c205.live,?_,c205.sp,c205.df,fun k hk => c205.saved k hk,fun p cp => (frame205 p (fun w => v.dataApart p w cp)).trans (c205.clean p cp)⟩
    change s205.rip + 5#64 = _;rw [c205.ip,BitVec.add_assoc];rfl
  have all := p192.join (p196.join (p201.join p205))
  simp only [List.nil_append,List.append_nil] at all
  exact ⟨s210,c210,all,loc210,pr210,dst⟩

end Lantern.Proofs.X86_64.SeenAddBlock
