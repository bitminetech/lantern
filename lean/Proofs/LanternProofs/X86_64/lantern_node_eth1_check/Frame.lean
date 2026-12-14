import LanternProofs.X86_64.lantern_node_eth1_check.Facts

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

def savedWords (e : Env) : List (Nat × Val) :=
  [(8, e.cpu.regs.get .rbx), (16, e.cpu.regs.get .rbp), (24, e.cpu.regs.get .r12),
   (32, e.cpu.regs.get .r13), (40, e.cpu.regs.get .r14), (48, e.cpu.regs.get .r15)]

def frameMemory (e : Env) : Mem :=
  (savedWords e).foldl (fun memory (offset, value) => memory.writeSize .q (slot e offset) value) e.cpu.mem

def saveHeights : List Nat := [8, 16, 24, 32, 40, 48, 56]

structure Entered (e : Env) (a : Args) (s : Cpu) : Prop where
  walked : Walk e e.cpu s 0 saves (saveAccesses e) saveHeights
  pc : s.rip = e.base + addr 14
  live : s.ms = none
  sp : s.regs.get .rsp = slot e 88
  original : ∀ g : GPR, g ≠ .rsp → s.regs.get g = e.cpu.regs.get g
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df
  memory : s.mem = frameMemory e
  placed : bytesLoaded (image a.preset a.fork) e.base s.mem

theorem frameStoreOutside {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (p : Val) (h : ¬stack e p) : (frameMemory e).read p = e.cpu.mem.read p := by
  unfold frameMemory savedWords
  simp only [List.foldl_cons, List.foldl_nil]
  rw [writeOutside _ _ _ _ (stackAway ha 48 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 40 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 32 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 24 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 16 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 8 (by decide) p h)]

theorem frameWord (e : Env) (n : Nat) (v : Val) (h : (n, v) ∈ savedWords e) :
    (frameMemory e).readSize .q (slot e n) = v := by
  simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold frameMemory savedWords
  simp only [List.foldl_cons, List.foldl_nil]
  rcases h with h | h | h | h | h | h
  all_goals cases h
  · rw [readOtherSlot _ e 48 8 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 40 8 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 32 8 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 24 8 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 16 8 _ (by decide) (by decide) (by decide)]
    exact X86.readSize_writeSize_q _ _ _
  · rw [readOtherSlot _ e 48 16 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 40 16 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 32 16 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 24 16 _ (by decide) (by decide) (by decide)]
    exact X86.readSize_writeSize_q _ _ _
  · rw [readOtherSlot _ e 48 24 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 40 24 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 32 24 _ (by decide) (by decide) (by decide)]
    exact X86.readSize_writeSize_q _ _ _
  · rw [readOtherSlot _ e 48 32 _ (by decide) (by decide) (by decide),
        readOtherSlot _ e 40 32 _ (by decide) (by decide) (by decide)]
    exact X86.readSize_writeSize_q _ _ _
  · rw [readOtherSlot _ e 48 40 _ (by decide) (by decide) (by decide)]
    exact X86.readSize_writeSize_q _ _ _
  · exact X86.readSize_writeSize_q _ _ _

theorem frameReturnWord (e : Env) :
    (frameMemory e).readSize .q (slot e 0) = retAddr e := by
  unfold frameMemory savedWords
  simp only [List.foldl_cons, List.foldl_nil]
  rw [readOtherSlot _ e 48 0 _ (by decide) (by decide) (by decide),
      readOtherSlot _ e 40 0 _ (by decide) (by decide) (by decide),
      readOtherSlot _ e 32 0 _ (by decide) (by decide) (by decide),
      readOtherSlot _ e 24 0 _ (by decide) (by decide) (by decide),
      readOtherSlot _ e 16 0 _ (by decide) (by decide) (by decide),
      readOtherSlot _ e 8 0 _ (by decide) (by decide) (by decide)]
  simp [slot]

theorem saveMember (p : Preset) (f : Fork) (item : Nat × Instr) :
    item ∈ offsets 0 saves → item ∈ program p f := by
  intro hm
  unfold program instructions
  simp only [offsetsAppend]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))

private theorem accessPush (i : Nat) (r : GPR) (s : Cpu) :
    accessOf (push r i) s = [⟨true, s.regs.get .rsp - 8, 8⟩] := rfl

structure SaveCursor (e : Env) (a : Args) (s : Cpu) (off depth : Nat) (memory : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e depth
  live : s.ms = none
  regs : ∀ g : GPR, g ≠ .rsp → s.regs.get g = e.cpu.regs.get g
  mem : s.mem = memory
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df
  placed : bytesLoaded (image a.preset a.fork) e.base s.mem

private theorem saveOne {e : Env} {m : Memory} {a : Args} {s : Cpu} {off depth : Nat}
    {memory : Mem} (ha : admitted e m a) (h : SaveCursor e a s off depth memory)
    (reg : GPR) (len : Nat) (bound : depth + 8 ≤ 88) (hr : reg ≠ .rsp)
    (inst : (off, push reg len) ∈ offsets 0 saves) :
    ∃ t, SaveCursor e a t (off + len) (depth + 8)
      (memory.writeSize .q (slot e (depth + 8)) (e.cpu.regs.get reg)) ∧
      Walk e s t off [push reg len] [⟨true, slot e (depth + 8), 8⟩] [depth + 8] := by
  let t := pushState s (slot e (depth + 8)) (e.cpu.regs.get reg) len
  have sub : slot e depth - 8 = slot e (depth + 8) := by
    unfold slot
    unfold addr
    rw [BitVec.ofNat_add]
    bv_omega
  have next : X86.step (push reg len) s = t := by
    rw [pushStep _ _ _ h.live, h.sp, sub, h.regs _ hr]
  have mem : t.mem = s.mem.writeSize .q (slot e (depth + 8)) (e.cpu.regs.get reg) := rfl
  have pc : t.rip = e.base + addr (off + len) := by
    change s.rip + addr len = _
    simp only [h.pc, addr, BitVec.ofNat_add, BitVec.add_assoc]
  have regs (g : GPR) (hg : g ≠ .rsp) :
      t.regs.get g = e.cpu.regs.get g := (putRegOther _ _ _ _ _ hg).trans (h.regs g hg)
  refine ⟨t, ⟨pc, putRegSame _ _ _ _, h.live, regs, ?_, h.fp, h.df, ?_⟩, ?_⟩
  · rw [mem, h.mem]
  · rw [mem]
    exact loadSaved ha _ bound _ h.placed
  · refine WalkStep h.pc (fetchMember ha.1 h.placed h.pc (saveMember _ _ _ inst))
      h.live next ?_ ?_
    · rw [accessPush, h.sp, sub]
    · rw [h.sp]
      exact stackHeight e depth (by omega)

private theorem reserve {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (h : SaveCursor e a s 10 48 (frameMemory e)) :
    ∃ t, SaveCursor e a t 14 88 (frameMemory e) ∧ Walk e s t 10 [subSp] [] [56] := by
  let t := moveSp s false (slot e 48)
  have next : X86.step subSp s = t := by rw [subStep _ h.live, h.sp]
  have pc : t.rip = e.base + addr 14 := by
    change s.rip + addr 4 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  have sh : t.regs.get .rsp = slot e 88 := by
    change (setSp (s.setFlags _) (slot e 48 - 40) 4).regs.get .rsp = _
    rw [setSp, putRegSame]
    unfold slot
    bv_omega
  have regs (g : GPR) (hg : g ≠ .rsp) :
      t.regs.get g = e.cpu.regs.get g := (putRegOther _ _ _ _ _ hg).trans (h.regs g hg)
  refine ⟨t, ⟨pc, sh, h.live, regs, h.mem, h.fp, h.df, h.placed⟩, ?_⟩
  have fetch := fetchMember ha.1 h.placed h.pc (saveMember _ _ (10, subSp)
    (by simp [saves, offsets, push, subSp]))
  refine WalkStep h.pc fetch h.live next rfl ?_
  rw [h.sp]
  exact stackHeight e 48 (by decide)

theorem enter {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    ∃ s, Entered e a s := by
  have h0 : SaveCursor e a e.cpu 0 0 e.cpu.mem :=
    ⟨by simpa using pcStart ha, by simp [slot], ha.2.live,
      fun _ _ => rfl, rfl, rfl, rfl, loadBytes ha⟩
  obtain ⟨s1, h1, w1⟩ := saveOne ha h0 .rbx 1 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s2, h2, w2⟩ := saveOne ha h1 .rbp 1 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s3, h3, w3⟩ := saveOne ha h2 .r12 2 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s4, h4, w4⟩ := saveOne ha h3 .r13 2 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s5, h5, w5⟩ := saveOne ha h4 .r14 2 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s6, h6, w6⟩ := saveOne ha h5 .r15 2 (by decide) (by decide)
    (by simp [saves, offsets, push, subSp])
  obtain ⟨s7, h7, w7⟩ := reserve ha h6
  have walked : Walk e e.cpu s7 0 saves (saveAccesses e) saveHeights :=
    ((w1.append w2 |>.append w3 |>.append w4 |>.append w5 |>.append w6).append w7)
  exact ⟨s7, ⟨walked, h7.pc, h7.live, h7.sp, h7.regs, h7.fp, h7.df, h7.mem, h7.placed⟩⟩

end Lantern.Proofs.X86_64.lantern_node_eth1_check
