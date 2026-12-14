import LanternProofs.X86_64.lantern_node_eth1_check.Publish

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def restoreHeights : List Nat := [96, 56, 48, 40, 32, 24, 16, 8]

structure Exited (e : Env) (m : Memory) (a : Args) (s pre final : Cpu) : Prop where
  walked : Walk e s final (bodyEnd a.preset a.fork) restores
    (restoreAccesses e ++ [returnRead e]) restoreHeights
  beforeSP : pre.regs.get .rsp = sp e
  beforePC : pre.rip = e.base + addr (bodyEnd a.preset a.fork + 14)
  beforeStack : pre.mem.readSize .q (sp e) = retAddr e
  returnedState : final = returned pre (retAddr e)
  preserved : machine.returned e final
  status : final.regs.get .rax = 0
  memory : final.mem = outputMemory e m a

private theorem accessPop (r : GPR) (n : Nat) (s : Cpu) :
    accessOf (pop r n) s = [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem accessRet (s : Cpu) :
    accessOf retInst s = [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem restoreIndexed (p : Preset) (f : Fork) :
    offsets (bodyEnd p f) restores = let endPc := bodyEnd p f
      [(endPc, addSp), (endPc + 4, pop .r15 2), (endPc + 6, pop .r14 2),
       (endPc + 8, pop .r13 2), (endPc + 10, pop .r12 2), (endPc + 12, pop .rbp 1),
       (endPc + 13, pop .rbx 1), (endPc + 14, retInst)] := by
  simp only [restores, offsets, addSp, pop, Nat.add_assoc]

private theorem readSaved {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) (v : Val) (h : (n, v) ∈ savedWords e) :
    (outputMemory e m a).readSize .q (slot e n) = v :=
  (outputSlot he ha n hn).trans (frameWord e n v h)

structure RestoreCursor (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (off depth : Nat) (restored : List GPR) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e depth
  live : s.ms = none
  code : bytesLoaded (image a.preset a.fork) e.base s.mem
  memory : s.mem = outputMemory e m a
  status : s.regs.get .rax = 0
  regs : ∀ g ∈ restored, s.regs.get g = e.cpu.regs.get g
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

private theorem release {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (h : Published e m a s) :
    ∃ t, RestoreCursor e m a t (bodyEnd a.preset a.fork + 4) 48 [] ∧
      Walk e s t (bodyEnd a.preset a.fork) [addSp] [] [96] := by
  let t := moveSp s true (slot e 88)
  have step : X86.step addSp s = t := by rw [addStep s h.live, h.sp]
  have pc : t.rip = e.base + addr (bodyEnd a.preset a.fork + 4) := by
    change s.rip + addr 4 = _
    rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs : t.regs.get .rsp = slot e 48 := by
    change (setSp (s.setFlags _) (slot e 88 + 40) 4).regs.get .rsp = _
    rw [setSp, putRegSame]
    unfold slot
    bv_omega
  have st : t.regs.get .rax = 0 := (putRegOther _ _ _ _ _ (by decide)).trans h.status
  refine ⟨t, ⟨pc, hs, h.live, h.code, h.memory, st, fun _ hn => (List.not_mem_nil hn).elim,
    h.fp, h.df⟩, ?_⟩
  have fetched := fetchMember ha.1 h.code h.pc
    (restoreMember _ _ (_, addSp) (by simp [restoreIndexed]))
  apply WalkStep h.pc fetched h.live step rfl
  rw [h.sp]
  exact stackHeight e 88 (by decide)

private theorem popOne {e : Env} {m : Memory} {a : Args} {s : Cpu} {off depth : Nat}
    {regs : List GPR} (he : Entry m a) (ha : admitted e m a)
    (h : RestoreCursor e m a s off (depth + 8) regs) (reg : GPR) (len : Nat)
    (hn : depth + 8 ≤ 88) (hg : reg ≠ .rsp) (hx : reg ≠ .rax)
    (kept : ∀ g ∈ regs, g ≠ .rsp)
    (saved : (depth + 8, e.cpu.regs.get reg) ∈ savedWords e)
    (atOff : (off, pop reg len) ∈ offsets (bodyEnd a.preset a.fork) restores) :
    ∃ t, RestoreCursor e m a t (off + len) depth (reg :: regs) ∧
      Walk e s t off [pop reg len] [⟨false, slot e (depth + 8), 8⟩] [depth + 8 + 8] := by
  let t := popState s reg (slot e (depth + 8)) (e.cpu.regs.get reg) len
  have step : X86.step (pop reg len) s = t := by
    rw [popStep s _ _ h.live, h.sp, h.memory, readSaved he ha _ hn _ saved]
  have pc : t.rip = e.base + addr (off + len) := by
    change s.rip + addr len = _
    simp only [h.pc, addr, BitVec.add_assoc, BitVec.ofNat_add]
  have hs : t.regs.get .rsp = slot e depth := by
    change (put _ _ _ _).regs.get .rsp = _
    rw [putRegOther _ _ _ _ _ (Ne.symm hg), setRegSame]
    unfold slot addr
    rw [BitVec.ofNat_add]
    bv_omega
  have same (g : GPR) (h1 : g ≠ reg) (h2 : g ≠ .rsp) :
      t.regs.get g = s.regs.get g := by
    change (put _ _ _ _).regs.get _ = _
    rw [putRegOther _ _ _ _ _ h1, setRegOther _ _ _ _ h2]
  have restored (g : GPR) (member : g ∈ reg :: regs) : t.regs.get g = e.cpu.regs.get g := by
    rcases List.mem_cons.mp member with rfl | old
    · exact putRegSame _ _ _ _
    · by_cases equal : g = reg
      · subst g; exact putRegSame _ _ _ _
      · exact (same g equal (kept g old)).trans (h.regs g old)
  refine ⟨t, ⟨pc, hs, h.live, h.code, h.memory, (same .rax (Ne.symm hx) (by decide)).trans h.status,
    restored, h.fp, h.df⟩, ?_⟩
  have fetched := fetchMember ha.1 h.code h.pc (restoreMember _ _ _ atOff)
  apply WalkStep h.pc fetched h.live step
  · rw [accessPop, h.sp]
  · rw [h.sp]
    exact stackHeight e _ hn

theorem leave {e : Env} {m : Memory} {a : Args} {s : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : Published e m a s) :
    ∃ pre final, Exited e m a s pre final := by
  obtain ⟨s1, h1, w1⟩ := release ha h
  obtain ⟨s2, h2, w2⟩ := popOne he ha (depth := 40) h1 .r15 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed])
  obtain ⟨s3, h3, w3⟩ := popOne he ha (depth := 32) h2 .r14 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed, Nat.add_assoc])
  obtain ⟨s4, h4, w4⟩ := popOne he ha (depth := 24) h3 .r13 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed, Nat.add_assoc])
  obtain ⟨s5, h5, w5⟩ := popOne he ha (depth := 16) h4 .r12 2 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed, Nat.add_assoc])
  obtain ⟨s6, h6, w6⟩ := popOne he ha (depth := 8) h5 .rbp 1 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed, Nat.add_assoc])
  obtain ⟨pre, hp, wp⟩ := popOne he ha (depth := 0) h6 .rbx 1 (by decide) (by decide)
    (by decide) (by simp) (by simp [savedWords]) (by simp [restoreIndexed, Nat.add_assoc])
  let final := returned pre (retAddr e)
  have pc : pre.rip = e.base + addr (bodyEnd a.preset a.fork + 14) := by
    simpa only [Nat.add_assoc] using hp.pc
  have before : pre.regs.get .rsp = sp e := by simpa [slot] using hp.sp
  have saved : pre.mem.readSize .q (sp e) = retAddr e := by
    rw [hp.memory, ← show slot e 0 = sp e by simp [slot], outputSlot he ha 0 (by decide)]
    exact frameReturnWord e
  have fetched := fetchMember ha.1 hp.code pc
    (restoreMember _ _ (_, retInst) (by simp [restoreIndexed]))
  have step : X86.step retInst pre = final :=
    retStep pre hp.live _ (by rw [before, saved]) ha.2.returnCanonical
  have access : accessOf retInst pre = [returnRead e] := by rw [accessRet, before]; rfl
  have height : (sp e + 8 - pre.regs.get .rsp).toNat = 8 := by
    rw [hp.sp]
    exact stackHeight e 0 (by decide)
  have wr := WalkStep pc fetched hp.live step access height
  have walk : Walk e s final (bodyEnd a.preset a.fork) restores
      (restoreAccesses e ++ [returnRead e]) restoreHeights :=
    (w1.append w2 |>.append w3 |>.append w4 |>.append w5 |>.append w6 |>.append wp).append wr
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, hp.df.trans ha.2.direction⟩, hp.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) before)
    · intro g member
      have rg : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (setRegOther _ _ _ _ rg).trans (hp.regs g (by simpa [sysvCalleeSaved] using member))
  exact ⟨pre, final, ⟨walk, before, pc, saved, rfl, preserved,
    (setRegOther _ _ _ _ (by decide)).trans hp.status, hp.memory⟩⟩

end Lantern.Proofs.X86_64.lantern_node_eth1_check
