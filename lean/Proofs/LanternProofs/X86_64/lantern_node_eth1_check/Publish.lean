import LanternProofs.X86_64.lantern_node_eth1_check.Body

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def outputMemory (e : Env) (m : Memory) (a : Args) : Mem :=
  ((frameMemory e).writeSize .q (addr (a.out + 0)) (addr (bridge m a))).writeSize .q
    (addr (a.out + 8)) (addr (index m a))

theorem outputOutside {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (p : Val) (hout : ¬writable m a p) (hs : ¬stack e p) :
    (outputMemory e m a).read p = m p := by
  have ext (n : Nat) (h : n ≤ 8) : ∀ j < 8, p ≠ addr (a.out + n) + addr j := by
    intro j hj hp
    exact hout (hp ▸ outByte he n j h hj)
  unfold outputMemory
  rw [writeOutside _ _ _ _ (ext 8 (by decide)), writeOutside _ _ _ _ (ext 0 (by decide)),
    frameStoreOutside ha p hs, ha.2.memory]

theorem outputSlot {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (n : Nat) (hn : n ≤ 88) :
    (outputMemory e m a).readSize .q (slot e n) =
      (frameMemory e).readSize .q (slot e n) := by
  unfold outputMemory
  rw [preserveStackRead ha he _ 8 n (by decide) hn,
    preserveStackRead ha he _ 0 n (by decide) hn]

theorem outputResult {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) : result m a 0 (outputMemory e m a).read := by
  have fits (n : Nat) (hn : n ≤ 8) : Fits (a.out + n) 8 := by
    have h := he.outFits
    change a.out + 16 ≤ 2^64 at h
    unfold Fits
    omega
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro i hi
    have hr : readable m a (addr (a.state + i)) := by
      simpa only [readable, BitVec.ofNat_add] using within_of_add he.stateFits hi
    apply outputOutside he ha
    · intro ho
      have h := he.apart
      unfold readable writable Within Apart at *
      omega
    · intro hs
      exact (ha.2.stackApart _ hs).2.1 hr
  · have hb := bridgeFlag_bound a.fork (index m a) (requestsStart m a)
    have bl : bridge m a < 2^64 := by unfold bridge; omega
    refine ⟨bl, ?_⟩
    let mem := outputMemory e m a
    have v : mem.readSize .q (addr a.out) = addr (bridge m a) := by
      unfold mem outputMemory
      rw [Nat.add_zero]
      rw [readOutside _ _ _ _ ?_, X86.readSize_writeSize_q]
      intro i hi j hj
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have hf := fits 8 (by decide)
      unfold Fits at hf
      intro hh
      have hh' := congrArg BitVec.toNat hh
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh'
      omega
    have hsize := readSize_q_u64At mem mem.read a.out (fun _ => rfl)
      (by simpa using fits 0 (by decide))
    rw [v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bl] at hsize
    exact hsize.symm
  · have il : index m a < 2^64 := u64At_lt _ _
    refine ⟨il, ?_⟩
    let mem := outputMemory e m a
    have v : mem.readSize .q (addr (a.out + 8)) = addr (index m a) :=
      X86.readSize_writeSize_q _ _ _
    have hsize := readSize_q_u64At mem mem.read (a.out + 8) (fun _ => rfl) (fits 8 (by decide))
    rw [v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt il] at hsize
    exact hsize.symm

structure Published (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr (bodyEnd a.preset a.fork)
  sp : s.regs.get .rsp = slot e 88
  code : bytesLoaded (image a.preset a.fork) e.base s.mem
  status : s.regs.get .rax = 0
  memory : s.mem = outputMemory e m a
  df : s.flags.df = e.cpu.flags.df
  fp : floatingState s = floatingState e.cpu

theorem publish {e : Env} {m : Memory} {a : Args} {s : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : BodyState e a s) (hp : s.rip = e.base + addr (checkEnd a.preset a.fork))
    (deposit : s.regs.get .rax = addr (index m a)) (flag : s.regs.get .rcx = addr (bridge m a)) :
    ∃ t, Walk e s t (checkEnd a.preset a.fork) resultInsts (writes a) [96, 96, 96] ∧
      Published e m a t := by
  let off := checkEnd a.preset a.fork
  let t1 := putMem s (addr (a.out + 0)) (addr (bridge m a)) 3
  let t2 := putMem t1 (addr (a.out + 8)) (addr (index m a)) 4
  let t3 := ok t2
  have out1 : s.regs.get .rsi = addr a.out := (h.argument (Or.inr rfl)).trans (argumentRegs ha).2
  have out2 : t1.regs.get .rsi = addr a.out := out1
  have val2 : t1.regs.get .rax = addr (index m a) := deposit
  have l1 : t1.ms = none := h.live
  have l2 : t2.ms = none := h.live
  have hp1 : t1.rip = e.base + addr (off + 3) := by
    change s.rip + addr 3 = _
    rw [hp, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp2 : t2.rip = e.base + addr (off + 7) := by
    change t1.rip + addr 4 = _
    rw [hp1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp3 : t3.rip = e.base + addr (bodyEnd a.preset a.fork) := by
    change t2.rip + addr 2 = e.base + addr (off + 9)
    rw [hp2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have step1 : X86.step (storeInst (.reg .rcx) 0 3) s = t1 := by
    rw [storeRegStep _ h.live, out1, flag, ← BitVec.ofNat_add]
  have step2 : X86.step (storeInst (.reg .rax) 8 4) t1 = t2 := by
    rw [storeRegStep _ l1, out2, val2, ← BitVec.ofNat_add]
  have step3 : X86.step okInst t2 = t3 := okStep _ l2
  have load1 : bytesLoaded (image a.preset a.fork) e.base t1.mem :=
    loadStored ha he 0 (by decide) _ h.placed
  have load2 : bytesLoaded (image a.preset a.fork) e.base t2.mem :=
    loadStored ha he 8 (by decide) _ load1
  have f1 := fetchMember ha.1 h.placed hp (writeMember _ _
    (off, storeInst (.reg .rcx) 0 3) (by simp [off, resultInsts, offsets]))
  have f2 := fetchMember ha.1 load1 hp1 (writeMember _ _
    (off + 3, storeInst (.reg .rax) 8 4) (by simp [off, resultInsts, offsets, storeInst]))
  have f3 := fetchMember ha.1 load2 hp2 (writeMember _ _
    (off + 7, okInst) (by simp [off, resultInsts, offsets, storeInst, Nat.add_assoc]))
  have ac1 : accessOf (storeInst (.reg .rcx) 0 3) s = [⟨true, addr a.out, 8⟩] := by
    rw [accessStore, out1]
    simp
  have ac2 : accessOf (storeInst (.reg .rax) 8 4) t1 = [⟨true, addr (a.out + 8), 8⟩] := by
    rw [accessStore, out2, ← BitVec.ofNat_add]
  have hs : (sp e + 8 - s.regs.get .rsp).toNat = 96 := by
    rw [h.stackReg]
    exact stackHeight e 88 (by decide)
  have hsp : t3.regs.get .rsp = slot e 88 :=
    (putRegOther _ _ _ _ _ (by decide)).trans h.stackReg
  have w3 := WalkStep hp2 f3 l2 step3 (show accessOf okInst t2 = [] by rfl)
    (show (sp e + 8 - t2.regs.get .rsp).toNat = 96 from hs)
  have w2 := Walk.cons hp1 f2 l1 step2 ac2
    (show (sp e + 8 - t1.regs.get .rsp).toNat = 96 from hs) w3
  have w1 := Walk.cons hp f1 h.live step1 ac1 hs w2
  refine ⟨t3, w1, ⟨h.live, hp3, hsp, load2, putRegSame _ _ _ _, ?_, h.df, h.fp⟩⟩
  change (s.mem.writeSize .q (addr (a.out + 0)) (addr (bridge m a))).writeSize .q
    (addr (a.out + 8)) (addr (index m a)) = _
  rw [h.memory]
  rfl

end Lantern.Proofs.X86_64.lantern_node_eth1_check
