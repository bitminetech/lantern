import LanternProofs.X86_64.lantern_node_builders.Facts

namespace Lantern.Proofs.X86_64.lantern_node_builders

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_builders
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem slotFrame {a : Args} {m : Memory} (he : Entry m a) (mem : Mem)
    (i j : Nat) (hi : i ≤ 16) (hj : j ≤ 16) (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : Val) :
    u64At (mem.writeSize .q (addr (a.out + j)) v).read (a.out + i) =
      u64At mem.read (a.out + i) := by
  have hf (k : Nat) (hk : k ≤ 16) : Fits (a.out + k) 8 := by
    have fit := he.outFits
    unfold Fits outBytes at *
    omega
  have hoc := readSize_q_u64At mem mem.read (a.out + i) (fun _ => rfl) (hf i hi)
  let stored := mem.writeSize .q (addr (a.out + j)) v
  have hnc := readSize_q_u64At stored stored.read (a.out + i) (fun _ => rfl) (hf i hi)
  rw [← hoc, ← hnc]
  congr 1
  change (mem.writeSize .q (addr (a.out + j)) v).readN (addr (a.out + i)) 8 =
    mem.readN (addr (a.out + i)) 8
  apply readN_congr
  intro k hk
  apply writeSize_q_unchanged _ _ _ (hf j hj)
  have fit := hf i hi
  unfold Fits at fit
  rw [addr_add_nat _ _ (by omega)]
  change ¬ ((a.out + j) ≤ (addr (a.out + i + k)).toNat ∧ _ )
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem storeValue {a : Args} {m : Memory} (he : Entry m a) (mem : Mem)
    (j : Nat) (hj : j ≤ 16) (v : Val) :
    HoldsU64 (mem.writeSize .q (addr (a.out + j)) v).read (a.out + j) v.toNat := by
  have hf : Fits (a.out + j) 8 := by
    have fit := he.outFits
    unfold Fits outBytes at *
    omega
  exact ⟨v.isLt, readLE_write8 mem _ v hf⟩

private theorem runOne {e : Env} {s next f : Cpu} {i : Instr} {suffix : List (Val × Instr)}
    {pc : Val} (hl : s.ms = none) (hpc : s.rip = pc) (hf : e.fetch s = some i)
    (hs : X86.step i s = next) (rest : Lantern.Models.X86_64.Run e.fetch next suffix f) :
    Lantern.Models.X86_64.Run e.fetch s ((pc, i) :: suffix) f := by
  simpa only [hpc] using (Lantern.Models.X86_64.Run.step hl hf (hs.symm ▸ rest))

private theorem activeSize (p : Preset) (f : Fork) (hf : hasBuilders f = true) :
    (image p f).size = 32 := by
  cases p <;> simp [image, hf, bytes1, bytes2, ByteArray.size]

private theorem inactiveSize (p : Preset) (f : Fork) (hf : hasBuilders f = false) :
    (image p f).size = 6 := by simp [image, hf, bytes0, ByteArray.size]

private theorem activeStack (e : Env) (s1 s2 s3 s4 s5 s6 : Cpu) (i0 i1 i2 i3 i4 i5 i6 : Instr)
    (h1 : s1.regs.get .rsp = e.cpu.regs.get .rsp) (h2 : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (h3 : s3.regs.get .rsp = e.cpu.regs.get .rsp) (h4 : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (h5 : s5.regs.get .rsp = e.cpu.regs.get .rsp) (h6 : s6.regs.get .rsp = e.cpu.regs.get .rsp) :
    stackUse e [(e.cpu,i0),(s1,i1),(s2,i2),(s3,i3),(s4,i4),(s5,i5),(s6,i6)] = 8 := by
  simp only [stackUse, h1, h2, h3, h4, h5, h6, List.foldl_cons, List.foldl_nil]
  rw [show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]]
  decide

private theorem loadAccess (s : Cpu) (r : GPR) (off : Nat) :
    accessOf (loadInst r off) s = [⟨false, s.regs.get .rdi + addr off, 8⟩] := by
  simp [accessOf, loadInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem regStoreAccess (s : Cpu) (r : GPR) (off len : Nat) :
    accessOf (storeInst (.reg r) off len) s = [⟨true, s.regs.get .rsi + addr off, 8⟩] := by
  simp [accessOf, storeInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem immStoreAccess (s : Cpu) (v : Val) (off len : Nat) :
    accessOf (storeInst (.imm v) off len) s = [⟨true, s.regs.get .rsi + addr off, 8⟩] := by
  simp [accessOf, storeInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem okAccess (s : Cpu) : accessOf okInst s = [] := rfl
private theorem retAccess (s : Cpu) : accessOf retInst s = [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem returnMem (s : Cpu) (pc : Val) : (returned s pc).mem = s.mem := rfl

private theorem activeOutput {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (h : hasBuilders a.fork = true) :
    let first := e.cpu.mem.writeSize .q (addr (a.out + 0)) (addr (partOffset m a))
    let pair := first.writeSize .q (addr (a.out + 8)) (addr (partCount m a))
    let full := pair.writeSize .q (addr (a.out + 16)) (addr stride)
    (∀ p, ¬Within a.out outBytes p → full.read p = m p) ∧ result m a 0 full.read := by
  intro first pair full
  have frame (p) (hp : ¬Within a.out outBytes p) : full.read p = m p := by
    dsimp only [full, pair, first]
    rw [storeOutside he _ 16 (by decide) _ _ hp, storeOutside he _ 8 (by decide) _ _ hp,
      storeOutside he _ 0 (by decide) _ _ hp, ha.2.memory]
  refine ⟨frame, frameFromOutput he frame, ?_⟩
  simp only [h, ite_true]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · let off := addr (partOffset m a)
    have w := storeValue he e.cpu.mem 0 (by decide) off
    have lt := u64At_lt m (a.state + buildersRef a.preset)
    simp only [off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, partOffset, Nat.add_zero] at w
    refine ⟨w.1, ?_⟩
    change u64At full.read (a.out + 0) = partOffset m a
    dsimp only [full, pair]
    rw [slotFrame he _ 0 16 (by decide) (by decide) (Or.inl (by decide)),
      slotFrame he _ 0 8 (by decide) (by decide) (Or.inl (by decide))]
    exact w.2
  · let cnt := addr (partCount m a)
    have w := storeValue he first 8 (by decide) cnt
    have lt := u64At_lt m (a.state + buildersRef a.preset + 8)
    simp only [cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, partCount] at w
    refine ⟨w.1, ?_⟩
    change u64At full.read (a.out + 8) = partCount m a
    dsimp only [full]
    rw [slotFrame he _ 8 16 (by decide) (by decide) (Or.inl (by decide))]
    exact w.2
  · exact storeValue he pair 16 (by decide) (addr stride)

theorem activeExecution (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (active : hasBuilders a.fork = true) : Nonempty (Complete e m a) := by
  have hf : a.fork = .gloas := by simpa only [hasBuilders_eq, beq_iff_eq] using active
  have fixed := buildersRef_bound a.preset
  have enough := he.fixedFits
  rw [hf] at enough
  have hstate := he.stateFits
  unfold Fits at hstate
  have refFits : Fits (a.state + buildersRef a.preset) 8 := by unfold Fits; omega
  have countFits : Fits (a.state + buildersRef a.preset + 8) 8 := by unfold Fits; omega
  obtain ⟨argState, argOut⟩ := argumentRegs ha
  have hpc := pcStart ha
  have loaded := loadBytes ha
  let count := addr (partCount m a)
  let offset := addr (partOffset m a)
  let sz := addr stride
  let s1 := put e.cpu .rcx count 7
  let s2 := put s1 .rax offset 7
  let s3 := putMem s2 (addr a.out) offset 3
  let s4 := putMem s3 (addr (a.out + 8)) count 4
  let s5 := putMem s4 (addr (a.out + 16)) sz 8
  let s6 := ok s5
  let final := returned s6 (returnAddress e)
  have getCount : e.cpu.mem.readSize .q (addr (a.state + buildersRef a.preset + 8)) = count :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory countFits
  have getOffset : e.cpu.mem.readSize .q (addr (a.state + buildersRef a.preset)) = offset :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory refFits
  have live0 : e.cpu.ms = none := ha.2.live
  have live1 : s1.ms = none := ha.2.live
  have live2 : s2.ms = none := ha.2.live
  have live3 : s3.ms = none := ha.2.live
  have live4 : s4.ms = none := ha.2.live
  have live5 : s5.ms = none := ha.2.live
  have live6 : s6.ms = none := ha.2.live
  have pc1 : s1.rip = e.base + addr 7 := by simp [s1, hpc]
  have pc2 : s2.rip = e.base + addr 14 := by
    simp only [s2, putRip, pc1, BitVec.add_assoc]; rfl
  have pc3 : s3.rip = e.base + addr 17 := by
    simp only [s3, storeRip, pc2, BitVec.add_assoc]; rfl
  have pc4 : s4.rip = e.base + addr 21 := by
    simp only [s4, storeRip, pc3, BitVec.add_assoc]; rfl
  have pc5 : s5.rip = e.base + addr 29 := by
    simp only [s5, storeRip, pc4, BitVec.add_assoc]; rfl
  have pc6 : s6.rip = e.base + addr 31 := by
    simp only [s6, okRip, pc5, BitVec.add_assoc]; rfl
  have step1 : X86.step (loadInst .rcx (buildersRef a.preset + 8)) e.cpu = s1 := by
    rw [loadStep _ ha.2.live, argState, ← BitVec.ofNat_add]
    rw [show a.state + (buildersRef a.preset + 8) = a.state + buildersRef a.preset + 8 by omega, getCount]
  have step2 : X86.step (loadInst .rax (buildersRef a.preset)) s1 = s2 := by
    rw [loadStep _ live1]
    have h : s1.regs.get .rdi = addr a.state := by simp [s1, putOther, argState, show GPR.rdi ≠ .rcx by decide]
    rw [h, ← BitVec.ofNat_add, putMemSame, getOffset]
  have step3 : X86.step (storeInst (.reg .rax) 0 3) s2 = s3 := by
    rw [storeRegStep _ live2]
    simp [s3, s2, s1, argOut, putOther, show GPR.rsi ≠ .rax by decide, show GPR.rsi ≠ .rcx by decide]
  have step4 : X86.step (storeInst (.reg .rcx) 8 4) s3 = s4 := by
    rw [storeRegStep _ live3]
    simp [s4, s3, s2, s1, argOut, putOther, ← BitVec.ofNat_add,
      show GPR.rsi ≠ .rax by decide, show GPR.rsi ≠ .rcx by decide, show GPR.rcx ≠ .rax by decide]
  have step5 : X86.step (storeInst (.imm sz) 16 8) s4 = s5 := by
    rw [storeImmStep _ live4]
    simp [s5, s4, s3, s2, s1, argOut, putOther, ← BitVec.ofNat_add,
      show GPR.rsi ≠ .rax by decide, show GPR.rsi ≠ .rcx by decide]
  have step6 : X86.step okInst s5 = s6 := okStep _ live5
  have preReturn : returnFacts e s6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s6, s5, s4, s3, s2, s1, show GPR.rsp ≠ .rax by decide, show GPR.rsp ≠ .rcx by decide]
    · simpa [s6, s5, s4, s3, s2, s1] using ha.2.direction
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s6, s5, s4, s3, s2, s1] <;> decide
    · simp [s6, s5, s4, s3, s2, s1]
  have slot : s6.mem.readSize .q (s6.regs.get .rsp) = returnAddress e := by
    rw [preReturn.1]
    simp only [s6, s5, s4, s3, s2, s1, okMem, storeMem, putMemSame,
      storeRetAddr ha he _ 16 (by decide), storeRetAddr ha he _ 8 (by decide),
      Nat.add_zero]
    exact storeRetAddr ha he _ 0 (by decide) _
  have step7 : X86.step retInst s6 = final := retStep _ live6 _ slot ha.2.returnCanonical
  have loaded1 : bytesLoaded (image a.preset a.fork) e.base s1.mem :=
    (putMemSame e.cpu .rcx count 7).symm ▸ loaded
  have loaded2 : bytesLoaded (image a.preset a.fork) e.base s2.mem :=
    (putMemSame s1 .rax offset 7).symm ▸ loaded1
  have loaded3 := storeLoaded ha he loaded2 0 (by decide) offset
  have loaded4 := storeLoaded ha he (show bytesLoaded _ _ s3.mem from loaded3) 8 (by decide) count
  have loaded5 := storeLoaded ha he (show bytesLoaded _ _ s4.mem from loaded4) 16 (by decide) sz
  have imageSize := activeSize a.preset a.fork active
  have at0 := fetch ha.1 loaded (show e.cpu.rip = e.base + addr 0 by simpa using hpc)
    (i := loadInst .rcx (buildersRef a.preset + 8)) (by simp [instrAt, program, active])
    (by rw [imageSize]; change 7 ≤ 32; decide)
  have at1 := fetch ha.1 loaded1 pc1 (i := loadInst .rax (buildersRef a.preset))
    (by simp [instrAt, program, active]) (by rw [imageSize]; change 14 ≤ 32; decide)
  have at2 := fetch ha.1 loaded2 pc2 (i := storeInst (.reg .rax) 0 3)
    (by simp [instrAt, program, active]) (by rw [imageSize]; decide)
  have at3 := fetch ha.1 (show bytesLoaded _ _ s3.mem from loaded3) pc3
    (i := storeInst (.reg .rcx) 8 4) (by simp [instrAt, program, active]) (by rw [imageSize]; decide)
  have at4 := fetch ha.1 (show bytesLoaded _ _ s4.mem from loaded4) pc4
    (i := storeInst (.imm sz) 16 8) (by simp [instrAt, program, active, sz]) (by rw [imageSize]; decide)
  have at5 := fetch ha.1 (show bytesLoaded _ _ s5.mem from loaded5) pc5
    (i := okInst) (by simp [instrAt, program, active]) (by rw [imageSize]; decide)
  have at6 := fetch ha.1 (show bytesLoaded _ _ s6.mem from loaded5) pc6
    (i := retInst) (by simp [instrAt, program, active]) (by rw [imageSize]; decide)
  have walk : Lantern.Models.X86_64.Run e.fetch e.cpu (path e a) final := by
    simpa only [path, program, active, ite_true, List.map_cons, List.map_nil] using
      runOne live0 (show e.cpu.rip = e.base + addr 0 by simpa using hpc) at0 step1
       (runOne live1 pc1 at1 step2
        (runOne live2 pc2 at2 step3
         (runOne live3 pc3 at3 step4
          (runOne live4 pc4 at4 step5
           (runOne live5 pc5 at5 step6
            (runOne live6 pc6 at6 step7 (Lantern.Models.X86_64.Run.nil final)))))))
  have trace : observe e.cpu ((path e a).map Prod.snd) =
      [(e.cpu, loadInst .rcx (buildersRef a.preset + 8)), (s1, loadInst .rax (buildersRef a.preset)),
       (s2, storeInst (.reg .rax) 0 3), (s3, storeInst (.reg .rcx) 8 4),
       (s4, storeInst (.imm sz) 16 8), (s5, okInst), (s6, retInst)] := by
    have hpath : (path e a).map Prod.snd =
        [loadInst .rcx (buildersRef a.preset + 8), loadInst .rax (buildersRef a.preset),
          storeInst (.reg .rax) 0 3, storeInst (.reg .rcx) 8 4, storeInst (.imm sz) 16 8,
          okInst, retInst] := by
      simp only [path, program, active, ite_true, List.map_cons, List.map_nil]
      rfl
    rw [hpath]
    change observe e.cpu [loadInst .rcx (buildersRef a.preset + 8), loadInst .rax (buildersRef a.preset),
      storeInst (.reg .rax) 0 3, storeInst (.reg .rcx) 8 4, storeInst (.imm sz) 16 8,
      okInst, retInst] = _
    simp only [observe, step1, step2, step3, step4, step5, step6]
  have aState : s1.regs.get .rdi = addr a.state :=
    (putOther _ _ _ _ _ (by decide)).trans argState
  have out2 : s2.regs.get .rsi = addr a.out :=
    (putOther _ _ _ _ _ (by decide)).trans ((putOther _ _ _ _ _ (by decide)).trans argOut)
  have out3 : s3.regs.get .rsi = addr a.out :=
    (storeRegs s2 (addr a.out) offset 3 .rsi).trans out2
  have out4 : s4.regs.get .rsi = addr a.out :=
    (storeRegs s3 (addr (a.out + 8)) count 4 .rsi).trans out3
  have accesses : accessList (observe e.cpu ((path e a).map Prod.snd)) =
      reads a ++ writes a ++ [returnRead e] := by
    rw [trace]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, loadAccess, regStoreAccess,
      immStoreAccess, okAccess, retAccess, argState, aState, out2, out3, out4, preReturn.1,
      reads, writes, returnRead, active, ite_true, ← BitVec.ofNat_add, Nat.add_zero,
      List.cons_append, List.nil_append, Nat.add_assoc]
  have sp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp :=
    putOther _ _ _ _ _ (by decide)
  have sp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp :=
    (putOther _ _ _ _ _ (by decide)).trans sp1
  have sp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp :=
    (storeRegs s2 (addr a.out) offset 3 .rsp).trans sp2
  have sp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp :=
    (storeRegs s3 (addr (a.out + 8)) count 4 .rsp).trans sp3
  have sp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp :=
    (storeRegs s4 (addr (a.out + 16)) sz 8 .rsp).trans sp4
  have height : stackUse e (observe e.cpu ((path e a).map Prod.snd)) = 8 := by
    rw [trace]
    exact activeStack _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp1 sp2 sp3 sp4 sp5 preReturn.1
  have m0 := putMemSame e.cpu .rcx count 7
  have m1 := putMemSame s1 .rax offset 7
  have m2 := storeMem s2 (addr a.out) offset 3
  have m3 := storeMem s3 (addr (a.out + 8)) count 4
  have m4 := storeMem s4 (addr (a.out + 16)) sz 8
  have m5 := okMem s5
  have frameMem : final.mem =
      (((e.cpu.mem.writeSize .q (addr (a.out + 0)) offset).writeSize .q (addr (a.out + 8)) count).writeSize .q (addr (a.out + 16)) sz) := by
    rw [returnMem, m5, m4, m3, m2, m1, m0]
    have zeroAddr : addr (a.out + 0) = addr a.out := congrArg addr (Nat.add_zero _)
    rw [zeroAddr]
  have status : (final.regs.get .rax).toNat = 0 := by
    change ((returned s6 (returnAddress e)).regs.get .rax).toNat = 0
    rw [returned, Cpu.setRip_regs, setReg_q_ne _ .rsp .rax _ (by decide)]
    exact congrArg BitVec.toNat (okResult s5)
  obtain ⟨frame, output⟩ := activeOutput he ha active
  refine ⟨⟨s6, final, walk, rfl, preReturn, rfl, accesses, height, ?_, ?_⟩⟩
  · rw [status, frameMem]
    exact output
  · intro p hp
    rw [frameMem]
    exact frame p hp

theorem inactiveExecution (e : Env) (m : Memory) (a : Args) (_he : Entry m a)
    (ha : admitted e m a) (inactive : hasBuilders a.fork = false) : Nonempty (Complete e m a) := by
  let s := put e.cpu .rax (addr noStateAnswer) 5
  let final := returned s (returnAddress e)
  have hl : s.ms = none := ha.2.live
  have hpc0 : e.cpu.rip = e.base + addr 0 := by simpa using pcStart ha
  have hpc1 : s.rip = e.base + addr 5 := by
    simp [s, pcStart ha]
  have load := loadBytes ha
  have key := inactiveSize a.preset a.fork inactive
  have at0 := fetch ha.1 load hpc0 (i := absentInst)
    (by simp [instrAt, program, inactive]) (by rw [key]; decide)
  have at1 := fetch ha.1 (show bytesLoaded _ _ s.mem from load) hpc1 (i := retInst)
    (by simp [instrAt, program, inactive]) (by rw [key]; decide)
  have step1 : X86.step absentInst e.cpu = s := absentStep _ ha.2.live
  have stack : s.regs.get .rsp = e.cpu.regs.get .rsp := putOther _ _ _ _ _ (by decide)
  have step2 : X86.step retInst s = final :=
    retStep _ hl _ (by rw [stack]; rfl) ha.2.returnCanonical
  have walk : Lantern.Models.X86_64.Run e.fetch e.cpu (path e a) final := by
    simpa only [path, program, inactive, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil] using
      runOne ha.2.live hpc0 at0 step1
        (runOne hl hpc1 at1 step2 (Lantern.Models.X86_64.Run.nil final))
  have trace : observe e.cpu ((path e a).map Prod.snd) = [(e.cpu, absentInst), (s, retInst)] := by
    simp only [path, program, inactive, Bool.false_eq_true, ite_false, List.map_cons,
      List.map_nil, observe, step1]
  have preReturn : returnFacts e s := by
    refine ⟨stack, ha.2.direction, ?_, rfl⟩
    intro g hg
    apply putOther
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have frame : ∀ p, final.mem.read p = m p := ha.2.memory
  refine ⟨⟨s, final, walk, rfl, preReturn, rfl, ?_, ?_, ?_, fun p _ => frame p⟩⟩
  · rw [trace]
    simp [accessList, accessOf, dataAccesses, operandAccess, absentInst, retInst, inactive,
      reads, writes, returnRead, stack]
  · rw [trace]
    simp only [stackUse, List.map_cons, List.map_nil, stack, BitVec.add_comm _ (8 : Val),
      BitVec.add_sub_cancel, List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat]
    decide
  · refine ⟨fun i _ => frame _, ?_⟩
    simp only [inactive, Bool.false_eq_true, ite_false]
    refine ⟨?_, fun i _ => frame _⟩
    change ((returned (put e.cpu .rax (addr noStateAnswer) 5) (returnAddress e)).regs.get .rax).toNat = noStateAnswer
    rw [returned, Cpu.setRip_regs, setReg_q_ne _ .rsp .rax _ (by decide), putSame]
    decide

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Complete e m a) := by
  cases h : hasBuilders a.fork
  · exact inactiveExecution e m a he ha h
  · exact activeExecution e m a he ha h

end Lantern.Proofs.X86_64.lantern_node_builders
