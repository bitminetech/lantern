import LanternProofs.RISCV64.lantern_node_builders.Transitions

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def prefixBytes : Preset → Nat
  | .mainnet => 8
  | .minimal => 6

def readOffset (a : Args) : DataAccess := ⟨false, addr (a.state + buildersRef a.preset + 0), 8⟩
def readCount (a : Args) : DataAccess := ⟨false, addr (a.state + buildersRef a.preset + 8), 8⟩
def writeAt (a : Args) (j : Nat) : DataAccess := ⟨true, addr (a.out + j), 8⟩

def prefixRows (e : Env) : Preset → List Event
  | .mainnet => [row e 0, row e 4]
  | .minimal => [row e 0, row e 2]

def bodyRows (e : Env) (a : Args) : List Event :=
  let k := prefixBytes a.preset
  [row e k, row e (k + 2) [readOffset a], row e (k + 6) [readCount a],
   row e (k + 10) [writeAt a 0], row e (k + 14) [writeAt a 8], row e (k + 18),
   row e (k + 22) [writeAt a 16], row e (k + 26), row e (k + 28)]

def events (e : Env) (a : Args) : List Event :=
  if hasBuilders a.fork then prefixRows e a.preset ++ bodyRows e a else [row e 0, row e 4]

structure Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a)
  abi : machine.returned e final
  output : result m a (final.cpu.reg 10#5).toNat final.cpu.mem
  unchanged : ∀ x, ¬writable m a x → final.cpu.mem x = m x

theorem read64Nat (mem before : Lantern.Reference.Memory)
    (h : ∀ x, mem x = before x) (n : Nat) (hf : Fits n 8) : (read64Mem mem (addr n)).toNat = u64At before n := by
  have e : mem = before := funext h
  rw [e, read64Mem_eq_u64At _ _ hf]

theorem regMemEq (s : CPU) (n : Nat) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s n) r v).mem = s.mem := by rw [cpuPut_mem, cpuAdvance_mem]

private theorem prefixMainnet {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (active : hasBuilders a.fork = true) (hp : a.preset = .mainnet)
    (s : Cursor e a 0) :
    ∃ t : Cursor e a 8, Segment s [row e 0, row e 4] t ∧ t.cpu.mem = s.cpu.mem ∧
      t.cpu.reg 17#5 = addr (buildersRef a.preset) ∧ t.cpu.reg 10#5 = s.cpu.reg 10#5 := by
  have hf := hasGloas active
  have w0 : Stepped s lui :=
    step_lui17 a.preset a.fork s.sail s.cpu e.base 0
      (by rw [hf, hp]; decide) (by decide) (by rw [hf, hp]; decide) (by rw [hf, hp]; decide)
      s.board s.agrees s.code (readImage ha) s.pc
  obtain ⟨t, st, ht⟩ := regNext s lui 4 17 0x29c000 w0 rfl (Or.inr (Or.inr (Or.inr rfl))) rfl [] rfl
  have w1 : Stepped t (addi 17 17 0x4f8) :=
    step_i_addi a.preset a.fork t.sail t.cpu e.base 4
      (by rw [hf, hp]; decide) (by decide) _ (by rw [hf, hp]; decide) (by rw [hf, hp]; decide)
      0x4f8 17 17 (decode_addiMainnet t.sail t.board) t.board t.agrees t.code (readImage ha) t.pc
  obtain ⟨u, tu, hu⟩ := regNext t (addi 17 17 0x4f8) 4 17 _ w1 rfl
    (Or.inr (Or.inr (Or.inr rfl))) rfl [] rfl
  have rt : t.cpu.reg 17#5 = 0x29c000#64 := ht.symm ▸ putSelf _ _ _ _ (by decide)
  have ru : u.cpu.reg 17#5 = t.cpu.reg 17#5 + (0x4f8#12).signExtend 64 := hu.symm ▸ putSelf _ _ _ _ (by decide)
  refine ⟨u, st.append tu, ?_, ?_, ?_⟩
  · rw [hu, regMemEq, ht, regMemEq]
  · rw [ru, rt, hp]; decide
  · rw [hu, putOther _ _ _ _ _ (by decide), ht, putOther _ _ _ _ _ (by decide)]

private theorem prefixMinimal {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (active : hasBuilders a.fork = true) (hp : a.preset = .minimal)
    (s : Cursor e a 0) :
    ∃ t : Cursor e a 6, Segment s [row e 0, row e 2] t ∧ t.cpu.mem = s.cpu.mem ∧
      t.cpu.reg 17#5 = addr (buildersRef a.preset) ∧ t.cpu.reg 10#5 = s.cpu.reg 10#5 := by
  have hf := hasGloas active
  have w0 : Stepped s clui :=
    step_clui17 a.fork s.sail s.cpu e.base 0
      (by rw [hf]; decide) (by decide) (by rw [hf]; decide)
      s.board s.agrees (by simpa only [hp] using s.code) (by simpa only [hp] using readImage ha) s.pc
  obtain ⟨t, st, ht⟩ := regNext s clui 2 17 0x3000 w0 rfl (Or.inr (Or.inr (Or.inr rfl))) rfl [] rfl
  have w1 : Stepped t (addi 17 17 0x978) :=
    step_i_addi a.preset a.fork t.sail t.cpu e.base 2
      (by rw [hf, hp]; decide) (by decide) _ (by rw [hf, hp]; decide) (by rw [hf, hp]; decide)
      0x978 17 17 (decode_addiMinimal t.sail t.board) t.board t.agrees t.code (readImage ha) t.pc
  obtain ⟨u, tu, hu⟩ := regNext t (addi 17 17 0x978) 4 17 _ w1 rfl
    (Or.inr (Or.inr (Or.inr rfl))) rfl [] rfl
  have rt : t.cpu.reg 17#5 = 0x3000#64 := ht.symm ▸ putSelf _ _ _ _ (by decide)
  have ru : u.cpu.reg 17#5 = t.cpu.reg 17#5 + (0x978#12).signExtend 64 := hu.symm ▸ putSelf _ _ _ _ (by decide)
  refine ⟨u, st.append tu, ?_, ?_, ?_⟩
  · rw [hu, regMemEq, ht, regMemEq]
  · rw [ru, rt, hp]; decide
  · rw [hu, putOther _ _ _ _ _ (by decide), ht, putOther _ _ _ _ _ (by decide)]

private theorem startPrefix {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (active : hasBuilders a.fork = true) (s : Cursor e a 0) :
    ∃ t : Cursor e a (prefixBytes a.preset), Segment s (prefixRows e a.preset) t ∧
      t.cpu.mem = s.cpu.mem ∧ t.cpu.reg 17#5 = addr (buildersRef a.preset) ∧
      t.cpu.reg 10#5 = s.cpu.reg 10#5 := by
  cases hp : a.preset
  · simpa only [prefixBytes, prefixRows, hp] using prefixMainnet ha active hp s
  · simpa only [prefixBytes, prefixRows, hp] using prefixMinimal ha active hp s

def afterStores (e : Env) (a : Args) : Lantern.Reference.Memory :=
  let off := read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 0))
  let cnt := read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 8))
  store64Mem (store64Mem (store64Mem e.cpu.mem (addr (a.out + 0)) off) (addr (a.out + 8)) cnt)
    (addr (a.out + 16)) (addr stride)

private theorem slotFrame {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (mem : Lantern.Reference.Memory) {i j : Nat} (hi : i ≤ 16) (hj : j ≤ 16)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : Addr) :
    u64At (store64Mem mem (addr (a.out + j)) v) (a.out + i) = u64At mem (a.out + i) := by
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro k hk
  apply store64Mem_outside _ _ _ (outputFits he hj)
  have fit := outputFits he hi
  unfold Fits at fit
  unfold Within
  change ¬ (a.out + j ≤ (a.out + i + k) % 2^64 ∧ (a.out + i + k) % 2^64 < a.out + j + 8)
  rw [Nat.mod_eq_of_lt (by omega : a.out + i + k < 2^64)]
  omega

private theorem frameOutput {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (h : hasBuilders a.fork = true) :
    (∀ x, ¬writable m a x → afterStores e a x = m x) ∧ result m a 0 (afterStores e a) := by
  have frame (q) (hq : ¬writable m a q) : afterStores e a q = m q := by
    unfold afterStores
    rw [store64Mem_outside _ _ _ (outputFits he (j := 16) (by decide)),
      store64Mem_outside _ _ _ (outputFits he (j := 8) (by decide)),
      store64Mem_outside _ _ _ (outputFits he (j := 0) (by decide)), ha.2.memory]
    all_goals
      intro hh
      apply hq
      unfold writable Within at *
      unfold outBytes
      omega
  refine ⟨frame, ?_, ?_⟩
  · intro j hj
    apply frame
    have hsep := he.apart
    have hf := he.stateFits
    unfold Fits at hf
    unfold writable Within Apart at *
    change ¬ (a.out ≤ (a.state + j) % 2^64 ∧ (a.state + j) % 2^64 < a.out + outBytes)
    rw [Nat.mod_eq_of_lt (by omega : a.state + j < 2^64)]
    omega
  · simp only [h, ite_true]
    refine ⟨rfl, ⟨u64At_lt _ _, ?_⟩, ⟨u64At_lt _ _, ?_⟩, ⟨by decide, ?_⟩⟩
    · change u64At (afterStores e a) (a.out + 0) = partOffset m a
      unfold afterStores
      rw [slotFrame he _ (i := 0) (j := 16) (by decide) (by decide) (by decide),
        slotFrame he _ (i := 0) (j := 8) (by decide) (by decide) (by decide),
        u64At_store64Mem _ _ _ (outputFits he (j := 0) (by decide))]
      exact read64Nat _ _ ha.2.memory _ (by
        rw [Nat.add_assoc]; exact subFits he.stateFits (by have := activeFits he h; omega))
    · change u64At (afterStores e a) (a.out + 8) = partCount m a
      unfold afterStores
      rw [slotFrame he _ (i := 8) (j := 16) (by decide) (by decide) (by decide),
        u64At_store64Mem _ _ _ (outputFits he (j := 8) (by decide))]
      exact read64Nat _ _ ha.2.memory _ (by
        rw [Nat.add_assoc]; exact subFits he.stateFits (by have := activeFits he h; omega))
    · unfold afterStores
      exact u64At_store64Mem _ _ _ (outputFits he (j := 16) (by decide))

private theorem activeExecution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) (active : hasBuilders a.fork = true) :
    Nonempty (Complete e m a) := by
  obtain ⟨s, hsail, hcpu⟩ := initialCursor ha
  obtain ⟨s0, prefixRun, mem0, off0, state0⟩ := startPrefix ha active s
  have hf := hasGloas active
  let k := prefixBytes a.preset
  have stateReg : s0.cpu.reg 10#5 = addr a.state := by
    rw [state0, hcpu]
    exact ha.2.argRegs 0 (by change 0 < 2; decide)
  have w0 : Stepped s0 cadd :=
    step_c_add a.preset a.fork s0.sail s0.cpu e.base k
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
      (by (try dsimp only [k]); cases hp : a.preset <;> decide)
      _ (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (by decide)
      17 10 (decode_cadd s0.sail s0.board) s0.board s0.agrees s0.code (readImage ha) s0.pc
  obtain ⟨s1, w01, hs1⟩ := regNext s0 cadd 2 17#5 (s0.cpu.reg 17#5 + s0.cpu.reg 10#5) w0 rfl
    (Or.inr (Or.inr (Or.inr rfl))) rfl [] rfl
  have ref1 : s1.cpu.reg 17#5 = addr (a.state + buildersRef a.preset) := by
    rw [hs1, putSelf _ _ _ _ (by decide), stateReg, off0, BitVec.add_comm, ← BitVec.ofNat_add]
  obtain ⟨s2, w12, hs2⟩ := loadNext s1 he ha active ref1 5#5 (Or.inl rfl) _ 0 (by decide) (by decide) 0 rfl
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (decode_offset s1.sail s1.board)
  have ref2 : s2.cpu.reg 17#5 = addr (a.state + buildersRef a.preset) := by
    rw [hs2, putOther _ _ _ _ _ (by decide), ref1]
  obtain ⟨s3, w23, hs3⟩ := loadNext s2 he ha active ref2 6#5 (Or.inr rfl) _ 8 (by decide) (by decide) 8 rfl
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (decode_count s2.sail s2.board)
  obtain ⟨s4, w34, hs4⟩ := storeNext s3 he ha 5#5 _ 0 (by decide) (by decide) 0 rfl
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (decode_storeOffset s3.sail s3.board)
  obtain ⟨s5, w45, hs5⟩ := storeNext s4 he ha 6#5 _ 8 (by decide) (by decide) 8 rfl
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (decode_storeCount s4.sail s4.board)
  have w5 : Stepped s5 (addi 5 0 96) :=
    step_i_addi a.preset a.fork s5.sail s5.cpu e.base _
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
      (by (try dsimp only [k]); cases hp : a.preset <;> decide) _
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
      96 0 5 (decode_stride s5.sail s5.board) s5.board s5.agrees s5.code (readImage ha) s5.pc
  obtain ⟨s6, w56, hs6⟩ := regNext s5 (addi 5 0 96) 4 5#5 (addr stride) w5 rfl (Or.inl rfl) rfl [] rfl
  obtain ⟨s7, w67, hs7⟩ := storeNext s6 he ha 5#5 _ 16 (by decide) (by decide) 16 rfl
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (decode_storeStride s6.sail s6.board)
  have w7 : Stepped s7 cli :=
    step_c_li a.preset a.fork s7.sail s7.cpu e.base _
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
      (by (try dsimp only [k]); cases hp : a.preset <;> decide) _
      (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide) (by decide)
      0 10 (decode_cli s7.sail s7.board) s7.board s7.agrees s7.code (readImage ha) s7.pc
  obtain ⟨s8, w78, hs8⟩ := regNext s7 cli 2 10#5 0 w7 rfl (Or.inr (Or.inr (Or.inl rfl))) rfl [] rfl
  obtain ⟨f, w8f, hret, hsys, fm, fv⟩ := retNext s8 ha
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); cases hp : a.preset <;> decide)
    (by (try dsimp only [k]); rw [hf]; cases hp : a.preset <;> decide)
  have pre := prefixRun.append (w01.append (w12.append (w23.append (w34.append (w45.append (w56.append (w67.append w78)))))))
  have wr : SailWalk e.canRead e.sail e.cpu f.sail f.cpu (events e a) := by
    change SailWalk e.canRead e.sail e.cpu f.sail f.cpu _
    simp only [events, active, ite_true]
    rw [← hsail, ← hcpu]
    simpa only [bodyRows, readOffset, readCount, writeAt, List.append_assoc, List.cons_append, List.nil_append] using
      pre.walk _ _ _ w8f
  have hm1 : s1.cpu.mem = e.cpu.mem := by rw [hs1, regMemEq, mem0, hcpu]
  have hm2 : s2.cpu.mem = e.cpu.mem := by rw [hs2, regMemEq, hm1]
  have hm3 : s3.cpu.mem = e.cpu.mem := by rw [hs3, regMemEq, hm2]
  have off2 : s2.cpu.reg 5#5 = read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 0)) := by
    rw [hs2, putSelf _ _ _ _ (by decide), hm1]
  have off3 : s3.cpu.reg 5#5 = read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 0)) := by rw [hs3, putOther _ _ _ _ _ (by decide), off2]
  have count3 : s3.cpu.reg 6#5 = read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 8)) := by
    rw [hs3, putSelf _ _ _ _ (by decide), hm2]
  have count4 : s4.cpu.reg 6#5 = read64Mem e.cpu.mem (addr (a.state + buildersRef a.preset + 8)) := by rw [hs4]; exact count3
  have st6 : s6.cpu.reg 5#5 = addr stride := by rw [hs6, putSelf _ _ _ _ (by decide)]
  have mf : f.cpu.mem = afterStores e a := by
    rw [fm, hs8, regMemEq, hs7]
    change store64Mem s6.cpu.mem (addr (a.out + 16)) (s6.cpu.reg 5#5) = _
    rw [st6, hs6, regMemEq, hs5]
    change store64Mem (store64Mem s4.cpu.mem (addr (a.out + 8)) (s4.cpu.reg 6#5)) _ _ = _
    rw [count4, hs4]
    change store64Mem (store64Mem (store64Mem s3.cpu.mem (addr (a.out + 0)) (s3.cpu.reg 5#5)) _ _) _ _ = _
    rw [off3, hm3]
    rfl
  have status : f.cpu.reg 10#5 = 0 := by rw [fv, hs8, putSelf _ _ _ _ (by decide)]
  have sys : SystemRegistersAgree e.sail f.sail := hsail ▸ pre.sys.trans hsys
  obtain ⟨frame, output⟩ := frameOutput he ha active
  refine ⟨⟨f, wr, ⟨hret, sys⟩, ?_, ?_⟩⟩
  · rw [status, mf]
    exact output
  · intro p hp
    rw [mf]
    exact frame p hp

private theorem inactiveExecution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (inactive : hasBuilders a.fork = false) : Nonempty (Complete e m a) := by
  obtain ⟨s, hsail, hcpu⟩ := initialCursor ha
  have w0 : Stepped s (addi 10 0 66) :=
    step_i_addi a.preset a.fork s.sail s.cpu e.base 0
      (by simp [textBytes, image, inactive]; decide) (by decide) _
      (by simp [lWord, linkedByte, image, inactive]; decide)
      (by simp [lHalf, linkedByte, image, inactive]; decide)
      66 0 10 (decode_absent s.sail s.board) s.board s.agrees s.code (readImage ha) s.pc
  obtain ⟨t, wt, ht⟩ := regNext s (addi 10 0 66) 4 10#5 66 w0 rfl
    (Or.inr (Or.inr (Or.inl rfl))) rfl [] rfl
  obtain ⟨f, wf, found, hs, fm, fv⟩ := retNext t ha
    (by simp [textBytes, image, inactive]; decide) (by decide)
    (by simp [lHalf, linkedByte, image, inactive]; decide)
  have wr : SailWalk e.canRead e.sail e.cpu f.sail f.cpu (events e a) := by
    simp only [events, inactive, Bool.false_eq_true, ite_false]
    rw [← hsail, ← hcpu]
    exact wt.walk _ _ _ wf
  have mem : f.cpu.mem = e.cpu.mem := by rw [fm, ht, regMemEq, hcpu]
  have status : f.cpu.reg 10#5 = 66 := by rw [fv, ht, putSelf _ _ _ _ (by decide)]
  refine ⟨⟨f, wr, ⟨found, hsail ▸ wt.sys.trans hs⟩, ?_, fun p _ => mem ▸ ha.2.memory p⟩⟩
  refine ⟨fun _ _ => mem ▸ ha.2.memory _, ?_⟩
  simp only [inactive, Bool.false_eq_true, ite_false, status]
  exact ⟨rfl, fun _ _ => mem ▸ ha.2.memory _⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Complete e m a) := by
  cases h : hasBuilders a.fork
  · exact inactiveExecution e m a ha h
  · exact activeExecution e m a he ha h

end Lantern.Proofs.RISCV64.lantern_node_builders
