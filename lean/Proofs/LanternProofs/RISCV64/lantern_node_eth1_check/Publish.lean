import LanternProofs.RISCV64.lantern_node_eth1_check.Select

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false

abbrev publishAt (a : Args) := flagEnd a.preset a.fork
def publishEnd (a : Args) := publishAt a + 10
def writeAccess (a : Args) (i : Nat) : DataAccess := ⟨true,addr (a.out + i),8⟩
def publishRows (e : Env) (a : Args) : List Event :=
  [row e (publishAt a) (low e) [writeAccess a 0], row e (publishAt a+4) (low e) [writeAccess a 8],
    row e (publishAt a+8) (low e)]

theorem publishEncoding (p : Preset) (f : Fork) :
    AtWord p f (flagEnd p f) 0x65b023 ∧
    AtWord p f (flagEnd p f+4) 0x55b423 ∧
    AtHalf p f (flagEnd p f+8) 0x4501 := by cases p <;> cases f <;> decide

theorem withinOut {e : Env} {a : Args} {m : Lantern.Reference.Memory} (_ha : admitted e m a)
    {n : Nat} (hn : n ≤ 8) {q : Addr} (h : Within (a.out+n) 8 q) : writable m a q := by
  change a.out ≤ q.toNat ∧ q.toNat < a.out + 16
  unfold Within at h
  omega

theorem awayFromState {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a) {q : Addr}
    (hr : readable m a q) (hw : writable m a q) : False := by
  have h := he.apart
  unfold Apart readable writable Within outBytes at *
  omega

theorem storeOutput {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (s : Cursor e a i)
    (sp : s.cpu.reg 2#5 = low e) (keep : Kept e s.cpu)
    (n : Nat) (hn : n ≤ 8) (hAlign : n % 8 = 0) (src : Reg) (w : BitVec 32)
    (encoding : AtWord a.preset a.fork i w)
    (decode : (ext_decode w).run s.sail = .ok (st src (BitVec.ofNat 12 n)) s.sail) :
    ∃ t : Cursor e a (i+4), Segment s [row e i (low e) [writeAccess a n]] t ∧
      (∀ r, t.cpu.reg r = s.cpu.reg r) ∧
      t.cpu.mem = store64Mem s.cpu.mem (addr (a.out+n)) (s.cpu.reg src) := by
  let loc := addr (a.out+n)
  let imm := BitVec.ofNat 12 n
  have immExact : imm.signExtend 64 = addr n := by
    have small : n = 0 ∨ n = 8 := by omega
    rcases small with rfl | rfl <;> rfl
  have out : s.cpu.reg 11#5 = addr a.out := (keep _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans (ha.2.argRegs 1 (by change 1 < 2; decide))
  have loc' : s.cpu.reg 11#5 + imm.signExtend 64 = loc := by rw [out, immExact, ← BitVec.ofNat_add]
  have fit := outputFits he hn
  have ram : RAMWindow loc 8 := ramOfWord _ fit (fun k hk =>
    ha.1.permittedRAM _ (ha.2.writePerm _ (outputWordAllowed he hn hk)).1)
  have al : loc.toNat % 8 = 0 := addrAligned fit (by have := he.outAligned; omega)
  have done : Stepped s (st src imm) := step_store _ _ _ _ _ _ encoding.1 encoding.2 _
    encoding.3 encoding.4 src imm decode s.board s.agrees s.code (readImage ha) s.pc
    (loc'.symm ▸ ram) (loc'.symm ▸ al)
  have h : cpuStep s.cpu (st src imm) =
      {cpuAdvance s.cpu 4 with mem := store64Mem s.cpu.mem loc (s.cpu.reg src)} := by
    change {cpuAdvance s.cpu 4 with mem := (store64Mem s.cpu.mem
      (s.cpu.reg 11#5 + imm.signExtend 64) (s.cpu.reg src))} = _
    rw [loc']
  have pc : (cpuStep s.cpu (st src imm)).pc = e.base + addr (i+4) := by rw [h]; exact addrAdvance s.pc 4
  have cd : CodePlaced a.preset a.fork e.base (cpuStep s.cpu (st src imm)).mem := by
    rw [h]
    exact codeWrite ha s.code _ fit (fun q x => ha.2.dataApart q (withinOut ha hn x)) _
  have ac : accesses s.cpu (st src imm) = [writeAccess a n] := by
    change [DataAccess.mk true (s.cpu.reg 11#5 + imm.signExtend 64) 8] = _
    rw [loc']; rfl
  obtain ⟨t,walked,eq⟩ := stepNext s (st src imm) rfl done pc cd _ sp _ ac
  exact ⟨t,walked,fun r => by rw [eq,h]; rfl,by rw [eq,h]⟩

def outputMemory (mem : Lantern.Reference.Memory) (m : Lantern.Reference.Memory) (a : Args) :=
  store64Mem (store64Mem mem (addr (a.out+0)) (addr (bridge m a))) (addr (a.out+8)) (addr (index m a))

structure PublishedMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) (mem : Lantern.Reference.Memory) : Prop where
  saved : ∀ k < 11, read64Mem mem (slot e (8*k)) = e.cpu.reg (saveReg k)
  outside : ∀ q, ¬stack e q → ¬writable m a q → mem q = m q
  result : result m a 0 mem

theorem outputMemorySpec {e : Env} {a : Args} {m mem : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (frame : FrameMem e 11 mem) :
    PublishedMem e m a (outputMemory mem m a) := by
  have h₀ := outputFits he (j := 0) (by decide)
  have h₈ := outputFits he (j := 8) (by decide)
  have outside (q : Addr) (s : ¬stack e q) (o : ¬writable m a q) :
      outputMemory mem m a q = m q := by
    unfold outputMemory
    rw [store64Mem_outside _ _ _ h₈ _ (fun h => o (withinOut ha (n := 8) (by decide) h)),
      store64Mem_outside _ _ _ h₀ _ (fun h => o (withinOut ha (n := 0) (by decide) h)),
      frame.1 _ s, ha.2.memory]
  have sep (k n : Nat) (hk : k < 11) (hn : n ≤ 8) :
      a.out+n+8 ≤ bottom e+8*k ∨ bottom e+8*k+8 ≤ a.out+n := by
    by_cases lo : a.out+n+8 ≤ bottom e+8*k
    · exact Or.inl lo
    by_cases hi : bottom e+8*k+8 ≤ a.out+n
    · exact Or.inr hi
    exfalso
    let v := max (a.out+n) (bottom e+8*k)
    have fit := slotFits (e := e) (n := 8*k) (by omega)
    have hf := outputFits he hn
    unfold Fits at fit hf
    have lt : v < 2^64 := by dsimp [v]; omega
    have x : Within (bottom e+8*k) 8 (addr v) := by
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; dsimp [v]; omega
    have y : Within (a.out+n) 8 (addr v) := by
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; dsimp [v]; omega
    exact (ha.2.stackApart _ (withinSlot ha (by omega : 8*k+8 ≤ 96) x)).2.2 (withinOut ha hn y)
  refine ⟨?_,outside,?_⟩
  · intro k hk
    have h := slotFits (e := e) (n := 8*k) (by omega)
    unfold outputMemory
    rw [readStoredOther _ _ _ _ h₈ h (sep k 8 hk (by decide)),
      readStoredOther _ _ _ _ h₀ h (sep k 0 hk (by decide)), frame.2 _ hk]
  · have flag : bridge m a < 2^64 := by
      have := bridgeFlag_bound a.fork (index m a) (requestsStart m a)
      unfold bridge; omega
    have idx : index m a < 2^64 := SaturatingSub.u64At_lt _ _
    refine ⟨?_,rfl,⟨flag,?_⟩,⟨idx,?_⟩⟩
    · intro j hj
      have q : readable m a (addr (a.state+j)) := by
        have fit := he.stateFits
        unfold readable Within Fits at *
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact outside _ (fun hs => (ha.2.stackApart _ hs).2.1 q) (awayFromState he q)
    · unfold outputMemory
      rw [← read64Mem_eq_u64At _ _ (by simpa using h₀),
        readStoredOther _ _ _ _ h₈ (by simpa using h₀) (Or.inr (by omega)), Nat.add_zero,
        readStored _ _ (by simpa using h₀), BitVec.toNat_ofNat, Nat.mod_eq_of_lt flag]
    · unfold outputMemory
      rw [u64At_store64Mem _ _ _ h₈, BitVec.toNat_ofNat, Nat.mod_eq_of_lt idx]

structure Leaving {e : Env} {a : Args} {i : Nat} (m : Lantern.Reference.Memory) (s : Cursor e a i) : Prop where
  sp : s.cpu.reg 2#5 = low e
  kept : Kept e s.cpu
  status : s.cpu.reg 10#5 = 0
  memory : PublishedMem e m a s.cpu.mem

theorem publishWords {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s : Cursor e a (publishAt a)) (h : Body s)
    (index : s.cpu.reg 5#5 = addr (NodeEth1Check.index m a)) (flag : s.cpu.reg 6#5 = addr (bridge m a)) :
    ∃ t : Cursor e a (publishEnd a), Segment s (publishRows e a) t ∧ Leaving m t := by
  obtain ⟨ec,ed,ee⟩ := publishEncoding a.preset a.fork
  obtain ⟨t,st,rt,mt⟩ := storeOutput he ha s h.frame.sp h.frame.kept 0 (by decide) (by decide) 6 _
    ec (decode_65b023 _ s.board)
  have tsp := (rt 2#5).trans h.frame.sp
  have tk : Kept e t.cpu := fun r h₂ h₅ h₆ h₇ h₁₀ h₁₇ =>
    (rt r).trans (h.frame.kept r h₂ h₅ h₆ h₇ h₁₀ h₁₇)
  obtain ⟨u,tu,ru,mu⟩ := storeOutput he ha t tsp tk 8 (by decide) (by decide) 5 _ ed (decode_55b423 _ t.board)
  have usp := (ru 2#5).trans tsp
  have uk : Kept e u.cpu := fun r h₂ h₅ h₆ h₇ h₁₀ h₁₇ =>
    (ru r).trans (tk r h₂ h₅ h₆ h₇ h₁₀ h₁₇)
  have done : Stepped u (cli 10 0) := step_c_li _ _ _ _ _ _ ee.1 ee.2 _ ee.3 ee.4 0 10
    (decode_4501 _ u.board) u.board u.agrees u.code (readImage ha) u.pc
  obtain ⟨v,uv,hv⟩ := putNext u (cli 10 0) 2 10 0 _ [] done rfl usp rfl rfl
  refine ⟨v, (st.append tu).append uv, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hv]
    exact (putOther u.cpu 2 10 2#5 0 (by decide)).trans usp
  · rw [hv]; exact uk.put 2 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rw [hv]; exact putSelf _ _ _ _ (by decide)
  · have di : t.cpu.reg 5 = addr (NodeEth1Check.index m a) := (rt 5).trans index
    have fl : s.cpu.reg 6 = addr (bridge m a) := flag
    rw [hv,cpuPut_mem,cpuAdvance_mem,mu,mt,di,fl]
    exact outputMemorySpec he ha h.frame.memory

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
