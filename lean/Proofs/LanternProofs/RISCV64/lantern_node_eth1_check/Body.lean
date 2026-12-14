import LanternProofs.RISCV64.lantern_node_eth1_check.Frame

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def field (p : Preset) (requests : Bool) := if requests then requestsOffset p else indexOffset p
def fieldReg (requests : Bool) : Reg := if requests then 7 else 5
def wide (p : Preset) : Nat := if p == .mainnet then 4 else 2
def indexEnd (p : Preset) := 24 + wide p + 12
def readStart (p : Preset) (requests : Bool) := if requests then indexEnd p else 24
def fieldEnd (p : Preset) (requests : Bool) := readStart p requests + wide p + 10

structure AtWord (p : Preset) (f : Fork) (i : Nat) (w : BitVec 32) : Prop where
  inside : i+4 ≤ textBytes p f
  aligned : i % 2 = 0
  word : lWord p f i = w
  standard : isRVC (lHalf p f i) = false

structure AtHalf (p : Preset) (f : Fork) (i : Nat) (w : BitVec 16) : Prop where
  inside : i+2 ≤ textBytes p f
  aligned : i % 2 = 0
  half : lHalf p f i = w
  short : isRVC w = true

instance (p f i w) : Decidable (AtWord p f i w) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩

instance (p f i w) : Decidable (AtHalf p f i w) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩

structure Body {e : Env} {a : Args} {i : Nat} (s : Cursor e a i) : Prop where
  frame : Framed s 11
  stateArg : s.cpu.reg 10#5 = addr a.state

theorem Body.put {e : Env} {a : Args} {i j : Nat} {s : Cursor e a i} {t : Cursor e a j}
    (h : Body s) (b : Nat) (d : Reg) (v : Addr) (eq : t.cpu = cpuPut (cpuAdvance s.cpu b) d v)
    (dst : d = 5#5 ∨ d = 6#5 ∨ d = 7#5 ∨ d = 17#5) : Body t := by
  have ne (r : Reg) (h₅ : r ≠ 5#5) (h₆ : r ≠ 6#5) (h₇ : r ≠ 7#5) (h₁₇ : r ≠ 17#5) :
      r ≠ d := by rcases dst with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [eq, putOther _ _ _ _ _ (ne _ (by decide) (by decide) (by decide) (by decide)), h.frame.sp]
  · rw [eq]
    exact h.frame.kept.put b v (by rcases dst with rfl | rfl | rfl | rfl <;> simp)
  · rw [eq, cpuPut_mem, cpuAdvance_mem]; exact h.frame.memory
  · rw [eq, putOther _ _ _ _ _ (ne _ (by decide) (by decide) (by decide) (by decide)), h.frame.arg]
  · rw [eq, putOther _ _ _ _ _ (ne _ (by decide) (by decide) (by decide) (by decide)), h.stateArg]

theorem bodyReg {e : Env} {a : Args} {i : Nat} (s : Cursor e a i) (h : Body s)
    (ins : instruction) (b : Nat) (d : Reg) (v : Addr) (ac : List DataAccess)
    (step : Stepped s ins) (hn : isRetIns ins = false) (data : accesses s.cpu ins = ac)
    (eq : cpuStep s.cpu ins = cpuPut (cpuAdvance s.cpu b) d v)
    (dst : d = 5#5 ∨ d = 6#5 ∨ d = 7#5 ∨ d = 17#5) :
    ∃ t : Cursor e a (i+b), Segment s [row e i (low e) ac] t ∧ Body t ∧
      t.cpu.reg d = v ∧ (∀ r, r ≠ d → t.cpu.reg r = s.cpu.reg r) := by
  obtain ⟨t, walked, hv⟩ := putNext s ins b d v _ ac step hn h.frame.sp data eq
  have nz : d ≠ 0#5 := by rcases dst with rfl | rfl | rfl | rfl <;> decide
  exact ⟨t,walked,h.put b d v hv dst,hv.symm ▸ putSelf _ _ _ _ nz,
    fun r ne => hv.symm ▸ putOther _ _ _ _ _ ne⟩

theorem fieldAccess {e : Env} {a : Args} {m : Lantern.Reference.Memory} {i : Nat}
    {s : Cursor e a i} (he : Entry m a) (ha : admitted e m a) (h : Body s) (req : Bool)
    (active : req = true → compares a.fork = true) :
    let loc := addr (a.state + field a.preset req)
    RAMWindow loc 8 ∧ loc.toNat % 8 = 0 ∧ canReadSpan e.canRead loc 8 = true ∧
      read64Mem s.cpu.mem loc = addr (u64At m (a.state+field a.preset req)) := by
  intro loc
  have bound : field a.preset req+8 ≤ a.stateBytes := by
    apply Nat.le_trans _ he.fixedFits
    cases req
    · exact indexBound _ _
    · exact requestsBound _ _ (active rfl)
  have al : field a.preset req % 8 = 0 := by cases req; exact indexAligned _; exact requestsAligned _
  have hf := subFits he.stateFits bound
  have allowed (j : Nat) (hj : j < 8) : readable m a (loc+addr j) := addr_within_sub he.stateFits bound hj
  have can (j : Nat) (hj : j < 8) := ha.2.readPerm _ (allowed j hj)
  refine ⟨ramOfWord _ hf (fun j hj => ha.1.permittedRAM _ (can j hj)), addrAligned hf (by
    have := he.stateAligned; omega), canReadSpan_of_all _ _ can, ?_⟩
  rw [read64Mem_eq_ofNat_u64At _ _ hf]
  apply congrArg addr
  apply SaturatingSub.u64At_of_sameBytes
  intro j hj
  have qr : readable m a (addr (a.state + field a.preset req + j)) := by
    rw [show addr (a.state + field a.preset req + j) = loc + addr j from BitVec.ofNat_add _ _]
    exact allowed j hj
  exact (h.frame.memory.1 _ (fun hs => (ha.2.stackApart _ hs).2.1 qr)).trans (ha.2.memory _)

def fieldRows (e : Env) (a : Args) (req : Bool) : List Event :=
  let i := readStart a.preset req
  let j := i+wide a.preset
  [row e i (low e), row e j (low e), row e (j+4) (low e),
   row e (j+6) (low e) [⟨false,addr (a.state+field a.preset req),8⟩]]

def fieldLow (p : Preset) (rq : Bool) : BitVec 12 :=
  if rq then (if p == .mainnet then 0x288 else 0x888) else 0x120

def fieldHigh (p : Preset) (rq : Bool) : Addr :=
  if rq then (if p == .mainnet then 0x29c000 else 0x3000) else (if p == .mainnet then 0x80000 else 0x1000)

def firstWide (rq : Bool) : BitVec 32 := if rq then 0x29c8b7 else 0x808b7
def firstNarrow (rq : Bool) : BitVec 16 := if rq then 0x688d else 0x6885

def fieldAddWord (p : Preset) (rq : Bool) : BitVec 32 :=
  if rq then (if p == .mainnet then 0x28888893 else 0x88888893) else 0x12088893
def fieldLoadWord (rq : Bool) : BitVec 32 := if rq then 0x0008b383 else 0x0008b283

theorem fieldEncoding (p : Preset) (f : Fork) (rq : Bool) (h : rq = true → compares f = true) :
    (if p == .mainnet then AtWord p f (readStart p rq) (firstWide rq)
      else AtHalf p f (readStart p rq) (firstNarrow rq)) ∧
    AtWord p f (readStart p rq+wide p) (fieldAddWord p rq) ∧
    AtHalf p f (readStart p rq+wide p+4) 0x98aa ∧
    AtWord p f (readStart p rq+wide p+6) (fieldLoadWord rq) := by
  cases p <;> cases f <;> cases rq <;>
    first | decide | exact False.elim (Bool.noConfusion (h rfl))

theorem fieldAddDecode (p : Preset) (rq : Bool) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode (fieldAddWord p rq)).run m = .ok (addi 17 17 (fieldLow p rq)) m := by
  cases p <;> cases rq <;> first
    | exact decode_12088893 m board
    | exact decode_28888893 m board
    | exact decode_88888893 m board

theorem fieldLoadDecode (rq : Bool) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode (fieldLoadWord rq)).run m = .ok (ldu (fieldReg rq) 0) m := by
  cases rq
  · exact decode_8b283 m board
  · exact decode_8b383 m board

theorem highField {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (rq : Bool) (active : rq = true → compares a.fork = true)
    (s : Cursor e a (readStart a.preset rq)) (h : Body s) :
    ∃ t : Cursor e a (readStart a.preset rq+wide a.preset),
      Segment s [row e (readStart a.preset rq) (low e)] t ∧ Body t ∧
      t.cpu.reg 17#5 = fieldHigh a.preset rq ∧ (∀ r, r ≠ 17#5 → t.cpu.reg r = s.cpu.reg r) := by
  have enc := (fieldEncoding a.preset a.fork rq active).1
  by_cases hp : a.preset = .mainnet
  ·
    let v : BitVec 20 := if rq then 0x29c else 0x80
    have code : AtWord a.preset a.fork (readStart a.preset rq) (firstWide rq) := by simpa [hp] using enc
    have decode : (ext_decode (firstWide rq)).run s.sail = .ok (lui v) s.sail := by
      cases rq
      · exact decode_808b7 _ s.board
      · exact decode_29c8b7 _ s.board
    have step : Stepped s (lui v) := step_lui17 _ _ _ _ _ _ code.1 code.2 _ _ code.3 code.4
      s.board decode s.agrees s.code (readImage ha) s.pc
    have value : (v +++ 0#12).signExtend 64 = fieldHigh a.preset rq := by rw [hp]; dsimp only [v]; cases rq <;> decide
    have sem : cpuStep s.cpu (lui v) = cpuPut (cpuAdvance s.cpu 4) 17 (fieldHigh a.preset rq) := by
      change cpuPut _ _ ((v +++ 0#12).signExtend 64) = _
      rw [value]
    have hl : wide a.preset = 4 := by rw [hp]; rfl
    rw [hl]
    exact bodyReg s h (lui v) 4 17 _ [] step rfl rfl sem (Or.inr (Or.inr (Or.inr rfl)))
  · have hp : a.preset = .minimal := by
      cases h : a.preset <;> simp_all
    let v : BitVec 6 := if rq then 3 else 1
    have code : AtHalf a.preset a.fork (readStart a.preset rq) (firstNarrow rq) := by simpa [hp] using enc
    have decode : (ext_decode_compressed (firstNarrow rq)).run s.sail = .ok (clui v) s.sail := by
      cases rq
      · exact decode_6885 _ s.board
      · exact decode_688d _ s.board
    have step : Stepped s (clui v) := step_clui17 _ _ _ _ _ _ code.1 code.2 _ _ code.3 code.4
      s.board decode s.agrees s.code (readImage ha) s.pc
    have value : (v.signExtend 20 +++ 0#12).signExtend 64 = fieldHigh a.preset rq := by rw [hp]; dsimp only [v]; cases rq <;> decide
    have sem : cpuStep s.cpu (clui v) = cpuPut (cpuAdvance s.cpu 2) 17 (fieldHigh a.preset rq) := by
      change cpuPut _ _ ((v.signExtend 20 +++ 0#12).signExtend 64) = _
      rw [value]
    have hl : wide a.preset = 2 := by rw [hp]; rfl
    rw [hl]
    exact bodyReg s h (clui v) 2 17 _ [] step rfl rfl sem (Or.inr (Or.inr (Or.inr rfl)))

theorem readField {e : Env} {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a)
    (rq : Bool) (active : rq = true → compares a.fork = true)
    (s : Cursor e a (readStart a.preset rq)) (h : Body s) :
    ∃ t : Cursor e a (fieldEnd a.preset rq), Segment s (fieldRows e a rq) t ∧ Body t ∧
      t.cpu.reg (fieldReg rq) = addr (u64At m (a.state+field a.preset rq)) ∧
      (∀ r, r ≠ 17#5 → r ≠ fieldReg rq → t.cpu.reg r = s.cpu.reg r) := by
  let j := readStart a.preset rq + wide a.preset
  let imm := fieldLow a.preset rq
  let off := field a.preset rq
  let loc := addr (a.state+off)
  obtain ⟨t, st, ht, hi, keep₁⟩ := highField ha rq active s h
  obtain ⟨_, ea, eb, ec⟩ := fieldEncoding a.preset a.fork rq active
  have add : Stepped t (addi 17 17 imm) :=
    step_i_addi _ _ _ _ _ j ea.1 ea.2 _ ea.3 ea.4 imm 17 17 (fieldAddDecode _ _ _ t.board)
      t.board t.agrees t.code (readImage ha) t.pc
  have sum : t.cpu.reg 17#5 + imm.signExtend 64 = addr off := by
    rw [hi]
    dsimp only [imm, off]
    generalize a.preset = p
    cases p <;> cases rq <;> rfl
  have eq₁ : cpuStep t.cpu (addi 17 17 imm) = cpuPut (cpuAdvance t.cpu 4) 17 (addr off) := by
    change cpuPut _ _ (t.cpu.reg 17#5 + imm.signExtend 64) = _
    rw [sum]
  obtain ⟨u, tu, hu, offset, keep₂⟩ := bodyReg t ht (addi 17 17 imm) 4 17 _ [] add rfl rfl eq₁
    (Or.inr (Or.inr (Or.inr rfl)))
  have addu : Stepped u cadd := step_c_add _ _ _ _ _ (j+4) eb.1 eb.2 _ eb.3 eb.4 17 10
    (decode_98aa _ u.board) u.board u.agrees u.code (readImage ha) u.pc
  have eq₂ : cpuStep u.cpu cadd = cpuPut (cpuAdvance u.cpu 2) 17 loc := by
    change cpuPut _ _ (u.cpu.reg 17#5 + u.cpu.reg 10#5) = _
    have offReg : u.cpu.reg 17#5 = addr off := offset
    rw [offReg, hu.stateArg, BitVec.add_comm]
    exact congrArg (cpuPut (cpuAdvance u.cpu 2) 17) (BitVec.ofNat_add _ _).symm
  obtain ⟨v, uv, hv, address, keep₃⟩ := bodyReg u hu cadd 2 17 _ [] addu rfl rfl eq₂
    (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨ram, align, readable, value⟩ := fieldAccess he ha hv rq active
  have loc' : v.cpu.reg 17#5 + (0#12).signExtend 64 = loc := by
    change v.cpu.reg 17#5 + 0#64 = loc
    rw [BitVec.add_zero]; exact address
  have ld : Stepped v (ldu (fieldReg rq) 0) := step_i_ld_off _ _ _ _ _ (j+6) ec.1 ec.2 _
    ec.3 ec.4 0 17 (fieldReg rq) (fieldLoadDecode rq _ v.board)
    v.board v.agrees v.code (readImage ha) v.pc
    (loc'.symm ▸ ram) (loc'.symm ▸ align) (loc'.symm ▸ readable)
  have eq₃ : cpuStep v.cpu (ldu (fieldReg rq) 0) =
      cpuPut (cpuAdvance v.cpu 4) (fieldReg rq) (addr (u64At m (a.state+off))) := by
    change cpuPut _ _ (read64Mem v.cpu.mem (v.cpu.reg 17#5 + (0#12).signExtend 64)) = _
    rw [loc',value]
  have trace₃ : accesses v.cpu (ldu (fieldReg rq) 0) = [⟨false,loc,8⟩] := by
    change [DataAccess.mk false (v.cpu.reg 17#5 + (0#12).signExtend 64) 8] = _
    rw [loc']
  obtain ⟨w, vw, hw, word, keep₄⟩ := bodyReg v hv (ldu (fieldReg rq) 0) 4 _ _ _
    ld rfl trace₃ eq₃ (by cases rq <;> decide)
  exact ⟨w,(st.append tu).append (uv.append vw), hw, word,
    fun r h17 hd => (keep₄ r hd).trans ((keep₃ r h17).trans ((keep₂ r h17).trans (keep₁ r h17)))⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
