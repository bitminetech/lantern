import LanternProofs.RISCV64.lantern_node_eth1_check.Memory

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000

def saveReg (n : Nat) : Reg := if n = 0 then 1 else if n = 1 then 9 else BitVec.ofNat 5 (16+n)

def saveHalf (n : Nat) : BitVec 16 :=
  #[0xe006,0xe426,0xe84a,0xec4e,0xf052,0xf456,0xf85a,0xfc5e,0xe0e2,0xe4e6,0xe8ea][n]!

def startHalf (n : Nat) : BitVec 6 := BitVec.ofNat 6 n

theorem slotScale (n : Fin 11) : (startHalf n.val).zeroExtend 64 <<< 3 = addr (8*n.val) := by
  decide +revert

theorem saveDecoded (n : Fin 11) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed (saveHalf n.val)).run m = .ok (spStore (startHalf n.val) (saveReg n.val)) m := by
  obtain ⟨n, hn⟩ := n
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
  | exact decode_e006 m board
  | exact decode_e426 m board
  | exact decode_e84a m board
  | exact decode_ec4e m board
  | exact decode_f052 m board
  | exact decode_f456 m board
  | exact decode_f85a m board
  | exact decode_fc5e m board
  | exact decode_e0e2 m board
  | exact decode_e4e6 m board
  | exact decode_e8ea m board

theorem saveEncoding (p : Preset) (f : Fork) (n : Fin 11) :
    2+2*n.val+2 ≤ textBytes p f ∧ lHalf p f (2+2*n.val) = saveHalf n.val ∧
      isRVC (saveHalf n.val) = true := by cases p <;> cases f <;> decide +revert

def FrameMem (e : Env) (n : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  (∀ q, ¬stack e q → mem q = e.cpu.mem q) ∧
  (∀ k < n, read64Mem mem (slot e (8*k)) = e.cpu.reg (saveReg k))

theorem readStored {mem : Lantern.Reference.Memory} (n : Nat) (v : Addr) (hf : Fits n 8) :
    read64Mem (store64Mem mem (addr n) v) (addr n) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf, u64At_store64Mem _ _ _ hf]

theorem readStoredOther (mem : Lantern.Reference.Memory) (base dst : Nat) (v : Addr)
    (hf : Fits base 8) (hd : Fits dst 8) (apart : base+8 ≤ dst ∨ dst+8 ≤ base) :
    read64Mem (store64Mem mem (addr base) v) (addr dst) = read64Mem mem (addr dst) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hd, read64Mem_eq_u64At _ _ hd]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  apply store64Mem_outside _ _ _ hf
  change ¬ (base ≤ (addr (dst+j)).toNat ∧ (addr (dst+j)).toNat < base+8)
  unfold Fits at hd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem FrameMem.push {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {mem : Lantern.Reference.Memory} {n : Nat} (hn : n < 11) (h : FrameMem e n mem) :
    FrameMem e (n+1) (store64Mem mem (slot e (8*n)) (e.cpu.reg (saveReg n))) := by
  have fit := slotFits (e := e) (n := 8*n) (by omega)
  refine ⟨fun q outside => (store64Mem_outside _ _ _ fit _ (fun hi => outside
    (withinSlot ha (n := 8*n) (by omega) hi))).trans (h.1 _ outside), ?_⟩
  intro k hk
  rcases (show k < n ∨ k = n by omega) with lt | rfl
  · rw [readStoredOther _ _ _ _ fit (slotFits (n := 8*k) (by omega)) (Or.inr (by omega)), h.2 _ lt]
  · exact readStored _ _ fit

def Kept (e : Env) (c : CPU) : Prop :=
  ∀ r, r ≠ 2#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 17#5 → c.reg r = e.cpu.reg r

theorem Kept.put {e : Env} {s : CPU} (h : Kept e s) (b : Nat) {d : Reg} (v : Addr)
    (changeable : d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 17) :
    Kept e (cpuPut (cpuAdvance s b) d v) := by
  intro r h₂ h₅ h₆ h₇ h₁₀ h₁₇
  have ne : r ≠ d := by rcases changeable with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h r h₂ h₅ h₆ h₇ h₁₀ h₁₇)

structure Framed {e : Env} {a : Args} {i : Nat} (s : Cursor e a i) (saved : Nat) : Prop where
  sp : s.cpu.reg 2#5 = low e
  kept : Kept e s.cpu
  memory : FrameMem e saved s.cpu.mem
  arg : s.cpu.reg 10#5 = e.cpu.reg 10#5

def saveRows (e : Env) (n : Nat) : List Event :=
  (List.range n).map (fun k => row e (2+2*k) (low e) [⟨true,slot e (8*k),8⟩])

theorem frameBegin {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : Cursor e a 0) (initial : s.cpu = e.cpu) :
    ∃ t : Cursor e a 2, Segment s [row e 0 (e.cpu.reg 2#5)] t ∧ Framed t 0 := by
  have enc (p : Preset) (f : Fork) : 2 ≤ textBytes p f ∧ lHalf p f 0 = 0x711d := by
    cases p <;> cases f <;> decide
  have done : Stepped s alloc :=
    step_adjustSp _ _ _ _ _ 0 (enc _ _).1 (by decide) _ (enc _ _).2 (by decide)
      false (decode_711d _ s.board) s.board s.agrees s.code (readImage ha) s.pc
  have sp : s.cpu.reg 2#5 = e.cpu.reg 2#5 := congrArg (fun c : CPU => c.reg 2#5) initial
  have eq : cpuStep s.cpu alloc = cpuPut (cpuAdvance s.cpu 2) 2 (low e) := by
    change cpuPut _ 2 (s.cpu.reg 2#5 - 96) = _
    rw [sp, lowEq ha]
  obtain ⟨t, walked, h⟩ := putNext s alloc 2 2 (low e) _ [] done rfl sp rfl eq
  refine ⟨t, walked, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h]; exact putSelf _ _ _ _ (by decide)
  · rw [h, initial]
    exact Kept.put (fun _ _ _ _ _ _ _ => rfl) 2 _ (Or.inl rfl)
  · rw [h, cpuPut_mem, cpuAdvance_mem, initial]
    exact ⟨fun _ _ => rfl, fun _ hn => (by omega : False).elim⟩
  · rw [h,initial]; exact putOther _ _ _ _ _ (by decide)

theorem frameSave {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n : Nat} (hn : n < 11) (s : Cursor e a (2+2*n)) (h : Framed s n) :
    ∃ t : Cursor e a (2+2*(n+1)), Segment s [row e (2+2*n) (low e) [⟨true,slot e (8*n),8⟩]] t ∧
      Framed t (n+1) := by
  let k : Fin 11 := ⟨n, hn⟩
  let ins := spStore (startHalf n) (saveReg n)
  have enc := saveEncoding a.preset a.fork k
  have loc : s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3) = slot e (8*n) := by
    rw [h.sp, show (startHalf n).zeroExtend 64 <<< 3 = addr (8*n) from slotScale k]
    exact slotAddress e _
  have geom := slotGeom ha (n := 8*n) (by omega) (by omega)
  have done : Stepped s ins :=
    step_spStore _ _ _ _ _ _ enc.1 (by omega) _ enc.2.1 enc.2.2 _ _
      (saveDecoded k _ s.board) s.board s.agrees s.code (readImage ha) s.pc
      (loc.symm ▸ geom.1) (loc.symm ▸ geom.2.1)
  have value : s.cpu.reg (saveReg n) = e.cpu.reg (saveReg n) := by
    have hs : saveReg n ≠ 2#5 ∧ saveReg n ≠ 5#5 ∧ saveReg n ≠ 6#5 ∧ saveReg n ≠ 7#5 ∧
        saveReg n ≠ 10#5 ∧ saveReg n ≠ 17#5 := by
      exact (show ∀ j : Fin 11, saveReg j.val ≠ 2#5 ∧ saveReg j.val ≠ 5#5 ∧ saveReg j.val ≠ 6#5 ∧
        saveReg j.val ≠ 7#5 ∧ saveReg j.val ≠ 10#5 ∧ saveReg j.val ≠ 17#5 by decide) k
    exact h.kept _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  have step : cpuStep s.cpu ins =
      {cpuAdvance s.cpu 2 with mem := store64Mem s.cpu.mem (slot e (8*n)) (e.cpu.reg (saveReg n))} := by
    change {cpuAdvance s.cpu 2 with mem := (store64Mem s.cpu.mem
      (s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3)) (s.cpu.reg (saveReg n)))} = _
    rw [loc,value]
  have pc : (cpuStep s.cpu ins).pc = e.base + addr (2+2*(n+1)) := by
    rw [step, show 2+2*(n+1) = 2+2*n+2 by omega]
    exact addrAdvance s.pc 2
  have placed : CodePlaced a.preset a.fork e.base (cpuStep s.cpu ins).mem := by
    rw [step]
    exact codeWrite ha s.code _ (slotFits (by omega : 8*n+8 ≤ 96))
      (fun q hq => (ha.2.stackApart q (withinSlot ha (n := 8*n) (by omega) hq)).1) _
  have data : accesses s.cpu ins = [⟨true,slot e (8*n),8⟩] := by
    change [DataAccess.mk true (s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3)) 8] = _
    rw [loc]
  obtain ⟨t, walked, same⟩ := stepNext s ins rfl done pc placed _ h.sp _ data
  refine ⟨t, walked, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [same, step]; exact h.sp
  · rw [same, step]; exact h.kept
  · rw [same, step]; exact h.memory.push ha hn
  · rw [same, step]; exact h.arg

theorem frameSaves {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : Cursor e a 2) (hs : Framed s 0) (n : Nat) (hn : n ≤ 11) :
    ∃ t : Cursor e a (2+2*n), Segment s (saveRows e n) t ∧ Framed t n := by
  induction n with
  | zero => exact ⟨s, ⟨fun _ _ _ h => h, fun _ _ => rfl⟩, hs⟩
  | succ n ih =>
    obtain ⟨u, seg, hu⟩ := ih (by omega)
    obtain ⟨t, segment, ht⟩ := frameSave ha (by omega) u hu
    refine ⟨t, ?_, ht⟩
    simpa only [saveRows, List.range_succ, List.map_append, List.map_singleton] using seg.append segment

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
