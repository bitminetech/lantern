import LanternProofs.RISCV64.lantern_node_eth1_check.Body

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false

def flagEnd (p : Preset) (f : Fork) :=
  if compares f then fieldEnd p true + 8 else if deprecated f then indexEnd p+2 else indexEnd p

def indexRows (e : Env) (a : Args) :=
  fieldRows e a false ++ [row e (fieldEnd a.preset false) (low e)]

def flagRows (e : Env) (a : Args) :=
  if compares a.fork then
    fieldRows e a true ++ [row e (fieldEnd a.preset true) (low e), row e (fieldEnd a.preset true+4) (low e)]
  else if deprecated a.fork then [row e (indexEnd a.preset) (low e)] else []

theorem indexFlagEncoding (p : Preset) (f : Fork) :
    AtHalf p f (fieldEnd p false) 0x4305 := by cases p <;> cases f <;> decide

theorem closedFlagEncoding (p : Preset) (f : Fork) (h : deprecated f = true) :
    AtHalf p f (indexEnd p) 0x4301 := by
  cases p <;> cases f <;> first | decide | exact False.elim (Bool.noConfusion h)

theorem comparisonEncoding (p : Preset) (f : Fork) (h : compares f = true) :
    AtWord p f (fieldEnd p true) 0x40728333 ∧ AtWord p f (fieldEnd p true+4) 0x00603333 := by
  cases p <;> cases f <;> first | decide | exact False.elim (Bool.noConfusion h)

theorem readIndex {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s : Cursor e a 24) (h : Body s) :
    ∃ t : Cursor e a (indexEnd a.preset), Segment s (indexRows e a) t ∧ Body t ∧
      t.cpu.reg 5#5 = addr (index m a) ∧ t.cpu.reg 6#5 = 1 := by
  obtain ⟨t, walked, ht, deposit, _⟩ := readField he ha false (fun h => Bool.noConfusion h) s h
  have enc := indexFlagEncoding a.preset a.fork
  have ready : Stepped t (cli 6 1) := step_c_li _ _ _ _ _ _ enc.1 enc.2 _ enc.3 enc.4 1 6
    (decode_4305 _ t.board) t.board t.agrees t.code (readImage ha) t.pc
  obtain ⟨u, tu, hu, opened, keep⟩ := bodyReg t ht (cli 6 1) 2 6 1 [] ready rfl rfl rfl (Or.inr (Or.inl rfl))
  exact ⟨u, walked.append tu, hu, (keep 5 (by decide)).trans deposit, opened⟩

theorem inequalityWord (m : Lantern.Reference.Memory) (a : Args) :
    (if (0 : Nat) < (addr (index m a) - addr (requestsStart m a)).toNat then (1 : Addr) else 0) =
      addr (if index m a = requestsStart m a then 0 else 1) := by
  have eq : addr (index m a) = addr (requestsStart m a) ↔ index m a = requestsStart m a := by
    constructor
    · intro h
      have n := congrArg BitVec.toNat h
      simpa only [addr, index, requestsStart, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _)] using n
    · exact congrArg addr
  have different : 0 < (addr (index m a) - addr (requestsStart m a)).toNat ↔
      addr (index m a) ≠ addr (requestsStart m a) := by bv_omega
  by_cases h : index m a = requestsStart m a
  · rw [ite_eq_right (fun k => different.mp k (eq.mpr h)), ite_eq_left h]; rfl
  · rw [ite_eq_left (different.mpr (fun k => h (eq.mp k))), ite_eq_right h]; rfl

theorem selectFlag {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s : Cursor e a (indexEnd a.preset)) (h : Body s)
    (deposit : s.cpu.reg 5#5 = addr (index m a)) (opened : s.cpu.reg 6#5 = 1) :
    ∃ t : Cursor e a (flagEnd a.preset a.fork), Segment s (flagRows e a) t ∧ Body t ∧
      t.cpu.reg 5#5 = addr (index m a) ∧ t.cpu.reg 6#5 = addr (bridge m a) := by
  cases active : compares a.fork with
  | false =>
    cases dep : deprecated a.fork with
    | false =>
      have walked : Segment s [] s := ⟨fun _ _ _ h => h, fun _ _ => rfl⟩
      have correct : s.cpu.reg 6#5 = addr (bridge m a) := by simp [opened, bridge, bridgeFlag, active, dep, addr]
      have j : flagEnd a.preset a.fork = indexEnd a.preset := by simp [flagEnd, active, dep]
      have trace : flagRows e a = [] := by simp [flagRows, active, dep]
      rw [j,trace]
      exact ⟨s,walked,h,deposit,correct⟩
    | true =>
      have enc := closedFlagEncoding a.preset a.fork dep
      have ready : Stepped s (cli 6 0) := step_c_li _ _ _ _ _ _ enc.1 enc.2 _ enc.3 enc.4 0 6
        (decode_4301 _ s.board) s.board s.agrees s.code (readImage ha) s.pc
      obtain ⟨t,walked,ht,zero,keep⟩ := bodyReg s h (cli 6 0) 2 6 0 [] ready rfl rfl rfl (Or.inr (Or.inl rfl))
      have correct : t.cpu.reg 6#5 = addr (bridge m a) := by simpa [bridge, bridgeFlag, dep, addr] using zero
      have j : flagEnd a.preset a.fork = indexEnd a.preset+2 := by simp [flagEnd, active, dep]
      have trace : flagRows e a = [row e (indexEnd a.preset) (low e)] := by simp [flagRows, active, dep]
      rw [j,trace]
      exact ⟨t,walked,ht,(keep 5 (by decide)).trans deposit,correct⟩
  | true =>
    obtain ⟨t, walked, ht, starting, keep⟩ := readField he ha true (fun _ => active) s h
    obtain ⟨ec, ed⟩ := comparisonEncoding a.preset a.fork active
    have before : t.cpu.reg 5#5 = addr (index m a) := (keep _ (by decide) (by decide)).trans deposit
    have evaluated : Stepped t compare := step_compare _ _ _ _ _ _ ec.1 ec.2 false ec.4 ec.3
      t.board t.agrees t.code (readImage ha) t.pc
    obtain ⟨u,tu,hu,sub,save⟩ := bodyReg t ht compare 4 6 _ [] evaluated rfl rfl rfl (Or.inr (Or.inl rfl))
    have ch : Stepped u choose := step_compare _ _ _ _ _ _ ed.1 ed.2 true ed.4 ed.3
      u.board u.agrees u.code (readImage ha) u.pc
    have closed : deprecated a.fork = false := by
      have hf : a.fork = .electra := by simpa [compares_eq] using active
      rw [hf]
      decide
    have pick : cpuStep u.cpu choose = cpuPut (cpuAdvance u.cpu 4) 6 (addr (bridge m a)) := by
      change cpuPut _ _ (if (u.cpu.reg 0#5).toNat < (u.cpu.reg 6#5).toNat then 1 else 0) = _
      have zr : u.cpu.reg 0#5 = 0 := rfl
      change u.cpu.reg 6#5 = t.cpu.reg 5#5 - t.cpu.reg 7#5 at sub
      change t.cpu.reg 7#5 = addr (requestsStart m a) at starting
      rw [zr,sub,before,starting]
      have eq := inequalityWord m a
      change cpuPut _ _ (if (0 : Nat) < _ then 1 else 0) = _
      rw [eq]
      simp [bridge, bridgeFlag, active, closed]
    obtain ⟨v,uv,hv,flag,keep'⟩ := bodyReg u hu choose 4 6 _ [] ch rfl rfl pick (Or.inr (Or.inl rfl))
    have final := (keep' 5 (by decide)).trans ((save 5 (by decide)).trans before)
    have all := walked.append (tu.append uv)
    have j : flagEnd a.preset a.fork = fieldEnd a.preset true+8 := by simp [flagEnd, active]
    have trace : flagRows e a = fieldRows e a true ++
        [row e (fieldEnd a.preset true) (low e), row e (fieldEnd a.preset true+4) (low e)] := by simp [flagRows, active]
    rw [j,trace]
    exact ⟨v,all,hv,final,flag⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
