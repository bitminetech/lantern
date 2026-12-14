import LanternProofs.RISCV64.lantern_verify_block_body_operation_limits.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockBodyOperationLimits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (cpuStep accesses SailWalk retireBltu retireSll)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr i
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide


private structure Ready (e : Env) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  mem : s.mem = e.cpu.mem
  arg : s.reg 10 = addr a.view
  saved : ∀ r, r ≠ 5 → r ≠ 6 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide)

private theorem codeLoaded {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : CPU} (mem : s.mem = e.cpu.mem) :
    Placed a.preset e.canRead e.base s.mem := by
  rw [mem, ← ha.1.placed]
  exact ha.2.1.placed

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩

def successLog (e : Env) := [quiet e 70,quiet e 72]
def rejectLog (e : Env) := [quiet e 74,quiet e 78]

def logSteps (e : Env) (m : Lantern.Reference.Memory) (v : Nat) :
    Nat → List (Nat × Nat) → List Event
  | _, [] => successLog e
  | i, (d,k)::xs =>
    let j := i + 4 + (if k < 32 then 2 else 4)
    ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr (v+d),8⟩],none⟩ :: quiet e (i+4) :: quiet e j ::
    (if k < u64At m (v+d) then rejectLog e else logSteps e m v (j+4) xs)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  logSteps e m a.view 0 (tests a.preset)

private def Runs (e : Env) (u : SailMachine) (s : CPU) (n : Nat) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = n ∧ f.cpu.mem = e.cpu.mem

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat)
    (xs : List (Nat × Nat)) : Prop :=
  ∀ u s, Ready e a i u s → Runs e u s (check m a.view xs) (logSteps e m a.view i xs)


private theorem success {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) :
    Chain e m a 70 [] := by
  intro u s h
  have code := codeLoaded (s := s) ha h.mem
  let b := cpuPut (cpuAdvance s 2) 10 0
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board code 70 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode70 a.preset u h.board) rt
  have cpu : cpuStep s (cStatus 0) = b := by rfl
  rw [cpu] at ag
  have pc : b.pc = pcAt e 72 := advanceAt (s := s) (i := 70) h.pc 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : b.reg r = e.cpu.reg r :=
    (putOther s 2 10 r 0 hr.1).trans (h.saved r hr.2.1 hr.2.2.1)
  have even : (b.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact ha.2.1.raEven
  obtain ⟨mf,rt2,_,ag2,sys2⟩ := retireReturn v b ag bd even
  have step2 := step16 ag bd code 72 (by decide) (by decide) pc (by decide)
    returnInst (by cases a.preset <;> decide) (decode72 a.preset v bd) rt2
  let final : Final := ⟨mf,cpuStep b returnInst⟩
  have obs1 : (⟨s.pc,s.reg 2,accesses s (cStatus 0),none⟩ : Event) = quiet e 70 := by
    rw [h.pc,h.sp]; rfl
  have obs2 : (⟨b.pc,b.reg 2,accesses b returnInst,none⟩ : Event) = quiet e 72 := by
    rw [pc,saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead v b mf final.cpu [quiet e 72] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag2
  refine ⟨final,toNext (e := e) step ag cpu rfl obs1 last,⟨?_,?_⟩,sys.trans sys2,?_,h.mem⟩
  · change b.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨j,hj⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s 2 10 0 (by decide)
    rw [hz]; rfl

private theorem reject {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) :
    ∀ u s, Ready e a 74 u s → Runs e u s Status.GOSSIP_REJECT (rejectLog e) := by
  intro u s h
  have code := codeLoaded (s := s) ha h.mem
  let b := cpuPut (cpuAdvance s 4) 10 45
  obtain ⟨v,rt,bd,ag,sys⟩ := retireAddi u s h.agree h.board 10 0 45
  have step := step32 h.agree h.board code 74 (by decide) (by decide) h.pc
    (addi 10 0 45) (by cases a.preset <;> decide) (decode74 a.preset u h.board) rt
  have cpu : cpuStep s (addi 10 0 45) = b := by simp [cpuStep,b,addi,CPU.reg]
  rw [cpu] at ag
  have pc : b.pc = pcAt e 78 := advanceAt (s := s) (i := 74) h.pc 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : b.reg r = e.cpu.reg r :=
    (putOther s 4 10 r 45 hr.1).trans (h.saved r hr.2.1 hr.2.2.1)
  have even : (b.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact ha.2.1.raEven
  obtain ⟨mf,rt2,_,ag2,sys2⟩ := retireReturn v b ag bd even
  have step2 := step16 ag bd code 78 (by decide) (by decide) pc (by decide)
    returnInst (by cases a.preset <;> decide) (decode78 a.preset v bd) rt2
  let final : Final := ⟨mf,cpuStep b returnInst⟩
  have obs1 : (⟨s.pc,s.reg 2,accesses s (addi 10 0 45),none⟩ : Event) = quiet e 74 := by
    rw [h.pc,h.sp]; rfl
  have obs2 : (⟨b.pc,b.reg 2,accesses b returnInst,none⟩ : Event) = quiet e 78 := by
    rw [pc,saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead v b mf final.cpu [quiet e 78] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag2
  refine ⟨final,toNext (e := e) step ag cpu rfl obs1 last,⟨?_,?_⟩,sys.trans sys2,?_,h.mem⟩
  · change b.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨j,hj⟩
  · have hz : final.cpu.reg 10 = 45 := putSelf s 4 10 45 (by decide)
    rw [hz]; rfl

private def width (k : Nat) := if k < 32 then 2 else 4

private def Constant (e : Env) (a : Args) (pos k : Nat) : Prop :=
  ∀ u s, Ready e a pos u s →
    ∃ (v : SailMachine) (t : CPU), Ready e a (pos + width k) v t ∧
      t.reg 5 = s.reg 5 ∧ t.reg 6 = addr k ∧ SystemRegistersAgree u v ∧
      ∀ mf sf es, SailWalk e.canRead v t mf sf es →
        SailWalk e.canRead u s mf sf (quiet e pos :: es)


private theorem constant4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 4 16 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 16)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi16 u s h.agree h.board
  have step := step16 h.agree h.board code 4 (by decide) (by decide) h.pc (by decide)
    (li 16) (by cases a.preset <;> decide) (decode4 a.preset u h.board) rt
  have cpu : cpuStep s (li 16) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 16),none⟩ : Event) = quiet e 4 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 4) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant14 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 14 1 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 1)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi1 u s h.agree h.board
  have step := step16 h.agree h.board code 14 (by decide) (by decide) h.pc (by decide)
    (li 1) (by cases a.preset <;> decide) (decode14 a.preset u h.board) rt
  have cpu : cpuStep s (li 1) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 1),none⟩ : Event) = quiet e 14 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 14) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant24 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 24 8 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 8)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi8 u s h.agree h.board
  have step := step16 h.agree h.board code 24 (by decide) (by decide) h.pc (by decide)
    (li 8) (by cases a.preset <;> decide) (decode24 a.preset u h.board) rt
  have cpu : cpuStep s (li 8) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 8),none⟩ : Event) = quiet e 24 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 24) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant34 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 34 0 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 0)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi0 u s h.agree h.board
  have step := step16 h.agree h.board code 34 (by decide) (by decide) h.pc (by decide)
    (li 0) (by cases a.preset <;> decide) (decode34 a.preset u h.board) rt
  have cpu : cpuStep s (li 0) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 0),none⟩ : Event) = quiet e 34 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 34) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant44 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 44 16 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 16)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi16 u s h.agree h.board
  have step := step16 h.agree h.board code 44 (by decide) (by decide) h.pc (by decide)
    (li 16) (by cases a.preset <;> decide) (decode44 a.preset u h.board) rt
  have cpu : cpuStep s (li 16) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 16),none⟩ : Event) = quiet e 44 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 44) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant54 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 54 16 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 16)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi16 u s h.agree h.board
  have step := step16 h.agree h.board code 54 (by decide) (by decide) h.pc (by decide)
    (li 16) (by cases a.preset <;> decide) (decode54 a.preset u h.board) rt
  have cpu : cpuStep s (li 16) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 16),none⟩ : Event) = quiet e 54 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 54) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem constant64 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Constant e a 64 4 := by
  intro u s h
  let t := cpuPut (cpuAdvance s 2) 6 (addr 4)
  have code := codeLoaded (s := s) ha h.mem
  obtain ⟨v,rt,bd,ag,sys⟩ := retireLi4 u s h.agree h.board
  have step := step16 h.agree h.board code 64 (by decide) (by decide) h.pc (by decide)
    (li 4) (by cases a.preset <;> decide) (decode64 a.preset u h.board) rt
  have cpu : cpuStep s (li 4) = t := by rfl
  rw [cpu] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (li 4),none⟩ : Event) = quiet e 64 := by
    rw [h.pc,h.sp]; rfl
  refine ⟨v,t,⟨advanceAt (s := s) (i := 64) h.pc 2, h.mem, ?_, ?_,ag,bd⟩,
    putOther _ _ _ _ _ (by decide),putSelf _ _ _ _ (by decide),sys,
    fun _ _ _ rest => toNext (e := e) step ag cpu rfl obs rest⟩
  · exact (putOther s 2 6 10 _ (by decide)).trans h.arg
  · intro r h5 h6
    exact (putOther s 2 6 r _ h6).trans (h.saved r h5 h6)

private theorem compareNext {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i d k j : Nat) (delta : BitVec 13)
    (xs : List (Nat × Nat)) (ok : d+8 ≤ extent a.preset) (aligned : d % 8 = 0)
    (immEq : (BitVec.ofNat 12 d).signExtend 64 = addr d)
    (small : k < 2^64) (site : i+4+width k = j)
    (ie : i % 2 = 0) (ib : i+4 ≤ 80) (je : j % 2 = 0) (jb : j+4 ≤ 80)
    (target : addr j + delta.signExtend 64 = addr 74)
    (wideI : isRVC (half a.preset i) = false)
    (wideJ : isRVC (half a.preset j) = false)
    (decodeI : ∀ u, ScalarBoard u → Dec32 a.preset u i (loadRoom (BitVec.ofNat 12 d)))
    (decodeJ : ∀ u, ScalarBoard u → Dec32 a.preset u j (br 6 5 delta .BLTU))
    (cst : Constant e a (i+4) k)
    (next : Chain e m a (j+4) xs) :
    Chain e m a i ((d,k)::xs) := by
  intro u s h
  let imm := BitVec.ofNat 12 d
  let x := addr (u64At m (a.view+d))
  let b := cpuPut (cpuAdvance s 4) 5 x
  have code := codeLoaded (s := s) ha h.mem
  have ptr : s.reg 10 + imm.signExtend 64 = addr (a.view + d) := by
    rw [h.arg,immEq,← BitVec.ofNat_add]
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [h.arg,immEq]; exact ha.2.2.offset ok
  have fit : Fits (a.view+d) 8 := by
    have := he.viewFit
    unfold Fits at this ⊢
    omega
  have hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.view + d < 2^64)]
    have := he.viewAligned
    omega
  have hr : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (addr_within_sub he.viewFit ok hj))
  obtain ⟨v,rt,bd,ag,sys⟩ := NodeForkLimit.retire_load_8 u s h.agree h.board 4 10 5 imm win hal hr
  have val : read64Mem s.mem (s.reg 10 + imm.signExtend 64) = x := by
    rw [ptr,h.mem,show e.cpu.mem = m from funext ha.2.1.memory,read64Mem_eq_ofNat_u64At m _ fit]
  have step := step32 h.agree h.board code i ie ib h.pc (loadRoom imm) wideI (decodeI u h.board) rt
  have cpu : cpuStep s (loadRoom imm) = b := by unfold b; rw [← val]; rfl
  rw [val] at ag
  have obs : (⟨s.pc,s.reg 2,accesses s (loadRoom imm),none⟩ : Event) =
      ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr (a.view+d),8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  have B : Ready e a (i+4) v b := by
    refine ⟨advanceAt (s := s) (i := i) h.pc 4,h.mem,?_,?_,ag,bd⟩
    · exact (putOther s 4 5 10 x (by decide)).trans h.arg
    · intro r h5 h6
      exact (putOther s 4 5 r x h5).trans (h.saved r h5 h6)
  obtain ⟨w,c,C,count,limit,sysC,prepend⟩ := cst v b B
  rw [site] at C
  have codeC := codeLoaded (s := c) ha C.mem
  have targetPC : c.pc + delta.signExtend 64 = pcAt e 74 := by
    rw [C.pc,pcAt,BitVec.add_assoc,target]; rfl
  have low : Sail.BitVec.access (c.pc + delta.signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [targetPC,pcAt,pcNat codeC (by decide)]
    have := codeC.aligned
    omega
  obtain ⟨z,rtZ,bdZ,agZ,sysZ⟩ := retireBltu w c C.agree C.board 6 5 delta low
  have stepZ := step32 C.agree C.board codeC j je jb C.pc (br 6 5 delta .BLTU)
    wideJ (decodeJ w C.board) rtZ
  have obsZ : (⟨c.pc,c.reg 2,accesses c (br 6 5 delta .BLTU),none⟩ : Event) = quiet e j := by
    rw [C.pc,C.sp]; rfl
  have cpuZ : cpuStep c (br 6 5 delta .BLTU) =
      if k < u64At m (a.view+d) then { c with pc := pcAt e 74 } else cpuAdvance c 4 := by
    have val5 : c.reg 5 = x := count.trans (putSelf s 4 5 x (by decide))
    simp only [cpuStep,br,limit,val5,targetPC,decide_eq_true_eq,
      show (addr k).toNat = k from Nat.mod_eq_of_lt small,
      show x.toNat = u64At m (a.view+d) from Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
  have tail : Runs e z (cpuStep c (br 6 5 delta .BLTU)) (check m a.view ((d,k)::xs))
      (if k < u64At m (a.view+d) then rejectLog e else logSteps e m a.view (j+4) xs) := by
    rw [cpuZ,check]
    rw [cpuZ] at agZ
    by_cases excess : k < u64At m (a.view+d)
    · simp only [excess,ite_true] at agZ ⊢
      exact reject ha _ _ ⟨rfl,C.mem,C.arg,C.saved,agZ,bdZ⟩
    · simp only [excess,ite_false] at agZ ⊢
      exact next _ _ ⟨advanceAt (s := c) (i := j) C.pc 4,C.mem,C.arg,C.saved,agZ,bdZ⟩
  obtain ⟨f,walk,abi,sysF,status,mem⟩ := tail
  have last := toNext (e := e) stepZ agZ rfl rfl obsZ walk
  have full := toNext (e := e) (t := b) step ag cpu rfl obs (prepend _ _ _ last)
  rw [logSteps]
  unfold width at site
  simp only [site]
  exact ⟨f,full,abi,sys.trans (sysC.trans (sysZ.trans sysF)),status,mem⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  have init : Ready e a 0 e.sail e.cpu := by
    refine ⟨?_,rfl,h.argRegs 0 (by simp [argsList]),fun _ _ _ => rfl,?_,?_⟩
    · rw [h.pc,ha.1.entryOffset]; rfl
    · rw [← ha.1.view]; exact h.view
    · rw [← ha.1.board]; exact h.board
  suffices run : Chain e m a 0 (tests a.preset) by
    obtain ⟨f,walk,abi,sys,status,mem⟩ := run _ _ init
    have kept : f.cpu.mem = m := mem.trans (funext h.memory)
    rw [← ref_eq] at status
    exact ⟨⟨f,walk,⟨abi,sys⟩,⟨status,kept⟩,fun q _ => congrFun kept q⟩⟩
  have last := success ha
  obtain ⟨pr,view⟩ := a
  cases pr
  · have c6 := compareNext he ha 60 488 4 66 8 _
      (by change 488+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 60) = false; decide)
      (by change isRVC (half .mainnet 66) = false; decide)
      (decode60Mainnet) (decode66 .mainnet) (constant64 ha) last
    have c5 := compareNext he ha 50 456 16 56 18 _
      (by change 456+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 50) = false; decide)
      (by change isRVC (half .mainnet 56) = false; decide)
      (decode50Mainnet) (decode56 .mainnet) (constant54 ha) c6
    have c4 := compareNext he ha 40 280 16 46 28 _
      (by change 280+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 40) = false; decide)
      (by change isRVC (half .mainnet 46) = false; decide)
      (decode40 .mainnet) (decode46 .mainnet) (constant44 ha) c5
    have c3 := compareNext he ha 30 264 0 36 38 _
      (by change 264+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 30) = false; decide)
      (by change isRVC (half .mainnet 36) = false; decide)
      (decode30 .mainnet) (decode36 .mainnet) (constant34 ha) c4
    have c2 := compareNext he ha 20 248 8 26 48 _
      (by change 248+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 20) = false; decide)
      (by change isRVC (half .mainnet 26) = false; decide)
      (decode20 .mainnet) (decode26 .mainnet) (constant24 ha) c3
    have c1 := compareNext he ha 10 232 1 16 58 _
      (by change 232+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 10) = false; decide)
      (by change isRVC (half .mainnet 16) = false; decide)
      (decode10 .mainnet) (decode16 .mainnet) (constant14 ha) c2
    have c0 := compareNext he ha 0 216 16 6 68 _
      (by change 216+8 ≤ extent .mainnet; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .mainnet 0) = false; decide)
      (by change isRVC (half .mainnet 6) = false; decide)
      (decode0 .mainnet) (decode6 .mainnet) (constant4 ha) c1
    exact c0
  · have c6 := compareNext he ha 60 432 4 66 8 _
      (by change 432+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 60) = false; decide)
      (by change isRVC (half .minimal 66) = false; decide)
      (decode60Minimal) (decode66 .minimal) (constant64 ha) last
    have c5 := compareNext he ha 50 400 16 56 18 _
      (by change 400+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 50) = false; decide)
      (by change isRVC (half .minimal 56) = false; decide)
      (decode50Minimal) (decode56 .minimal) (constant54 ha) c6
    have c4 := compareNext he ha 40 280 16 46 28 _
      (by change 280+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 40) = false; decide)
      (by change isRVC (half .minimal 46) = false; decide)
      (decode40 .minimal) (decode46 .minimal) (constant44 ha) c5
    have c3 := compareNext he ha 30 264 0 36 38 _
      (by change 264+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 30) = false; decide)
      (by change isRVC (half .minimal 36) = false; decide)
      (decode30 .minimal) (decode36 .minimal) (constant34 ha) c4
    have c2 := compareNext he ha 20 248 8 26 48 _
      (by change 248+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 20) = false; decide)
      (by change isRVC (half .minimal 26) = false; decide)
      (decode20 .minimal) (decode26 .minimal) (constant24 ha) c3
    have c1 := compareNext he ha 10 232 1 16 58 _
      (by change 232+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 10) = false; decide)
      (by change isRVC (half .minimal 16) = false; decide)
      (decode10 .minimal) (decode16 .minimal) (constant14 ha) c2
    have c0 := compareNext he ha 0 216 16 6 68 _
      (by change 216+8 ≤ extent .minimal; decide) (by decide) (by decide) (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change isRVC (half .minimal 0) = false; decide)
      (by change isRVC (half .minimal 6) = false; decide)
      (decode0 .minimal) (decode6 .minimal) (constant4 ha) c1
    exact c0

end Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits
