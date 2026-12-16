import LanternProofs.ARM64.SidecarGloas.Program


namespace Lantern.ARM64.SidecarGloas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst (publish (r 9)) s = (s.setMem (s.mem.write64 (get s 2) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

theorem clearStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst (publish .xzr) s = (s.setMem (s.mem.write64 (get s 2) 0)).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

theorem codeAfterStore {e : Env} {p : Preset} (h : Image p e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 64 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 64 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m p)]

abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 16}
    {p : Preset} (hi : Image p e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk


structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem.write64 (addr a.out) 0
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega


theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : State) (pc : c.pc = pcAt e 14) (running : c.status = .Running)
    (loaded' : e.prog.CodeLoaded c.mem) (sp : c.sp = e.state.sp) (fp : floatingState c = floatingState e.state)
    (kept : ∀ k, 18 ≤ k → k ≤ 30 → get c k = get e.state k)
    (n : Nat) (holds : HoldsU64 c.mem.read8 a.out n)
    (unch : ∀ p, ¬contract.writable m a p → c.mem.read8 p = m p) :
    Runs e m a c n [quiet e 14,quiet e 15] := by
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 15 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)), ]
    exact kept k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨15,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) running
    hit (by rfl) (by rw [last]; exact running)
  have obs : e.mkEvent retInst d = quiet e 15 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 14) :=
    one (s := c) (i := ⟨14,by decide⟩) ha.1 loaded' running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_,holds,unch⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl

theorem reject {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} (h : Ready e a 14 s) :
    Runs e m a s 0 [quiet e 14,quiet e 15] := by
  refine finish ha s h.pc h.running ?_ h.sp h.fp h.saved 0 ?_ ?_
  · rw [h.mem]; exact codeAfterStore ha.1 he.outFit _ ha.2.dataApart ha.2.loaded
  · rw [h.mem]; exact ⟨by decide,readLE_write64 e.state.mem a.out 0 he.outFit⟩
  · intro p hp
    rw [h.mem,read8_write64_outside _ _ he.outFit _ _ hp,ha.2.memory]

theorem canRead8_write64_of_within (m : Arm64.Memory) (outA base n off : Nat)
    (v : BitVec 64) (hfit : Fits base n) (hoff : off + 8 ≤ n)
    (hr : ∀ p, Within base n p → m.canRead p 1 = true) :
    (m.write64 (addr outA) v).canRead (addr (base + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro _ hj
  have h1 := hr _ (addr_within_sub hfit hoff hj)
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_eq_true, Bool.and_true, Bool.not_eq_true'] at h1 ⊢
  refine ⟨?_, ?_⟩
  · rw [perm_write64]; exact h1.1
  · rw [isLazyFree_write64_false _ _ _ _ h1.2]

theorem canWrite8_write64_of_within (m : Arm64.Memory) (outA : Nat) (v : BitVec 64)
    (hw : ∀ p, Within outA 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit_out : Fits outA 8) :
    (m.write64 (addr outA) v).canWrite (addr outA) 8 = true := by
  apply canWrite8_of_canWrite1
  intro _ hj
  have h1 := (hw _ (addr_within_sub hfit_out (off := 0) (by omega) hj)).2
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h1 ⊢
  rw [perm_write64]
  exact h1

theorem read64_write64_apart (m : Arm64.Memory) (outA base n off : Nat) (v : BitVec 64)
    (hfit_out : Fits outA 8) (hfit : Fits base n) (hoff : off + 8 ≤ n)
    (hapart : Apart outA 8 base n) :
    (m.write64 (addr outA) v).read64 (addr (base + off)) = m.read64 (addr (base + off)) := by
  have hbyte : ∀ j < 8,
      (m.write64 (addr outA) v).read8 (addr (base + off) + BitVec.ofNat 64 j) =
        m.read8 (addr (base + off) + BitVec.ofNat 64 j) := by
    intro j hj
    have hw := addr_within_sub hfit hoff hj
    have hnw : ¬Within outA 8 (addr (base + off) + BitVec.ofNat 64 j) := by
      intro hout
      unfold Within at hw hout
      rcases hapart with h | h <;> omega
    exact read8_write64_outside m outA hfit_out v _ hnw
  simp only [Arm64.Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hbyte 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hbyte 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hbyte 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hbyte 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hbyte 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hbyte 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hbyte 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hbyte 7 (by omega)]

theorem atField {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : Ready e a i s)
    {p n : Nat} (fit : Fits p n) (apart : Apart a.out 8 p n)
    (rd : ∀ q, Within p n q → contract.readable m a q) (d : Nat) (ok : d+8 ≤ n) :
    s.mem.canRead (addr p + addr d) 8 = true ∧ s.mem.read64 (addr p + addr d) = addr (u64At m (p+d)) := by
  rw [h.mem,← BitVec.ofNat_add]
  constructor
  · exact canRead8_write64_of_within _ _ _ _ _ _ fit ok (fun q hq => ha.2.readPerm _ (rd q hq))
  · exact (read64_write64_apart _ _ _ _ _ _ he.outFit fit ok apart).trans (uintRead e ha _)

end Lantern.ARM64.SidecarGloas
