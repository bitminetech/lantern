import LanternProofs.ARM64.GetAncestor.Steps


namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}


set_option maxHeartbeats 4800000

def before (g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64) : List Event :=
  if g then [⟨pcAt e 0,e.state.sp,[⟨true,low true e + addr 0,8⟩,⟨true,low true e + addr 8,8⟩],none⟩,
    ⟨pcAt e 1,low true e,[],none⟩,
    ⟨pcAt e 2,low true e,[],some c⟩] else
    [⟨pcAt e 0,e.state.sp,[⟨true,low false e + addr 0,8⟩,⟨true,low false e + addr 8,8⟩],none⟩,
     ⟨pcAt e 1,low false e,[],none⟩,
     ⟨pcAt e 2,low false e,[⟨true,low false e + addr 56,8⟩],none⟩,
     ⟨pcAt e 3,low false e,[⟨false,addr a.node,8⟩],none⟩,
     ⟨pcAt e 4,low false e,[⟨false,addr a.slot,8⟩],none⟩,
     ⟨pcAt e 5,low false e,[⟨true,low false e + addr 16,8⟩],none⟩,
     ⟨pcAt e 6,low false e,[],none⟩,
     ⟨pcAt e 7,low false e,[⟨true,low false e + addr 24,8⟩],none⟩,
     ⟨pcAt e 8,low false e,[⟨true,low false e + addr 32,8⟩],none⟩,
     ⟨pcAt e 9,low false e,[],none⟩,
     ⟨pcAt e 10,low false e,[],none⟩,
     ⟨pcAt e 11,low false e,[],none⟩,
     ⟨pcAt e 12,low false e,[],some c⟩]

structure Pre (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) : Prop where
  pc : s.pc = c
  run : s.status = .Running
  sp : s.sp = low g e
  x0 : get s 0 = addr a.store
  x1 : get s 1 = addr (inner a (tmp g e)).node
  x2 : get s 2 = addr (inner a (tmp g e)).slot
  x3 : get s 3 = addr (inner a (tmp g e)).out
  link : get s 30 = pcAt e (site g + 1)
  saved : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame g e m s.mem (packed g e m a)
  lift : ∀ f l, DWalk e.prog e.mkEvent 1 s f l →
    DWalk e.prog e.mkEvent 0 e.state f (before g e a c ++ l)

theorem jump (h : Layout g e a c) (s : State) (pc : s.pc = pcAt e (site g)) :
    e.prog.evalInst (call g e.base c) s = (put s 30 (pcAt e (site g + 1))).setPC c := by
  have reach : e.base + addr (4*site g) +
      ((callImm (e.base + addr (4*site g)) c).signExtend 64 <<< 2) = c := by rw [h.reach];bv_omega
  have ret : s.pc + 4#64 = pcAt e (site g + 1) := advancePcAt pc
  dsimp only [call,Program.evalInst,execInstWithSvc]
  rw [ret,pc];unfold pcAt; rw [reach]; rfl

theorem jumpObs (h : Layout g e a c) (s : State) (pc : s.pc = pcAt e (site g))
    (sp : s.sp = low g e) :
    e.mkEvent (call g e.base c) s = ⟨pcAt e (site g),low g e,[],some c⟩ := by
  rw [h.events]
  exact (Event.mk.injEq ..).mpr ⟨pc,sp,rfl,congrArg some (by rw [pc,pcAt,h.reach];bv_omega)⟩

theorem regKeep {r : Nat} (lo : 18 ≤ r) (hi : r ≤ 28) (j : Nat) (ne : j ≤ 7 ∨ j = 29 ∨ j = 30)
    (s : State) (v : BitVec 64) : get (put s j v) r = get s r := by
  apply getPutOther
  intro bad
  have u := congrArg BitVec.toNat bad
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : r < 2^5),
    Nat.mod_eq_of_lt (by omega : j < 2^5)] at u
  omega

theorem begintrue (h : Layout true e a c) (v : Valid true e m a) (_he : Entry m a) :
    ∃ s, Pre true e m a c s := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,h.entry,pcAt] using v.pc
  have f0 := Frame.start v
  have g0 : get s0 0 = addr a.store := v.argRegs 0 (by simp [argsList])
  have g1 : get s0 1 = addr a.node := v.argRegs 1 (by simp [argsList])
  have g2 : get s0 2 = addr a.slot := v.argRegs 2 (by simp [argsList])
  have g3 : get s0 3 = addr a.out := v.argRegs 3 (by simp [argsList])
  have kept0 (r : Nat) (_lo : 18 ≤ r) (_hi : r ≤ 28) : get s0 r = get e.state r := rfl
  have fe0 := fetch (s := s0) h (Frame.load h v f0) 0 (by decide) pc0 (push true) (dect0 _ _)
  let s1 := ((s0.setMem ((s0.mem.write64 ((low true e) + addr 0) (get s0 29)).write64 ((low true e) + addr 8) (get s0 30))).writeReg64 .sp (low true e)).advancePC
  have st0 : Seq e s0 s1 ⟨pcAt e 0,e.state.sp,[⟨true,low true e + addr 0,8⟩,⟨true,low true e + addr 8,8⟩],none⟩ 0 := by
    apply one (s := s0) v.running fe0 rfl 0 rfl (pushStep true e.prog s0 _ v.spAligned rfl (f0.canWrite v 0 (by decide)) (f0.canWrite v 8 (by decide)))
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc0,rfl,?_,rfl⟩
    dsimp only [dataAccesses,push,evalAddrMode,State.readReg64,s0,low]
    rw [show e.state.sp + -addr (depth true) = e.state.sp - addr (depth true) by bv_omega]
    simp [addr]
  have kept1 : ∀ r, 18 ≤ r → r ≤ 28 → get s1 r = get e.state r := kept0
  have f1 := ((f0.write v 0 (by decide) (get s0 29) (by simp)).write v 8 (by decide) (get s0 30) (by simp [depth]))
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := s0) pc0
  have fe1 := fetch (s := s1) h (Frame.load h v f1) 1 (by decide) pc1 (ptr 29 0) (dect1 _ _)
  let s2 := (put s1 29 (s1.sp + addr 0)).advancePC
  have st1 : Seq e s1 s2 ⟨pcAt e 1,low true e,[],none⟩ 0 := by
    apply one (s := s1) v.running fe1 rfl 0 rfl (ptr29 e.prog s1)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc1,rfl,rfl,rfl⟩
  have kept2 : ∀ r, 18 ≤ r → r ≤ 28 → get s2 r = get e.state r := fun r lo hi => (regKeep lo hi 29 (by decide) s1 _).trans (kept1 r lo hi)
  have f2 := f1
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := s1) pc1
  have fe2 := fetch (s := s2) h (Frame.load h v f2) 2 (by decide) pc2 (call true e.base c) (dect2 _ _)
  let s3 := (put s2 30 (pcAt e 3)).setPC c
  have st2 : Seq e s2 s3 ⟨pcAt e 2,low true e,[],some c⟩ 1 := by
    apply one (s := s2) v.running fe2 rfl 1 rfl (jump h s2 pc2)
    exact jumpObs h s2 pc2 rfl
  have kept3 : ∀ r, 18 ≤ r → r ≤ 28 → get s3 r = get e.state r := fun r lo hi => (regKeep lo hi 30 (by decide) s2 _).trans (kept2 r lo hi)
  have f3 := f2
  refine ⟨s3,rfl,v.running,rfl,g0,?_,?_,?_,rfl,kept3,rfl,f3,?_⟩
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact g1
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact g2
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact g3
  · intro f l walk
    exact st0 _ _ (st1 _ _ (st2 _ _ (walk)))

structure Part3 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) : Prop where
  pc : s.pc = pcAt e 3
  run : s.status = .Running
  sp : s.sp = low false e
  x0 : get s 0 = addr a.store
  x1 : get s 1 = addr a.node
  x2 : get s 2 = addr a.slot
  kept : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame false e m s.mem [(56,addr a.out),(8,get e.state 30),(0,get e.state 29)]
  lift : ∀ f l, DWalk e.prog e.mkEvent 0 s f l →
    DWalk e.prog e.mkEvent 0 e.state f ((before false e a c).take 3 ++ l)

theorem part3 (h : Layout false e a c) (v : Valid false e m a) (_he : Entry m a) :
    ∃ s, Part3 e m a c s := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,h.entry,pcAt] using v.pc
  have f0 := Frame.start v
  have g0 : get s0 0 = addr a.store := v.argRegs 0 (by simp [argsList])
  have g1 : get s0 1 = addr a.node := v.argRegs 1 (by simp [argsList])
  have g2 : get s0 2 = addr a.slot := v.argRegs 2 (by simp [argsList])
  have g3 : get s0 3 = addr a.out := v.argRegs 3 (by simp [argsList])
  have kept0 (r : Nat) (_lo : 18 ≤ r) (_hi : r ≤ 28) : get s0 r = get e.state r := rfl
  have al := lowAligned v
  have fe0 := fetch (s := s0) h (Frame.load h v f0) 0 (by decide) pc0 (push false) (decf0 _ _)
  let s1 := ((s0.setMem ((s0.mem.write64 ((low false e) + addr 0) (get s0 29)).write64 ((low false e) + addr 8) (get s0 30))).writeReg64 .sp (low false e)).advancePC
  have st0 : Seq e s0 s1 ⟨pcAt e 0,e.state.sp,[⟨true,low false e + addr 0,8⟩,⟨true,low false e + addr 8,8⟩],none⟩ 0 := by
    apply one (s := s0) v.running fe0 rfl 0 rfl (pushStep false e.prog s0 _ v.spAligned rfl (f0.canWrite v 0 (by decide)) (f0.canWrite v 8 (by decide)))
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc0,rfl,?_,rfl⟩
    dsimp only [dataAccesses,push,evalAddrMode,State.readReg64,s0,low]
    rw [show e.state.sp + -addr (depth false) = e.state.sp - addr (depth false) by bv_omega]
    simp [addr]
  have kept1 : ∀ r, 18 ≤ r → r ≤ 28 → get s1 r = get e.state r := kept0
  have f1 := ((f0.write v 0 (by decide) (get s0 29) (by simp)).write v 8 (by decide) (get s0 30) (by simp [depth]))
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := s0) pc0
  have fe1 := fetch (s := s1) h (Frame.load h v f1) 1 (by decide) pc1 (ptr 29 0) (decf1 _ _)
  let s2 := (put s1 29 (s1.sp + addr 0)).advancePC
  have st1 : Seq e s1 s2 ⟨pcAt e 1,low false e,[],none⟩ 0 := by
    apply one (s := s1) v.running fe1 rfl 0 rfl (ptr29 e.prog s1)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc1,rfl,rfl,rfl⟩
  have kept2 : ∀ r, 18 ≤ r → r ≤ 28 → get s2 r = get e.state r := fun r lo hi => (regKeep lo hi 29 (by decide) s1 _).trans (kept1 r lo hi)
  have f2 := f1
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := s1) pc1
  have fe2 := fetch (s := s2) h (Frame.load h v f2) 2 (by decide) pc2 (write 3 .sp 56) (decf2 _ _)
  let s3 := (s2.setMem (s2.mem.write64 ((low false e) + addr 56) (addr a.out))).advancePC
  have st2 : Seq e s2 s3 ⟨pcAt e 2,low false e,[⟨true,low false e + addr 56,8⟩],none⟩ 0 := by
    apply one (s := s2) v.running fe2 rfl 0 rfl (strStep e.prog s2 3 56 (low false e) (addr a.out) al rfl g3 (f2.canWrite v 56 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc2,rfl,rfl,rfl⟩
  have kept3 : ∀ r, 18 ≤ r → r ≤ 28 → get s3 r = get e.state r := kept2
  have f3 := (f2.write v 56 (by decide) (addr a.out) (by simp [depth]))
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := s2) pc2
  refine ⟨s3,pc3,v.running,rfl,g0,g1,g2,kept3,rfl,f3,?_⟩
  intro f l walk
  exact st0 _ _ (st1 _ _ (st2 _ _ (walk)))

structure Part6 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) : Prop where
  pc : s.pc = pcAt e 6
  run : s.status = .Running
  sp : s.sp = low false e
  x0 : get s 0 = addr a.store
  x1 : get s 1 = addr (index m a)
  x2 : get s 2 = addr (target m a)
  kept : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame false e m s.mem [(16,addr (index m a)),(56,addr a.out),(8,get e.state 30),(0,get e.state 29)]
  lift : ∀ f l, DWalk e.prog e.mkEvent 0 s f l →
    DWalk e.prog e.mkEvent 0 e.state f ((before false e a c).take 6 ++ l)

theorem part6 (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a) :
    ∃ s, Part6 e m a c s := by
  obtain ⟨s3,pr⟩ := part3 h v he
  have kept3 := pr.kept
  have pc3 := pr.pc
  have f3 := pr.cells
  have g1 := pr.x1
  have g2 := pr.x2
  have w : width a = 8 := by simp [width,show a.fork ≠ .gloas by simpa using h.chosen.symm]
  have al : s3.sp.toNat % 16 = 0 := by rw [pr.sp]; exact lowAligned v
  have fe3 := fetch (s := s3) h (Frame.load h v f3) 3 (by decide) pc3 (read 1 (argReg 1) 0) (decf3 _ _)
  have inp3 := Frame.loadInput (base := a.node) v f3 (by simpa only [w] using he.nodeFit) (by intro q hq; exact .inr (.inl (by rw [w];exact hq)))
  let s4 := (put s3 1 (addr (index m a))).advancePC
  have st3 : Seq e s3 s4 ⟨pcAt e 3,low false e,[⟨false,addr a.node,8⟩],none⟩ 0 := by
    apply one (s := s3) pr.run fe3 rfl 0 rfl (regStep e.prog s3 1 _ _ g1 inp3.1 inp3.2)
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc3,pr.sp,?_,rfl⟩
    change [DataAccess.mk false (get s3 1 + 0#64) 8] = _
    rw [BitVec.add_zero,show get s3 1 = addr a.node from g1]
  have kept4 : ∀ r, 18 ≤ r → r ≤ 28 → get s4 r = get e.state r := fun r lo hi => (regKeep lo hi 1 (by decide) s3 _).trans (kept3 r lo hi)
  have f4 := f3
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3) pc3
  have fe4 := fetch (s := s4) h (Frame.load h v f4) 4 (by decide) pc4 (read 2 (argReg 2) 0) (decf4 _ _)
  have inp4 := Frame.loadInput (base := a.slot) v f4 (he.slotFit) (fun _ hq => .inr (.inr hq))
  let s5 := (put s4 2 (addr (target m a))).advancePC
  have st4 : Seq e s4 s5 ⟨pcAt e 4,low false e,[⟨false,addr a.slot,8⟩],none⟩ 0 := by
    apply one (s := s4) pr.run fe4 rfl 0 rfl (regStep e.prog s4 2 _ _ g2 inp4.1 inp4.2)
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc4,pr.sp,?_,rfl⟩
    change [DataAccess.mk false (get s4 2 + 0#64) 8] = _
    rw [BitVec.add_zero,show get s4 2 = addr a.slot from g2]
  have kept5 : ∀ r, 18 ≤ r → r ≤ 28 → get s5 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s4 _).trans (kept4 r lo hi)
  have f5 := f4
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := s4) pc4
  have fe5 := fetch (s := s5) h (Frame.load h v f5) 5 (by decide) pc5 (write 1 .sp 16) (decf5 _ _)
  let s6 := (s5.setMem (s5.mem.write64 ((low false e) + addr 16) (addr (index m a)))).advancePC
  have st5 : Seq e s5 s6 ⟨pcAt e 5,low false e,[⟨true,low false e + addr 16,8⟩],none⟩ 0 := by
    apply one (s := s5) pr.run fe5 rfl 0 rfl (strStep e.prog s5 1 16 (low false e) (addr (index m a)) al pr.sp rfl (f5.canWrite v 16 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc5,pr.sp,by dsimp only [dataAccesses,write,evalAddrMode,State.readReg64];rw [show s5.sp = low false e from pr.sp];rfl,rfl⟩
  have kept6 : ∀ r, 18 ≤ r → r ≤ 28 → get s6 r = get e.state r := kept5
  have f6 := (f5.write v 16 (by decide) (addr (index m a)) (by simp [depth]))
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := s5) pc5
  refine ⟨s6,pc6,pr.run,pr.sp,pr.x0,rfl,rfl,kept6,pr.fp,f6,?_⟩
  intro f l walk
  exact pr.lift _ _ (st3 _ _ (st4 _ _ (st5 _ _ (walk))))

structure Part9 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) : Prop where
  pc : s.pc = pcAt e 9
  run : s.status = .Running
  sp : s.sp = low false e
  x0 : get s 0 = addr a.store
  x1 : get s 1 = addr (index m a)
  x2 : get s 2 = addr (target m a)
  kept : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame false e m s.mem [(32,addr (target m a)),(24,2),(16,addr (index m a)),(56,addr a.out),(8,get e.state 30),(0,get e.state 29)]
  lift : ∀ f l, DWalk e.prog e.mkEvent 0 s f l →
    DWalk e.prog e.mkEvent 0 e.state f ((before false e a c).take 9 ++ l)

theorem part9 (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a) :
    ∃ s, Part9 e m a c s := by
  obtain ⟨s6,pr⟩ := part6 h v he
  have kept6 := pr.kept
  have pc6 := pr.pc
  have f6 := pr.cells
  have al : s6.sp.toNat % 16 = 0 := by rw [pr.sp]; exact lowAligned v
  have fe6 := fetch (s := s6) h (Frame.load h v f6) 6 (by decide) pc6 (pending) (decf6 _ _)
  let s7 := (put s6 7 2).advancePC
  have st6 : Seq e s6 s7 ⟨pcAt e 6,low false e,[],none⟩ 0 := by
    apply one (s := s6) pr.run fe6 rfl 0 rfl (lantern_app_store_slot.movZStep e.prog s6 7 2)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc6,pr.sp,rfl,rfl⟩
  have kept7 : ∀ r, 18 ≤ r → r ≤ 28 → get s7 r = get e.state r := fun r lo hi => (regKeep lo hi 7 (by decide) s6 _).trans (kept6 r lo hi)
  have f7 := f6
  have pc7 : s7.pc = pcAt e 7 := advancePcAt (s := s6) pc6
  have fe7 := fetch (s := s7) h (Frame.load h v f7) 7 (by decide) pc7 (write 7 .sp 24) (decf7 _ _)
  let s8 := (s7.setMem (s7.mem.write64 ((low false e) + addr 24) (2))).advancePC
  have st7 : Seq e s7 s8 ⟨pcAt e 7,low false e,[⟨true,low false e + addr 24,8⟩],none⟩ 0 := by
    apply one (s := s7) pr.run fe7 rfl 0 rfl (strStep e.prog s7 7 24 (low false e) (2) al pr.sp rfl (f7.canWrite v 24 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc7,pr.sp,by dsimp only [dataAccesses,write,evalAddrMode,State.readReg64];rw [show s7.sp = low false e from pr.sp];rfl,rfl⟩
  have kept8 : ∀ r, 18 ≤ r → r ≤ 28 → get s8 r = get e.state r := kept7
  have f8 := (f7.write v 24 (by decide) (2) (by simp [depth]))
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := s7) pc7
  have fe8 := fetch (s := s8) h (Frame.load h v f8) 8 (by decide) pc8 (write 2 .sp 32) (decf8 _ _)
  let s9 := (s8.setMem (s8.mem.write64 ((low false e) + addr 32) (addr (target m a)))).advancePC
  have st8 : Seq e s8 s9 ⟨pcAt e 8,low false e,[⟨true,low false e + addr 32,8⟩],none⟩ 0 := by
    apply one (s := s8) pr.run fe8 rfl 0 rfl (strStep e.prog s8 2 32 (low false e) (addr (target m a)) al pr.sp pr.x2 (f8.canWrite v 32 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc8,pr.sp,by dsimp only [dataAccesses,write,evalAddrMode,State.readReg64];rw [show s8.sp = low false e from pr.sp];rfl,rfl⟩
  have kept9 : ∀ r, 18 ≤ r → r ≤ 28 → get s9 r = get e.state r := kept8
  have f9 := (f8.write v 32 (by decide) (addr (target m a)) (by simp [depth]))
  have pc9 : s9.pc = pcAt e 9 := advancePcAt (s := s8) pc8
  refine ⟨s9,pc9,pr.run,pr.sp,pr.x0,pr.x1,pr.x2,kept9,pr.fp,f9,?_⟩
  intro f l walk
  exact pr.lift _ _ (st6 _ _ (st7 _ _ (st8 _ _ (walk))))

theorem beginfalse (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a) :
    ∃ s, Pre false e m a c s := by
  obtain ⟨s9,pr⟩ := part9 h v he
  have kept9 := pr.kept
  have pc9 := pr.pc
  have f9 := pr.cells
  have fe9 := fetch (s := s9) h (Frame.load h v f9) 9 (by decide) pc9 (ptr 1 16) (decf9 _ _)
  let s10 := (put s9 1 (s9.sp + addr 16)).advancePC
  have st9 : Seq e s9 s10 ⟨pcAt e 9,low false e,[],none⟩ 0 := by
    apply one (s := s9) pr.run fe9 rfl 0 rfl (ptr1 e.prog s9)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc9,pr.sp,rfl,rfl⟩
  have kept10 : ∀ r, 18 ≤ r → r ≤ 28 → get s10 r = get e.state r := fun r lo hi => (regKeep lo hi 1 (by decide) s9 _).trans (kept9 r lo hi)
  have f10 := f9
  have pc10 : s10.pc = pcAt e 10 := advancePcAt (s := s9) pc9
  have fe10 := fetch (s := s10) h (Frame.load h v f10) 10 (by decide) pc10 (ptr 2 32) (decf10 _ _)
  let s11 := (put s10 2 (s10.sp + addr 32)).advancePC
  have st10 : Seq e s10 s11 ⟨pcAt e 10,low false e,[],none⟩ 0 := by
    apply one (s := s10) pr.run fe10 rfl 0 rfl (ptr2 e.prog s10)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc10,pr.sp,rfl,rfl⟩
  have kept11 : ∀ r, 18 ≤ r → r ≤ 28 → get s11 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s10 _).trans (kept10 r lo hi)
  have f11 := f10
  have pc11 : s11.pc = pcAt e 11 := advancePcAt (s := s10) pc10
  have fe11 := fetch (s := s11) h (Frame.load h v f11) 11 (by decide) pc11 (ptr 3 40) (decf11 _ _)
  let s12 := (put s11 3 (s11.sp + addr 40)).advancePC
  have st11 : Seq e s11 s12 ⟨pcAt e 11,low false e,[],none⟩ 0 := by
    apply one (s := s11) pr.run fe11 rfl 0 rfl (ptr3 e.prog s11)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc11,pr.sp,rfl,rfl⟩
  have kept12 : ∀ r, 18 ≤ r → r ≤ 28 → get s12 r = get e.state r := fun r lo hi => (regKeep lo hi 3 (by decide) s11 _).trans (kept11 r lo hi)
  have f12 := f11
  have pc12 : s12.pc = pcAt e 12 := advancePcAt (s := s11) pc11
  have fe12 := fetch (s := s12) h (Frame.load h v f12) 12 (by decide) pc12 (call false e.base c) (decf12 _ _)
  let s13 := (put s12 30 (pcAt e 13)).setPC c
  have st12 : Seq e s12 s13 ⟨pcAt e 12,low false e,[],some c⟩ 1 := by
    apply one (s := s12) pr.run fe12 rfl 1 rfl (jump h s12 pc12)
    exact jumpObs h s12 pc12 pr.sp
  have kept13 : ∀ r, 18 ≤ r → r ≤ 28 → get s13 r = get e.state r := fun r lo hi => (regKeep lo hi 30 (by decide) s12 _).trans (kept12 r lo hi)
  have f13 := f12
  refine ⟨s13,rfl,pr.run,pr.sp,pr.x0,?_,?_,?_,rfl,kept13,pr.fp,f13,?_⟩
  · simp only [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)]
    change s9.sp + addr 16 = _; rw [pr.sp]; exact (address (low false e) 16).symm
  · simp only [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)]
    change s9.sp + addr 32 = _; rw [pr.sp]; exact (address (low false e) 32).symm
  · simp only [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)]
    change s9.sp + addr 40 = _; rw [pr.sp]; exact (address (low false e) 40).symm
  · intro f l walk
    exact pr.lift _ _ (st9 _ _ (st10 _ _ (st11 _ _ (st12 _ _ walk))))

end Lantern.Proofs.ARM64.GetAncestor
