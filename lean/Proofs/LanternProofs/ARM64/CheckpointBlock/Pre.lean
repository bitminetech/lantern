import LanternProofs.ARM64.CheckpointBlock.Scale


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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
  [⟨pcAt e 0,e.state.sp,[⟨true,low g e + addr 0,8⟩,⟨true,low g e + addr 8,8⟩],none⟩,
   ⟨pcAt e 1,low g e,[],none⟩,
   ⟨pcAt e 2,low g e,[⟨false,addr a.slot,8⟩],none⟩,
   ⟨pcAt e 3,low g e,[],none⟩,
   ⟨pcAt e 4,low g e,[],none⟩,
   ⟨pcAt e 5,low g e,[],none⟩,
   ⟨pcAt e 6,low g e,[⟨true,low g e + addr 16,8⟩],none⟩,
   ⟨pcAt e 7,low g e,[],none⟩,
   ⟨pcAt e 8,low g e,[],some c⟩]

def early (g : Bool) (e : Contract.Env) (a : Args) : List Event :=
  [⟨pcAt e 0,e.state.sp,[⟨true,low g e + addr 0,8⟩,⟨true,low g e + addr 8,8⟩],none⟩,
   ⟨pcAt e 1,low g e,[],none⟩,
   ⟨pcAt e 2,low g e,[⟨false,addr a.slot,8⟩],none⟩,
   ⟨pcAt e 3,low g e,[],none⟩,
   ⟨pcAt e 4,low g e,[],none⟩,
   ⟨pcAt e 11,low g e,[],none⟩]

structure Bad (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  pc : s.pc = pcAt e 12
  run : s.status = .Running
  sp : s.sp = low g e
  status : get s 0 = 4
  kept : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame g e m s.mem (saved e)
  lift : ∀ f l, DWalk e.prog e.mkEvent 0 s f l →
    DWalk e.prog e.mkEvent 0 e.state f (early g e a ++ l)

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


structure Prefix (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) : Prop where
  pc : s.pc = pcAt e 3
  run : s.status = .Running
  sp : s.sp = low g e
  x0 : get s 0 = addr a.store
  x1 : get s 1 = addr a.node
  x2 : get s 2 = addr (target m a)
  x3 : get s 3 = addr a.out
  kept : ∀ r, 18 ≤ r → r ≤ 28 → get s r = get e.state r
  fp : Lantern.ARM64.Ancestor.floatingState s = Lantern.ARM64.Ancestor.floatingState e.state
  cells : Frame g e m s.mem (saved e)
  lift : ∀ f l, DWalk e.prog e.mkEvent 0 s f l →
    DWalk e.prog e.mkEvent 0 e.state f ((before g e a c).take 3 ++ l)

theorem starttrue (h : Layout true e a c) (v : Valid true e m a) (he : Entry m a)
    : ∃ s, Prefix true e m a c s := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,h.entry,pcAt] using v.pc
  have f0 := Frame.start v
  have g0 : get s0 0 = addr a.store := v.argRegs 0 (by simp [argsList])
  have g1 : get s0 1 = addr a.node := v.argRegs 1 (by simp [argsList])
  have g2 : get s0 2 = addr a.slot := v.argRegs 2 (by simp [argsList])
  have g3 : get s0 3 = addr a.out := v.argRegs 3 (by simp [argsList])
  have kept0 (r : Nat) (_lo : 18 ≤ r) (_hi : r ≤ 28) : get s0 r = get e.state r := rfl
  have al := lowAligned v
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
  have fe2 := fetch (s := s2) h (Frame.load h v f2) 2 (by decide) pc2 (read 2 (argReg 2) 0) (dect2 _ _)
  have inp2 := Frame.loadInput (base := a.slot) v f2 (he.slotFit) (fun _ hq => .inr (.inr hq))
  let s3 := (put s2 2 (addr (target m a))).advancePC
  have st2 : Seq e s2 s3 ⟨pcAt e 2,low true e,[⟨false,addr a.slot,8⟩],none⟩ 0 := by
    apply one (s := s2) v.running fe2 rfl 0 rfl (regStep e.prog s2 2 _ _ g2 inp2.1 inp2.2)
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc2,rfl,?_,rfl⟩
    change [DataAccess.mk false (get s2 2 + 0#64) 8] = _
    rw [BitVec.add_zero,show get s2 2 = addr a.slot from g2]
  have kept3 : ∀ r, 18 ≤ r → r ≤ 28 → get s3 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s2 _).trans (kept2 r lo hi)
  have f3 := f2
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := s2) pc2
  refine ⟨s3,pc3,v.running,rfl,g0,g1,rfl,g3,kept3,rfl,f3,?_⟩
  intro f l walk
  exact st0 _ _ (st1 _ _ (st2 _ _ walk))

theorem begintrue (h : Layout true e a c) (v : Valid true e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ s, Pre true e m a c s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  obtain ⟨s3,pr⟩ := starttrue h v he
  have f3 := pr.cells
  have kept3 := pr.kept
  have pc3 := pr.pc
  have al : s3.sp.toNat % 16 = 0 := by rw [pr.sp];exact lowAligned v
  have fe3 := fetch (s := s3) h (Frame.load h v f3) 3 (by decide) pc3 (upper a.preset) (by rw [ep];exact dect3 _ _)
  let s4 := (put s3 4 (addr (high m a))).advancePC
  have st3 : Seq e s3 s4 ⟨pcAt e 3,low true e,[],none⟩ 0 := by
    apply one (s := s3) pr.run fe3 rfl 0 rfl (by dsimp only [s4];rw [stepUpper,pr.x2,highWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc3,pr.sp,rfl,rfl⟩
  have kept4 : ∀ r, 18 ≤ r → r ≤ 28 → get s4 r = get e.state r := fun r lo hi => (regKeep lo hi 4 (by decide) s3 _).trans (kept3 r lo hi)
  have f4 := f3
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3) pc3
  have fe4 := fetch (s := s4) h (Frame.load h v f4) 4 (by decide) pc4 (branch) (dect4 _ _)
  let s5 := s4.advancePC
  have st4 : Seq e s4 s5 ⟨pcAt e 4,low true e,[],none⟩ 0 := by
    apply one (s := s4) pr.run fe4 rfl 0 rfl (branchOK _ _ (show get s4 4 = 0 by change addr (high m a) = 0;rw [test];rfl))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc4,pr.sp,rfl,rfl⟩
  have kept5 : ∀ r, 18 ≤ r → r ≤ 28 → get s5 r = get e.state r := kept4
  have f5 := f4
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := s4) pc4
  have fe5 := fetch (s := s5) h (Frame.load h v f5) 5 (by decide) pc5 (lower a.preset) (by rw [ep];exact dect5 _ _)
  let s6 := (put s5 2 (addr (scaled m a))).advancePC
  have st5 : Seq e s5 s6 ⟨pcAt e 5,low true e,[],none⟩ 0 := by
    apply one (s := s5) pr.run fe5 rfl 0 rfl (by dsimp only [s6];rw [stepLower,show get s5 2 = addr (target m a) from pr.x2,scaleWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc5,pr.sp,rfl,rfl⟩
  have kept6 : ∀ r, 18 ≤ r → r ≤ 28 → get s6 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s5 _).trans (kept5 r lo hi)
  have f6 := f5
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := s5) pc5
  have fe6 := fetch (s := s6) h (Frame.load h v f6) 6 (by decide) pc6 (write 2 .sp 16) (dect6 _ _)
  let s7 := (s6.setMem (s6.mem.write64 ((low true e) + addr 16) (addr (scaled m a)))).advancePC
  have st6 : Seq e s6 s7 ⟨pcAt e 6,low true e,[⟨true,low true e + addr 16,8⟩],none⟩ 0 := by
    apply one (s := s6) pr.run fe6 rfl 0 rfl (strStep e.prog s6 2 16 (low true e) (addr (scaled m a)) al pr.sp rfl (f6.canWrite v 16 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc6,pr.sp,by dsimp only [dataAccesses,write,evalAddrMode,State.readReg64];rw [show s6.sp = low true e from pr.sp];rfl,rfl⟩
  have kept7 : ∀ r, 18 ≤ r → r ≤ 28 → get s7 r = get e.state r := kept6
  have f7 := (f6.write v 16 (by decide) (addr (scaled m a)) (by intro x hx;simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> simp [depth]))
  have pc7 : s7.pc = pcAt e 7 := advancePcAt (s := s6) pc6
  have fe7 := fetch (s := s7) h (Frame.load h v f7) 7 (by decide) pc7 (ptr 2 16) (dect7 _ _)
  let s8 := (put s7 2 (s7.sp + addr 16)).advancePC
  have st7 : Seq e s7 s8 ⟨pcAt e 7,low true e,[],none⟩ 0 := by
    apply one (s := s7) pr.run fe7 rfl 0 rfl (ptr2 e.prog s7)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc7,pr.sp,rfl,rfl⟩
  have kept8 : ∀ r, 18 ≤ r → r ≤ 28 → get s8 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s7 _).trans (kept7 r lo hi)
  have f8 := f7
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := s7) pc7
  have fe8 := fetch (s := s8) h (Frame.load h v f8) 8 (by decide) pc8 (call true e.base c) (dect8 _ _)
  let s9 := (put s8 30 (pcAt e 9)).setPC c
  have st8 : Seq e s8 s9 ⟨pcAt e 8,low true e,[],some c⟩ 1 := by
    apply one (s := s8) pr.run fe8 rfl 1 rfl (jump h s8 pc8)
    exact jumpObs h s8 pc8 pr.sp
  have kept9 : ∀ r, 18 ≤ r → r ≤ 28 → get s9 r = get e.state r := fun r lo hi => (regKeep lo hi 30 (by decide) s8 _).trans (kept8 r lo hi)
  have f9 := f8
  refine ⟨s9,rfl,pr.run,pr.sp,pr.x0,pr.x1,by change s7.sp + addr 16 = _; rw [show s7.sp = low true e from pr.sp];exact (address (low true e) 16).symm,pr.x3,rfl,kept9,pr.fp,f9,?_⟩
  intro f l walk
  exact pr.lift _ _ (st3 _ _ (st4 _ _ (st5 _ _ (st6 _ _ (st7 _ _ (st8 _ _ (walk)))))))

theorem overtrue (h : Layout true e a c) (v : Valid true e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ s, Bad true e m a s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  obtain ⟨s3,pr⟩ := starttrue h v he
  have f3 := pr.cells
  have kept3 := pr.kept
  have pc3 := pr.pc
  have al : s3.sp.toNat % 16 = 0 := by rw [pr.sp];exact lowAligned v
  have fe3 := fetch (s := s3) h (Frame.load h v f3) 3 (by decide) pc3 (upper a.preset) (by rw [ep];exact dect3 _ _)
  let s4 := (put s3 4 (addr (high m a))).advancePC
  have st3 : Seq e s3 s4 ⟨pcAt e 3,low true e,[],none⟩ 0 := by
    apply one (s := s3) pr.run fe3 rfl 0 rfl (by dsimp only [s4];rw [stepUpper,pr.x2,highWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc3,pr.sp,rfl,rfl⟩
  have kept4 : ∀ r, 18 ≤ r → r ≤ 28 → get s4 r = get e.state r := fun r lo hi => (regKeep lo hi 4 (by decide) s3 _).trans (kept3 r lo hi)
  have f4 := f3
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3) pc3
  have fe4 := fetch (s := s4) h (Frame.load h v f4) 4 (by decide) pc4 (branch) (dect4 _ _)
  let s5 := s4.setPC (s4.pc+28)
  have st4 : Seq e s4 s5 ⟨pcAt e 4,low true e,[],none⟩ 0 := by
    apply one (s := s4) pr.run fe4 rfl 0 rfl (branchOver _ _ (show get s4 4 ≠ 0 from highNe test))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc4,pr.sp,rfl,rfl⟩
  have kept5 : ∀ r, 18 ≤ r → r ≤ 28 → get s5 r = get e.state r := kept4
  have f5 := f4
  have pc5 : s5.pc = pcAt e 11 := by change s4.pc + 28 = _; rw [pc4,pcAt,pcAt,BitVec.add_assoc];rfl
  have fe5 := fetch (s := s5) h (Frame.load h v f5) 11 (by decide) pc5 (failCode) (dect11 _ _)
  let s6 := (put s5 0 4).advancePC
  have st5 : Seq e s5 s6 ⟨pcAt e 11,low true e,[],none⟩ 0 := by
    apply one (s := s5) pr.run fe5 rfl 0 rfl (stepFail _ _)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc5,pr.sp,rfl,rfl⟩
  have kept6 : ∀ r, 18 ≤ r → r ≤ 28 → get s6 r = get e.state r := fun r lo hi => (regKeep lo hi 0 (by decide) s5 _).trans (kept5 r lo hi)
  have f6 := f5
  have pc6 : s6.pc = pcAt e 12 := advancePcAt (s := s5) pc5
  refine ⟨s6,pc6,pr.run,pr.sp,rfl,kept6,pr.fp,f6,?_⟩
  intro f l walk
  exact pr.lift _ _ (st3 _ _ (st4 _ _ (st5 _ _ (walk))))

theorem startfalse (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a)
    : ∃ s, Prefix false e m a c s := by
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
  have fe2 := fetch (s := s2) h (Frame.load h v f2) 2 (by decide) pc2 (read 2 (argReg 2) 0) (decf2 _ _)
  have inp2 := Frame.loadInput (base := a.slot) v f2 (he.slotFit) (fun _ hq => .inr (.inr hq))
  let s3 := (put s2 2 (addr (target m a))).advancePC
  have st2 : Seq e s2 s3 ⟨pcAt e 2,low false e,[⟨false,addr a.slot,8⟩],none⟩ 0 := by
    apply one (s := s2) v.running fe2 rfl 0 rfl (regStep e.prog s2 2 _ _ g2 inp2.1 inp2.2)
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc2,rfl,?_,rfl⟩
    change [DataAccess.mk false (get s2 2 + 0#64) 8] = _
    rw [BitVec.add_zero,show get s2 2 = addr a.slot from g2]
  have kept3 : ∀ r, 18 ≤ r → r ≤ 28 → get s3 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s2 _).trans (kept2 r lo hi)
  have f3 := f2
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := s2) pc2
  refine ⟨s3,pc3,v.running,rfl,g0,g1,rfl,g3,kept3,rfl,f3,?_⟩
  intro f l walk
  exact st0 _ _ (st1 _ _ (st2 _ _ walk))

theorem beginfalse (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ s, Pre false e m a c s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  obtain ⟨s3,pr⟩ := startfalse h v he
  have f3 := pr.cells
  have kept3 := pr.kept
  have pc3 := pr.pc
  have al : s3.sp.toNat % 16 = 0 := by rw [pr.sp];exact lowAligned v
  have fe3 := fetch (s := s3) h (Frame.load h v f3) 3 (by decide) pc3 (upper a.preset) (by rw [ep];exact decf3 _ _)
  let s4 := (put s3 4 (addr (high m a))).advancePC
  have st3 : Seq e s3 s4 ⟨pcAt e 3,low false e,[],none⟩ 0 := by
    apply one (s := s3) pr.run fe3 rfl 0 rfl (by dsimp only [s4];rw [stepUpper,pr.x2,highWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc3,pr.sp,rfl,rfl⟩
  have kept4 : ∀ r, 18 ≤ r → r ≤ 28 → get s4 r = get e.state r := fun r lo hi => (regKeep lo hi 4 (by decide) s3 _).trans (kept3 r lo hi)
  have f4 := f3
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3) pc3
  have fe4 := fetch (s := s4) h (Frame.load h v f4) 4 (by decide) pc4 (branch) (decf4 _ _)
  let s5 := s4.advancePC
  have st4 : Seq e s4 s5 ⟨pcAt e 4,low false e,[],none⟩ 0 := by
    apply one (s := s4) pr.run fe4 rfl 0 rfl (branchOK _ _ (show get s4 4 = 0 by change addr (high m a) = 0;rw [test];rfl))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc4,pr.sp,rfl,rfl⟩
  have kept5 : ∀ r, 18 ≤ r → r ≤ 28 → get s5 r = get e.state r := kept4
  have f5 := f4
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := s4) pc4
  have fe5 := fetch (s := s5) h (Frame.load h v f5) 5 (by decide) pc5 (lower a.preset) (by rw [ep];exact decf5 _ _)
  let s6 := (put s5 2 (addr (scaled m a))).advancePC
  have st5 : Seq e s5 s6 ⟨pcAt e 5,low false e,[],none⟩ 0 := by
    apply one (s := s5) pr.run fe5 rfl 0 rfl (by dsimp only [s6];rw [stepLower,show get s5 2 = addr (target m a) from pr.x2,scaleWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc5,pr.sp,rfl,rfl⟩
  have kept6 : ∀ r, 18 ≤ r → r ≤ 28 → get s6 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s5 _).trans (kept5 r lo hi)
  have f6 := f5
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := s5) pc5
  have fe6 := fetch (s := s6) h (Frame.load h v f6) 6 (by decide) pc6 (write 2 .sp 16) (decf6 _ _)
  let s7 := (s6.setMem (s6.mem.write64 ((low false e) + addr 16) (addr (scaled m a)))).advancePC
  have st6 : Seq e s6 s7 ⟨pcAt e 6,low false e,[⟨true,low false e + addr 16,8⟩],none⟩ 0 := by
    apply one (s := s6) pr.run fe6 rfl 0 rfl (strStep e.prog s6 2 16 (low false e) (addr (scaled m a)) al pr.sp rfl (f6.canWrite v 16 (by decide)))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc6,pr.sp,by dsimp only [dataAccesses,write,evalAddrMode,State.readReg64];rw [show s6.sp = low false e from pr.sp];rfl,rfl⟩
  have kept7 : ∀ r, 18 ≤ r → r ≤ 28 → get s7 r = get e.state r := kept6
  have f7 := (f6.write v 16 (by decide) (addr (scaled m a)) (by intro x hx;simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> simp [depth]))
  have pc7 : s7.pc = pcAt e 7 := advancePcAt (s := s6) pc6
  have fe7 := fetch (s := s7) h (Frame.load h v f7) 7 (by decide) pc7 (ptr 2 16) (decf7 _ _)
  let s8 := (put s7 2 (s7.sp + addr 16)).advancePC
  have st7 : Seq e s7 s8 ⟨pcAt e 7,low false e,[],none⟩ 0 := by
    apply one (s := s7) pr.run fe7 rfl 0 rfl (ptr2 e.prog s7)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc7,pr.sp,rfl,rfl⟩
  have kept8 : ∀ r, 18 ≤ r → r ≤ 28 → get s8 r = get e.state r := fun r lo hi => (regKeep lo hi 2 (by decide) s7 _).trans (kept7 r lo hi)
  have f8 := f7
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := s7) pc7
  have fe8 := fetch (s := s8) h (Frame.load h v f8) 8 (by decide) pc8 (call false e.base c) (decf8 _ _)
  let s9 := (put s8 30 (pcAt e 9)).setPC c
  have st8 : Seq e s8 s9 ⟨pcAt e 8,low false e,[],some c⟩ 1 := by
    apply one (s := s8) pr.run fe8 rfl 1 rfl (jump h s8 pc8)
    exact jumpObs h s8 pc8 pr.sp
  have kept9 : ∀ r, 18 ≤ r → r ≤ 28 → get s9 r = get e.state r := fun r lo hi => (regKeep lo hi 30 (by decide) s8 _).trans (kept8 r lo hi)
  have f9 := f8
  refine ⟨s9,rfl,pr.run,pr.sp,pr.x0,pr.x1,by change s7.sp + addr 16 = _; rw [show s7.sp = low false e from pr.sp];exact (address (low false e) 16).symm,pr.x3,rfl,kept9,pr.fp,f9,?_⟩
  intro f l walk
  exact pr.lift _ _ (st3 _ _ (st4 _ _ (st5 _ _ (st6 _ _ (st7 _ _ (st8 _ _ (walk)))))))

theorem overfalse (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ s, Bad false e m a s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  obtain ⟨s3,pr⟩ := startfalse h v he
  have f3 := pr.cells
  have kept3 := pr.kept
  have pc3 := pr.pc
  have al : s3.sp.toNat % 16 = 0 := by rw [pr.sp];exact lowAligned v
  have fe3 := fetch (s := s3) h (Frame.load h v f3) 3 (by decide) pc3 (upper a.preset) (by rw [ep];exact decf3 _ _)
  let s4 := (put s3 4 (addr (high m a))).advancePC
  have st3 : Seq e s3 s4 ⟨pcAt e 3,low false e,[],none⟩ 0 := by
    apply one (s := s3) pr.run fe3 rfl 0 rfl (by dsimp only [s4];rw [stepUpper,pr.x2,highWord])
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc3,pr.sp,rfl,rfl⟩
  have kept4 : ∀ r, 18 ≤ r → r ≤ 28 → get s4 r = get e.state r := fun r lo hi => (regKeep lo hi 4 (by decide) s3 _).trans (kept3 r lo hi)
  have f4 := f3
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3) pc3
  have fe4 := fetch (s := s4) h (Frame.load h v f4) 4 (by decide) pc4 (branch) (decf4 _ _)
  let s5 := s4.setPC (s4.pc+28)
  have st4 : Seq e s4 s5 ⟨pcAt e 4,low false e,[],none⟩ 0 := by
    apply one (s := s4) pr.run fe4 rfl 0 rfl (branchOver _ _ (show get s4 4 ≠ 0 from highNe test))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc4,pr.sp,rfl,rfl⟩
  have kept5 : ∀ r, 18 ≤ r → r ≤ 28 → get s5 r = get e.state r := kept4
  have f5 := f4
  have pc5 : s5.pc = pcAt e 11 := by change s4.pc + 28 = _; rw [pc4,pcAt,pcAt,BitVec.add_assoc];rfl
  have fe5 := fetch (s := s5) h (Frame.load h v f5) 11 (by decide) pc5 (failCode) (decf11 _ _)
  let s6 := (put s5 0 4).advancePC
  have st5 : Seq e s5 s6 ⟨pcAt e 11,low false e,[],none⟩ 0 := by
    apply one (s := s5) pr.run fe5 rfl 0 rfl (stepFail _ _)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc5,pr.sp,rfl,rfl⟩
  have kept6 : ∀ r, 18 ≤ r → r ≤ 28 → get s6 r = get e.state r := fun r lo hi => (regKeep lo hi 0 (by decide) s5 _).trans (kept5 r lo hi)
  have f6 := f5
  have pc6 : s6.pc = pcAt e 12 := advancePcAt (s := s5) pc5
  refine ⟨s6,pc6,pr.run,pr.sp,rfl,kept6,pr.fp,f6,?_⟩
  intro f l walk
  exact pr.lift _ _ (st3 _ _ (st4 _ _ (st5 _ _ (walk))))

end Lantern.Proofs.ARM64.CheckpointBlock
