import LanternProofs.RISCV64.SeenFindKey.Replay

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

structure Row (e : Env) (a : Args) (m : Lantern.Reference.Memory) (h : Addr)
    (k : Nat) (u : SailMachine) (s : CPU) : Prop where
  live : Ready e a.preset k u s
  mem : s.mem = m
  keys : s.reg 10 = addr (SeenProbe.keys m a) - 32#64
  key : s.reg 11 = addr a.key
  out : s.reg 12 = addr a.out
  ix : s.reg 15 = h
  mask : s.reg 6 = SeenProbe.mask m a
  table : s.reg 13 = addr (SeenProbe.table m a)

theorem wordAtPtr (ha : admitted e m a) (hs : s.mem = m) (r : Reg) (b w n : Nat)
    (ptr : s.reg r = addr b) (aln : n%8 = 0) (hn : n+8 ≤ w)
    (hf : Fits b w) (hal : b%8 = 0) (ram : RAMWindow (addr b) w)
    (allow : ∀ q, Within b w q → Readable a q) :
    s.reg r + addr n = addr (b+n) ∧ RAMWindow (s.reg r + addr n) 8 ∧
    (s.reg r + addr n).toNat % 8 = 0 ∧ canReadSpan e.canRead (s.reg r + addr n) 8 = true ∧
    read64Mem s.mem (s.reg r + addr n) = addr (u64At m (b+n)) := by
  rw [ptr,← BitVec.ofNat_add]
  unfold Fits at hf
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rw [BitVec.ofNat_add];exact ram.offset hn
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b+n < 2^64)];omega
  · exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (allow _ (cwWithin hf hn hj)))
  · rw [read64Mem_eq_ofNat_u64At s.mem _ (by unfold Fits;omega),hs]

def introLog (e : Env) (a : Args) :=
  [quiet e 0,
   quiet e 4,
   readLog e 8 (a.key+0),
   quiet e 10,
   readLog e 14 (a.key+24),
   quiet e 16,
   quiet e 18,
   readLog e 22 (a.key+16),
   quiet e 24,
   quiet e 26,
   readLog e 30 (a.key+8),
   quiet e 32,
   quiet e 34,
   quiet e 38,
   readLog e 42 (a.seen+88),
   quiet e 46,
   readLog e 48 (a.seen+80),
   quiet e 50,
   readLog e 52 (a.seen+8),
   quiet e 54,
   quiet e 56]


theorem digest10 (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u s, Ready e a.preset 10 u s ∧ s.mem = m ∧ s.reg 10 = addr a.seen ∧
      s.reg 11 = addr a.key ∧ s.reg 12 = addr a.out ∧ s.reg 5 = 0xffffffff9e3779b1#64 ∧
      s.reg 15 = addr (u64At m (a.key+0)) ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (quiet e 0 :: quiet e 4 :: readLog e 8 (a.key+0) :: l) := by
  have h := ha.2.1
  let s0 := e.cpu
  let u0 := e.sail
  have ag0 : StateAgrees e.canRead u0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard u0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 u0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.seen := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.key := h.argRegs 1 (by simp [argsList])


  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])

  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  obtain ⟨u4,f0,H4⟩ := setReg (s := s0) H0 (by decide)
    (by cases a.preset <;> decide) i0 (by cases a.preset <;> decide) (decode0 _ _ H0.board)
    (retire0 _ _ H0.agree H0.board) rfl 5 (0xffffffff9e378000#64) (by decide) (rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (0xffffffff9e378000#64)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide)
    (by cases a.preset <;> decide) i4 (by cases a.preset <;> decide) (decode4 _ _ H4.board)
    (retireAddi _ _ H4.agree H4.board _ _ _) rfl 5 (0xffffffff9e3779b1#64) (by decide) (by change cpuPut (cpuAdvance s4 4) 5 (s4.reg 5 + 0xfffffffffffff9b1#64) = _;rw [show s4.reg 5 = 0xffffffff9e378000#64 by simp (config := {decide := true}) only [s4,putSelf]];rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (0xffffffff9e3779b1#64)
  have argAt8 : s8.reg 11 = addr a.key := by simp (config := {decide := true}) only [s8,s4,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr8,win8,al8,can8,val8⟩ := wordAtPtr ha (s := s8) mem 11 a.key 32 0 argAt8
    (by decide) (by omega) he.keyFit he.keyAligned ha.2.2.2.1 (fun _ => Or.inr)
  obtain ⟨u10,f8,H10⟩ := setShort (s := s8) H8 (by decide) (by cases a.preset <;> decide) i8
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retire8 _ _ H8.agree H8.board win8 al8 can8) rfl 15 (addr (u64At m (a.key+0))) (by decide) (by
      change cpuPut (cpuAdvance s8 2) 15 (read64Mem s8.mem (s8.reg 11 + addr 0)) = _
      rw [val8])
    (ev := readLog e 8 (a.key+0)) (Event.mk.injEq .. |>.mpr
      ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr8,rfl⟩)
  let s10 := cpuPut (cpuAdvance s8 2) 15 (addr (u64At m (a.key+0)))
  refine ⟨u10,s10,H10,mem,?_,?_,?_,?_,?_,fun _ run => f0.pre (f4.pre (f8.pre (run)))⟩
  all_goals simp (config := {decide := true}) only [s10,s8,s4,arg0,arg1,arg2,putOther,putSelf] <;> rfl

theorem digest18 (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u s, Ready e a.preset 18 u s ∧ s.mem = m ∧ s.reg 10 = addr a.seen ∧
      s.reg 11 = addr a.key ∧ s.reg 12 = addr a.out ∧ s.reg 5 = 0xffffffff9e3779b1#64 ∧
      s.reg 15 = (addr (u64At m (a.key+0)) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+24))) ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (quiet e 0 :: quiet e 4 :: readLog e 8 (a.key+0) :: quiet e 10 :: readLog e 14 (a.key+24) :: quiet e 16 :: l) := by
  obtain ⟨u10,s10,H10,mem,arg0,arg1,arg2,mul,prev,pre⟩ := digest10 he ha
  obtain ⟨u14,f10,H14⟩ := setReg (s := s10) H10 (by decide)
    (by cases a.preset <;> decide) i10 (by cases a.preset <;> decide) (decode10 _ _ H10.board)
    (retire10 _ _ H10.agree H10.board) rfl 15 (s10.reg 15 * s10.reg 5) (by decide) (by change cpuPut (cpuAdvance s10 4) 15 (mult_to_bits_half .Signed .Signed (s10.reg 15) (s10.reg 5) .Low) = _; rw [mulLowExact])
    (ev := quiet e 10) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  let s14 := cpuPut (cpuAdvance s10 4) 15 (s10.reg 15 * s10.reg 5)
  have argAt14 : s14.reg 11 = addr a.key := by simp (config := {decide := true}) only [s14,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr14,win14,al14,can14,val14⟩ := wordAtPtr ha (s := s14) mem 11 a.key 32 24 argAt14
    (by decide) (by omega) he.keyFit he.keyAligned ha.2.2.2.1 (fun _ => Or.inr)
  obtain ⟨u16,f14,H16⟩ := setShort (s := s14) H14 (by decide) (by cases a.preset <;> decide) i14
    (by cases a.preset <;> decide) (decode14 _ _ H14.board)
    (retire14 _ _ H14.agree H14.board win14 al14 can14) rfl 13 (addr (u64At m (a.key+24))) (by decide) (by
      change cpuPut (cpuAdvance s14 2) 13 (read64Mem s14.mem (s14.reg 11 + addr 24)) = _
      rw [val14])
    (ev := readLog e 14 (a.key+24)) (Event.mk.injEq .. |>.mpr
      ⟨H14.pc,H14.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr14,rfl⟩)
  let s16 := cpuPut (cpuAdvance s14 2) 13 (addr (u64At m (a.key+24)))
  obtain ⟨u18,f16,H18⟩ := setShort (s := s16) H16 (by decide)
    (by cases a.preset <;> decide) i16 (by cases a.preset <;> decide) (decode16 _ _ H16.board)
    (retire16 _ _ H16.agree H16.board) rfl 15 (s16.reg 15 + s16.reg 13) (by decide) (rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s16 2) 15 (s16.reg 15 + s16.reg 13)
  refine ⟨u18,s18,H18,mem,?_,?_,?_,?_,?_,fun _ run => pre _ (f10.pre (f14.pre (f16.pre (run))))⟩
  all_goals simp (config := {decide := true}) only [s18,s16,s14,arg0,arg1,arg2,mul,prev,putOther,putSelf] <;> rfl

theorem digest26 (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u s, Ready e a.preset 26 u s ∧ s.mem = m ∧ s.reg 10 = addr a.seen ∧
      s.reg 11 = addr a.key ∧ s.reg 12 = addr a.out ∧ s.reg 5 = 0xffffffff9e3779b1#64 ∧
      s.reg 15 = ((addr (u64At m (a.key+0)) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+24))) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+16))) ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (quiet e 0 :: quiet e 4 :: readLog e 8 (a.key+0) :: quiet e 10 :: readLog e 14 (a.key+24) :: quiet e 16 :: quiet e 18 :: readLog e 22 (a.key+16) :: quiet e 24 :: l) := by
  obtain ⟨u18,s18,H18,mem,arg0,arg1,arg2,mul,prev,pre⟩ := digest18 he ha
  obtain ⟨u22,f18,H22⟩ := setReg (s := s18) H18 (by decide)
    (by cases a.preset <;> decide) i18 (by cases a.preset <;> decide) (decode18 _ _ H18.board)
    (retire18 _ _ H18.agree H18.board) rfl 15 (s18.reg 15 * s18.reg 5) (by decide) (by change cpuPut (cpuAdvance s18 4) 15 (mult_to_bits_half .Signed .Signed (s18.reg 15) (s18.reg 5) .Low) = _; rw [mulLowExact])
    (ev := quiet e 18) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  let s22 := cpuPut (cpuAdvance s18 4) 15 (s18.reg 15 * s18.reg 5)
  have argAt22 : s22.reg 11 = addr a.key := by simp (config := {decide := true}) only [s22,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr22,win22,al22,can22,val22⟩ := wordAtPtr ha (s := s22) mem 11 a.key 32 16 argAt22
    (by decide) (by omega) he.keyFit he.keyAligned ha.2.2.2.1 (fun _ => Or.inr)
  obtain ⟨u24,f22,H24⟩ := setShort (s := s22) H22 (by decide) (by cases a.preset <;> decide) i22
    (by cases a.preset <;> decide) (decode22 _ _ H22.board)
    (retire22 _ _ H22.agree H22.board win22 al22 can22) rfl 13 (addr (u64At m (a.key+16))) (by decide) (by
      change cpuPut (cpuAdvance s22 2) 13 (read64Mem s22.mem (s22.reg 11 + addr 16)) = _
      rw [val22])
    (ev := readLog e 22 (a.key+16)) (Event.mk.injEq .. |>.mpr
      ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr22,rfl⟩)
  let s24 := cpuPut (cpuAdvance s22 2) 13 (addr (u64At m (a.key+16)))
  obtain ⟨u26,f24,H26⟩ := setShort (s := s24) H24 (by decide)
    (by cases a.preset <;> decide) i24 (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retire24 _ _ H24.agree H24.board) rfl 15 (s24.reg 15 + s24.reg 13) (by decide) (rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s26 := cpuPut (cpuAdvance s24 2) 15 (s24.reg 15 + s24.reg 13)
  refine ⟨u26,s26,H26,mem,?_,?_,?_,?_,?_,fun _ run => pre _ (f18.pre (f22.pre (f24.pre (run))))⟩
  all_goals simp (config := {decide := true}) only [s26,s24,s22,arg0,arg1,arg2,mul,prev,putOther,putSelf] <;> rfl

theorem digest34 (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u s, Ready e a.preset 34 u s ∧ s.mem = m ∧ s.reg 10 = addr a.seen ∧
      s.reg 11 = addr a.key ∧ s.reg 12 = addr a.out ∧ s.reg 5 = 0xffffffff9e3779b1#64 ∧
      s.reg 15 = (((addr (u64At m (a.key+0)) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+24))) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+16))) * 0xffffffff9e3779b1#64 + addr (u64At m (a.key+8))) ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (quiet e 0 :: quiet e 4 :: readLog e 8 (a.key+0) :: quiet e 10 :: readLog e 14 (a.key+24) :: quiet e 16 :: quiet e 18 :: readLog e 22 (a.key+16) :: quiet e 24 :: quiet e 26 :: readLog e 30 (a.key+8) :: quiet e 32 :: l) := by
  obtain ⟨u26,s26,H26,mem,arg0,arg1,arg2,mul,prev,pre⟩ := digest26 he ha
  obtain ⟨u30,f26,H30⟩ := setReg (s := s26) H26 (by decide)
    (by cases a.preset <;> decide) i26 (by cases a.preset <;> decide) (decode26 _ _ H26.board)
    (retire26 _ _ H26.agree H26.board) rfl 15 (s26.reg 15 * s26.reg 5) (by decide) (by change cpuPut (cpuAdvance s26 4) 15 (mult_to_bits_half .Signed .Signed (s26.reg 15) (s26.reg 5) .Low) = _; rw [mulLowExact])
    (ev := quiet e 26) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s26 4) 15 (s26.reg 15 * s26.reg 5)
  have argAt30 : s30.reg 11 = addr a.key := by simp (config := {decide := true}) only [s30,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr30,win30,al30,can30,val30⟩ := wordAtPtr ha (s := s30) mem 11 a.key 32 8 argAt30
    (by decide) (by omega) he.keyFit he.keyAligned ha.2.2.2.1 (fun _ => Or.inr)
  obtain ⟨u32,f30,H32⟩ := setShort (s := s30) H30 (by decide) (by cases a.preset <;> decide) i30
    (by cases a.preset <;> decide) (decode30 _ _ H30.board)
    (retire30 _ _ H30.agree H30.board win30 al30 can30) rfl 13 (addr (u64At m (a.key+8))) (by decide) (by
      change cpuPut (cpuAdvance s30 2) 13 (read64Mem s30.mem (s30.reg 11 + addr 8)) = _
      rw [val30])
    (ev := readLog e 30 (a.key+8)) (Event.mk.injEq .. |>.mpr
      ⟨H30.pc,H30.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr30,rfl⟩)
  let s32 := cpuPut (cpuAdvance s30 2) 13 (addr (u64At m (a.key+8)))
  obtain ⟨u34,f32,H34⟩ := setShort (s := s32) H32 (by decide)
    (by cases a.preset <;> decide) i32 (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retire32 _ _ H32.agree H32.board) rfl 15 (s32.reg 15 + s32.reg 13) (by decide) (rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s34 := cpuPut (cpuAdvance s32 2) 15 (s32.reg 15 + s32.reg 13)
  refine ⟨u34,s34,H34,mem,?_,?_,?_,?_,?_,fun _ run => pre _ (f26.pre (f30.pre (f32.pre (run))))⟩
  all_goals simp (config := {decide := true}) only [s34,s32,s30,arg0,arg1,arg2,mul,prev,putOther,putSelf] <;> rfl

theorem prepare (he : Entry .find m a) (ha : admitted e m a) :
    ∃ u s, Row e a m (start m a) 58 u s ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (introLog e a ++ l) := by

  obtain ⟨u34,s34,H34,mem,arg0,arg1,arg2,_,hash34,pre⟩ := digest34 he ha
  change s34.reg 15 = mix m a at hash34
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  obtain ⟨u38,f34,H38⟩ := setReg (s := s34) H34 (by decide)
    (by cases a.preset <;> decide) i34 (by cases a.preset <;> decide) (decode34 _ _ H34.board)
    (retireSrl _ _ H34.agree H34.board _ _ _) rfl 6 (s34.reg 15 >>> (29 : Nat)) (by decide) (rfl)
    (ev := quiet e 34) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  let s38 := cpuPut (cpuAdvance s34 4) 6 (s34.reg 15 >>> (29 : Nat))
  obtain ⟨u42,f38,H42⟩ := setReg (s := s38) H38 (by decide)
    (by cases a.preset <;> decide) i38 (by cases a.preset <;> decide) (decode38 _ _ H38.board)
    (retire38 _ _ H38.agree H38.board) rfl 15 (s38.reg 15 ^^^ s38.reg 6) (by decide) (rfl)
    (ev := quiet e 38) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  let s42 := cpuPut (cpuAdvance s38 4) 15 (s38.reg 15 ^^^ s38.reg 6)
  have argAt42 : s42.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s42,s38,arg0,arg1,putOther,putSelf]
  obtain ⟨u46,f42,H46⟩ := read ha H42 (by decide) (by cases a.preset <;> decide) 10 a.seen a.extent 88
    (u64At m (a.seen+88)) (by change u64At s34.mem _ = _;rw [mem]) he.geom.extentFits
    (by have := he.geom.baseAligned;omega) ha.2.2.1 (fun _ => Or.inl) 6 (by omega) 88
    (by rw [argAt42];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode42 _ _ H42.board)
  let s46 := cpuPut (cpuAdvance s42 4) 6 (addr (u64At m (a.seen+88)))
  obtain ⟨u48,f46,H48⟩ := setShort (s := s46) H46 (by decide)
    (by cases a.preset <;> decide) i46 (by cases a.preset <;> decide) (decode46 _ _ H46.board)
    (retire46 _ _ H46.agree H46.board) rfl 6 (s46.reg 6 - 1#64) (by decide) (by change cpuPut (cpuAdvance s46 2) 6 (s46.reg 6 + (-1#64)) = _;rw [← BitVec.sub_eq_add_neg])
    (ev := quiet e 46) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s46 2) 6 (s46.reg 6 - 1#64)
  have argAt48 : s48.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s48,s46,s42,s38,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr48,win48,al48,can48,val48⟩ := wordAtPtr ha (s := s48) mem 10 a.seen a.extent 80 argAt48
    (by decide) (by omega) he.geom.extentFits he.geom.baseAligned ha.2.2.1 (fun _ => Or.inl)
  obtain ⟨u50,f48,H50⟩ := setShort (s := s48) H48 (by decide) (by cases a.preset <;> decide) i48
    (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retire48 _ _ H48.agree H48.board win48 al48 can48) rfl 13 (addr (u64At m (a.seen+80))) (by decide) (by
      change cpuPut (cpuAdvance s48 2) 13 (read64Mem s48.mem (s48.reg 10 + addr 80)) = _
      rw [val48])
    (ev := readLog e 48 (a.seen+80)) (Event.mk.injEq .. |>.mpr
      ⟨H48.pc,H48.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr48,rfl⟩)
  let s50 := cpuPut (cpuAdvance s48 2) 13 (addr (u64At m (a.seen+80)))
  obtain ⟨u52,f50,H52⟩ := setShort (s := s50) H50 (by decide)
    (by cases a.preset <;> decide) i50 (by cases a.preset <;> decide) (decode50 _ _ H50.board)
    (retire50 _ _ H50.agree H50.board) rfl 13 (s50.reg 13 + s50.reg 10) (by decide) (rfl)
    (ev := quiet e 50) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s50 2) 13 (s50.reg 13 + s50.reg 10)
  have argAt52 : s52.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s52,s50,s48,s46,s42,s38,arg0,arg1,putOther,putSelf]
  obtain ⟨ptr52,win52,al52,can52,val52⟩ := wordAtPtr ha (s := s52) mem 10 a.seen a.extent 8 argAt52
    (by decide) (by omega) he.geom.extentFits he.geom.baseAligned ha.2.2.1 (fun _ => Or.inl)
  obtain ⟨u54,f52,H54⟩ := setShort (s := s52) H52 (by decide) (by cases a.preset <;> decide) i52
    (by cases a.preset <;> decide) (decode52 _ _ H52.board)
    (retire52 _ _ H52.agree H52.board win52 al52 can52) rfl 14 (addr (u64At m (a.seen+8))) (by decide) (by
      change cpuPut (cpuAdvance s52 2) 14 (read64Mem s52.mem (s52.reg 10 + addr 8)) = _
      rw [val52])
    (ev := readLog e 52 (a.seen+8)) (Event.mk.injEq .. |>.mpr
      ⟨H52.pc,H52.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr52,rfl⟩)
  let s54 := cpuPut (cpuAdvance s52 2) 14 (addr (u64At m (a.seen+8)))
  obtain ⟨u56,f54,H56⟩ := setShort (s := s54) H54 (by decide)
    (by cases a.preset <;> decide) i54 (by cases a.preset <;> decide) (decode54 _ _ H54.board)
    (retire54 _ _ H54.agree H54.board) rfl 10 (s54.reg 10 + s54.reg 14) (by decide) (rfl)
    (ev := quiet e 54) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s54 2) 10 (s54.reg 10 + s54.reg 14)
  obtain ⟨u58,f56,H58⟩ := setShort (s := s56) H56 (by decide)
    (by cases a.preset <;> decide) i56 (by cases a.preset <;> decide) (decode56 _ _ H56.board)
    (retire56 _ _ H56.agree H56.board) rfl 10 (s56.reg 10 - 32#64) (by decide) (by change cpuPut (cpuAdvance s56 2) 10 (s56.reg 10 + (-32#64)) = _;rw [← BitVec.sub_eq_add_neg])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s58 := cpuPut (cpuAdvance s56 2) 10 (s56.reg 10 - 32#64)
  refine ⟨u58,s58,⟨H58,mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => pre _ (f34.pre (f38.pre (f42.pre (f46.pre (f48.pre (f50.pre (f52.pre (f54.pre (f56.pre (run))))))))))⟩
  all_goals simp (config := {decide := true}) only [s58,s56,s54,s52,s50,s48,s46,s42,s38,arg0,arg1,arg2,start_eq,hash34,mask,slots,table,keys,Nat.add_zero,putOther,putSelf] <;>
    simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _ | rw [BitVec.add_comm]

end Lantern.Proofs.RISCV64.SeenFindKey
