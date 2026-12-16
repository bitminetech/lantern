import LanternProofs.RISCV64.SeenAddBits.Replay

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

structure Moving (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i j : Nat) (u : SailMachine) (s : CPU) : Prop where
  live : Ready e a.preset i u s
  copy : Header m a s.mem j
  sel : s.reg 11 = addr a.selector
  root : s.reg 12 = addr a.root
  bits : s.reg 13 = addr a.bits
  ptr : s.reg 5 = addr (dest m a)

def introLog (e : Env) (a : Args) := [readLog e 0 (a.seen+32),readLog e 4 (a.seen+24),quiet e 8,
  quiet e 10,quiet e 14,quiet e 18,quiet e 20,writeLog e 22 (a.seen+32)]

theorem beginRow (he : Entry m a) (ha : admitted e m a) :
    ∃ u s, Ready e a.preset 14 u s ∧ s.mem = m ∧ s.reg 5 = addr (table m a) ∧
      s.reg 6 = addr (count m a) ∧ s.reg 7 = 320 ∧ s.reg 10 = addr a.seen ∧
      s.reg 11 = addr a.selector ∧ s.reg 12 = addr a.root ∧ s.reg 13 = addr a.bits ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu ([readLog e 0 (a.seen+32),readLog e 4 (a.seen+24),quiet e 8,quiet e 10] ++ l) := by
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
  have arg1 : s0.reg 11 = addr a.selector := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.root := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.bits := h.argRegs 3 (by simp [argsList])

  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have argAt0 : s0.reg 10 = addr a.seen := by exact arg0
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by cases a.preset <;> decide) 10 a.seen a.extent 32
    (u64At m (a.seen+32)) (by change u64At s0.mem _ = _;rw [mem]) he.geom.extentFits
    (by have := he.geom.baseAligned;omega) ha.2.2.1 (fun _ => Or.inl) 6 (by omega) 32
    (by rw [argAt0];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m (a.seen+32)))
  have argAt4 : s4.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s4,arg0,putOther,putSelf]
  obtain ⟨u8,f4,H8⟩ := read ha H4 (by decide) (by cases a.preset <;> decide) 10 a.seen a.extent 24
    (u64At m (a.seen+24)) (by change u64At s0.mem _ = _;rw [mem]) he.geom.extentFits
    (by have := he.geom.baseAligned;omega) ha.2.2.1 (fun _ => Or.inl) 5 (by omega) 24
    (by rw [argAt4];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (u64At m (a.seen+24)))
  obtain ⟨u10,f8,H10⟩ := setShort (s := s8) H8 (by decide)
    (by cases a.preset <;> decide) i8 (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retire8 _ _ H8.agree H8.board) rfl 5 (s8.reg 5 + s8.reg 10) (by decide) (rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s10 := cpuPut (cpuAdvance s8 2) 5 (s8.reg 5 + s8.reg 10)
  obtain ⟨u14,f10,H14⟩ := setReg (s := s10) H10 (by decide)
    (by cases a.preset <;> decide) i10 (by cases a.preset <;> decide) (decode10 _ _ H10.board)
    (retireAddi _ _ H10.agree H10.board _ _ _) rfl 7 (320) (by decide) (by change cpuPut (cpuAdvance s10 4) 7 (s10.reg 0 + 320) = _;rw [show s10.reg 0 = 0#64 from rfl, BitVec.zero_add])
    (ev := quiet e 10) (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  let s14 := cpuPut (cpuAdvance s10 4) 7 (320)
  refine ⟨u14,s14,H14,mem,?_,?_,?_,?_,?_,?_,?_,fun _ run => f0.pre (f4.pre (f8.pre (f10.pre run)))⟩
  all_goals simp (config := {decide := true}) only [s14,s10,s8,s4,putSelf,putOther,arg0,arg1,arg2,arg3,count,table,addr,BitVec.ofNat_add] <;>
    first | rfl | exact BitVec.add_comm _ _

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u s, Moving e m a 26 0 u s ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (introLog e a ++ l) := by
  obtain ⟨u14,s14,H14,mem,base,number,mul,arg0,arg1,arg2,arg3,path⟩ := beginRow he ha
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  obtain ⟨u18,f14,H18⟩ := setReg (s := s14) H14 (by decide)
    (by cases a.preset <;> decide) i14 (by cases a.preset <;> decide) (decode14 _ _ H14.board)
    (retire14 _ _ H14.agree H14.board) rfl 7 (s14.reg 6 * s14.reg 7) (by decide) (by change cpuPut (cpuAdvance s14 4) 7 (mult_to_bits_half .Signed .Signed (s14.reg 6) (s14.reg 7) .Low) = _;rw [mulLowExact])
    (ev := quiet e 14) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s14 4) 7 (s14.reg 6 * s14.reg 7)
  obtain ⟨u20,f18,H20⟩ := setShort (s := s18) H18 (by decide)
    (by cases a.preset <;> decide) i18 (by cases a.preset <;> decide) (decode18 _ _ H18.board)
    (retire18 _ _ H18.agree H18.board) rfl 5 (s18.reg 5 + s18.reg 7) (by decide) (rfl)
    (ev := quiet e 18) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s18 2) 5 (s18.reg 5 + s18.reg 7)
  obtain ⟨u22,f20,H22⟩ := setShort (s := s20) H20 (by decide)
    (by cases a.preset <;> decide) i20 (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retire20 _ _ H20.agree H20.board) rfl 6 (s20.reg 6+1) (by decide) (rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s22 := cpuPut (cpuAdvance s20 2) 6 (s20.reg 6+1)
  have ptr : s22.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s22,s20,s18,base,number,mul,arg0,arg1,arg2,arg3,count,putOther,putSelf]
  have val : s22.reg 6 = addr (count m a+1) := by
    simp (config := {decide := true}) only [s22,s20,s18,base,number,mul,arg0,arg1,arg2,arg3,count,putOther,putSelf];unfold addr;rw [BitVec.ofNat_add];rfl
  have destPtr : s22.reg 5 = addr (dest m a) := by
    rw [dest_eq];simp (config := {decide := true}) only [s22,s20,s18,base,number,mul,arg0,arg1,arg2,arg3,count,putOther,putSelf]

  have ram : RAMWindow (addr (a.seen+32)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact ha.2.2.1.offset (by omega)
  obtain ⟨u26,f22,H26,wr⟩ := write ha H22 (by decide) (by cases a.preset <;> decide)
    6 10 32 (a.seen+32) (count m a+1) (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) val
    he.counterFit (by have := he.geom.baseAligned;omega) ram he.countBound
    (fun _ => he.counterByte) (by cases a.preset <;> decide) (decode22 _ _ H22.board)
  let s26 := {cpuAdvance s22 4 with mem := store64Mem s22.mem (addr (a.seen+32)) (addr (count m a+1))}
  have ww : Write s14.mem (a.seen+32) (count m a+1) s26.mem := wr
  rw [mem] at ww
  refine ⟨u26,s26,⟨H26,Header.start ww,?_,?_,?_,destPtr⟩,fun _ run => path _ (f14.pre (f18.pre (f20.pre (f22.pre (run)))))⟩
  all_goals change s22.reg _ = _;simp (config := {decide := true}) only [s22,s20,s18,base,number,mul,arg0,arg1,arg2,arg3,count,putOther,putSelf]

end Lantern.Proofs.RISCV64.SeenAddBits
