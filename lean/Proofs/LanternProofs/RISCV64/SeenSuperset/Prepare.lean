import LanternProofs.RISCV64.SeenSuperset.Replay

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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

structure Row (e : Env) (a : Args) (m : Lantern.Reference.Memory) (i : Nat)
    (k : Nat) (u : SailMachine) (s : CPU) : Prop where
  live : Ready e a.preset k u s
  mem : s.mem = m
  ptr : s.reg 5 = addr (row m a i)
  rem : s.reg 6 = addr (count m a - i)
  sel : s.reg 11 = addr a.selector
  root : s.reg 12 = addr a.root
  bits : s.reg 13 = addr a.bits
  out : s.reg 14 = addr a.out

def introLog (e : Env) (a : Args) := [readLog e 0 (a.seen+32),readLog e 4 (a.seen+24),quiet e 8]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u s, Row e a m 0 10 u s ∧
      ∀ l, Runs e m a u s l → Runs e m a e.sail e.cpu (introLog e a ++ l) := by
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
  have arg4 : s0.reg 14 = addr a.out := h.argRegs 4 (by simp [argsList])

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
  refine ⟨u10,s10,⟨H10,mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f0.pre (f4.pre (f8.pre (run)))⟩
  all_goals simp (config := {decide := true}) only [s10,s8,s4,arg0,arg1,arg2,arg3,arg4,row,table,count,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,putOther,putSelf] <;>
    simp only [addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _

end Lantern.Proofs.RISCV64.SeenSuperset
