import LanternProofs.RISCV64.DbDiffer.Choose

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

theorem shifted (x : Nat) : addr x <<< 3 = addr (x*8) := by
  unfold addr
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
  rfl

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.range :: readLog e 4 (a.range+8) :: readLog e 8 (a.range+16) ::
    quiet e 12 :: quiet e 16 :: chooseLog e a

theorem start (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.sail e.cpu (ref m a) (footprint e m a) := by
  let s := e.cpu
  let u := e.sail
  have ag : StateAgrees e.canRead u s := by rw [← ha.1.view];exact ha.2.1.view
  have bd : ScalarBoard u := ha.1.board ▸ ha.2.1.board
  have pc : s.pc = pcAt e 0 := by rw [show s.pc = _ from ha.2.1.pc,ha.1.entryOffset];rfl
  have h : Ready e 0 u s := ⟨pc,rfl,fun _ _ _ _ _ _ _ _ _ => rfl,ag,bd⟩
  have base : s.reg 10 = addr a.base := ha.2.1.argRegs 0 (by simp [argsList])
  have state : s.reg 11 = addr a.state := ha.2.1.argRegs 1 (by simp [argsList])
  have rangeArg : s.reg 12 = addr a.range := ha.2.1.argRegs 2 (by simp [argsList])
  have fits0 : Fits (a.range) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  refine putStep ha h _ (by decide) (by decide) (by decide) (decode0 u h.board)
    rfl 5 (by decide) (addr (u64At m (a.range))) [⟨false,addr (a.range),8⟩] ?_ _ ?_
  · exact loadField ha h.agree h.board 12 a.range 24 rangeArg (h.mem.trans (funext ha.2.1.memory)) he.rangeFit he.rangeAligned ha.2.2.2.2.1 (fun _ hq => .inr hq) 5 0 (by decide) (by decide)
  intro u1 s1 h1 _ val1 keep1
  change s1.reg 5 = addr (u64At m a.range) at val1
  rw [he.commonEq] at val1
  have fits4 : Fits (a.range+8) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  refine putStep ha h1 _ (by decide) (by decide) (by decide) (decode4 u1 h1.board)
    rfl 6 (by decide) (addr (u64At m (a.range+8))) [⟨false,addr (a.range+8),8⟩] ?_ _ ?_
  · exact loadField ha h1.agree h1.board 12 a.range 24 ((keep1 12 (by decide)).trans rangeArg) (h1.mem.trans (funext ha.2.1.memory)) he.rangeFit he.rangeAligned ha.2.2.2.2.1 (fun _ hq => .inr hq) 6 8 (by decide) (by decide)
  intro u2 s2 h2 _ val2 keep2
  rw [he.sizeEq] at val2
  have fits8 : Fits (a.range+16) 8 := by have hf := he.rangeFit;unfold Fits at hf ⊢;omega
  refine putStep ha h2 _ (by decide) (by decide) (by decide) (decode8 u2 h2.board)
    rfl 7 (by decide) (addr (u64At m (a.range+16))) [⟨false,addr (a.range+16),8⟩] ?_ _ ?_
  · exact loadField ha h2.agree h2.board 12 a.range 24 ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans rangeArg)) (h2.mem.trans (funext ha.2.1.memory)) he.rangeFit he.rangeAligned ha.2.2.2.2.1 (fun _ hq => .inr hq) 7 16 (by decide) (by decide)
  intro u3 s3 h3 _ val3 keep3
  rw [he.wordEq] at val3
  refine putStep ha h3 _ (by decide) (by decide) (by decide) (decode12 u3 h3.board)
    rfl 7 (by decide) (addr a.start) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireSll u3 s3 h3.agree h3.board 7 7 3
    have eq : cpuStep s3 (shift 7 7 3 .SLLI) = cpuPut (cpuAdvance s3 4) 7 (addr a.start) := by
      change cpuPut (cpuAdvance s3 4) 7 (s3.reg 7 <<< 3) = _
      rw [val3,shifted];rfl
    change StateAgrees e.canRead w (cpuStep s3 (shift 7 7 3 .SLLI)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
  intro u4 s4 h4 _ val4 keep4
  refine putStep ha h4 _ (by decide) (by decide) (by decide) (decode16 u4 h4.board)
    rfl 28 (by decide) (addr (a.start+8)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u4 s4 h4.agree h4.board 28 7 8
    have eq : cpuStep s4 (addi 28 7 8) = cpuPut (cpuAdvance s4 4) 28 (addr (a.start+8)) := by
      change cpuPut (cpuAdvance s4 4) 28 (s4.reg 7 + addr 8) = _
      rw [val4,← BitVec.ofNat_add]
    change StateAgrees e.canRead w (cpuStep s4 (addi 28 7 8)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
  intro u5 s5 h5 _ val5 keep5
  exact choose he ha h5
    ((keep5 11 (by decide)).trans ((keep4 11 (by decide)).trans ((keep3 11 (by decide)).trans ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans state)))))
    ((keep5 10 (by decide)).trans ((keep4 10 (by decide)).trans ((keep3 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans base)))))
    ((keep5 5 (by decide)).trans ((keep4 5 (by decide)).trans ((keep3 5 (by decide)).trans ((keep2 5 (by decide)).trans val1))))
    ((keep5 6 (by decide)).trans ((keep4 6 (by decide)).trans ((keep3 6 (by decide)).trans val2)))
    ((keep5 7 (by decide)).trans val4)
    val5

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨f,walk,abi,sys,status,out,frame⟩ := start ha he
  exact ⟨f,walk,⟨abi,sys⟩,⟨status,out⟩,frame⟩

end Lantern.Proofs.RISCV64.DbDiffer
