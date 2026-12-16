import LanternProofs.RISCV64.AppLineIp4.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

theorem setup (he : Entry m a) (ha : admitted e m a) (h : Ready e 0 u s)
    (memory : s.mem = m) (src : s.reg 10 = addr a.value) (dst : s.reg 11 = addr a.line) :
    Play e m a u s (trace e a) := by
  unfold trace
  obtain ⟨w,rt,bd,ag,sys,cpu,obs⟩ := loadField ha h.agree h.board 11 a.line 520 0 a.used
    (by rw [memory];exact he.usedEq) he.lineFit he.lineAligned ha.2.2.2
    (fun _ hp => .inr hp) 7 (by decide) 0 ((BitVec.add_zero _).trans dst)
  have load : Retired e.canRead u s 4 (readAt 7 11 0) := ⟨w,rt,bd,by rw [cpu];exact ag,sys⟩
  refine applyStep h (readAt 7 11 0) (by decide) (by decide) (by decide) (decode0 _ h.board)
    (load) rfl 7 (addr a.used) (by decide) ?_ [⟨false,addr a.line,8⟩] obs _ ?_
  · exact cpu
  intro u1 s1 h1 m1 v1 r1
  refine applyStep h1 (addi 6 0 10) (by decide) (by decide) (by decide) (decode4 _ h1.board)
    (retireAddi _ _ h1.agree h1.board _ _ _) rfl 6 (addr 10) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u2 s2 h2 m2 v2 r2
  refine applyStep h2 (addi 28 0 0) (by decide) (by decide) (by decide) (decode8 _ h2.board)
    (retireAddi _ _ h2.agree h2.board _ _ _) rfl 28 (addr 0) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u3 s3 h3 m3 v3 r3
  refine applyStep h3 (addi 12 0 4) (by decide) (by decide) (by decide) (decode12 _ h3.board)
    (retireAddi _ _ h3.agree h3.board _ _ _) rfl 12 (addr 4) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u4 s4 h4 m4 v4 r4
  refine applyStep h4 (addi 13 0 512) (by decide) (by decide) (by decide) (decode16 _ h4.board)
    (retireAddi _ _ h4.agree h4.board _ _ _) rfl 13 (addr 512) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u5 s5 h5 m5 v5 r5
  refine groups he ha 4 0 0 rfl ⟨h5,
    ((r5 10 (by decide)).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans src))))),
    ((r5 11 (by decide)).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans dst))))),
    ((r5 6 (by decide)).trans ((r4 6 (by decide)).trans ((r3 6 (by decide)).trans v2))),
    ((r5 7 (by decide)).trans ((r4 7 (by decide)).trans ((r3 7 (by decide)).trans ((r2 7 (by decide)).trans v1)))),
    ((r5 28 (by decide)).trans ((r4 28 (by decide)).trans v3)),
    ((r5 12 (by decide)).trans v4),
    v5⟩ ?_
  rw [(m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))))),memory]
  exact start m a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Play e m a e.sail e.cpu (trace e a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.value := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.line := h.argRegs 1 (by simp [argsList])

  exact setup he ha H0 mem arg0 arg1

end Lantern.Proofs.RISCV64.AppLineIp4
