import LanternProofs.RISCV64.ShuffledIndex.Restore
import LanternProofs.RISCV64.ShuffledIndex.Decode8
import LanternProofs.RISCV64.ShuffledIndex.Decode9
import LanternProofs.RISCV64.ShuffledIndex.Decode10
import LanternProofs.RISCV64.ShuffledIndex.Decode11

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def popBad (e : Env) := [
  rwEvent e 340 false (low e+80) 8,
  rwEvent e 344 false (low e+88) 8,
  rwEvent e 348 false (low e+96) 8,
  rwEvent e 352 false (low e+104) 8,
  rwEvent e 356 false (low e+112) 8,
  rwEvent e 360 false (low e+120) 8,
  rwEvent e 364 false (low e+128) 8,
  rwEvent e 368 false (low e+136) 8,
  rwEvent e 372 false (low e+144) 8,
  rwEvent e 376 false (low e+152) 8,
  rwEvent e 380 false (low e+160) 8,
  quiet e 384,quiet e 388]

theorem finishBad (ha : admitted e m a) (h340 : Ready e a.preset 340 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (popBad e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s340 := s
  have m340 : s340.mem = s.mem := rfl
  obtain ⟨u344,s344,h344,w340,z340⟩ := restore ha h340 (by decide) (by decide) (by decide) 1 (by decide) 80
    (by cases a.preset <;> decide) (decode340 a.preset _ h340.board) 80 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m340];exact saved 0 (by decide))
  have m344 : s344.mem = s.mem := z340.mem.trans m340
  obtain ⟨u348,s348,h348,w344,z344⟩ := restore ha h344 (by decide) (by decide) (by decide) 9 (by decide) 88
    (by cases a.preset <;> decide) (decode344 a.preset _ h344.board) 88 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m344];exact saved 1 (by decide))
  have m348 : s348.mem = s.mem := z344.mem.trans m344
  obtain ⟨u352,s352,h352,w348,z348⟩ := restore ha h348 (by decide) (by decide) (by decide) 18 (by decide) 96
    (by cases a.preset <;> decide) (decode348 a.preset _ h348.board) 96 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m348];exact saved 2 (by decide))
  have m352 : s352.mem = s.mem := z348.mem.trans m348
  obtain ⟨u356,s356,h356,w352,z352⟩ := restore ha h352 (by decide) (by decide) (by decide) 19 (by decide) 104
    (by cases a.preset <;> decide) (decode352 a.preset _ h352.board) 104 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m352];exact saved 3 (by decide))
  have m356 : s356.mem = s.mem := z352.mem.trans m352
  obtain ⟨u360,s360,h360,w356,z356⟩ := restore ha h356 (by decide) (by decide) (by decide) 20 (by decide) 112
    (by cases a.preset <;> decide) (decode356 a.preset _ h356.board) 112 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m356];exact saved 4 (by decide))
  have m360 : s360.mem = s.mem := z356.mem.trans m356
  obtain ⟨u364,s364,h364,w360,z360⟩ := restore ha h360 (by decide) (by decide) (by decide) 21 (by decide) 120
    (by cases a.preset <;> decide) (decode360 a.preset _ h360.board) 120 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m360];exact saved 5 (by decide))
  have m364 : s364.mem = s.mem := z360.mem.trans m360
  obtain ⟨u368,s368,h368,w364,z364⟩ := restore ha h364 (by decide) (by decide) (by decide) 22 (by decide) 128
    (by cases a.preset <;> decide) (decode364 a.preset _ h364.board) 128 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m364];exact saved 6 (by decide))
  have m368 : s368.mem = s.mem := z364.mem.trans m364
  obtain ⟨u372,s372,h372,w368,z368⟩ := restore ha h368 (by decide) (by decide) (by decide) 23 (by decide) 136
    (by cases a.preset <;> decide) (decode368 a.preset _ h368.board) 136 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m368];exact saved 7 (by decide))
  have m372 : s372.mem = s.mem := z368.mem.trans m368
  obtain ⟨u376,s376,h376,w372,z372⟩ := restore ha h372 (by decide) (by decide) (by decide) 24 (by decide) 144
    (by cases a.preset <;> decide) (decode372 a.preset _ h372.board) 144 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m372];exact saved 8 (by decide))
  have m376 : s376.mem = s.mem := z372.mem.trans m372
  obtain ⟨u380,s380,h380,w376,z376⟩ := restore ha h376 (by decide) (by decide) (by decide) 25 (by decide) 152
    (by cases a.preset <;> decide) (decode376 a.preset _ h376.board) 152 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m376];exact saved 9 (by decide))
  have m380 : s380.mem = s.mem := z376.mem.trans m376
  obtain ⟨u384,s384,h384,w380,z380⟩ := restore ha h380 (by decide) (by decide) (by decide) 26 (by decide) 160
    (by cases a.preset <;> decide) (decode380 a.preset _ h380.board) 160 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m380];exact saved 10 (by decide))
  have m384 : s384.mem = s.mem := z380.mem.trans m380
  obtain ⟨z,b,hb,w384,r388⟩ := writeReg h384 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode384 a.preset _ h384.board) (lantern_store_size.retireAddi _ _ h384.agree h384.board 2 2 176) rfl
    2 (by decide) (s384.reg 2 + 176#64) rfl (by
      change s384.reg 2 + 176#64 = e.cpu.reg 2
      rw [show s384.reg 2 = addr (low e) from h384.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  have ra : s384.reg 1 = e.cpu.reg 1 := by
    rw [z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.value]
  have link := (r388.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 388 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode388 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 388] := by
    have obs : quiet e 388 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w340.join w344).join w348).join w352).join w356).join w360).join w364).join w368).join w372).join w376).join w380).join w384).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r388.mem.trans m384,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r388.other _ (by decide),z380.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r388.other _ (by decide),z380.other _ (by decide),z376.other _ (by decide),z372.other _ (by decide),z368.other _ (by decide),z364.other _ (by decide),z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),z348.other _ (by decide),z344.other _ (by decide),z340.other _ (by decide)]


end Lantern.Proofs.RISCV64.ShuffledIndex
