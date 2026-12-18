import LanternProofs.RISCV64.ShuffledPermutation.Restore
import LanternProofs.RISCV64.ShuffledPermutation.Decode11
import LanternProofs.RISCV64.ShuffledPermutation.Decode12
import LanternProofs.RISCV64.ShuffledPermutation.Decode13
import LanternProofs.RISCV64.ShuffledPermutation.Decode14
import LanternProofs.RISCV64.ShuffledPermutation.Decode15

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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

def popOK (e : Env) := [
  rwEvent e 412 false (low e+80) 8,
  rwEvent e 416 false (low e+88) 8,
  rwEvent e 420 false (low e+96) 8,
  rwEvent e 424 false (low e+104) 8,
  rwEvent e 428 false (low e+112) 8,
  rwEvent e 432 false (low e+120) 8,
  rwEvent e 436 false (low e+128) 8,
  rwEvent e 440 false (low e+136) 8,
  rwEvent e 444 false (low e+144) 8,
  rwEvent e 448 false (low e+152) 8,
  rwEvent e 452 false (low e+160) 8,
  quiet e 456,quiet e 460]

theorem finishOK (ha : admitted e m a) (h412 : Ready e a.preset 412 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (popOK e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s412 := s
  have m412 : s412.mem = s.mem := rfl
  obtain ⟨u416,s416,h416,w412,z412⟩ := restore ha h412 (by decide) (by decide) (by decide) 1 (by decide) 80
    (by cases a.preset <;> decide) (decode412 a.preset _ h412.board) 80 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m412];exact saved 0 (by decide))
  have m416 : s416.mem = s.mem := z412.mem.trans m412
  obtain ⟨u420,s420,h420,w416,z416⟩ := restore ha h416 (by decide) (by decide) (by decide) 9 (by decide) 88
    (by cases a.preset <;> decide) (decode416 a.preset _ h416.board) 88 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m416];exact saved 1 (by decide))
  have m420 : s420.mem = s.mem := z416.mem.trans m416
  obtain ⟨u424,s424,h424,w420,z420⟩ := restore ha h420 (by decide) (by decide) (by decide) 18 (by decide) 96
    (by cases a.preset <;> decide) (decode420 a.preset _ h420.board) 96 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m420];exact saved 2 (by decide))
  have m424 : s424.mem = s.mem := z420.mem.trans m420
  obtain ⟨u428,s428,h428,w424,z424⟩ := restore ha h424 (by decide) (by decide) (by decide) 19 (by decide) 104
    (by cases a.preset <;> decide) (decode424 a.preset _ h424.board) 104 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m424];exact saved 3 (by decide))
  have m428 : s428.mem = s.mem := z424.mem.trans m424
  obtain ⟨u432,s432,h432,w428,z428⟩ := restore ha h428 (by decide) (by decide) (by decide) 20 (by decide) 112
    (by cases a.preset <;> decide) (decode428 a.preset _ h428.board) 112 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m428];exact saved 4 (by decide))
  have m432 : s432.mem = s.mem := z428.mem.trans m428
  obtain ⟨u436,s436,h436,w432,z432⟩ := restore ha h432 (by decide) (by decide) (by decide) 21 (by decide) 120
    (by cases a.preset <;> decide) (decode432 a.preset _ h432.board) 120 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m432];exact saved 5 (by decide))
  have m436 : s436.mem = s.mem := z432.mem.trans m432
  obtain ⟨u440,s440,h440,w436,z436⟩ := restore ha h436 (by decide) (by decide) (by decide) 22 (by decide) 128
    (by cases a.preset <;> decide) (decode436 a.preset _ h436.board) 128 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m436];exact saved 6 (by decide))
  have m440 : s440.mem = s.mem := z436.mem.trans m436
  obtain ⟨u444,s444,h444,w440,z440⟩ := restore ha h440 (by decide) (by decide) (by decide) 23 (by decide) 136
    (by cases a.preset <;> decide) (decode440 a.preset _ h440.board) 136 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m440];exact saved 7 (by decide))
  have m444 : s444.mem = s.mem := z440.mem.trans m440
  obtain ⟨u448,s448,h448,w444,z444⟩ := restore ha h444 (by decide) (by decide) (by decide) 24 (by decide) 144
    (by cases a.preset <;> decide) (decode444 a.preset _ h444.board) 144 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m444];exact saved 8 (by decide))
  have m448 : s448.mem = s.mem := z444.mem.trans m444
  obtain ⟨u452,s452,h452,w448,z448⟩ := restore ha h448 (by decide) (by decide) (by decide) 25 (by decide) 152
    (by cases a.preset <;> decide) (decode448 a.preset _ h448.board) 152 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m448];exact saved 9 (by decide))
  have m452 : s452.mem = s.mem := z448.mem.trans m448
  obtain ⟨u456,s456,h456,w452,z452⟩ := restore ha h452 (by decide) (by decide) (by decide) 26 (by decide) 160
    (by cases a.preset <;> decide) (decode452 a.preset _ h452.board) 160 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m452];exact saved 10 (by decide))
  have m456 : s456.mem = s.mem := z452.mem.trans m452
  obtain ⟨z,b,hb,w456,r460⟩ := writeReg h456 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode456 a.preset _ h456.board) (lantern_store_size.retireAddi _ _ h456.agree h456.board 2 2 176) rfl
    2 (by decide) (s456.reg 2 + 176#64) rfl (by
      change s456.reg 2 + 176#64 = e.cpu.reg 2
      rw [show s456.reg 2 = addr (low e) from h456.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h456.pc,h456.sp,rfl,rfl⟩)
  have ra : s456.reg 1 = e.cpu.reg 1 := by
    rw [z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.value]
  have link := (r460.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 460 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode460 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 460] := by
    have obs : quiet e 460 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w412.join w416).join w420).join w424).join w428).join w432).join w436).join w440).join w444).join w448).join w452).join w456).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r460.mem.trans m456,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r460.other _ (by decide),z452.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r460.other _ (by decide),z452.other _ (by decide),z448.other _ (by decide),z444.other _ (by decide),z440.other _ (by decide),z436.other _ (by decide),z432.other _ (by decide),z428.other _ (by decide),z424.other _ (by decide),z420.other _ (by decide),z416.other _ (by decide),z412.other _ (by decide)]


end Lantern.Proofs.RISCV64.ShuffledPermutation
