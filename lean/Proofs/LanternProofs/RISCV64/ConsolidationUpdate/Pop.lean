import LanternProofs.RISCV64.ConsolidationUpdate.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

def recover (e : Env) := [rwEvent e 224 false (low e+48) 8,quiet e 228,quiet e 232]

theorem finish (ha : admitted e m a) (h : Exit e m a 224 u s) :
    ∃ f : Final, Walk e.base u s f.sail f.cpu (recover e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s224 := s
  have h224 : Ready e (mode a) 224 u s224 := h.ready
  obtain ⟨u228,s228,h228,w224,z224⟩ := load8 h224 (by decide) (by decide) (by decide)
    1 (by decide) 2 48 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode224 (mode a) _ h224.board) (low e+48) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h224.sp];exact (BitVec.ofNat_add (low e) 48).symm)
  obtain ⟨z,b,hb,w228,r232⟩ := writeReg h228 (by decide) (by decide) _ (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode228 (mode a) _ h228.board) (lantern_store_size.retireAddi _ _ h228.agree h228.board 2 2 64) rfl
    2 (by decide) (s228.reg 2 + 64#64) rfl (by
      change s228.reg 2 + 64#64 = e.cpu.reg 2
      rw [show s228.reg 2 = addr (low e) from h228.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)

  have ra : s228.reg 1 = e.cpu.reg 1 := by
    rw [z224.value,value h.link,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have link := (r232.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 232 (by decide) (by decide) hb.pc _
    (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode232 (mode a) _ hb.board) ret
  have run : Walk e.base z b fin (effect b return32) [quiet e 232] := by
    have obs : quiet e 232 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag

  refine ⟨⟨fin,effect b return32⟩,(w224.join w228).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r232.mem.trans z224.mem,?_⟩
  · intro j hj
    change b.reg _ = _
    by_cases hh : j = 2
    · subst j;exact hb.sp
    exact ((h.held.put z224 (by unfold Guard;decide)).put r232 (by unfold Guard;decide)) j hj hh
  · exact (r232.other _ (by decide)).trans (z224.other _ (by decide))

end Lantern.Proofs.RISCV64.ConsolidationUpdate
