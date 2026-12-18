import LanternProofs.RISCV64.ConsolidationUpdate.Pop
import LanternProofs.RISCV64.ConsolidationUpdate.Calc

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

def okLog (e : Env) (a : Args) := [rwEvent e 188 false (low e+16) 8,
  rwEvent e 192 true (queue .consolidation a) 8,rwEvent e 196 true (queue .consolidation a+8) 8,
  rwEvent e 200 true a.out 8,rwEvent e 204 true a.verdict 8,quiet e 208]
def badLog (e : Env) (a : Args) := [quiet e 212,rwEvent e 216 true a.verdict 8]

theorem written (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a 188 u s)
    {left epoch : Nat} (l6 : s.reg 16 = addr left) (e3 : s.reg 13 = addr epoch)
    (lf : left < 2^64) (ef : epoch < 2^64) :
    ∃ v t, Exit e m a 220 v t ∧ Segment e u s v t (okLog e a) ∧ accepted .consolidation a t.mem epoch left := by
  let s188 := s
  have h188 : Ready e (mode a) 188 u s188 := h.ready
  obtain ⟨u192,s192,h192,w188,z188⟩ := load8 h188 (by decide) (by decide) (by decide)
    14 (by decide) 2 16 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode188 (mode a) _ h188.board) (low e+16) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h188.sp];exact (BitVec.ofNat_add (low e) 16).symm)

  have out : s192.reg 14 = addr a.out := by
    rw [z188.value,value h.saved.2.2.2.1,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.argRegs 4 (by change 4 < 6;decide)
  have hq := queueFit he
  unfold Fits at hq
  have al := queueAlign he
  have lk : u64At s192.mem (low e+48) = (e.cpu.reg 1).toNat := by rw [z188.mem];exact h.saved.1
  have fr : Frame e a m s192.mem := by rw [z188.mem];exact h.toBase.exit.frame
  have outAl : a.out%8 = 0 := (active he).2.2.2.2.2.2.1
  obtain ⟨u196,s196,h196,w192,r192,v192,l192,f192⟩ := storeOutput ha h192 (by decide) (by decide) (by decide)
    16 5 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode192 (mode a) _ h192.board) (p:=queue .consolidation a) (by unfold Fits;omega) al
    (by rw [z188.other _ (by decide),h.loc];exact BitVec.add_zero _)
    (fun _ hp => .inl (by unfold Within at *;omega)) ((z188.other _ (by decide)).trans l6) lf lk fr
  obtain ⟨u200,s200,h200,w196,r196,v196,l196,f196⟩ := storeOutput ha h196 (by decide) (by decide) (by decide)
    13 5 8 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode196 (mode a) _ h196.board) (p:=queue .consolidation a+8) (by unfold Fits;omega) (by omega)
    (by rw [r192,z188.other _ (by decide),h.loc];exact (BitVec.ofNat_add _ _).symm)
    (fun _ hp => .inl (by unfold Within at *;omega)) (by rw [r192,z188.other _ (by decide),e3]) ef l192 f192
  obtain ⟨u204,s204,h204,w200,r200,v200,l200,f200⟩ := storeOutput ha h200 (by decide) (by decide) (by decide)
    13 14 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode200 (mode a) _ h200.board) (outFit he) outAl
    (by rw [r196,r192,out];exact BitVec.add_zero _)
    (fun _ hp => .inr (.inl hp)) (by rw [r196,r192,z188.other _ (by decide),e3]) ef l196 f196
  obtain ⟨u208,s208,h208,w204,r204,v204,l204,f204⟩ := storeOutput ha h204 (by decide) (by decide) (by decide)
    0 15 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode204 (mode a) _ h204.board) he.verdictFit he.verdictAligned
    (by rw [r200,r196,r192,z188.other _ (by decide),h.verdict];exact BitVec.add_zero _)
    (fun _ hp => .inr (.inr hp)) (x:=0) rfl (by decide) l200 f200
  obtain ⟨v,t,ht,w208,m208,r208⟩ := jump208 h208 True (by simp)
  rw [ite_true] at ht
  have keep (p : Nat) (h1 : queue .consolidation a ≤ p) (h2 : p+8 ≤ queue .consolidation a+16) :
      u64At s208.mem p = u64At s200.mem p := by
    apply wordEq (Nat.le_trans h2 (queueFit he))
    intro q hp
    have hs := queueIn he (q:=q) (by unfold Within at *;omega)
    have ho := outState he
    have hv' := he.stateVerdict
    exact (v204.frame _ (by unfold Apart Within at *;omega)).trans (v200.frame _ (by unfold Apart Within at *;omega))
  have out' : u64At s208.mem a.out = epoch := by
    have ap := he.outVerdict
    exact (wordEq (outFit he) (fun q hq => v204.frame q (by unfold Apart Within at *;omega))).trans v200.value
  have ll : u64At s200.mem (queue .consolidation a) = left :=
    (wordEq (by unfold Fits;omega) (fun q hq => v196.frame q (by unfold Within at *;omega))).trans v192.value
  refine ⟨_,_,⟨ht,by rw [m208];exact l204,by rw [m208];exact f204,(((((((h.held).put z188 (by unfold Guard;decide)).same r192).same r196).same r200).same r204).same r208)⟩,(((((w188.join w192).join w196).join w200).join w204).join w208),?_⟩
  rw [m208]
  exact ⟨⟨by decide,v204.value⟩,⟨ef,out'⟩,⟨lf,(keep _ (by omega) (by omega)).trans ll⟩,
    ⟨ef,(keep _ (by omega) (by omega)).trans v196.value⟩⟩

theorem failWrite {l : Site} (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : WithVerdict e m a 212 u s) :
    ∃ v t, Exit e m a 220 v t ∧ Segment e u s v t (badLog e a) ∧ rejected m a t.mem := by
  let s212 := s
  have h212 : Ready e (mode a) 212 u s212 := h.ready
  obtain ⟨u216,s216,h216,w212,z212⟩ := writeReg h212 (by decide) (by decide) (addi 6 0 4) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode212 (mode a) _ h212.board)
    (lantern_store_size.retireAddi _ _ h212.agree h212.board 6 0 4) rfl 6 (by decide) ((4#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)

  obtain ⟨v,t,ht,w216,r216,v216,l216,f216⟩ := storeOutput ha h216 (by decide) (by decide) (by decide)
    6 15 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode216 (mode a) _ h216.board) he.verdictFit he.verdictAligned
    (by rw [z212.other _ (by decide),h.verdict];exact BitVec.add_zero _)
    (fun _ hp => .inr (.inr hp)) (x:=Status.INVALID_OVERFLOW) z212.value (by decide)
    (by rw [z212.mem];exact h.saved.1) (by rw [z212.mem];exact h.toBase.exit.frame)
  refine ⟨_,_,⟨ht,l216,f216,(((h.held).put z212 (by unfold Guard;decide)).same r216)⟩,w212.join w216,⟨by decide,v216.value⟩,?_,?_⟩
  · intro q hq
    have ap := he.stateVerdict
    rw [v216.frame q (by unfold Apart Within at *;omega),z212.mem]
    exact h.original q (hl.separate q (.inl (.inl (.inl hq))))
  · intro q hq
    have ap := he.outVerdict
    rw [v216.frame q (by unfold Apart Within at *;omega),z212.mem]
    exact h.original q (hl.separate q (.inl (.inl (.inr (.inr hq)))))

end Lantern.Proofs.RISCV64.ConsolidationUpdate
