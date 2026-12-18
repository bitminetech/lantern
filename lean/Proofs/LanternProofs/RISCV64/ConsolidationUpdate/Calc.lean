import LanternProofs.RISCV64.ConsolidationUpdate.Product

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

open ChurnQueue (Input)

def calcLog (e : Env) (y : Input) :=
  selectLog e y ++ [quiet e 124] ++ if y.amount ≤ y.available then [quiet e 184] else
  [quiet e 128] ++ if y.rate = 0 then [] else [quiet e 132,quiet e 136,quiet e 140,quiet e 144,quiet e 148,quiet e 152] ++
    if 2^64 ≤ y.advanced then [] else [quiet e 156,quiet e 160,quiet e 164,quiet e 168] ++
    if y.product < 2^64 then [quiet e 172,quiet e 176] ++
      (if 2^64 ≤ y.enough then [] else [quiet e 180,quiet e 184])
    else []

def Computed (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (t : CPU) :=
  match (x m a).evaluate with
  | .error _ => WithVerdict e m a 212 v t
  | .ok (epoch,left) => Data e m a 188 v t ∧ t.reg 13 = addr epoch ∧ t.reg 16 = addr left ∧
      epoch < 2^64 ∧ left < 2^64

theorem compute (b : (x m a).Bounded) (h : Data e m a 108 u s)
    (first : s.reg 13 = addr (x m a).first) (left : s.reg 16 = addr (x m a).left)
    (earliest : s.reg 17 = addr (x m a).earliest) :
    ∃ v t, Segment e u s v t (calcLog e (x m a)) ∧ Computed e m a v t := by
  obtain ⟨_,_,ws,hs,ep,av⟩ := selectQueue b h first left earliest
  obtain ⟨_,_,hv,wv,mv,rv⟩ := jump124 hs.ready ((x m a).amount ≤ (x m a).available) (by
    rw [hs.amount,av,val b.amount,val (Input.availableLt b)])
  have d := hs.carry hv mv (hs.held.same rv) (by rw [rv,hs.verdict]) (by rw [rv,hs.loc])
    (by rw [rv,hs.amount]) (by rw [rv,hs.rate])
  have v6 := (rv 16).trans av
  have v3 := (rv 13).trans ep
  have pre := ws.join wv
  unfold calcLog Computed Input.evaluate
  by_cases le : (x m a).amount ≤ (x m a).available
  · simp only [ite_eq_left le] at d ⊢
    obtain ⟨_,_,wt,ht,t3,t6⟩ := subtract d v6 le
    exact ⟨_,_,pre.join wt,ht,t3.trans v3,t6,Input.epochLt b,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Input.availableLt b)⟩
  have gt := Nat.lt_of_not_ge le
  simp only [ite_eq_right le] at d ⊢
  obtain ⟨_,_,hw,ww,mw,rw'⟩ := jump128 d.ready ((x m a).rate = 0) (by rw [d.rate];exact addrZero b.rate)
  have z := d.carry hw mw (d.held.same rw') (by rw [rw',d.verdict]) (by rw [rw',d.loc])
    (by rw [rw',d.amount]) (by rw [rw',d.rate])
  by_cases zero : (x m a).rate = 0
  · simp only [zero,ite_true,List.append_nil] at z ⊢
    exact ⟨_,_,pre.join ww,z.toWithVerdict⟩
  simp only [ite_eq_right zero] at z ⊢
  obtain ⟨_,_,wp,hp,p3,p6,p10⟩ := divide b z ((rw' 13).trans v3) ((rw' 16).trans v6) gt zero
  by_cases over : 2^64 ≤ (x m a).advanced
  · rw [ite_eq_left over] at hp
    simp only [ite_eq_left over,Nat.not_lt_of_ge over,false_and,ite_false,List.append_nil]
    exact ⟨_,_,pre.join (ww.join wp),hp.toWithVerdict⟩
  rw [ite_eq_right over] at hp
  have ad := Nat.lt_of_not_ge over
  simp only [ite_eq_right over,ad,true_and]
  obtain ⟨_,_,wq,hq,q3,q6,q11⟩ := product b hp p3 p6 p10 gt
  by_cases mul : (x m a).product < 2^64
  · rw [ite_eq_right (fun f => f mul)] at hq
    simp only [mul,ite_true,true_and]
    obtain ⟨_,s180,wr',hr,r3,r6⟩ := addAmount b hq q3 q6 q11 mul
    by_cases sum : 2^64 ≤ (x m a).enough
    · rw [ite_eq_left sum] at hr
      simp only [ite_eq_left sum,ite_eq_right (Nat.not_lt_of_ge sum),List.append_nil]
      exact ⟨_,_,pre.join (ww.join (wp.join (wq.join wr'))),hr.toWithVerdict⟩
    rw [ite_eq_right sum] at hr
    simp only [ite_eq_right sum,ite_eq_left (Nat.lt_of_not_ge sum)]
    have h180 := hr.ready
    obtain ⟨u184,s184,h184,w180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 16 28 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode180 (mode a) _ h180.board)
      (lantern_store_size.retireAddi _ _ h180.agree h180.board 16 28 0) rfl 16 (by decide) (s180.reg 28) (by change cpuPut (cpuAdvance s180 4) 16 (s180.reg 28 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
      (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
    have last := (hr.carry h184 (by rw [z180.mem]) ((hr.held).put z180 (by unfold Guard;decide)) (by rw [z180.other 15 (by decide),hr.verdict]) (by rw [z180.other 5 (by decide),hr.loc]) (by rw [z180.other 11 (by decide),hr.amount]) (by rw [z180.other 12 (by decide),hr.rate]))
    have cov := Input.covers gt (Nat.pos_of_ne_zero zero)
    obtain ⟨_,_,wt,ht,t3,t6⟩ := subtract last (z180.value.trans r6) cov
    exact ⟨_,_,pre.join (ww.join (wp.join (wq.join (wr'.join (w180.join wt))))),ht,t3.trans ((z180.other _ (by decide)).trans r3),t6,
      ad,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_not_ge sum)⟩
  · rw [ite_eq_left mul] at hq
    simp only [mul,false_and,ite_false,List.append_nil]
    exact ⟨_,_,pre.join (ww.join (wp.join wq)),hq.toWithVerdict⟩

end Lantern.Proofs.RISCV64.ConsolidationUpdate
