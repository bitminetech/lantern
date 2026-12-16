import LanternProofs.RISCV64.SeenIndex.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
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

variable {l : Layout} {T : Index}
variable {stop : Addr} {U : Index} {xs : List (Nat × Addr)}
theorem close (ha : admitted e m a) (h : Ready e a.preset 126 u s)
    (ok : Post m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 126] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i126
    (by cases a.preset <;> decide) (decode126 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i126⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i126,none⟩ : Event) = quiet e 126 := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨l,hl⟩



theorem finish (ha : admitted e m a) (H124 : Ready e a.preset 124 u s)
    (post : Post m a 0 s.mem) : Runs e m a u s [quiet e 124,quiet e 126] := by
  let s124 := s
  obtain ⟨u126,f124,H126⟩ := setShort (s := s124) H124 (by decide)
    (by cases a.preset <;> decide) i124 (by cases a.preset <;> decide) (decode124 _ _ H124.board)
    (retire124 _ _ H124.agree H124.board) rfl 10 (0) (by decide) (rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s126 := cpuPut (cpuAdvance s124 2) 10 (0)

  apply f124.pre
  apply close ha H126
  change Post m a (s126.reg 10).toNat s.mem
  simp (config := {decide := true}) only [s126,putSelf]
  exact post

def footprint (e : Env) (a : Args) (l : Layout) (xs : List (Nat × Addr)) :=
  introLog e a ++ clearLog e l 0 l.slots ++ keysLog e a ++
    fillLog e l 0 xs ++ [quiet e 124,quiet e 126]

theorem execution (he : Entry m a) (ha : admitted e m a) (pr : Fill (layout m a) 0 empty xs U) :
    Runs e m a e.sail e.cpu (footprint e a (layout m a) xs) := by
  obtain ⟨v,s₁,b₁,mem,p₁⟩ := prepare he ha
  obtain ⟨v,s₂,b₂,c₂,p₂⟩ := clearAll he ha rfl (Nat.zero_add _) b₁
    (by rw [mem];exact Cleared.init _ _ _)
  obtain ⟨v,s₃,b₃,c₃,p₃⟩ := beginKeys he ha rfl b₂ c₂
  obtain ⟨v,s₄,b₄,c₄,p₄⟩ := rebuild he ha rfl pr b₃ c₃
  have post := finishIndex he pr c₄
  simp only [footprint,List.append_assoc]

  exact p₁ _ (p₂ _ (p₃ _ (p₄ _ (finish ha b₄.live post))))

end Lantern.Proofs.RISCV64.SeenIndex
