import LanternProofs.RISCV64.AppMetObs.Invoke
noncomputable section
namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def epilogue (e : Env) : List Event :=
  [frameEvent e 12 false,quiet e 14,row e 16 (e.cpu.reg 2) []]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) := beforeCall e ++ (callEvent e a :: (nestedLog e m a ++ epilogue e))

theorem restore (ha : admitted e m a) (h : Live e a 12 u s) :
    ∃ v t, Live e a 14 v t ∧ t.reg 1 = e.cpu.reg 1 ∧ t.reg 10 = s.reg 10 ∧ t.mem = s.mem ∧
      Segment e u s v t [frameEvent e 12 false] := by
  let t := cpuPut (cpuAdvance s 2) 1 (e.cpu.reg 1)
  have loc : s.reg 2 + ((0#6).append (0#3)).zeroExtend 64 = slot e 0 := by
    rw [h.sp];exact slotAddress e 0
  obtain ⟨win,al,rd⟩ := slotGeom ha (n:=0) (by decide) (by decide)
  have rt := lantern_zero_deltas.retireCRestore _ _ h.ready.agree h.ready.board 0#6 1
    (by change RAMWindow (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) 8; rwa [loc])
    (by change (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64).toNat%8 = 0;rwa [loc])
    (by change canReadSpan e.canRead (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) 8 = true;rwa [loc])
  have next : cpuStep s (crestore 0 1) = t := by
    change cpuPut (cpuAdvance s 2) 1 (read64Mem s.mem (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64)) = _
    rw [loc,h.memory.saved]
  have mem : t.mem = s.mem := cpuPut_mem ..
  have same (g : Reg) (hg : g ≠ 1) : t.reg g = s.reg g := putOther _ _ _ _ _ hg
  obtain ⟨v,hv,w⟩ := execute16 (j:=14) (ev:=frameEvent e 12 false) h.ready (by decide) (by decide)
    (crestore 0 1) (width12 _) (decode12 _ _ h.ready.board) rt rfl rfl next
    (by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 2) (by rw [mem];exact h.ready.code)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,by
      change [DataAccess.mk false (s.reg 2 + ((0#6).append (0#3)).zeroExtend 64) 8] = _
      rw [loc],rfl⟩)
  exact ⟨v,t,⟨hv,(same _ (by decide)).trans h.sp,
    fun k hk ne => (same _ (distinct hk ne 1 (by decide))).trans (h.held k hk ne),
    by rw [mem];exact h.memory⟩,putSelf _ _ _ _ (by decide),same _ (by decide),mem,w⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f : Final, Walk e.canRead false e.sail e.cpu f.sail f.cpu (events e m a) ∧ machine.returned e f ∧
      result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬stack e q → ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨u,s,h,start,ra,i,p,o,z⟩ := enter ha
  obtain ⟨v,t,ht,res,body⟩ := invoke ha he h ra i p o z
  obtain ⟨w,r,hr,link,st,mem,leave⟩ := restore ha ht
  obtain ⟨y,hy,pop⟩ := putShort hr.ready (by decide) (by decide) (caddi 16 2) (width14 _)
    (decode14 _ _ hr.ready.board) (lantern_zero_deltas.retireCAddi _ _ hr.ready.agree hr.ready.board _ _) rfl rfl 2 (e.cpu.reg 2)
    (by change cpuPut (cpuAdvance r 2) 2 (r.reg 2 + 16) = _
        rw [hr.sp,lowEq ha,BitVec.sub_add_cancel];rfl) rfl
  rw [hr.sp] at pop
  let q := cpuPut (cpuAdvance r 2) 2 (e.cpu.reg 2)
  change Ready e a 16 y q at hy
  have other (g : Reg) (hg : g ≠ 2) : q.reg g = r.reg g := putOther _ _ _ _ _ hg
  have sp : q.reg 2 = e.cpu.reg 2 := putSelf _ _ _ _ (by decide)
  have restored : q.reg 1 = e.cpu.reg 1 := (other _ (by decide)).trans link
  have even : (q.reg 1).toNat%2 = 0 := by rw [restored];exact ha.2.1.raEven
  obtain ⟨y',retired,_,ag,sys⟩ := lantern_zero_deltas.retireRet _ _ hy.agree hy.board even
  have last := step16 hy.agree hy.board hy.code 16 (by decide) (by decide) hy.pc ret
    (width16 _) (decode16 _ _ hy.board) retired
  let f : Final := ⟨y',cpuStep q ret⟩
  have done : Walk e.canRead false y q f.sail f.cpu [row e 16 (e.cpu.reg 2) []] := by
    have ev : stepEvent false q ret = row e 16 (e.cpu.reg 2) [] :=
      Event.mk.injEq .. |>.mpr ⟨hy.pc,sp,rfl,rfl⟩
    rw [← ev]
    exact .last rfl last rfl ag
  have all := ((start.join body).join leave).join pop
  have memory : f.cpu.mem = t.mem := (show q.mem = r.mem from cpuPut_mem ..).trans mem
  refine ⟨f,?_,⟨⟨restored,?_⟩,all.2.trans sys⟩,?_,?_⟩
  · have walk := all.1 done
    simp only [events,epilogue,quiet,List.append_assoc,List.cons_append,List.nil_append] at walk ⊢
    exact walk
  · intro k hk
    by_cases eq : k = 2
    · subst k;exact sp
    exact (other _ (distinct hk eq 2 (by decide))).trans (hr.held k hk eq)
  · rw [memory,show f.cpu.reg 10 = t.reg 10 from (other 10 (by decide)).trans st]
    exact res
  · rw [memory]
    exact fun q ns hw => (ht.memory.outside q ns hw).trans (ha.2.1.memory q)

end Lantern.Proofs.RISCV64.AppMetObs
