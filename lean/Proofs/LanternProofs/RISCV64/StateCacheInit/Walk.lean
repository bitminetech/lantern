import LanternProofs.RISCV64.StateCacheInit.Fill
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def epilogue (e : Env) (i : Nat) : List Event :=
  [frameEvent e i false,quiet e (i+2),row e (i+4) (e.cpu.reg 2) []]

def events (e : Env) (a : Args) :=
  beforeCall e ++ (callEvent e false :: nestedLog e a false) ++ checkLog e a ++
    if a.room < a.need then quiet e 82 :: epilogue e 84
    else writes e a ++ (callEvent e true :: nestedLog e a true) ++ epilogue e 76

def Done (e : Env) (m : Lantern.Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (es : List Event) :=
  ∃ f : Final, Walk e.canRead false u s f.sail f.cpu es ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬stack e q → ¬Writable a q → f.cpu.mem q = m q)

theorem Segment.done {xs ys : List Event} (w : Segment e u s v t xs) (d : Done e m a v t ys) :
    Done e m a u s (xs++ys) := by
  obtain ⟨f,h,r,sys,p⟩ := d
  exact ⟨f,w.1 h,r,w.2.trans sys,p⟩

theorem finish (ha : admitted e m a) (ht : Live e a i v t) (atExit : i = 76 ∨ i = 84)
    (res : result m a (t.reg 10).toNat t.mem) : Done e m a v t (epilogue e i) := by
  have lim : i+6 ≤ 90 := by omega
  have even : i%2 = 0 := by omega
  have dec : Dec16 (reloc e.base a) v i (crestore 4 1) := by
    rcases atExit with rfl|rfl
    · exact decode76 _ _ ht.ready.board
    · exact decode84 _ _ ht.ready.board
  have width : isRVC (half (reloc e.base a) i) = true := by
    rcases atExit with rfl|rfl
    · exact width76 _
    · exact width84 _
  obtain ⟨w,r,hr,leave,link,unchanged,mem⟩ := loadSlot ha ht even (by omega) 1 4
    (by decide) width dec 32 (by decide) (by decide) rfl _ ht.memory.saved
  have st := unchanged 10 (by decide)
  have dec' : Dec16 (reloc e.base a) w (i+2) release := by
    rcases atExit with rfl|rfl
    · exact decode78 _ _ hr.ready.board
    · exact decode86 _ _ hr.ready.board
  have width' : isRVC (half (reloc e.base a) (i+2)) = true := by
    rcases atExit with rfl|rfl
    · exact width78 _
    · exact width86 _
  obtain ⟨y,hy,pop⟩ := putShort hr.ready (by omega) (by omega) release width' dec'
    (retireRelease _ _ hr.ready.agree hr.ready.board) rfl rfl 2 (e.cpu.reg 2)
    (by change cpuPut (cpuAdvance r 2) 2 (r.reg 2 + 48) = _
        rw [hr.sp,lowEq ha,BitVec.sub_add_cancel];rfl) rfl
  rw [hr.sp] at pop
  let q := cpuPut (cpuAdvance r 2) 2 (e.cpu.reg 2)
  change Ready e a (i+4) y q at hy
  have other (g : Reg) (hg : g ≠ 2) : q.reg g = r.reg g := putOther _ _ _ _ _ hg
  have sp : q.reg 2 = e.cpu.reg 2 := putSelf _ _ _ _ (by decide)
  have restored : q.reg 1 = e.cpu.reg 1 := (other _ (by decide)).trans link
  have even : (q.reg 1).toNat%2 = 0 := by rw [restored];exact ha.2.1.raEven
  obtain ⟨y',retired,_,ag,sys⟩ := lantern_zero_deltas.retireRet _ _ hy.agree hy.board even
  have d : Dec16 (reloc e.base a) y (i+4) ret := by
    rcases atExit with rfl|rfl
    · exact decode80 _ _ hy.board
    · exact decode88 _ _ hy.board
  have widthRet : isRVC (half (reloc e.base a) (i+4)) = true := by
    rcases atExit with rfl|rfl
    · exact width80 _
    · exact width88 _
  have last := step16 hy.agree hy.board hy.code (i+4) (by omega) (by omega) hy.pc ret widthRet d retired
  let f : Final := ⟨y',cpuStep q ret⟩
  have done : Walk e.canRead false y q f.sail f.cpu [row e (i+4) (e.cpu.reg 2) []] := by
    have ev : stepEvent false q ret = row e (i+4) (e.cpu.reg 2) [] :=
      Event.mk.injEq .. |>.mpr ⟨hy.pc,sp,rfl,rfl⟩
    rw [← ev]
    exact .last rfl last rfl ag
  have all := leave.join pop
  have memory : f.cpu.mem = t.mem := (show q.mem = r.mem from cpuPut_mem ..).trans mem
  refine ⟨f,?_,⟨restored,?_⟩,all.2.trans sys,?_,?_⟩
  · have walk := all.1 done
    exact walk
  · intro k hk
    by_cases eq : k = 2
    · subst k;exact sp
    exact (other _ (distinct hk eq 2 (by decide))).trans (hr.held k hk eq)
  · rw [memory,show f.cpu.reg 10 = t.reg 10 from (other 10 (by decide)).trans st]
    exact res
  · rw [memory]
    exact fun q ns hw => (ht.memory.outside q ns hw).trans (ha.2.1.memory q)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f : Final, Walk e.canRead false e.sail e.cpu f.sail f.cpu (events e a) ∧ machine.returned e f ∧
      result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬stack e q → ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨u,s,h,start,args,ra,i,p,o,z⟩ := enter ha
  obtain ⟨v,t,ht,res,body⟩ := invoke ha he false (by simp [Lantern.Reference.StateCacheInit.Ready]) h ra i p o z
  obtain ⟨u82,s82,h82,checked,idx,ptr,cache⟩ := check ha he args ht res
  have done : Done e m a e.sail e.cpu (events e a) := by
    unfold events
    apply ((start.join body).join checked).done
    by_cases small : a.room < a.need
    · rw [ite_eq_left small] at h82 ⊢
      obtain ⟨u84,s84,h84,w82,m82,v82,k82⟩ := advance h82 (d:=10) (by decide)
        (putShort h82.ready (by decide) (by decide) (cimm 1 10) (width82 _) (decode82 _ _ h82.ready.board)
          (lantern_zero_deltas.retireCLi _ _ h82.ready.agree h82.ready.board 1 10) rfl rfl 10 (1) rfl rfl)
      have r : result m a (s84.reg 10).toNat s84.mem := by
        rw [m82,v82];exact failure he small cache
      exact w82.done (finish ha h84 (Or.inr rfl) r)
    · rw [ite_eq_right small] at h82 ⊢
      have ok := Nat.le_of_not_lt small
      obtain ⟨u',s',h',writes,prep,ra',idx',ptr',out',trees⟩ := fill ha he h82 ok idx ptr cache
      obtain ⟨v',t',ht',ret,last⟩ := invoke ha he true (fun _ => ok) h' ra' idx' ptr' out' trees
      exact (writes.join last).done (finish ha ht' (Or.inl rfl) (ret prep))
  obtain ⟨f,w,r,sys,g⟩ := done
  exact ⟨f,w,⟨r,sys⟩,g⟩

end Lantern.Proofs.RISCV64.StateCacheInit
