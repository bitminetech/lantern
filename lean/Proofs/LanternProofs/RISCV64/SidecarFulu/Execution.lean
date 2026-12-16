import LanternProofs.RISCV64.SidecarFulu.Invoke
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

def trace (e : Env) (a : Args) (l : Site) (es : List Event) : Outcome → List Event
  | .high => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ (endTrace e))
  | .empty => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ ([tick e 46 [⟨false,addr (a.sidecar+40),8⟩], tick e 50] ++ (endTrace e)))
  | .excess => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ ([tick e 46 [⟨false,addr (a.sidecar+40),8⟩], tick e 50] ++ (setupTrace e a ++ ((tick e 74 [] (some l.callee) :: es) ++ ([tick e 78 [⟨false,addr (a.sidecar+40),8⟩], tick e 82 [⟨false,addr (buf e+16),8⟩], tick e 84] ++ (endTrace e))))))
  | .mismatch => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ ([tick e 46 [⟨false,addr (a.sidecar+40),8⟩], tick e 50] ++ (setupTrace e a ++ ((tick e 74 [] (some l.callee) :: es) ++ ([tick e 78 [⟨false,addr (a.sidecar+40),8⟩], tick e 82 [⟨false,addr (buf e+16),8⟩], tick e 84] ++ ([tick e 88 [⟨false,addr (a.sidecar+24),8⟩], tick e 92] ++ (endTrace e)))))))
  | .badProofs => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ ([tick e 46 [⟨false,addr (a.sidecar+40),8⟩], tick e 50] ++ (setupTrace e a ++ ((tick e 74 [] (some l.callee) :: es) ++ ([tick e 78 [⟨false,addr (a.sidecar+40),8⟩], tick e 82 [⟨false,addr (buf e+16),8⟩], tick e 84] ++ ([tick e 88 [⟨false,addr (a.sidecar+24),8⟩], tick e 92] ++ ([tick e 96 [⟨false,addr (a.sidecar+56),8⟩], tick e 100] ++ (endTrace e))))))))
  | .valid => beforeTrace e a ++ ([tick e 34 [⟨false,addr (a.sidecar+8),8⟩], tick e 38, tick e 42] ++ ([tick e 46 [⟨false,addr (a.sidecar+40),8⟩], tick e 50] ++ (setupTrace e a ++ ((tick e 74 [] (some l.callee) :: es) ++ ([tick e 78 [⟨false,addr (a.sidecar+40),8⟩], tick e 82 [⟨false,addr (buf e+16),8⟩], tick e 84] ++ ([tick e 88 [⟨false,addr (a.sidecar+24),8⟩], tick e 92] ++ ([tick e 96 [⟨false,addr (a.sidecar+56),8⟩], tick e 100] ++ ([tick e 104, tick e 106 [⟨true,addr a.out,8⟩]] ++ (endTrace e)))))))))

def Result (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (es : List Event) (o : Outcome) :=
  (o ≠ .high → o ≠ .empty → Observed e m a l es) ∧
  ∃ f, Exit e m a e.sail e.cpu f (if o = .valid then 1 else 0) (trace e a l es o)

theorem execution (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu) :
    ∃ es, Result e m a l es (outcome m a) := by
  obtain ⟨u34,s34,p34,c0⟩ := before h v he
  obtain ⟨u38,s38,q38,r38,x38,c34⟩ := run34 h v he hf p34.toReady p34.side
  have p38 := p34.move q38 r38 (by decide) (by decide) (by decide)
  obtain ⟨u42,s42,q42,r42,x42,c38⟩ := run38 p38.toReady
  have p42 := p38.move q42 r42 (by decide) (by decide) (by decide)
  have v5_42 := ((r42.2 5 (by decide)).trans x38)
  obtain ⟨u46,s46,q46,m46,r46,c42⟩ := test42 p42.toReady he v5_42 x42
  have p46 := p42.same q46 m46 r46
  by_cases b0 : ¬index m a < 128
  · rw [ite_eq_left b0] at p46
    obtain ⟨f,done⟩ := finish h v p46.toReady p46.clear
    have path : outcome m a = .high := by simp [outcome,b0]
    rw [path]
    refine ⟨[],by simp,f,?_⟩
    exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (done))
  rw [ite_eq_right b0] at p46
  obtain ⟨u50,s50,q50,r50,x50,c46⟩ := run46 h v he hf p46.toReady p46.side
  have p50 := p46.move q50 r50 (by decide) (by decide) (by decide)
  have v5_50 := x50
  obtain ⟨u54,s54,q54,m54,r54,c50⟩ := test50 p50.toReady he v5_50
  have p54 := p50.same q54 m54 r54
  by_cases b1 : commits m a = 0
  · rw [ite_eq_left b1] at p54
    obtain ⟨f,done⟩ := finish h v p54.toReady p54.clear
    have path : outcome m a = .empty := by simp [outcome,Classical.byContradiction b0,b1]
    rw [path]
    refine ⟨[],by simp,f,?_⟩
    exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (Exit.prepend (c46.join (c50)) (done)))
  rw [ite_eq_right b1] at p54

  obtain ⟨u74,s74,p74,ep,a0,a1,a2,dest,c54⟩ := setup h v he hf p54
  obtain ⟨u78,s78,es,p78,lim,ob,c74⟩ := invoke h v he hf p74 ep a0 a1 a2 dest
  obtain ⟨u82,s82,q82,r82,x82,c78⟩ := run78 h v he hf p78.toReady p78.side
  have p82 := p78.move q82 r82 (by decide) (by decide) (by decide)

  obtain ⟨u84,s84,q84,r84,x84,c82⟩ := run82 h v p82.toReady (by rw [r82.1];exact lim)
  have p84 := p82.move q84 r84 (by decide) (by decide) (by decide)
  have v5_84 := ((r84.2 5 (by decide)).trans x82)
  obtain ⟨u88,s88,q88,m88,r88,c84⟩ := test84 p84.toReady he v5_84 x84
  have p88 := p84.same q88 m88 r88
  by_cases b2 : ¬commits m a ≤ limit m a
  · rw [ite_eq_left b2] at p88
    obtain ⟨f,done⟩ := finish h v p88.toReady p88.clear
    have path : outcome m a = .excess := by simp [outcome,Classical.byContradiction b0,b1,b2]
    rw [path]
    refine ⟨es,fun _ _ => ob,f,?_⟩
    exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (Exit.prepend (c46.join (c50)) (Exit.prepend c54 (Exit.prepend c74 (Exit.prepend (c78.join (c82.join (c84))) (done))))))
  rw [ite_eq_right b2] at p88
  have v5_88 := (r88 5).trans v5_84
  obtain ⟨u92,s92,q92,r92,x92,c88⟩ := run88 h v he hf p88.toReady p88.side
  have p92 := p88.move q92 r92 (by decide) (by decide) (by decide)
  have v5_92 := ((r92.2 5 (by decide)).trans v5_88)
  obtain ⟨u96,s96,q96,m96,r96,c92⟩ := test92 p92.toReady he v5_92 x92
  have p96 := p92.same q96 m96 r96
  by_cases b3 : ¬cells m a = commits m a
  · rw [ite_eq_left b3] at p96
    obtain ⟨f,done⟩ := finish h v p96.toReady p96.clear
    have path : outcome m a = .mismatch := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,b3]
    rw [path]
    refine ⟨es,fun _ _ => ob,f,?_⟩
    exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (Exit.prepend (c46.join (c50)) (Exit.prepend c54 (Exit.prepend c74 (Exit.prepend (c78.join (c82.join (c84))) (Exit.prepend (c88.join (c92)) (done)))))))
  rw [ite_eq_right b3] at p96
  have v5_96 := (r96 5).trans v5_92
  obtain ⟨u100,s100,q100,r100,x100,c96⟩ := run96 h v he hf p96.toReady p96.side
  have p100 := p96.move q100 r100 (by decide) (by decide) (by decide)
  have v5_100 := ((r100.2 5 (by decide)).trans v5_96)
  obtain ⟨u104,s104,q104,m104,r104,c100⟩ := test100 p100.toReady he v5_100 x100
  have p104 := p100.same q104 m104 r104
  by_cases b4 : ¬proofs m a = commits m a
  · rw [ite_eq_left b4] at p104
    obtain ⟨f,done⟩ := finish h v p104.toReady p104.clear
    have path : outcome m a = .badProofs := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,Classical.byContradiction b3,b4]
    rw [path]
    refine ⟨es,fun _ _ => ob,f,?_⟩
    exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (Exit.prepend (c46.join (c50)) (Exit.prepend c54 (Exit.prepend c74 (Exit.prepend (c78.join (c82.join (c84))) (Exit.prepend (c88.join (c92)) (Exit.prepend (c96.join (c100)) (done))))))))
  rw [ite_eq_right b4] at p104
  obtain ⟨u106,s106,q106,r106,x106,c104⟩ := run104 p104.toReady
  have p106 := p104.move q106 r106 (by decide) (by decide) (by decide)

  obtain ⟨u110,s110,q110,set,_,c106⟩ := storeOutput h v he p106.toReady p106.out 5 (go106 p106.toReady)
  rw [x106] at set
  obtain ⟨f,done⟩ := finish h v q110 set
  have path : outcome m a = .valid := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,Classical.byContradiction b3,Classical.byContradiction b4]
  rw [path]
  refine ⟨es,fun _ _ => ob,f,?_⟩
  exact Exit.prepend c0 (Exit.prepend (c34.join (c38.join (c42))) (Exit.prepend (c46.join (c50)) (Exit.prepend c54 (Exit.prepend c74 (Exit.prepend (c78.join (c82.join (c84))) (Exit.prepend (c88.join (c92)) (Exit.prepend (c96.join (c100)) (Exit.prepend (c104.join (c106)) (done)))))))))

end Lantern.Proofs.RISCV64.SidecarFulu
