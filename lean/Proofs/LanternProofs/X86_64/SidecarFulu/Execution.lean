import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Finish


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


def beforeCall (g : Bool) (e : Contract.Env) (a : Args) (c : Val) := [row e 0 f0, row e 4 f4, row e 9 f9, row e 14 f14, row e 21 f21, row e 29 f29, row e 31 f31, row e 36 f36, row e 38 f38, row e 42 (shrSlot a.preset), row e 46 f46, row e 50 f50, row e 53 f53, row e 58 (f58 (disp g e c))]
def suffix (e : Contract.Env) : Outcome → Trace
  | .high => []
  | .empty => []
  | .excess => [row e 63 f63, row e 68 f68, row e 72 f72, row e 77 f77] ++ lastTrace e
  | .mismatch => [row e 63 f63, row e 68 f68, row e 72 f72, row e 77 f77, row e 79 f79, row e 83 f83] ++ lastTrace e
  | .badProofs => [row e 63 f63, row e 68 f68, row e 72 f72, row e 77 f77, row e 79 f79, row e 83 f83, row e 85 f85, row e 89 f89] ++ lastTrace e
  | .valid => [row e 63 f63, row e 68 f68, row e 72 f72, row e 77 f77, row e 79 f79, row e 83 f83, row e 85 f85, row e 89 f89, row e 91 f91, row e 96 f96] ++ lastTrace e

def trace (g : Bool) (e : Contract.Env) (a : Args) (c : Val) (tr : Trace) : Outcome → Trace
  | .high => [row e 0 f0, row e 4 f4, row e 9 f9, row e 14 f14, row e 21 f21, row e 29 f29] ++ lastTrace e
  | .empty => [row e 0 f0, row e 4 f4, row e 9 f9, row e 14 f14, row e 21 f21, row e 29 f29, row e 31 f31, row e 36 f36] ++ lastTrace e
  | .excess => beforeCall g e a c ++ (tr ++ suffix e .excess)
  | .mismatch => beforeCall g e a c ++ (tr ++ suffix e .mismatch)
  | .badProofs => beforeCall g e a c ++ (tr ++ suffix e .badProofs)
  | .valid => beforeCall g e a c ++ (tr ++ suffix e .valid)

def reads (e : Contract.Env) (a : Args) (rd : List Val) : Outcome → List Val
  | .high => visible e (addr a.sidecar + addr 8)
  | .empty => visible e (addr a.sidecar + addr 8) ++ visible e (addr a.sidecar + addr 40)
  | .excess => visible e (addr a.sidecar + addr 8) ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 64) ++ rd ++ visible e (addr a.sidecar + addr 40)
  | .mismatch => visible e (addr a.sidecar + addr 8) ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 64) ++ rd ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 24)
  | .badProofs => visible e (addr a.sidecar + addr 8) ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 64) ++ rd ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 24) ++ visible e (addr a.sidecar + addr 56)
  | .valid => visible e (addr a.sidecar + addr 8) ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 64) ++ rd ++ visible e (addr a.sidecar + addr 40) ++ visible e (addr a.sidecar + addr 24) ++ visible e (addr a.sidecar + addr 56)


def writes (e : Contract.Env) (a : Args) (o : Outcome) :=
  visible e (addr a.out) ++ (if o = .valid then visible e (addr a.out) else [])
def names (o : Outcome) := if o = .high ∨ o = .empty then [] else ["lantern_get_blob_parameters"]

def Result (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val)
    (tr : Trace) (rd : List Val) (o : Outcome) :=
  (o ≠ .high → o ≠ .empty → Observed g e m a c tr rd) ∧
  ∃ f, Final e m a f (if o = .valid then 1 else 0) ∧
    Chunk e e e.cpu f (trace g e a c tr o) (reads e a rd o) (writes e a o) (names o)

theorem execution (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu) :
    ∃ tr rd, Result g e m a c tr rd (outcome m a) := by
  obtain ⟨s21,u21,side21,src21,init⟩ := start h v he
  obtain ⟨s31,u31,reg31,ch21⟩ := test21 h v he hf u21 side21
  by_cases b0 : ¬index m a < 128
  · rw [ite_eq_left b0] at u31
    obtain ⟨f,done,ret⟩ := finish h v u31
    have path : outcome m a = .high := by simp [outcome,b0]
    rw [path]
    refine ⟨[],[],by simp,f,done,?_⟩
    simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ret))
  rw [ite_eq_right b0] at u31
  have side31 : s31.regs.get .rdi = addr a.sidecar := by rw [reg31,side21]
  have src31 : s31.regs.get .rsi = addr a.source := by rw [reg31,src21]
  obtain ⟨s38,u38,reg38,ch31⟩ := test31 h v he hf u31 side31
  by_cases b1 : commits m a = 0
  · rw [ite_eq_left b1] at u38
    obtain ⟨f,done,ret⟩ := finish h v u38
    have path : outcome m a = .empty := by simp [outcome,Classical.byContradiction b0,b1]
    rw [path]
    refine ⟨[],[],by simp,f,done,?_⟩
    simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ch31.join (ret)))
  rw [ite_eq_right b1] at u38
  have side38 : s38.regs.get .rdi = addr a.sidecar := by rw [reg38,side31]
  have src38 : s38.regs.get .rsi = addr a.source := by rw [reg38,src31]

  obtain ⟨st,pr,pref⟩ := setup h v he hf u38 side38 src38
  obtain ⟨s63,tr,rd,u63,childRun,ob⟩ := invoke h v he hf pr
  obtain ⟨s72,u72,side72,rax72,load⟩ := reload h v he hf u63
  obtain ⟨s79,u79,reg79,ch72⟩ := test72 h v he hf u72 side72 rax72
  by_cases b2 : ¬commits m a ≤ limit m a
  · rw [ite_eq_left b2] at u79
    obtain ⟨f,done,ret⟩ := finish h v u79
    have path : outcome m a = .excess := by simp [outcome,Classical.byContradiction b0,b1,b2]
    rw [path]
    refine ⟨tr,rd,fun _ _ => ob,f,done,?_⟩
    simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ch31.join (pref.join (childRun.join (load.join (ch72.join (ret)))))))
  rw [ite_eq_right b2] at u79
  have side79 : s79.regs.get .rdi = addr a.sidecar := by rw [reg79,side72]
  have rax79 : s79.regs.get .rax = addr (commits m a) := by rw [reg79,rax72]
  obtain ⟨s85,u85,reg85,ch79⟩ := test79 h v he hf u79 side79 rax79
  by_cases b3 : ¬cells m a = commits m a
  · rw [ite_eq_left b3] at u85
    obtain ⟨f,done,ret⟩ := finish h v u85
    have path : outcome m a = .mismatch := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,b3]
    rw [path]
    refine ⟨tr,rd,fun _ _ => ob,f,done,?_⟩
    simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ch31.join (pref.join (childRun.join (load.join (ch72.join (ch79.join (ret))))))))
  rw [ite_eq_right b3] at u85
  have side85 : s85.regs.get .rdi = addr a.sidecar := by rw [reg85,side79]
  have rax85 : s85.regs.get .rax = addr (commits m a) := by rw [reg85,rax79]
  obtain ⟨s91,u91,reg91,ch85⟩ := test85 h v he hf u85 side85 rax85
  by_cases b4 : ¬proofs m a = commits m a
  · rw [ite_eq_left b4] at u91
    obtain ⟨f,done,ret⟩ := finish h v u91
    have path : outcome m a = .badProofs := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,Classical.byContradiction b3,b4]
    rw [path]
    refine ⟨tr,rd,fun _ _ => ob,f,done,?_⟩
    simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ch31.join (pref.join (childRun.join (load.join (ch72.join (ch79.join (ch85.join (ret)))))))))
  rw [ite_eq_right b4] at u91
  obtain ⟨s103,u103,pub⟩ := publish h v he u91
  obtain ⟨f,done,ret⟩ := finish h v u103
  have path : outcome m a = .valid := by simp [outcome,Classical.byContradiction b0,b1,Classical.byContradiction b2,Classical.byContradiction b3,Classical.byContradiction b4]
  rw [path]
  refine ⟨tr,rd,fun _ _ => ob,f,done,?_⟩
  simpa [trace,beforeCall,suffix,reads,writes,names,List.append_assoc] using init.join (ch21.join (ch31.join (pref.join (childRun.join (load.join (ch72.join (ch79.join (ch85.join (pub.join (ret))))))))))

end Lantern.Proofs.X86_64.SidecarFulu
