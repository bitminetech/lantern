import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Equal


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


open Lantern.Proofs.X86_64.lantern_get_blob_parameters
  (loopTrace loopReads runTrace epilogueTrace filtAddr)
open GetBlobParameters (blobScheduleCount blobEntryEpoch)

variable {b : Contract.Env} {n : Memory} {tr tr' : Trace} {rd rd' : List Val} {o : Outcome}

theorem seen (hp : SamePublic e b) : visible e = visible b := by
  obtain ⟨base,text,_,bound,_,sp,_⟩ := hp
  funext v
  simp only [visible,stack,stackLow,code,base,text,bound,sp]
  rfl

theorem sameSub (hp : SamePublic e b) (ep : epoch m a = epoch n a)
    (sc : SameSchedule m n a.source)
    (u : Observed g e m a c tr rd) (v : Observed g b n a c tr' rd') :
    tr = tr' ∧ rd = rd' := by
  obtain ⟨x,sx,ex,rfl,rfl⟩ := u.log
  obtain ⟨y,sy,ey,rfl,rfl⟩ := v.log
  have cnt := sx.count.symm.trans (sc.count.trans sy.count)
  have eq : u64At x.mem.read (tmp g e) = u64At y.mem.read (tmp g b) := ex.trans (ep.trans ey.symm)
  have same (k : Nat) (lt : k < blobScheduleCount x.mem.read a.source) :
      blobEntryEpoch x.mem.read a.source k = blobEntryEpoch y.mem.read a.source k := by
    rw [← sx.first k (by rwa [sx.count]), ← sy.first k (by rwa [← sc.count,sx.count]),
      sc.first k (by rwa [sx.count])]
  have filt : filtAddr e = filtAddr b := by
    obtain ⟨base,text,_,bound,_,sp,_⟩ := hp
    funext acc
    simp only [filtAddr,stack,stackLow,code,base,text,bound,sp]
    rfl
  have base : (child e c a x).base = (child b c a y).base := rfl
  have loop (k) (le : k ≤ blobScheduleCount x.mem.read a.source) :
      loopTrace x.mem.read (inputs g e a) (child e c a x) k =
        loopTrace y.mem.read (inputs g b a) (child b c a y) k ∧
      loopReads x.mem.read (inputs g e a) e k = loopReads y.mem.read (inputs g b a) b k := by
    induction k with
    | zero => simp only [loopTrace,loopReads,epilogueTrace,base,filt,inputs,params,and_self]
    | succ k ih =>
      have test : (blobEntryEpoch x.mem.read (inputs g e a).config k ≤ u64At x.mem.read (inputs g e a).epoch) =
          (blobEntryEpoch y.mem.read (inputs g b a).config k ≤ u64At y.mem.read (inputs g b a).epoch) :=
        congr (congrArg Nat.le (same k le)) eq
      obtain ⟨i,j⟩ := ih (by omega)
      rw [loopTrace,loopTrace,loopReads,loopReads,i,j]
      by_cases cond : blobEntryEpoch x.mem.read (inputs g e a).config k ≤ u64At x.mem.read (inputs g e a).epoch
      · have cond' := test.mp cond
        simp only [inputs,params] at cond cond'
        simp only [cond,cond',ite_true,epilogueTrace,base,filt,inputs,params,and_self]
      · have cond' := mt test.mpr cond
        simp only [inputs,params] at cond cond'
        simp only [cond,cond',ite_false,epilogueTrace,base,filt,inputs,params,and_self]
  obtain ⟨l,r⟩ := loop _ (Nat.le_refl _)
  rw [cnt] at l r
  unfold runTrace access
  change _ ++ loopTrace _ _ _ (blobScheduleCount x.mem.read a.source) =
    _ ++ loopTrace _ _ _ (blobScheduleCount y.mem.read a.source) ∧ _
  rw [cnt,base,l,r,seen hp]
  exact ⟨rfl,rfl⟩

theorem compareRun (hp : SamePublic e b) (ep : epoch m a = epoch n a)
    (sc : SameSchedule m n a.source)
    (u : Result g e m a c tr rd o) (v : Result g b n a c tr' rd' o) :
    trace g e a c tr o = trace g b a c tr' o ∧ reads e a rd o = reads b a rd' o ∧
    writes e a o = writes b a o := by
  by_cases early : o = .high ∨ o = .empty
  · rcases early with rfl | rfl <;> simp only [trace,lastTrace,reads,writes,row,hp.1,seen hp,and_self]
  obtain ⟨na,nb⟩ := not_or.mp early
  obtain ⟨rfl,rfl⟩ := sameSub hp ep sc (u.1 na nb) (v.1 na nb)
  cases o <;> simp only [trace,lastTrace,reads,writes,row,hp.1,seen hp,and_self,
    beforeCall,suffix,disp]

theorem same {p q : Instance} {u v : Trace}
    (he : contract.entry m a) (hn : contract.entry n a)
    (am : machine.admissible p m a) (an : machine.admissible q n a) (hp : machine.samePublic p q)
    (hm : ∀ x, readable m a x → m x = n x)
    (l : Run p.toEnv.fetch p.toEnv.cpu u s) (cl : closes 0 u = true)
    (r : Run q.toEnv.fetch q.toEnv.cpu v t) (cr : closes 0 v = true) :
    u = v ∧ dataBytes p.toEnv false (obs p.toEnv.cpu u) = dataBytes q.toEnv false (obs q.toEnv.cpu v) ∧
      dataBytes p.toEnv true (obs p.toEnv.cpu u) = dataBytes q.toEnv true (obs q.toEnv.cpu v) ∧
      calls p.toEnv (obs p.toEnv.cpu u) = calls q.toEnv (obs q.toEnv.cpu v) := by
  obtain ⟨g,h,w⟩ : ∃ g, Layout g p.toEnv a p.link ∧ Valid p.toEnv m a := am
  obtain ⟨k,j,y⟩ : ∃ k, Layout k q.toEnv a q.link ∧ Valid q.toEnv n a := an
  have eq := j.chosen.trans h.chosen.symm
  subst k
  rw [← hp.2] at j
  obtain ⟨ep,sc,way⟩ := sameInputs he.2 he.1 hm
  obtain ⟨xs,rx,xx⟩ := execution h w he.2 he.1
  obtain ⟨ys,ry,yy⟩ := execution j y hn.2 hn.1
  rw [← way] at yy
  obtain ⟨et,er,ew⟩ := compareRun hp.1 ep sc xx yy
  obtain ⟨ou,_,_,cu⟩ := xx
  obtain ⟨ov,_,_,cv⟩ := yy
  have tu := (closes_unique l cl cu.run (closesTrace ou).1).1
  have tv := (closes_unique r cr cv.run (closesTrace ov).1).1
  rw [tu,tv,cu.readsEq,cv.readsEq,cu.writesEq,cv.writesEq,cu.callsEq,cv.callsEq]
  exact ⟨et,er,ew,rfl⟩

theorem publicTrace : contract.PublicTrace machine := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,cl,rfl⟩ := ex
  obtain ⟨l',w',cl',rfl⟩ := ex'

  obtain ⟨hl,r,w,hc⟩ := same he hn am an pub (fun x hx => eq x hx (fun z => z)) w cl w' cl'
  exact ⟨r,w,hc,rfl,congrArg List.length hl⟩

def controlExecution (p : Instance) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, Run p.toEnv.fetch p.toEnv.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst


theorem controlTrace : VerifyDataColumnSidecar.ControlTrace contract machine controlExecution := by
  intro p q m n a s t r u he hn am an pub eq ex ex'
  obtain ⟨l,w,cl,rfl⟩ := ex
  obtain ⟨l',w',cl',rfl⟩ := ex'
  exact congrArg (List.map Prod.fst) (same he hn am an pub (fun x hx => eq x hx (fun z => z)) w cl w' cl').1

end Lantern.Proofs.X86_64.SidecarFulu
