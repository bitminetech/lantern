import LanternProofs.AppDbRecordStores
import LanternProofs.ARM64.lantern_app_db_record.Fields

namespace Lantern.Proofs.ARM64.lantern_app_db_record

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def route {α : Type} (m : Lantern.Reference.Memory) (a : Args) (h l c y : List α) :=
  if a.bytes < a.stop then h else
  if a.room < payload m a then h ++ l else
  if diff m a = 0 then h ++ l ++ c ++ y else h ++ l ++ c

def prefixTrace (e : Env) (a : Args) (m : Lantern.Reference.Memory) :=
  route m a (boundsEvents e a) (lengthEvents e a) (checkEvents e a) (hitEvents e)

theorem prepare {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 19 ∧ get t 14 = addr (Lantern.Reference.AppDbRecord.ref m a) ∧
      Framed m a t.mem.read8 ∧ Fragment e e.state t (prefixTrace e a m) := by
  have frame {t : State} (same : t.mem = e.state.mem) : Framed m a t.mem.read8 := by
    rw [same]
    exact fun q _ => ha.2.memory q
  obtain ⟨s,p,mem,z,off,bytes,stop,seg,w⟩ := inspect he ha
  rw [ref_eq he]
  by_cases short : a.bytes < a.stop
  · simp only [prefixTrace,route,ite_eq_left short] at p ⊢
    exact ⟨s,p,z,frame mem,w⟩
  have ok := Nat.le_of_not_gt short
  rw [ite_eq_right short] at p
  obtain ⟨u,pu,mu,zu,ou,base,len,wu⟩ :=
    inspectLength he ha ok p mem off bytes stop seg
  have a1 := fragmentAppend w wu
  by_cases long : a.room < payload m a
  · simp only [prefixTrace,route,ite_eq_right short,ite_eq_left long] at pu ⊢
    exact ⟨u,pu,zu.trans z,frame mu,a1⟩
  rw [ite_eq_right long] at pu
  obtain ⟨c,pc,mc,zc,oc,wc⟩ := inspectFields he ha ok
    (sz := u64At m (a.base+56)) (part := u64At m (a.base+64)) (n := payload m a) rfl rfl pu mu base len
  change At e c (if diff m a = 0 then 18 else 19) at pc
  have a2 := fragmentAppend a1 wc
  by_cases good : diff m a = 0
  · rw [ite_eq_left good] at pc
    obtain ⟨t,pt,mt,vt,wt⟩ := found ha pc (oc.trans ou)
    have a3 := fragmentAppend a2 wt
    simp only [prefixTrace,route,ite_eq_right short,ite_eq_right long,ite_eq_left good]
    exact ⟨t,pt,vt,frame (mt.trans mc),a3⟩
  · simp only [prefixTrace,route,ite_eq_right short,ite_eq_right long,ite_eq_right good] at pc ⊢
    exact ⟨c,pc,zc.trans (zu.trans z),frame mc,a2⟩

end Lantern.Proofs.ARM64.lantern_app_db_record
