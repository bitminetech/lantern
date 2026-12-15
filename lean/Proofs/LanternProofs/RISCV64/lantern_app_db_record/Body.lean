import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Fields

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.AppDbRecord


def route {α : Type} (m : Lantern.Reference.Memory) (a : Args) (h l c y : List α) :=
  if a.bytes < a.stop then h else
  if a.room < payload m a then h ++ l else
  if diff m a = 0 then h ++ l ++ c ++ y else h ++ l ++ c

def prefixTrace (e : Env) (a : Args) (m : Lantern.Reference.Memory) :=
  route m a (boundsEvents e a) (lengthEvents e a) (checkEvents e a) (hitEvents e)

theorem prepare {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    ∃ bt t, At e bt t 17 ∧ get t 30 = addr (Lantern.Reference.AppDbRecord.ref m a) ∧
      Framed m a t.mem ∧ Fragment e e.sail e.cpu bt t (prefixTrace e a m) := by
  have frame {t : CPU} (same : t.mem = e.cpu.mem) : Framed m a t.mem := by
    rw [same]
    exact fun q _ => ha.2.1.memory q
  obtain ⟨b,s,p,mem,z,off,bytes,stop,seg,w⟩ := inspect he ha
  rw [ref_eq he]
  by_cases short : a.bytes < a.stop
  · simp only [prefixTrace,route,ite_eq_left short] at p ⊢
    exact ⟨b,s,p,z,frame mem,w⟩
  have ok := Nat.le_of_not_gt short
  rw [ite_eq_right short] at p
  obtain ⟨bu,u,pu,mu,zu,ou,base,len,wu⟩ :=
    inspectLengthAt he ha ok (n := payload m a) rfl p mem off bytes stop seg
  have a1 := fragmentAppend w wu
  by_cases long : a.room < payload m a
  · simp only [prefixTrace,route,ite_eq_right short,ite_eq_left long] at pu ⊢
    exact ⟨bu,u,pu,zu.trans z,frame mu,a1⟩
  rw [ite_eq_right long] at pu
  obtain ⟨bc,c,pc,mc,zc,oc,wc⟩ := inspectFields he ha ok
    (sz := u64At m (a.base+56)) (part := u64At m (a.base+64)) (n := payload m a) rfl rfl pu mu base len
  change At e bc c (if diff m a = 0 then 16 else 17) at pc
  have a2 := fragmentAppend a1 wc
  by_cases good : diff m a = 0
  · rw [ite_eq_left good] at pc
    obtain ⟨bt,t,pt,mt,vt,wt⟩ := found pc (oc.trans ou)
    have a3 := fragmentAppend a2 wt
    simp only [prefixTrace,route,ite_eq_right short,ite_eq_right long,ite_eq_left good]
    exact ⟨bt,t,pt,vt,frame (mt.trans mc),a3⟩
  · simp only [prefixTrace,route,ite_eq_right short,ite_eq_right long,ite_eq_right good] at pc ⊢
    exact ⟨bc,c,pc,zc.trans (zu.trans z),frame mc,a2⟩

end Lantern.Proofs.RISCV64.lantern_app_db_record
