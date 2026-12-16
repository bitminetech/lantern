import LanternProofs.X86_64.SeenAddBlock.Steps

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem visibleQ {i : Instr} {w : Bool} {b : Val}
    (access : opAccess i s = [⟨w,b,8⟩]) :
    bytesOf e w [(s,i)] = visible e b := by
  simp only [bytesOf,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    access,List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil]
  rfl

theorem readOriginal (v : Valid e m a) (ho : Outside e s.mem) (p : Nat) (fit : Fits p 8)
    (rd : ∀ x, Within p 8 x → Readable a x) :
    s.mem.readSize .q (addr p) = addr (u64At m p) := by
  refine Eq.trans ?_ (readSize_q_eq_ofNat_u64At e.cpu.mem m p v.memory fit)
  apply readSize_eq_of_agree
  intro i hi
  exact ho _ (fun hs => (v.stackApart _ hs).2.1 (rd _ (within_of_add fit hi)))

theorem fsub (e : Contract.Env) : frame e - 8#64 = callAddr e := by
  unfold frame callAddr addr;bv_omega

end Lantern.Proofs.X86_64.SeenAddBlock
