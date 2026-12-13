import LanternProofs.X86_64.lantern_zero_deltas.Return

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev Loaded (e : Env) (c : Val) (mem : Mem) : Prop :=
  bytesLoaded (linkedBytes (callDisp e c)) e.base mem ∧ bytesLoaded zBytes c mem

theorem stackAt {e : Env} {c : Val} (hm : Match e c) (n i : Nat)
    (h : n + i < 24) :
    stack e (callSP e + addr n + addr i) := by
  unfold stack stackLow
  rw [hm.bound]
  have heq : sp e + 8 - addr 24 = callSP e := by
    dsimp only [addr, callSP]
    bv_omega
  change (callSP e + addr n + addr i - (sp e + 8 - addr 24)).toNat < _
  rw [heq, BitVec.add_assoc, BitVec.add_comm (callSP e), BitVec.add_sub_cancel,
    addr, addr, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

theorem headerWriteWithin {m : Memory} {a : Args} (hcap : required m a ≤ a.extent)
    (he : Entry m a) {n i : Nat} (hn : n + i < 24) :
    writable m a (addr (a.list + n) + addr i) := by
  have hf : Fits a.list a.extent := he.listFits
  have h : n + i < a.extent := by unfold required at hcap; omega
  rw [show addr (a.list + n) + addr i = addr a.list + addr (n+i) by
    simp [addr, BitVec.ofNat_add, BitVec.add_assoc]]
  exact within_of_add hf h

private theorem codeByte {e : Env} {c : Val} (hm : Match e c) (k : Nat)
    (hk : k < (linkedBytes (callDisp e c)).size) : code e (e.base + addr k) := by
  rw [imageSize] at hk
  unfold code
  rwa [hm.size, BitVec.add_comm, BitVec.add_sub_cancel, addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem calleeByte (c : Val) (k : Nat) (hk : k < zBytes.size) :
    calleeCode c (c + addr k) := by
  have hb : zBytes.size = 11 := by decide
  unfold calleeCode
  rwa [BitVec.add_comm, BitVec.add_sub_cancel, addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem keepLoaded {e : Env} {c : Val} (hm : Match e c) {mem : Mem}
    (hcode : Loaded e c mem) {w v : Val}
    (houter : ∀ i < 8, ¬code e (w + addr i))
    (hcallee : ∀ i < 8, e.authority.writable (w + addr i)) :
    Loaded e c (mem.writeSize .q w v) := by
  constructor
  · refine ⟨hcode.1.1, fun k => ⟨(hcode.1.2 k).1, ?_⟩⟩
    change (mem.writeN w v 8).read (e.base + addr k.val) = _
    rw [writeN_read_outside _ _ _ _ _ (fun i hi h => houter i hi (h ▸ codeByte hm k.val k.isLt))]
    exact (hcode.1.2 k).2
  · refine ⟨hcode.2.1, fun k => ⟨(hcode.2.2 k).1, ?_⟩⟩
    change (mem.writeN w v 8).read (c + addr k.val) = _
    rw [writeN_read_outside _ _ _ _ _ (fun i hi h => by
      apply (hm.calleePermissions _ (calleeByte c k.val k.isLt)).2.2
      rw [h]
      exact hcallee i hi)]
    exact (hcode.2.2 k).2

theorem dataKeepsLoaded {e : Env} {m : Memory} {a : Args} {c : Val}
    (hm : Match e c) (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    {mem : Mem} (hcode : Loaded e c mem) {w v : Val}
    (hw : ∀ i < 8, writable m a (w + addr i)) :
    Loaded e c (mem.writeSize .q w v) :=
  keepLoaded hm hcode (fun i hi => ha.dataApart _ (hw i hi))
    (fun i hi => (ha.writePerm _ (hw i hi)).2)

theorem frameKeepsLoaded {e : Env} {m : Memory} {a : Args} {c : Val}
    (hm : Match e c) (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    {mem : Mem} (hcode : Loaded e c mem) {w v : Val}
    (hw : ∀ i < 8, stack e (w + addr i)) :
    Loaded e c (mem.writeSize .q w v) :=
  keepLoaded hm hcode (fun i hi => (ha.stackApart _ (hw i hi)).1)
    (fun i hi => (ha.stackPerm _ (hw i hi)).2)

end Lantern.Proofs.X86_64.lantern_zero_deltas
