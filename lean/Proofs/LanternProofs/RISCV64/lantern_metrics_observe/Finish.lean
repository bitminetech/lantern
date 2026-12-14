import LanternProofs.RISCV64.lantern_metrics_observe.Scan

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem preservedAvoids :
    ∀ k : Fin lp64dPreservedRegs.length,
      BitVec.ofNat 5 lp64dPreservedRegs[k.val] ∉ ([5, 6, 7, 10, 11, 12, 28, 29, 30] : List Reg) := by decide

private theorem oldBucket {r : Relocated} {e : Env} {m : Memory} {a : Args} (s : Started r e m a)
    (p : Address) (hp : Within (bucketAddress a (chosen m a)) 8 p) : s.next.s.mem p = m p := by
  have hr : a.histogram + 8 + 8 ≤ bucketAddress a (chosen m a) := by
    unfold bucketAddress bucketOffset
    omega
  have hc : ¬Within a.histogram 8 p := fun h => disjoint (Or.inl (by omega)) h hp
  have hs : ¬Within (a.histogram + 8) 8 p := fun h => disjoint (Or.inl hr) h hp
  exact (s.sumWrite.outside p hs).trans (s.countWrite.outside p hc)

structure Finished {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (start : Started r e m a) (c : Cursor (r := r) e.canRead e.base 78) where
  final : Final
  walk : SailWalk e.canRead c.m c.s final.sail final.cpu (finishTrace e m a)
  word : WordWrite start.next.s.mem final.cpu.mem (bucketAddress a (chosen m a))
    (wrapAdd (decode m (bucketAddress a (chosen m a))) 1)
  system : SystemRegistersAgree c.m final.sail
  abi : Returned e final
  status : (final.cpu.reg 10).toNat = 0
  frame : ∀ p, ¬writable m a p → final.cpu.mem p = m p

theorem finish (e : Env) (m : Memory) (a : Args) (he : Entry m a) {r : Relocated}
    (hm : Match e a r) (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (start : Started r e m a) {c : Cursor (r := r) e.canRead e.base 78}
    (hmem : c.s.mem = start.next.s.mem) (hpres : Preserved e c.s)
    (hist : c.s.reg 10 = addr a.histogram) (hidx : c.s.reg 29 = addr (chosen m a)) :
    Nonempty (Finished start c) := by
  let i := chosen m a
  let p := bucketAddress a i
  let nv := wrapAdd (decode m p) 1
  have hi : i < bucketCount := bucket_lt _ _
  have hfit : Fits p 8 := he.bucketFit hi
  have hw : ∀ q, Within p 8 q → writable m a q := fun _ hq => partialWrite (bucket_fits hi) hq
  have hr : ∀ q, Within p 8 q → readable m a q := fun q hq => Or.inl (hw q hq)
  have hal : (addr p).toNat % 8 = 0 := by
    rw [addrNat _ (by unfold Fits at hfit; omega)]
    have h := he.histogramAlign
    unfold p bucketAddress bucketOffset
    omega
  have vOld : read64Mem c.s.mem (addr p) = (decode m p).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [read64Mem_eq_u64At _ _ hfit, hmem, show (decode m p).toBitVec.toNat = u64At m p from decode_nat m p]
    unfold u64At
    exact readLE_same (fun j hj => oldBucket start _ (byte_within hfit hj))
  obtain ⟨t1⟩ := at78 (out := 80) c (retireCShift c.m c.s c.agree c.board 29 (Or.inl rfl))
    (advanceAt c.pc 2) c.placed
  let c1 := t1.next
  have s1 : c1.s = cpuPut (cpuAdvance c.s 2) 29 (addr (8 * i)) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance c.s 2) 29 (c.s.reg 29 <<< 3) = _
    rw [hidx, addrShift]
  have hp1 : Preserved e c1.s := s1.symm ▸ hpres.put 2 29 _ (by decide)
  have w1 := Prefix.one (e := e) t1 rfl hpres.sp [] rfl
  obtain ⟨t2⟩ := at80 (out := 82) c1 (retireCAdd c1.m c1.s c1.agree c1.board 29 10)
    (advanceAt c1.pc 2) c1.placed
  let c2 := t2.next
  have s2 : c2.s = cpuPut (cpuAdvance c1.s 2) 29 (addr (8 * i + a.histogram)) := by
    rw [t2.cpu]
    change cpuPut (cpuAdvance c1.s 2) 29 (c1.s.reg 29 + c1.s.reg 10) = _
    have hi1 : c1.s.reg 29 = addr (8 * i) := by
      rw [s1]; exact putSelf _ _ _ _ (by decide)
    have hb1 : c1.s.reg 10 = addr a.histogram := by
      rw [s1, putOther _ _ _ _ _ (by decide), hist]
    rw [hi1, hb1, addAt]
  have hp2 : Preserved e c2.s := s2.symm ▸ hp1.put 2 29 _ (by decide)
  have w2 := Prefix.one (e := e) t2 rfl hp1.sp [] rfl
  have ea2 : c2.s.reg 29 + (16#12).signExtend 64 = addr p := by
    rw [s2, putSelf _ _ _ _ (by decide)]
    change addr (8 * i + a.histogram) + addr 16 = addr p
    rw [addAt]
    change addr (8 * i + a.histogram + 16) = addr (a.histogram + (16 + 8 * i))
    congr 1
    omega
  obtain ⟨t3⟩ := at82 (out := 86) c2
    (retireLd c2.m c2.s c2.agree c2.board 30 29 16
      (ea2.symm ▸ ramWindow hm ha hfit (by decide) hr) (ea2.symm ▸ hal)
      (ea2.symm ▸ accessSpan ha hfit hr))
    (advanceAt c2.pc 4) c2.placed
  let c3 := t3.next
  have oldMem2 : c2.s.mem = c.s.mem := by
    rw [s2, cpuPut_mem, cpuAdvance_mem, s1, cpuPut_mem, cpuAdvance_mem]
  have s3 : c3.s = cpuPut (cpuAdvance c2.s 4) 30 (decode m p).toBitVec := by
    rw [t3.cpu]
    change cpuPut (cpuAdvance c2.s 4) 30 (read64Mem c2.s.mem (c2.s.reg 29 + (16#12).signExtend 64)) = _
    rw [ea2, oldMem2, vOld]
  have hp3 : Preserved e c3.s := s3.symm ▸ hp2.put 4 30 _ (by decide)
  have w3 := Prefix.one (e := e) t3 rfl hp2.sp [readEvent (addr p)] (by
    change [readEvent (c2.s.reg 29 + (16#12).signExtend 64)] = _
    rw [ea2])
  obtain ⟨t4⟩ := at86 (out := 88) c3 (retireCAddi c3.m c3.s c3.agree c3.board 30 1)
    (advanceAt c3.pc 2) c3.placed
  let c4 := t4.next
  have s4 : c4.s = cpuPut (cpuAdvance c3.s 2) 30 nv.toBitVec := by
    rw [t4.cpu]
    change cpuPut (cpuAdvance c3.s 2) 30 (c3.s.reg 30 + (1#6).signExtend 64) = _
    have reg3 : c3.s.reg 30 = (decode m p).toBitVec := by
      rw [s3]; exact putSelf _ _ _ _ (by decide)
    rw [reg3, show nv.toBitVec = _ from bitsAdd (decode m p) 1]
    rfl
  have hp4 : Preserved e c4.s := s4.symm ▸ hp3.put 2 30 _ (by decide)
  have w4 := Prefix.one (e := e) t4 rfl hp3.sp [] rfl
  have ea4 : c4.s.reg 29 + (16#12).signExtend 64 = addr p := by
    rw [s4, putOther _ _ _ _ _ (by decide), s3, putOther _ _ _ _ _ (by decide)]
    exact ea2
  have reg4 : c4.s.reg 30 = nv.toBitVec := by
    rw [s4]; exact putSelf _ _ _ _ (by decide)
  have load5 : Placed r e.canRead e.base (cpuStep c4.s (sd 30 29 16)).mem := by
    change Placed r e.canRead e.base (store64Mem c4.s.mem (c4.s.reg 29 + (16#12).signExtend 64) (c4.s.reg 30))
    rw [ea4]
    exact keepCode hm ha c4.placed hfit hw _
  obtain ⟨t5⟩ := at88 (out := 92) c4
    (retireSd c4.m c4.s c4.agree c4.board 30 29 16 (ea4.symm ▸ ramWindow hm ha hfit (by decide) hr)
      (ea4.symm ▸ hal)) (advanceAt c4.pc 4) load5
  let c5 := t5.next
  have hp5 : Preserved e c5.s := by rw [t5.cpu]; exact hp4
  have w5 := Prefix.one (e := e) t5 rfl hp4.sp [writeEvent (addr p)] (by
    change [writeEvent (c4.s.reg 29 + (16#12).signExtend 64)] = _
    rw [ea4])
  obtain ⟨t6⟩ := at92 (out := 94) c5 (retireClear c5.m c5.s c5.agree c5.board 10)
    (advanceAt c5.pc 2) c5.placed
  let c6 := t6.next
  have s6 : c6.s = cpuPut (cpuAdvance c5.s 2) 10 0 := t6.cpu
  have hp6 : Preserved e c6.s := s6.symm ▸ hp5.put 2 10 0 (by decide)
  have w6 := Prefix.one (e := e) t6 rfl hp5.sp [] rfl
  have hev : (c6.s.reg 1).toNat % 2 = 0 := hp6.ra.symm ▸ ha.raEven
  obtain ⟨mf, wr, ws⟩ := atReturn c6 hev
  have traceRet : (⟨c6.s.pc, c6.s.reg 2, [], none⟩ : Event) = event e 94 := by
    rw [c6.pc, hp6.sp]
    rfl
  rw [traceRet] at wr
  let f : Final := ⟨mf, cpuStep c6.s retInst⟩
  have hwalk := ((((w1.append w2).append w3).append w4).append w5).append w6
  have fabi : Returned e f := by
    refine ⟨?_, ?_⟩
    · change c6.s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ hev, hp6.ra]
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      exact hp6 _ (preservedAvoids ⟨k, hk⟩)
  have fstatus : (f.cpu.reg 10).toNat = 0 := by
    change (c6.s.reg 10).toNat = _
    rw [s6, putSelf _ _ _ _ (by decide)]
    rfl
  have fmem : f.cpu.mem = store64Mem start.next.s.mem (addr p) nv.toBitVec := by
    change c6.s.mem = _
    rw [s6, cpuPut_mem, cpuAdvance_mem, t5.cpu]
    change store64Mem c4.s.mem (c4.s.reg 29 + (16#12).signExtend 64) (c4.s.reg 30) = _
    rw [ea4, reg4, s4, cpuPut_mem, cpuAdvance_mem, s3, cpuPut_mem, cpuAdvance_mem, oldMem2, hmem]
  have word : WordWrite start.next.s.mem f.cpu.mem p nv := by
    rw [fmem]
    exact wordWrite _ _ _ hfit
  refine ⟨⟨f, hwalk.extend wr, word, hwalk.system.trans ws, fabi, fstatus, ?_⟩⟩
  intro q hq
  exact (word.outside q (fun hq' => hq (hw q hq'))).trans (start.frame q hq)

end Lantern.Proofs.RISCV64.lantern_metrics_observe
