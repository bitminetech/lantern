import LanternProofs.ARM64.lantern_node_size.Plan

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def afterLists (r : Room) (total : Nat) : RunPlan :=
  let roots := total + n r .dbRoots * 8
  rootsPlan (n r .dbRoots) total (productPlan r .dbSlots 119 104 roots
    (tailPlan (roots + n r .dbSlots * 104)))

def afterCounts (r : Room) (total : Nat) : RunPlan :=
  let outbound := total + listBytes (n r .p2pOut)
  bytesPlan r .p2pOut 97 total
    (bytesPlan r .engineBytes 103 outbound (afterLists r (outbound + listBytes (n r .engineBytes))))

def countPlan (r : Room) (total : Nat) : RunPlan :=
  let t1 := total + n r .blocks * 248
  let t2 := t1 + n r .checkpoints * 48
  let t3 := t2 + n r .powBlocks * 96
  let t4 := t3 + n r .peers * 240
  let t5 := t4 + n r .messages * 96
  let t6 := t5 + n r .blobs * 72
  let t7 := t6 + n r .apiStreams * 720
  let t8 := t7 + n r .pool * 96
  let t9 := t8 + n r .proposers * 136
  let t10 := t9 + n r .eth1Blocks * 88
  let t11 := t10 + n r .eth1Deposits * 280
  productPlan r .blocks 20 248 total
    (productPlan r .checkpoints 27 48 t1
      (productPlan r .powBlocks 34 96 t2
        (productPlan r .peers 41 240 t3
          (productPlan r .messages 48 96 t4
            (productPlan r .blobs 55 72 t5
              (productPlan r .apiStreams 62 720 t6
                (productPlan r .pool 69 96 t7
                  (productPlan r .proposers 76 136 t8
                    (productPlan r .eth1Blocks 83 88 t9
                      (productPlan r .eth1Deposits 90 280 t10 (afterCounts r t11)))))))))))

def plan (r : Room) : RunPlan :=
  let requests := termSize r .requestBytes .streams 95
  let responses := termSize r .responseBytes .responses 39
  widthPlan r .requestBytes 0
    (variablePlan r .requestBytes .streams 3 95
      (widthPlan r .responseBytes 9
        (variablePlan r .responseBytes .responses 12 39
          (sumPlan requests responses 18 (countPlan r (requests + responses))))))

theorem countReplay {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Nat} (p : Point e a 80 path) (total : Nat) (ht : total < 2^64)
    (hreg : value p.state 12 = addr total) :
    Conforms e a path (countPlan (decodeRoom m a.room) total) := by
  unfold countPlan
  apply conformsProduct ha he p blocksSite total ht hreg
  intro q1 b1 r1
  apply conformsProduct ha he q1 checkpointsSite _ b1 r1
  intro q2 b2 r2
  apply conformsProduct ha he q2 powBlocksSite _ b2 r2
  intro q3 b3 r3
  apply conformsProduct ha he q3 peersSite _ b3 r3
  intro q4 b4 r4
  apply conformsProduct ha he q4 messagesSite _ b4 r4
  intro q5 b5 r5
  apply conformsProduct ha he q5 blobsSite _ b5 r5
  intro q6 b6 r6
  apply conformsProduct ha he q6 apiStreamsSite _ b6 r6
  intro q7 b7 r7
  apply conformsProduct ha he q7 poolSite _ b7 r7
  intro q8 b8 r8
  apply conformsProduct ha he q8 proposersSite _ b8 r8
  intro q9 b9 r9
  apply conformsProduct ha he q9 eth1BlocksSite _ b9 r9
  intro q10 b10 r10
  apply conformsProduct ha he q10 eth1DepositsSite _ b10 r10
  intro q11 b11 r11
  unfold afterCounts afterLists
  apply conformsBytes ha he q11 outboundSite _ b11 r11
  intro q12 b12 r12
  apply conformsBytes ha he q12 engineSite _ b12 r12
  intro q13 b13 r13
  apply conformsRoots ha he q13 _ b13 r13
  intro q14 b14 r14
  apply conformsProduct ha he q14 dbSlotsSite _ b14 r14
  intro q15 b15 r15
  exact conformsTail ha he q15 _ b15 r15

theorem replay {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Conforms e a [] (plan (decodeRoom m a.room)) := by
  unfold plan
  apply conformsWidth ha he (enter e m a ha) requestSite
  intro request fit1 read1 _
  apply conformsVariable ha he request streamsSite fit1 read1
  intro streams fit2 count _
  apply conformsWidth ha he streams responseSite
  intro response fit3 read2 saved
  apply conformsVariable ha he response responsesSite fit3 read2
  intro amounts fit4 result main
  apply conformsSum ha (start := 18) amounts _ _ fit2 fit4
    ((main (by decide)).trans (saved.trans count)) result (by decide) (by decide) rfl rfl
  intro rest fits reg
  exact countReplay ha he rest _ fits reg

end Lantern.Proofs.ARM64.lantern_node_size
