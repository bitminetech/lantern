import LanternProofs.X86_64.lantern_node_size.Phases

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

theorem blocksPhase : ProductPhase .blocks 248 94 3 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem checkpointsPhase : ProductPhase .checkpoints 48 120 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem powBlocksPhase : ProductPhase .powBlocks 96 147 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem peersPhase : ProductPhase .peers 240 174 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem messagesPhase : ProductPhase .messages 96 201 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem blobsPhase : ProductPhase .blobs 72 228 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem apiStreamsPhase : ProductPhase .apiStreams 720 255 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem poolPhase : ProductPhase .pool 96 282 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem proposersPhase : ProductPhase .proposers 136 309 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem eth1BlocksPhase : ProductPhase .eth1Blocks 88 336 4 6 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem eth1DepositsPhase : ProductPhase .eth1Deposits 280 363 7 2 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem dbSlotsPhase : ProductPhase .dbSlots 104 459 4 2 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Lantern.Proofs.X86_64.lantern_node_size
