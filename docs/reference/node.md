# Node

The node: events, actions, sync, gossip.

## Contents

### Functions

- [`lantern_node_size`](#function-lantern_node_size): the bytes of a `Node` with given capacities.
- [`lantern_node_init`](#function-lantern_node_init): a `Node` at an anchor block and state.
- [`lantern_node_copy`](#function-lantern_node_copy): copies a `Node` into a buffer with more capacity.
- [`lantern_node_step`](#function-lantern_node_step): handles events and gives actions.
- [`lantern_node_run`](#function-lantern_node_run): does one unit of work on beacon states or stored bytes.
- [`lantern_node_protocols`](#function-lantern_node_protocols): the req/resp protocol IDs for the libp2p config.
- [`lantern_node_import`](#function-lantern_node_import): on_block of a block's SSZ bytes, for one fork.
- [`lantern_node_import_envelope`](#function-lantern_node_import_envelope): on_execution_payload_envelope of an envelope's SSZ bytes, for gloas.
- [`lantern_node_ptc_message`](#function-lantern_node_ptc_message): on_payload_attestation_message of a message's SSZ bytes from the wire, for gloas.
- [`lantern_node_payload_attributes`](#function-lantern_node_payload_attributes): the `PayloadAttributes` of a payload preparation with the proposer's preferences, for gloas.
- [`lantern_node_build_on_full`](#function-lantern_node_build_on_full): whether a proposer builds on the payload of the head's block, for gloas.
- [`lantern_node_builder_config`](#function-lantern_node_builder_config): the `BuilderConfig` of a produceBlockV4 body, for gloas.
- [`lantern_node_block_root`](#function-lantern_node_block_root): the root of a block's SSZ bytes, for one fork.
- [`lantern_node_proposers`](#function-lantern_node_proposers): the proposers of an epoch and its dependent root, from the state at its first slot, for one fork.
- [`lantern_node_attestation_data`](#function-lantern_node_attestation_data): the `AttestationData` of a state's slot, for one fork.
- [`lantern_node_attester_duties`](#function-lantern_node_attester_duties): the committee assignments of validators in an epoch, for one fork.
- [`lantern_node_ptc_duties`](#function-lantern_node_ptc_duties): the PTC assignments of validators in an epoch, for one fork.
- [`lantern_node_liveness`](#function-lantern_node_liveness): whether validators were seen live in an epoch, from a state and a `Seen`, for one fork.
- [`lantern_node_block_rewards`](#function-lantern_node_block_rewards): the proposer's rewards of a block, part by part, on its pre-state, for one fork.
- [`lantern_node_sync_rewards`](#function-lantern_node_sync_rewards): the balance changes of a block's sync aggregate, on its pre-state, for one fork.
- [`lantern_node_reward_totals`](#function-lantern_node_reward_totals): the totals of an epoch's attestation rewards, for one fork.
- [`lantern_node_attestation_rewards`](#function-lantern_node_attestation_rewards): the attestation rewards of a window of validators, for one fork.
- [`lantern_node_ideal_reward`](#function-lantern_node_ideal_reward): the attestation rewards of a validator of an effective balance that voted in time, for one fork.
- [`lantern_node_payload_parent`](#function-lantern_node_payload_parent): the block number and hash of a state's latest execution payload header, for one fork from bellatrix.
- [`lantern_node_sidecar_root`](#function-lantern_node_sidecar_root): hash_tree_root of the block header of a sidecar's SSZ bytes, for one fork from deneb.
- [`lantern_node_randao`](#function-lantern_node_randao): the RANDAO mix of an epoch in a state, for one fork.
- [`lantern_node_sync_committee`](#function-lantern_node_sync_committee): the validator indices of a state's sync committee of an epoch, for one fork.
- [`lantern_node_proposer_lookahead`](#function-lantern_node_proposer_lookahead): a state's `proposer_lookahead`, for one fork.
- [`lantern_node_ptc`](#function-lantern_node_ptc): a slot and its payload timeliness committee in a state, for one fork.
- [`lantern_node_builders`](#function-lantern_node_builders): the builders of a state, for one fork.
- [`lantern_node_weights`](#function-lantern_node_weights): get_weight of each node of a store, for one fork.
- [`lantern_node_data_root`](#function-lantern_node_data_root): hash_tree_root of an `AttestationData`'s SSZ bytes, for one fork.
- [`lantern_node_sync_subnets`](#function-lantern_node_sync_subnets): compute_subnets_for_sync_committee of a validator, for one fork.
- [`lantern_node_sync_positions`](#function-lantern_node_sync_positions): the places of a validator in that sync committee, for one fork.
- [`lantern_node_produce_check`](#function-lantern_node_produce_check): the proposer of a state's slot, its randao reveal checked, for one fork.
- [`lantern_node_payload_result`](#function-lantern_node_payload_result): the SSZ bytes of an engine_getPayload result, for one fork.
- [`lantern_node_produce_fold`](#function-lantern_node_produce_fold): a pool entry added to the body draft of a block to produce, for one fork.
- [`lantern_node_reconstruct`](#function-lantern_node_reconstruct): every column sidecar of a block from half of them (fulu reconstruction).
- [`lantern_node_custody`](#function-lantern_node_custody): the custody group count of the node's validators (fulu validator custody).
- [`lantern_node_eth1_check`](#function-lantern_node_eth1_check): whether a state still takes votes on the deposit contract's chain, for one fork.
- [`lantern_node_produce_eth1`](#function-lantern_node_produce_eth1): the eth1 vote and the deposits of a block to produce, for one fork.
- [`lantern_node_produce_block`](#function-lantern_node_produce_block): the block of produceBlockV3 from its draft and the engine's payload, or blinded with the builder's bid, for one fork.
- [`lantern_node_produce_bid`](#function-lantern_node_produce_bid): the valid bid of a builder's getHeader answer, for one fork.
- [`lantern_node_publish_decode`](#function-lantern_node_publish_decode): the signed block of a publishBlockV2 body, or the signed envelope of a publishExecutionPayloadEnvelope body, for one fork.
- [`lantern_node_publish_sidecars`](#function-lantern_node_publish_sidecars): the sidecars of a publishBlockV2 body, or in gloas of a publishExecutionPayloadEnvelope body, for one fork from deneb.
- [`lantern_node_publish_check`](#function-lantern_node_publish_check): the checks of `broadcast_validation` of a block or an envelope to publish, for one fork.
- [`lantern_node_pending`](#function-lantern_node_pending): the items of a pending list of a state, for one fork.
- [`lantern_node_blinded_block`](#function-lantern_node_blinded_block): the blinded block of a block's SSZ bytes, for one fork.
- [`lantern_node_event_roots`](#function-lantern_node_event_roots): the block root, state root and dependent roots of a block's post-state, for one fork.
- [`lantern_node_attestation`](#function-lantern_node_attestation): on_attestation of an attestation's SSZ bytes, for one fork.
- [`lantern_node_attester_slashing`](#function-lantern_node_attester_slashing): on_attester_slashing of a slashing's SSZ bytes, for one fork.
- [`lantern_node_gossip`](#function-lantern_node_gossip): the gossip validation of a message's SSZ bytes, for one fork.
- [`lantern_node_sig_input`](#function-lantern_node_sig_input): the inputs of the signature check of a beacon_attestation message, for a SigTable.
- [`lantern_node_attestation_sig`](#function-lantern_node_attestation_sig): the inputs of a SingleAttestation's signature check, for one fork from electra.
- [`lantern_node_blob_sidecar`](#function-lantern_node_blob_sidecar): the checks of a blob sidecar of a response, for deneb or electra.
- [`lantern_node_column_sidecar`](#function-lantern_node_column_sidecar): the checks of a column sidecar of a response, for fulu.
- [`lantern_node_db_scan`](#function-lantern_node_db_scan): adds a segment file's records to the node's `Db`.
- [`lantern_node_anchor`](#function-lantern_node_anchor): the anchor state and block of a genesis state's SSZ bytes, for one fork.
- [`lantern_node_anchor_block`](#function-lantern_node_anchor_block): the anchor state and block of a finalized state and its block, for one fork.
- [`lantern_node_state_bytes`](#function-lantern_node_state_bytes): the SSZ bytes of a state, for one fork.
- [`lantern_node_upgrade`](#function-lantern_node_upgrade): the state of the fork from a state of the fork before, for one fork.
- [`lantern_node_replay`](#function-lantern_node_replay): the post-state again of a block the node imported, for one fork.
- [`lantern_node_backfill`](#function-lantern_node_backfill): the proposer signature of an older block of the backfill, for the fork of a state.
- [`lantern_node_block_header`](#function-lantern_node_block_header): the signed header of a block's SSZ bytes, for one fork.
- [`lantern_node_state_checkpoints`](#function-lantern_node_state_checkpoints): the three checkpoints of a state, for one fork.
- [`lantern_node_new_payload`](#function-lantern_node_new_payload): the HTTP request of engine_newPayload for a block's SSZ bytes, for one fork.
- [`lantern_node_json`](#function-lantern_node_json): the JSON of a block's or a state's SSZ bytes, a chunk at a time, for one fork.
- [`lantern_e1v_consider`](#function-lantern_e1v_consider): whether an Eth1Data is the data of a block of votes_to_consider.
- [`lantern_e1v_match`](#function-lantern_e1v_match): whether an Eth1Data is get_eth1_data of an Eth1Block.
- [`lantern_e1v_same`](#function-lantern_e1v_same): whether two Eth1Data values are equal.
- [`lantern_node_act`](#function-lantern_node_act): appends a new action to the step's actions.
- [`lantern_node_aggregate`](#function-lantern_node_aggregate): the aggregate of a SignedAggregateAndProof's bytes.
- [`lantern_node_archive`](#function-lantern_node_archive): moves the finalized chain into the Db.
- [`lantern_node_archive_base`](#function-lantern_node_archive_base): the base of a replay among the Db's state records.
- [`lantern_node_archive_done`](#function-lantern_node_archive_done): publishes the archive cursor after a successful database insertion.
- [`lantern_node_archive_queue`](#function-lantern_node_archive_queue): fills the payload of a reserved state archive action.
- [`lantern_node_archive_state`](#function-lantern_node_archive_state): the BeaconState of an archive record's SSZ bytes.
- [`lantern_node_attnets`](#function-lantern_node_attnets): the attestation subnets of the node at an epoch.
- [`lantern_node_attnets_set`](#function-lantern_node_attnets_set): sets the node's attestation subnets of an epoch.
- [`lantern_node_await`](#function-lantern_node_await): sets the waiting status and availability of a network block.
- [`lantern_node_backfill_ask`](#function-lantern_node_backfill_ask): sends the backfill's next BeaconBlocksByRange.
- [`lantern_node_backfill_link`](#function-lantern_node_backfill_link): joins the backfill's blocks to the Db.
- [`lantern_node_blob_added`](#function-lantern_node_blob_added): lets a block wait again for its blobs.
- [`lantern_node_blob_held`](#function-lantern_node_blob_held): the node's valid entry of a sidecar.
- [`lantern_node_blobs_held`](#function-lantern_node_blobs_held): whether the node holds every blob of a root.
- [`lantern_node_block_entry`](#function-lantern_node_block_entry): the root entry of a BLOCK event.
- [`lantern_node_body_item`](#function-lantern_node_body_item): an item of a list of a block's body.
- [`lantern_node_checkpoint_state`](#function-lantern_node_checkpoint_state): the state id of a checkpoint state.
- [`lantern_node_children`](#function-lantern_node_children): finds the first child with a given parent root and status.
- [`lantern_node_early`](#function-lantern_node_early): finds the first waiting block whose slot has begun.
- [`lantern_node_el_hash`](#function-lantern_node_el_hash): the execution block hash of a store node for engine_forkchoiceUpdated.
- [`lantern_node_column_count`](#function-lantern_node_column_count): the columns the node samples.
- [`lantern_node_column_raise_topics`](#function-lantern_node_column_raise_topics): selects new column topics after projecting custody to subnets.
- [`lantern_node_columns_held`](#function-lantern_node_columns_held): whether the node holds every column it samples of a root.
- [`lantern_node_cross`](#function-lantern_node_cross): brings a state copy across the fork boundaries up to a slot's fork.
- [`lantern_node_custody_columns`](#function-lantern_node_custody_columns): the columns of a node's custody groups, as bits.
- [`lantern_node_custody_due`](#function-lantern_node_custody_due): finds the first live proposer preparation for validator custody.
- [`lantern_node_db_append`](#function-lantern_node_db_append): queues a DB_APPEND action.
- [`lantern_node_db_block`](#function-lantern_node_db_block): the NODE_DB_REF of a slot's block in the Db.
- [`lantern_node_db_envelope`](#function-lantern_node_db_envelope): the NODE_DB_REF of a slot's envelope in the Db.
- [`lantern_node_db_envelope_put`](#function-lantern_node_db_envelope_put): prepares an envelope record when the chain builds on the payload.
- [`lantern_node_db_put`](#function-lantern_node_db_put): a block or envelope record at the end of the block segment of its slot.
- [`lantern_node_db_sidecar`](#function-lantern_node_db_sidecar): the NODE_DB_REF of a sidecar of a slot in the Db.
- [`lantern_node_db_sidecars`](#function-lantern_node_db_sidecars): moves the valid sidecars of a block to the Db.
- [`lantern_node_db_slot`](#function-lantern_node_db_slot): the DbSlot of a slot with a block.
- [`lantern_node_decode`](#function-lantern_node_decode): decodes SSZ bytes into the end of a scratch.
- [`lantern_node_drop_message`](#function-lantern_node_drop_message): removes a message entry.
- [`lantern_node_drop_peer`](#function-lantern_node_drop_peer): removes a disconnected peer after stream cleanup.
- [`lantern_node_drop_sidecars`](#function-lantern_node_drop_sidecars): drops the sidecar segments the node no longer serves.
- [`lantern_node_drop_stream`](#function-lantern_node_drop_stream): removes a stream entry.
- [`lantern_node_end_stream`](#function-lantern_node_end_stream): ends a stream and its BeaconBlocksByRange request.
- [`lantern_node_engine_consume`](#function-lantern_node_engine_consume): drops bytes from the front of engine_in.
- [`lantern_node_engine_failed`](#function-lantern_node_engine_failed): ends an engine call that failed.
- [`lantern_node_engine_next`](#function-lantern_node_engine_next): starts the next engine call.
- [`lantern_node_engine_read`](#function-lantern_node_engine_read): reads the engine's response bytes.
- [`lantern_node_enr`](#function-lantern_node_enr): dials the node of a record when it is a peer the node wants.
- [`lantern_node_enr_entries`](#function-lantern_node_enr_entries): queues the node's record entries for an epoch.
- [`lantern_node_enr_pair`](#function-lantern_node_enr_pair): the value of a byte string pair of a record.
- [`lantern_node_entry_serving`](#function-lantern_node_entry_serving): whether a stream that serves still lists the bytes or the envelope of a block entry.
- [`lantern_node_envelope_done`](#function-lantern_node_envelope_done): ends the import of a block's envelope.
- [`lantern_node_envelope_drop`](#function-lantern_node_envelope_drop): rejects the envelope of a block entry.
- [`lantern_node_envelope_event`](#function-lantern_node_envelope_event): selects the envelope status and availability for a matched event.
- [`lantern_node_envelope_fetch`](#function-lantern_node_envelope_fetch): asks a peer for the envelopes waiting blocks need.
- [`lantern_node_envelope_go`](#function-lantern_node_envelope_go): moves a waiting envelope on once its block is imported.
- [`lantern_node_envelope_gossip`](#function-lantern_node_envelope_gossip): selects the envelope status and availability for a validated gossip envelope.
- [`lantern_node_envelope_import`](#function-lantern_node_envelope_import): prepares the import of a block's envelope.
- [`lantern_node_envelope_import_event`](#function-lantern_node_envelope_import_event): encodes an event of a block's imported envelope.
- [`lantern_node_envelope_response`](#function-lantern_node_envelope_response): selects the envelope status and availability for a matched by-root response.
- [`lantern_node_eth1_answer`](#function-lantern_node_eth1_answer): handles the answer of the eth1 call in flight.
- [`lantern_node_eth1_block_add`](#function-lantern_node_eth1_block_add): adds an Eth1Block to the follower's blocks.
- [`lantern_node_eth1_block_drop`](#function-lantern_node_eth1_block_drop): drops the lowest of the follower's blocks.
- [`lantern_node_eth1_check_due`](#function-lantern_node_eth1_check_due): computes the next ETH1_CHECK marker for a store slot.
- [`lantern_node_eth1_next`](#function-lantern_node_eth1_next): starts the follower's next eth1 call.
- [`lantern_node_eth1_period`](#function-lantern_node_eth1_period): the start of the voting period of the store's slot.
- [`lantern_node_eth1_reach`](#function-lantern_node_eth1_reach): the follow reach of the config.
- [`lantern_node_eth1_send`](#function-lantern_node_eth1_send): sends an eth1 call.
- [`lantern_node_eth1_snapshot`](#function-lantern_node_eth1_snapshot): puts the follower's Eth1Snapshot under a new id.
- [`lantern_node_eth1_snapshot_size`](#function-lantern_node_eth1_snapshot_size): the bytes of the follower's Eth1Snapshot.
- [`lantern_node_event`](#function-lantern_node_event): handles one event of a step.
- [`lantern_node_f_slot`](#function-lantern_node_f_slot): the slot of the finalized block.
- [`lantern_node_find_block`](#function-lantern_node_find_block): the block of a root.
- [`lantern_node_find_checkpoint`](#function-lantern_node_find_checkpoint): the checkpoint entry of an epoch and a root.
- [`lantern_node_find_message`](#function-lantern_node_find_message): the message entry of a libp2p handle.
- [`lantern_node_find_opening`](#function-lantern_node_find_opening): the opening stream of a tag.
- [`lantern_node_find_peer`](#function-lantern_node_find_peer): the peer entry of a libp2p handle.
- [`lantern_node_find_stream`](#function-lantern_node_find_stream): the stream entry of a libp2p handle.
- [`lantern_node_fork`](#function-lantern_node_fork): the fork of a slot.
- [`lantern_node_free_block`](#function-lantern_node_free_block): frees a block entry.
- [`lantern_node_free_envelope`](#function-lantern_node_free_envelope): frees the envelope of a block entry.
- [`lantern_node_free_responses`](#function-lantern_node_free_responses): the count of free NodeResponse entries.
- [`lantern_node_gossip_held`](#function-lantern_node_gossip_held): the IGNORE of a gloas gossip check whose state the node does not hold, for lantern_node_gossip.
- [`lantern_node_gossip_member`](#function-lantern_node_gossip_member): the slot, committee and member of a valid beacon_attestation, for lantern_node_gossip.
- [`lantern_node_gossip_shed`](#function-lantern_node_gossip_shed): selects unused gossip proposer states for retirement after two slots.
- [`lantern_node_gossip_state`](#function-lantern_node_gossip_state): selects the proposer state and fallback entry of a gossip message.
- [`lantern_node_gossip_state_done`](#function-lantern_node_gossip_state_done): ends the use of a proposer state by a GOSSIP work.
- [`lantern_node_head`](#function-lantern_node_head): finds the head of the node's store.
- [`lantern_node_ids`](#function-lantern_node_ids): queues an action of one or two BufferIds.
- [`lantern_node_import_now`](#function-lantern_node_import_now): starts the import of a block whose parent is imported.
- [`lantern_node_json_decode`](#function-lantern_node_json_decode): lantern_json_decode with the type of a NODE_JSON_* kind.
- [`lantern_node_lacks_sidecars`](#function-lantern_node_lacks_sidecars): whether a block lacks the blobs or columns it needs.
- [`lantern_node_layout`](#function-lantern_node_layout): lays out the parts of a node.
- [`lantern_node_lookup`](#function-lantern_node_lookup): queues a discv5 lookup when the node needs peers.
- [`lantern_node_lvh`](#function-lantern_node_lvh): marks the blocks a latestValidHash makes invalid.
- [`lantern_node_max_blobs`](#function-lantern_node_max_blobs): the blob sidecars one response may hold.
- [`lantern_node_max_blocks`](#function-lantern_node_max_blocks): the blocks one request may name.
- [`lantern_node_max_columns`](#function-lantern_node_max_columns): the column sidecars one response may hold.
- [`lantern_node_max_payloads`](#function-lantern_node_max_payloads): the envelopes one request may name.
- [`lantern_node_message`](#function-lantern_node_message): takes a gossip MESSAGE of libp2p.
- [`lantern_node_message_bytes`](#function-lantern_node_message_bytes): reads the slot and root of a message's bytes, and keeps the bytes.
- [`lantern_node_message_run`](#function-lantern_node_message_run): acts on a status of a message entry.
- [`lantern_node_message_status`](#function-lantern_node_message_status): acts on a MESSAGE_STATUS of libp2p.
- [`lantern_node_new_blob`](#function-lantern_node_new_blob): takes a sidecar entry.
- [`lantern_node_new_block`](#function-lantern_node_new_block): takes a block entry.
- [`lantern_node_new_checkpoint`](#function-lantern_node_new_checkpoint): takes a checkpoint entry.
- [`lantern_node_new_id`](#function-lantern_node_new_id): a new BufferId.
- [`lantern_node_next_peer`](#function-lantern_node_next_peer): the next peer that can serve a slot.
- [`lantern_node_notice`](#function-lantern_node_notice): acts on a libp2p application notice.
- [`lantern_node_op_fork`](#function-lantern_node_op_fork): the fork of a valid operation.
- [`lantern_node_open`](#function-lantern_node_open): opens a request stream of the node.
- [`lantern_node_out`](#function-lantern_node_out): takes room for a libp2p event at the end of the node's queue.
- [`lantern_node_out_consume`](#function-lantern_node_out_consume): drops the queued libp2p events that libp2p took.
- [`lantern_node_out_count`](#function-lantern_node_out_count): the count of events in the front bytes of the node's queue.
- [`lantern_node_out_handle`](#function-lantern_node_out_handle): queues a libp2p event of a handle.
- [`lantern_node_p2p_append`](#function-lantern_node_p2p_append): queues the libp2p events of a range of P2P events.
- [`lantern_node_p2p_left`](#function-lantern_node_p2p_left): the P2P events libp2p did not take.
- [`lantern_node_p2p_notices`](#function-lantern_node_p2p_notices): selects application notices and updates the libp2p wakeup time.
- [`lantern_node_p2p_round`](#function-lantern_node_p2p_round): one libp2p_step whose actions go in a P2P_LIST action.
- [`lantern_node_justified`](#function-lantern_node_justified): selects the justified checkpoint work and computes the pending flag.
- [`lantern_node_payload_retry`](#function-lantern_node_payload_retry): sends a block whose payload call failed back to wait.
- [`lantern_node_peer_custody`](#function-lantern_node_peer_custody): sets the custody columns of a peer from its MetaData.
- [`lantern_node_peer_room`](#function-lantern_node_peer_room): the peer room of the node.
- [`lantern_node_peer_serves`](#function-lantern_node_peer_serves): whether a peer serves a slot.
- [`lantern_node_peer_status`](#function-lantern_node_peer_status): keeps the Status of a peer and applies the Status rules.
- [`lantern_node_pool_add`](#function-lantern_node_pool_add): adds an operation to the node's pool.
- [`lantern_node_pool_check_done`](#function-lantern_node_pool_check_done): ends a POOL_CHECK work.
- [`lantern_node_pool_checks`](#function-lantern_node_pool_checks): checks the pool against a new head.
- [`lantern_node_pool_drop`](#function-lantern_node_pool_drop): removes a pool entry.
- [`lantern_node_post_state`](#function-lantern_node_post_state): the post-state of an imported block.
- [`lantern_node_pow_block`](#function-lantern_node_pow_block): the PowBlock of a block hash.
- [`lantern_node_prepare`](#function-lantern_node_prepare): starts the payload preparation of the next slot when it is due.
- [`lantern_node_prepare_go`](#function-lantern_node_prepare_go): starts the payload preparation of a slot on the head.
- [`lantern_node_produce_engine`](#function-lantern_node_produce_engine): starts the engine call of the first produceBlockV3 entry that waits.
- [`lantern_node_produce_fail_at`](#function-lantern_node_produce_fail_at): checks whether a produceBlockV3 entry should receive HTTP 500.
- [`lantern_node_produce_payload`](#function-lantern_node_produce_payload): takes the engine_getPayload result of a produceBlockV3 entry.
- [`lantern_node_protocol`](#function-lantern_node_protocol): the method and version of a protocol index.
- [`lantern_node_prune`](#function-lantern_node_prune): prunes the node at a new finalized epoch.
- [`lantern_node_ptc_event`](#function-lantern_node_ptc_event): selects work for a payload attestation and its block’s post-state.
- [`lantern_node_put`](#function-lantern_node_put): queues a BYTES_PUT of a ByteList under a new id.
- [`lantern_node_rebuild`](#function-lantern_node_rebuild): rebuilds the post-state of an imported block.
- [`lantern_node_recon_count`](#function-lantern_node_recon_count): the valid sidecars of a root.
- [`lantern_node_reconstruct_due`](#function-lantern_node_reconstruct_due): starts or goes on with the column reconstruction.
- [`lantern_node_reorg_count`](#function-lantern_node_reorg_count): counts a reorg at a new head.
- [`lantern_node_request`](#function-lantern_node_request): answers the request of a stream.
- [`lantern_node_respond`](#function-lantern_node_respond): writes a response of one chunk and ends the stream.
- [`lantern_node_response`](#function-lantern_node_response): reads the response bytes of a request stream of the node.
- [`lantern_node_reward_entry`](#function-lantern_node_reward_entry): the reward entry of a validator.
- [`lantern_node_room`](#function-lantern_node_room): whether the actions have room for some bytes.
- [`lantern_node_run_archive`](#function-lantern_node_run_archive): the ARCHIVE_LOAD work of lantern_node_run.
- [`lantern_node_run_backfill`](#function-lantern_node_run_backfill): the BACKFILL work of lantern_node_run.
- [`lantern_node_run_vote`](#function-lantern_node_run_vote): the BLOCK_ATTESTATION or BLOCK_SLASHING work of lantern_node_run.
- [`lantern_node_sampled`](#function-lantern_node_sampled): whether the node samples a column.
- [`lantern_node_seg_end`](#function-lantern_node_seg_end): the end of a block segment.
- [`lantern_node_serve`](#function-lantern_node_serve): finds the first ready stream with a cursor inside the bound.
- [`lantern_node_serve_slot`](#function-lantern_node_serve_slot): the first slot a node must serve blocks of.
- [`lantern_node_serving`](#function-lantern_node_serving): whether a stream that serves still lists a BufferId.
- [`lantern_node_shed`](#function-lantern_node_shed): frees the post-states the node can rebuild.
- [`lantern_node_short_columns`](#function-lantern_node_short_columns): updates the short columns for one serving peer.
- [`lantern_node_side_end`](#function-lantern_node_side_end): the end of a sidecar segment.
- [`lantern_node_sidecar_ask`](#function-lantern_node_sidecar_ask): sends the sidecar requests of a range.
- [`lantern_node_sidecar_retry`](#function-lantern_node_sidecar_retry): asks again for the sidecars blocks wait for.
- [`lantern_node_ssz_default`](#function-lantern_node_ssz_default): writes the SSZ default value of a type.
- [`lantern_node_status_bytes`](#function-lantern_node_status_bytes): writes the node's Status.
- [`lantern_node_status_refresh`](#function-lantern_node_status_refresh): selects the first peer due for a Status refresh.
- [`lantern_node_store_find`](#function-lantern_node_store_find): the store's node of a root.
- [`lantern_node_store_slot`](#function-lantern_node_store_slot): the current slot of a store.
- [`lantern_node_stream_list`](#function-lantern_node_stream_list): the ByteList that holds the bytes of a stream.
- [`lantern_node_sub`](#function-lantern_node_sub): queues a SUBSCRIBE or UNSUBSCRIBE of a gossip topic.
- [`lantern_node_subnet_topics`](#function-lantern_node_subnet_topics): selects changed subnets for the current and next digests.
- [`lantern_node_subnets_want`](#function-lantern_node_subnets_want): the beacon_attestation subnets the node keeps.
- [`lantern_node_subscribe`](#function-lantern_node_subscribe): keeps the node's gossip topics in step with the forks.
- [`lantern_node_sync`](#function-lantern_node_sync): reads the sync's responses and sends its next requests.
- [`lantern_node_sync_gap`](#function-lantern_node_sync_gap): finds the first hashing veto or waiting block needing a parent lookup.
- [`lantern_node_sync_values`](#function-lantern_node_sync_values): the two sync rewards given the active balance and base reward per increment.
- [`lantern_node_syncnets_want`](#function-lantern_node_syncnets_want): the sync_committee subnets the node keeps.
- [`lantern_node_topics`](#function-lantern_node_topics): queues the gossip topics of a fork.
- [`lantern_node_try_import`](#function-lantern_node_try_import): starts the import of a block when its parent has a post-state.
- [`lantern_node_type_of_kind`](#function-lantern_node_type_of_kind): the TypeDescriptor of a NODE_JSON_* kind.
- [`lantern_node_validation`](#function-lantern_node_validation): queues a VALIDATION of a gossip message.
- [`lantern_node_vote_counts`](#function-lantern_node_vote_counts): the vote counts of a block for its event.
- [`lantern_node_vote_due`](#function-lantern_node_vote_due): finds the first queued vote whose slot has ended.
- [`lantern_node_votes`](#function-lantern_node_votes): bounds attestation and slashing work for an imported block.
- [`lantern_node_window`](#function-lantern_node_window): the first epoch of a sidecar window.
- [`lantern_node_work`](#function-lantern_node_work): queues a WORK action.
- [`lantern_produce_add_signature`](#function-lantern_produce_add_signature): adds a signature to an aggregate.
- [`lantern_produce_att_bits`](#function-lantern_produce_att_bits): the aggregation bits length of a drafted attestation.
- [`lantern_produce_attestations`](#function-lantern_produce_attestations): writes the attestations of a produced block.
- [`lantern_produce_attester_slashings`](#function-lantern_produce_attester_slashings): writes the attester slashings of a produced block.
- [`lantern_produce_bid_parts`](#function-lantern_produce_bid_parts): the parts of the winning bid.
- [`lantern_produce_blind`](#function-lantern_produce_blind): makes the produced block a BlindedBeaconBlock.
- [`lantern_produce_blind_root`](#function-lantern_produce_blind_root): the state root of the produced blinded block.
- [`lantern_produce_choice`](#function-lantern_produce_choice): whether the builder's bid wins.
- [`lantern_produce_contents`](#function-lantern_produce_contents): makes the produced block a BlockContents.
- [`lantern_produce_copy_bits`](#function-lantern_produce_copy_bits): sets the bits of an aggregate in a bitlist.
- [`lantern_produce_differ`](#function-lantern_produce_differ): whether two byte strings differ.
- [`lantern_produce_health`](#function-lantern_produce_health): whether the chain is healthy for a builder.
- [`lantern_produce_in_slashing`](#function-lantern_produce_in_slashing): whether an index is in both attestations of a drafted attester slashing.
- [`lantern_produce_records`](#function-lantern_produce_records): writes the drafted records of a topic.
- [`lantern_produce_room`](#function-lantern_produce_room): whether bytes fit in out.
- [`lantern_produce_same_data`](#function-lantern_produce_same_data): whether two AttestationData values are equal.
- [`lantern_produce_slashed`](#function-lantern_produce_slashed): whether drafted slashings slash an index.
- [`lantern_produce_standin`](#function-lantern_produce_standin): writes the stand-in payload of the winning bid.
- [`lantern_produce_takes_slashing`](#function-lantern_produce_takes_slashing): whether an attester slashing slashes an index that no drafted proposer slashing does.
- [`lantern_publish_blinded_transition`](#function-lantern_publish_blinded_transition): the state transition of a published blinded block.
- [`lantern_publish_gossip`](#function-lantern_publish_gossip): lantern_node_gossip with its outputs on the stack.
- [`lantern_publish_unblind`](#function-lantern_publish_unblind): the SignedBeaconBlock of a blinded block with its stand-in payload.

### Types

- [`ProduceValues`](#type-producevalues): the values lantern_node_produce_block writes besides the block.
- [`Node`](#type-node): the state of the node.
- [`NodeRoom`](#type-noderoom): the capacities of a `Node`.
- [`Eth1Count`](#type-eth1count): the deposits of the contract after an eth1 block with deposits (the eth1 follower).
- [`NodeProposer`](#type-nodeproposer): a validator's fee recipient (beacon-api.md, prepareBeaconProposer).
- [`NodePrepare`](#type-nodeprepare): the inputs and outputs of lantern_node_payload_attributes.
- [`ProduceDraft`](#type-producedraft): the body draft of a produceBlockV3 (beacon-api.md), which the fold works fill in place.
- [`Eth1Snapshot`](#type-eth1snapshot): what the eth1 follower holds for a block to produce (lantern_node_produce_eth1).
- [`DraftAggregate`](#type-draftaggregate): the aggregate of the pool's attestations of one `AttestationData` and committee.
- [`NodePool`](#type-nodepool): an operation of the pool (beacon-api.md, the pools).
- [`NodeBlock`](#type-nodeblock): a block the node knows.
- [`NodeCheckpoint`](#type-nodecheckpoint): a checkpoint state the node keeps.
- [`NodePeer`](#type-nodepeer): a connected libp2p peer.
- [`NodeStream`](#type-nodestream): a req/resp stream a peer opened.
- [`NodeResponse`](#type-noderesponse): the response bytes of a request of the node.
- [`NodeGossipState`](#type-nodegossipstate): a proposer state of gossip messages: a copy of a parent's post-state that the messages of that parent root and slot share.
- [`NodeMessage`](#type-nodemessage): a gossip message the node holds.
- [`NodeBlob`](#type-nodeblob): a blob sidecar, or from fulu a column sidecar, the node holds.
- [`NodeApi`](#type-nodeapi): a Beacon API answer the node streams.
- [`NodeGossip`](#type-nodegossip): the inputs of lantern_node_gossip.
- [`NodeAnchor`](#type-nodeanchor): the anchor of lantern_node_init.
- [`NodeStepResult`](#type-nodestepresult): the output of lantern_node_step.
- [`NodeEvents`](#type-nodeevents): the events of one step: a ByteList whose bytes are `NodeEvent` entries one after another.
- [`NodeEvent`](#type-nodeevent): NodeEvent.
- [`NodeActions`](#type-nodeactions): the actions of one step: a ByteList whose bytes are `NodeAction` entries one after another. The step adds after its `count` bytes.
- [`NodeAction`](#type-nodeaction): NodeAction.
- [`BufferId`](#type-bufferid): the name of a beacon state or a stored byte string that the shell holds: a u64 the node gives.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs), `fork-choice.md` of phase0 to gloas: the handlers, `store.block_states` and `store.checkpoint_states`.
- Section: `fork.md` of altair to gloas, Fork transition: the upgrade runs once process_slots has set the slot to the fork's first slot; the block of that slot then goes on from the upgraded state. A state of an older fork crosses each fork boundary in turn.
- Section: `p2p-interface.md` of phase0, altair and fulu, The Req/Resp domain: Status, Goodbye, Ping and MetaData, their versions, and the result codes.
- Section: `p2p-interface.md` of phase0, Status: once the handshake completes, the client with the lower `head_slot` requests blocks with BeaconBlocksByRange; after some rounds of it, a client may send Status again to learn of a higher head. Clients SHOULD disconnect on another `fork_digest`, or on a finalized checkpoint not in their chain at its epoch.
- Section: `p2p-interface.md` of phase0 to gloas, The gossip domain: the topics of each fork, the message-id, `MAX_PAYLOAD_SIZE`, and the validation of each topic, as [networking.md](networking.md) gives it.
- Section: `fork-choice.md` of deneb, `is_data_available`: a block is not valid until its blobs are downloaded; the network does not promise sidecars outside `MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS`.
- Section: `p2p-interface.md` of deneb, BlobSidecarsByRange v1: the reader checks each sidecar's format, inclusion proof and KZG proof before the next chunk.
- Section: `p2p-interface.md` of fulu, BeaconBlocksByHead v1: the blocks of the ancestry of `beacon_root`, inclusive, in descending slot order, until `min(count, MAX_REQUEST_BLOCKS_DENEB)` blocks or an ancestor outside the epochs a node must serve; at least one block when the node has the block at `beacon_root`; a ForkDigest context for each chunk.
- Section: `p2p-interface.md` of deneb, BlobSidecarsByRange v1 and BlobSidecarsByRoot v1: the server sends the sidecars of the head's chain in (slot, index) order, or of the requested identifiers in their order, at most compute_max_request_blob_sidecars; of electra, its limit; of fulu, the deprecation: sidecars before `FULU_FORK_EPOCH`, an empty list at or after it.
- Section: `fork-choice.md` of fulu, `is_data_available`: every column sidecar the node samples is of the block (the root of its header is the block's root) and passes verify_data_column_sidecar, verify_data_column_sidecar_inclusion_proof and verify_data_column_sidecar_kzg_proofs; the network does not promise sidecars outside `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS`.
- Section: `das-core.md` of fulu, Custody sampling: the node samples the columns of the groups of get_custody_groups(node_id, max(`SAMPLES_PER_SLOT`, custody_group_count)); its custody groups are the first custody_group_count of them. Column gossip: the node joins the subnets of the columns it samples. A node may custody more than `CUSTODY_REQUIREMENT` groups, "up to `NUMBER_OF_CUSTODY_GROUPS`, indicating a super-full node": with `NODE_FLAG_SUPERNODE`, lantern's custody_group_count is `NUMBER_OF_CUSTODY_GROUPS`, so it samples every column.
- Section: `p2p-interface.md` of fulu, DataColumnSidecarsByRange v1 and DataColumnSidecarsByRoot v1: the reader checks each sidecar's format, inclusion proof and KZG proofs before the next chunk; the server sends the sidecars of the head's chain in (slot, column index) order, or of the requested identifiers in their order, at most compute_max_request_data_column_sidecars. GetMetaData v3: the peer's `custody_group_count`.
- Section: `p2p-interface.md` of gloas, ExecutionPayloadEnvelopesByRange v1 and ExecutionPayloadEnvelopesByRoot v1: the `SignedExecutionPayloadEnvelope` of each block in a range of slots, in slot order, as BeaconBlocksByRange v2 serves blocks, or of each requested `beacon_block_root`, at most `MAX_REQUEST_PAYLOADS`; a ForkDigest context of the epoch of the block's slot for each chunk; a node that misses an envelope may ask for it by root. `DataColumnSidecar` of gloas: its `slot` and `beacon_block_root` in place of the signed block header.
- Section: `validator.md` of fulu, Validator custody: a node with validators attached custodies get_validators_custody_requirement of the latest finalized state and their indices, advertises that count in its MetaData and record, never advertises a lower one, keeps it across restarts, and its Status v2 `earliest_available_slot` is the slot from which it serves all its sidecars (`p2p-interface.md` of fulu, Status v2).
- Section: `das-core.md` of fulu, Reconstruction and cross-seeding: with 50% or more of the columns of a block the node rebuilds the others (recover_matrix with recover_cells_and_kzg_proofs), after a delay the spec allows, keeps and serves them as if received, and sends those of its subnets on gossip.
- The node ID of a secp256k1 key: keccak256 of the key's 64-byte uncompressed point (x then y), the discv5 identity scheme "v4" (EIP-778). get_custody_groups reads those 32 bytes as a big-endian number, as Lighthouse does (`U256::from_be_slice` in consensus/types/src/data/data_column_custody_group.rs); a `NodeID` holds them in reverse order.
- Section: `p2p-interface.md` of phase0 to fulu, The discovery domain: discv5: the ENR keys `eth2` (`ENRForkID`), `attnets`, `syncnets` (altair), `cgc` and `nfd` (fulu); peers whose `eth2` fork digest is the node's. The Req/Resp domain, Status: the dialing client MUST send a Status request upon connection.
- Section: `optimistic-sync.md` of bellatrix: optimistic import, the optimistic candidate, how to apply `latestValidHash`, execution engine errors.
- [execution-apis 981aa66](https://github.com/ethereum/execution-apis/tree/981aa66d79364be8322a9c358aaf0a571cca0873/src/engine): engine_newPayload and engine_forkchoiceUpdated, with the requests and answers of [engine-api.md](engine-api.md). The safe block is the justified checkpoint's root (fork-choice `safe-block.md`).
- ARCHITECTURE.md sections 2 and 6: the event and action model; section 7: the calls to asm-libp2p.
## Function `lantern_node_size`

The bytes of a `Node` whose parts have the capacities of a `NodeRoom`.

### Signature

```
lantern_node_size(room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | `NodeRoom` |
| `size` | output | u64 |

### Caller must

- Provide a readable, 8-byte-aligned 152-byte `NodeRoom` and a readable and writable, 8-byte-aligned 8-byte `size` extent. The extents are disjoint from each other, the function's code and constants, and its return stack slot on x86-64. Keep both byte spans within the address space and provide a valid core ABI return address and stack.
- Keep `room` stable for the duration of the call. Concurrent calls may share `room` and must use disjoint output extents. `size` can initially hold any bytes. All 19 capacity words are public.

### Returns

- `LANTERN_OK` (0) when both byte limits and the root count are valid and the exact size fits in a u64. The function writes that size to `size`.
- `LANTERN_INVALID_OVERFLOW` (4) when `request_bytes` or `response_bytes` is at least 2^32, `db_roots` is zero or not a power of two, or the exact size is at least 2^64. The function leaves `size` unchanged. Each byte limit applies even when the corresponding stream or response count is zero.

### Function does

- Adds `NODE_FIXED` and the sizes of all parts. Stream and response strides are their respective headers (88 and 32 bytes) plus the associated byte capacity, rounded up to 8 bytes. Each of `p2p_out` and `engine_in` includes its 24-byte `ByteList` header and is rounded up to 8 bytes. The result is always a multiple of 8.
- Sizes the embedded [`Db`](db.md#type-db) using the same `db_slots` and `db_roots` as [`lantern_db_size`](db.md#function-lantern_db_size). `db_roots` may be as large as 2^60 when the other parts fit. The return value specifies the byte count. Allocation and initialization occur in the caller.

### Function never

- Writes `room` or reads `size`.
- Allocates memory, calls another function, or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 127 modeled instructions on x86-64, 136 on ARM64, and 154 on RISC-V, including return.

### ABI

- Role: L0.
- Symbol: `lantern_node_size` and, in LX builds, `lx_lantern_node_size`, with a leading underscore on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). `room` points to a `NodeRoom` and `size` points to a u64.
- Argument order: `room`, `size`.

### Reference

- [Lantern.Reference.NodeSize.spec](../../lean/Reference/LanternReference/NodeSize.lean) uses the [NodeRoom](#type-noderoom) layout and pinned EthLib [checked multiplication](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L30) and [checked addition](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L38). The reference proves that successful sizes are eight-byte aligned and that the embedded DB component agrees with the standalone DB sizing reference.

### Proofs

- The registered `equal` claims cover status, the conditional size store, permitted byte accesses and memory preservation, the ABI and modeled registers, resource and effect bounds, and return within the stated instruction bound. The `publicTrace` and `controlTrace` claims prove equality of the data access traces, step counts, and retired instruction addresses for two calls with the same public inputs and calling layout. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_node_size/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_node_size/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_node_size/Statement.lean).
- The return conditions include XMM, MXCSR and MMX on x86-64, vector registers and FPSR on ARM64, and Sail floating-point registers under LP64D. The pinned x86-64 and ARM64 models omit the x87 control word and FPCR respectively. Native direct checks cover those registers.
- The [linked-image check](../../tests/runner/check_node_size_linked.py) compares the modeled instructions with the complete function bodies in both presets and in scalar and LX builds where available. It binds the direct transfers in `lantern_node_init`, `lantern_node_copy`, `lantern_app_start`, and `lantern_app_grow` where each is linked. Placement witnesses provide aligned room and output extents and a valid return environment at the checked load address.
- Each linked caller supplies a local stack word for the size and checks status before reading it. Node initialization and copy take the room from their caller. Application startup and growth take the room from their application state. The calling environment provides the room lifetime and exclusive output access. The leaf proof assumes those conditions at entry.
- The RISC-V Sail placement uses the scalar-board RAM window `[0x80000000, 0x100000000)`. It takes a four-byte-aligned entry and 544 readable bytes there, including two readable bytes of arbitrary value after the 542-byte function for the final compressed-instruction fetch.

### Test vectors

- The [independent vector generator](../../tests/generator/direct/node_size.py) covers request and response byte limits, strides and products, both padded byte lists, root capacity boundaries and DB sizing, and individual and aggregate overflow. The [direct runner](../../tests/runner/node_size.py) checks the status, exact result, untouched failure output, guard bytes, and ABI. Native runs compare the embedded DB sizing with the standalone DB function and exercise Node initialization and copy. Mapped runs execute the audited leaf bodies under the corresponding ISA. Large valid byte counts are tested as integers without allocating the resulting Node.

## Function `lantern_node_init`

A node whose one block is the anchor, imported with post-state id 1, and whose one checkpoint is the anchor's epoch and root with state id 1. Its head is the anchor.

### Signature

```
lantern_node_init(room, config, anchor, flags, node) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | `NodeRoom` |
| `config` | input | `Config` |
| `anchor` | input | `NodeAnchor` |
| `flags` | input | u64: `NODE_FLAG_*` |
| `node` | output | `Node`, its `size` set |

### Returns

- `LANTERN_OK`: the node is written.
- `LANTERN_BUFFER_TOO_SMALL`: `node` is smaller than lantern_node_size of `room`, or `room` has no block or no checkpoint.
- `LANTERN_INVALID_OVERFLOW`: as lantern_node_size.
- `LANTERN_INVALID_EVENT`: with `NODE_FLAG_ENGINE`, `engine_host_len` is above `NODE_ENGINE_HOST_MAX`; with `NODE_FLAG_BUILDER`, `builder_host_len` is.
- `LANTERN_INVALID_CUSTODY_GROUP`: max(`SAMPLES_PER_SLOT`, the node's custody group count) of `config` is above `NUMBER_OF_CUSTODY_GROUPS` or 128.

### Caller must

- Keep the anchor state as `BufferId` 1, and the light client store as `BufferId` 2: an `LcStore` of lantern_lc_store_init (light-client.md) of the anchor state and its block, with capacities of the caller's choice.
- Make the store with lantern_get_forkchoice_store of the same anchor.

### Function does

- The node keeps the anchor's `node_id`; `attnets` is 0 until its first subscription.
- The first `BufferId` the node gives is 3: 1 is the anchor state, 2 the light client store.
- The node's custody group count, `custody_count`: `NUMBER_OF_CUSTODY_GROUPS` with `NODE_FLAG_SUPERNODE` among `flags`, else the higher of `CUSTODY_REQUIREMENT` of `config` and the anchor's `custody_count`, at most `NUMBER_OF_CUSTODY_GROUPS`; `custody_slot` the anchor's.
- The node's `columns`: each column of compute_columns_for_custody_group of each group of get_custody_groups(the anchor's `node_id`, max(`SAMPLES_PER_SLOT`, its custody group count)) of `config`: every column with `NODE_FLAG_SUPERNODE`.
- With `NODE_FLAG_BUILDER`, the node keeps the anchor's `builder_host`.
- With `NODE_FLAG_DB`, the node keeps the anchor's `archive_slots`; `archive_slot`, `archive_first` and `archive_segment` are 2^64 - 1.
- With `NODE_FLAG_ENGINE`, the node keeps the anchor's `jwt_secret` and `engine_host`; its first JSON-RPC id is 1, and it takes `NODE_FLAG_FCU`, so the anchor's head goes to the engine first.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 160 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_init`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `room`, `config`, `anchor`, `flags`, `node`.

## Function `lantern_node_copy`

The node in a new buffer with the capacities of a `NodeRoom`.

### Signature

```
lantern_node_copy(node, room, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | `Node` |
| `room` | input | `NodeRoom` |
| `out` | output | `Node`, its `size` set |

### Returns

- `LANTERN_OK`: `out` holds the node.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is smaller than lantern_node_size of `room`, a capacity of `room` is below the entries of its part, or lantern_db_copy of the `Db` to `db_slots` and `db_roots` fails.
- `LANTERN_INVALID_OVERFLOW`: as lantern_node_size.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_copy`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node`, `room`, `out`.

## Function `lantern_node_step`

Checks every event, then handles each in order, then sets the head.

### Signature

```
lantern_node_step(node, store, p2p, tick, events, scratch, actions, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | state | `Node` |
| `store` | state | `Store` |
| `p2p` | state | asm-libp2p `State`, or 0 for a node with no network |
| `tick` | input | asm-libp2p `Tick`, with `p2p` |
| `events` | input | `NodeEvents` |
| `scratch` | scratch | `Scratch` |
| `actions` | state | `NodeActions`: the step adds its actions after the ones there |
| `result` | output | `NodeStepResult` |

### Returns

- `LANTERN_OK`: the events up to `accepted` are handled and the actions added.
- `LANTERN_INVALID_EVENT`: an event breaks the rules of `NodeEvent`, or libp2p_step takes a libp2p event as invalid. Nothing is changed.
- `LANTERN_BUFFER_TOO_SMALL`: `actions`, a part of `node`, or `scratch` has too little room; `short` of `result` names it, and `room` of `result` names the part of `node`. Nothing else is changed.

### Caller must

- Do the actions in order before the next step.
- Pass the events after `accepted` again in the next step, before new ones.
- Step again by `wakeup`.
- On `LANTERN_BUFFER_TOO_SMALL`, grow the buffer that `short` names (the node with lantern_node_copy and more of the `NodeRoom` capacity that `room` names, or more room for `actions` or `scratch`), then call again with the same events.
- The shell does the actions of one step in order. For a `NODE_ACT_WORK` action it calls lantern_node_run with the buffers of its ids, and passes the event that run writes to a later step.
- The shell builds the node's libp2p `State` of asm-libp2p with `libp2p_init`, from a config whose protocol list is lantern_node_protocols.
- The application's shell may run asm-discv5 for the node (`NODE_FLAG_DISCV5`): it passes each record discv5 finds, and each bootnode record, in a `NODE_EV_ENR`, and the asm-discv5 events of each `NODE_ACT_DISCV5` to discv5_step.
- The shell keeps the Beacon API's connections: it reads each request with lantern_http_request and passes it in a `NODE_EV_API`, one request of a connection at a time, and writes the bytes of each `NODE_ACT_API_SEND` to its connection. A connection is a u64 the shell gives.

### Function does

- For gossip state retirement, after [lantern_node_shed](#function-lantern_node_shed) pass `NODE_CURRENT_SLOT` and the two proposer records to [lantern_node_gossip_shed](#function-lantern_node_gossip_shed). Check status before consuming the IDs in order. Skip zeros and stop when fewer than 32 bytes of action space remain. Publish each `STATE_FREE` before clearing the corresponding 56-byte record.

- Walk the pinned libp2p actions in record order for each completed round. Start with wakeup 2^64 − 1 and use [lantern_node_p2p_notices](#function-lantern_node_p2p_notices) to update the time and select each application notice. Deliver selected records to [lantern_node_notice](#function-lantern_node_notice) before advancing by the record size.

- From Fulu, when the store epoch plus one exceeds `custody_epoch`, use [lantern_node_custody_due](#function-lantern_node_custody_due) on the proposer expiries. On a match with a held finalized post-state, publish the marker in `custody_epoch` and submit `NODE_WORK_CUSTODY` for that state.

- After the head update, when both `NODE_FLAG_ENGINE` and `NODE_FLAG_ETH1` are set, pass the store slot and last check marker to [lantern_node_eth1_check_due](#function-lantern_node_eth1_check_due). On success with a nonzero result, find the head. Only when its post-state ID is nonzero, publish that marker to `eth1_check_epoch` and queue `NODE_WORK_ETH1_CHECK` with that ID.

- Room: `actions` has the event bytes + 512 per event + `NODE_ACT_WORK_SIZE` per vote of each `NODE_EV_WORK_DONE` of a valid `NODE_WORK_IMPORT_BLOCK` (its `NodeEvent_index` + `NodeEvent_root` counts) + 384 per known block + 160 per `NodeBlob` entry + 32 per `NodeCheckpoint` entry + 2048 bytes free (the crossing of a fork boundary takes 208), with an engine_getPayload in flight the bytes `engine_in` holds + 1072 more (the `NODE_ACT_BYTES_PUT` of its result), with `eth1_state` 1 the bytes of an `Eth1Snapshot` of the follower + 2048 more (the snapshot and the eth1 call), and `LIBP2P_ACTIONS_MIN` + 40 more with `p2p`; with `p2p`, `p2p_out` has room for the libp2p events of the `NODE_EV_P2P` events, and `scratch` holds as many bytes again and `LIBP2P_SCRATCH_SIZE`; the blocks part has an entry free per `NODE_EV_BLOCK` and per `NODE_EV_WORK_DONE` of `NODE_WORK_GOSSIP` or `NODE_WORK_PUBLISH_CHECK`, and `NODE_SYNC_BATCH` more with `p2p`; the blobs part has an entry free per `NODE_EV_WORK_DONE` of `NODE_WORK_GOSSIP` or `NODE_WORK_PUBLISH_SIDECAR`, and with `p2p` `NODE_SYNC_BATCH` times the largest of `MAX_BLOBS_PER_BLOCK`, `MAX_BLOBS_PER_BLOCK_ELECTRA` and the count of `columns` more; the checkpoints part has 2 free per `NODE_EV_WORK_DONE`, and 2; the pow blocks part has an entry free per `NODE_EV_POW_BLOCK`; `engine_in` has room for the bytes of the `NODE_EV_ENGINE` events; `scratch` has `LANTERN_SCRATCH_FIXED` + 64 + 16 bytes per store node + 8 per `NodeBlock` entry, and `DISCV5_ENR_SIZE` + `DISCV5_ENR_SCRATCH` more with a `NODE_EV_ENR`, and `NODE_API_SCRATCH` (8192) + 4 bytes per byte of the `query` and 16 per byte of the `body` of the largest request more with a `NODE_EV_API`; `actions` has 2048 more, and 16 per byte of its `body`, per `NODE_EV_API`; the api part has an entry free per `NODE_EV_API`; `scratch` has `NODE_API_SCRATCH` more, and `actions` 2048 more, per `NODE_EV_WORK_DONE` of `NODE_WORK_API_LOOKUP`; `actions` has 1024 more per event for each `NodeApi` entry of eventstream, and 2 times `NODE_ACT_WORK_SIZE` more, and `NODE_ACT_WORK_SIZE` more for each pool entry; per `NODE_EV_WORK_DONE` of `NODE_WORK_API_SUBMIT`, `NODE_WORK_PUBLISH_CHECK` or `NODE_WORK_PUBLISH_SIDECAR`, `actions` has 2048 more and, of `LANTERN_VALID`, its bytes once more and `NODE_ACT_WORK_SIZE` more per valid payload attestation message, and the api part an entry free; with `NODE_FLAG_SUBSCRIBED` and `p2p`, `p2p_out` has room for 2 times its bytes and 512 more per operation, and `scratch` the largest of `SNAPPY_SCRATCH_COMPRESS` + 192 + its bytes more; per such `NODE_WORK_API_SUBMIT` of `LANTERN_VALID` of publishExecutionPayloadBid or submitProposerPreferences, `actions` has 4096 more and `NODE_ACT_WORK_SIZE` + 64 more per record, and the messages part an entry free per record; per `NODE_EV_WORK_DONE` of a `NODE_WORK_GOSSIP` of a local message, `actions` has 2048 more, and of `LANTERN_VALID` its ByteList at `NodeEvent_chunk` is inside the event, and with `NODE_FLAG_SUBSCRIBED` and `p2p` `p2p_out` has room for 2 times its bytes and 512 more and `scratch` the largest of `SNAPPY_SCRATCH_COMPRESS` + 192 + its bytes more; the pool part asks for no room: a full pool keeps no more operations, and those still go out.
- For the first libp2p round the step passes the validated outer extent and the sum of inner P2P lengths to `lantern_node_p2p_append` with the queue pointer. It checks the status before invoking libp2p. The room check already reserves the full append.
- Before any change: the root of each `NODE_EV_BLOCK`, with lantern_node_block_root of the fork of its slot. A status of that call is the step's.
- On `LANTERN_BUFFER_TOO_SMALL`, `short`: `NODE_SHORT_ACTIONS` for the room of `actions`, and for `LIBP2P_BUFFER_TOO_SMALL` of libp2p_step (its scratch is the step's own); `NODE_SHORT_NODE` for a part of the node, with `room` the byte offset in `NodeRoom` of its capacity (`blocks`, `checkpoints`, `pow_blocks`, `p2p_out`, `blobs`, `engine_bytes` or `api_streams`); `NODE_SHORT_SCRATCH` for `scratch`, and for `LANTERN_BUFFER_TOO_SMALL` of lantern_node_block_root.
- The prune, after libp2p's first round and before the node's events, when the store's finalized epoch is above `pruned_epoch`: lantern_store_prune with the step's scratch; on its success `pruned_epoch` takes that epoch, and with F the block of the finalized root:
  - F, imported with no post-state, gets it again first (the rebuild below), while its ancestors keep theirs.
  - Each imported ancestor of F, by `parent_root`, gets a `NODE_ACT_STATE_FREE` of any post-state and `state_id` 0 (the base state stays, below); its bytes and sidecars stay, for the node serves the chain.
  - An imported block with a post-state, or above F's slot, and no node in the store is of another branch: a `NODE_ACT_STATE_FREE` of any post-state and a `NODE_ACT_BYTES_FREE`, and its entry is free.
  - A `NODE_BLOCK_INVALID`, `NODE_BLOCK_WAITING`, `NODE_BLOCK_BLOBS` or `NODE_BLOCK_PAYLOAD` block at or below F's slot: a `NODE_ACT_BYTES_FREE` of any bytes, and its entry is free.
  - A `NODE_BLOB_VALID` entry at or below F's slot whose block is neither imported nor in `NODE_BLOCK_BACKFILL`: a `NODE_ACT_BYTES_FREE`, and its entry is free.
  - A `NodeCheckpoint` below the finalized epoch: a `NODE_ACT_STATE_FREE` of its state, except the base state; its entry is free.
  - Bytes that a stream in `NODE_STREAM_SERVE` or `NODE_STREAM_SERVING` lists at or after its `next` stay, with their entry, until a later prune.
  - With `NODE_FLAG_DB`, before the other blocks: the chain from F down to `db_next_slot`, by `parent_root`, then from its lowest slot up, each block with bytes goes to the `Db`, but one whose root the `Db` holds already (lantern_db_find_root), as after a restart, gets no record and only its sidecars' bytes and entries go: lantern_db_add of its `DbRecord` (kind `DB_BLOCK`, index 0) at the end of the segment of its slot and a `NODE_ACT_DB_APPEND`; then each `NODE_BLOB_VALID` sidecar of its root, by index from 0 to `DB_SIDECAR_INDICES` - 1 (kind `DB_COLUMN_SIDECAR` from fulu on, else `DB_BLOB_SIDECAR`), the same way in its sidecar segment, its bytes freed and its entry free; then, for F, a `NODE_ACT_DB_STATE` of its post-state, its bytes and its slot; then the block's bytes are freed and its entry is free, but F keeps its entry and its envelope. `db_next_slot` takes each block's slot + 1. A block record lantern_db_add refuses ends the archive of a block until a later prune; a sidecar it refuses stays for the prune.
  - Gloas, with `NODE_FLAG_DB`: the envelope of a block goes to the `Db` after the block's record (kind `DB_ENVELOPE`, index 0, the same way in the block segment of its slot), when it is `NODE_ENVELOPE_IMPORTED` and the next block of the chain builds on its payload (that block's `parent_block_hash` is its `block_hash`). So the envelope of F waits for the next prune, and first in that archive: the parent of the chain's lowest block, below `db_next_slot`, when it is `NODE_BLOCK_IMPORTED`. An envelope record lantern_db_add refuses is not written. A stream that lists a block's envelope keeps the block's bytes and entry, as one that lists its bytes.
  - With `NODE_FLAG_DB`, an ancestor of F, or a sidecar of one, below `db_next_slot` whose bytes stay goes as the other branches do.
  - The end of a block segment: `db_block_end` for `db_block_segment`, else `backfill_end` for `backfill_segment`, else 0 (a new segment). The archive's segment is `db_block_segment` and the backfill's `backfill_segment`; a record makes its writer's segment that of its slot, and each of the two ends whose segment it is takes the record's end. So the two writers of one segment append after each other. A sidecar segment the same way, with `db_sidecar_segment`, `db_sidecar_end`, `backfill_sidecar_segment` and `backfill_sidecar_end`.
- The archive (beacon-api.md, the state of a `state_id`), with `NODE_FLAG_DB` and `archive_slots` not 0: at the prune, after F's `NODE_ACT_DB_STATE`, when F's block is in the `Db` (`db_next_slot` above its slot), F has a post-state, `archive_busy` is 0, and `archive_slot` is 2^64 - 1 or below F's slot by a run of `archive_slots` (F's slot / `archive_slots` above `archive_slot` / `archive_slots`): a `NODE_ACT_DB_ARCHIVE` of F's post-state, the state segment of F's slot, the offset `archive_end` when `archive_segment` is that segment, else 0, and a `DbRecord` of kind `DB_STATE` for offset 0, else `DB_STATE_DIFF`, F's slot, index 0 and F's root; `archive_busy` takes 1.
- `NODE_EV_DB_ARCHIVE`: `archive_busy` takes 0. With a record (its kind not 0): lantern_db_add of the record at its offset; on `LANTERN_OK`, `archive_segment` takes its segment, `archive_end` its offset + its size, `archive_slot` its slot, and `archive_first` its slot when that is less. A record lantern_db_add refuses is not indexed; the next one of the segment goes at the same offset.
- With `NODE_FLAG_DB`, after the backfill's blocks: the sidecars the node no longer serves go (deneb and fulu `p2p-interface.md`: a node serves the sidecars of the blob window and the column window; it may drop older ones). The drop slot: the first slot of the earlier of the blob window's and the column window's first epochs, at most the `Db`'s `end_slot`, rounded down to a multiple of `DB_SEGMENT_SLOTS`, and at most 16 segments above `sidecar_floor`. When it is above `sidecar_floor`: a `NODE_ACT_DB_DROP` of each sidecar segment from that of `sidecar_floor` below it, lantern_db_drop_sidecars of the `Db` to the drop slot, `sidecar_floor` takes it, and `db_sidecar_segment` and `backfill_sidecar_segment` below it take 2^64 - 1. A sidecar below `sidecar_floor` gets no record.
- With `NODE_FLAG_DB`, before any change: the `Db` has room for twice its blocks and the `NodeBlock` entries in its root table, with a store's finalized epoch above `pruned_epoch` for the slots up to the finalized epoch's first slot, and with `backfill_start` not 2^64 - 1 (a backfill request open or not weighed) for the slots below `backfill_slot`; else `LANTERN_BUFFER_TOO_SMALL` with `NODE_SHORT_NODE` and `room` the offset of `db_slots` or `db_roots`.
- A block whose parent is imported with no post-state is no descendant of the finalized block: it becomes `NODE_BLOCK_INVALID`, and its bytes are freed.
- `NODE_EV_TICK`: sets `time_ms` of the node, then on_tick of the fork of the new slot. Then, when the store's slot is after the slot of the node's `time_ms` before the tick, the import of each `NODE_BLOCK_WAITING` block whose slot is the store's slot or before (lantern_node_early): a block that waited for its slot imports at a tick of it.
- `NODE_EV_BLOCK`: for a root the node does not know, a `NODE_ACT_BYTES_PUT` of the bytes and a `NodeBlock` in `NODE_BLOCK_WAITING`, in gloas with `blobs` the count of its bid's `blob_kzg_commitments`. Bytes that are no `SignedBeaconBlock` are dropped.
- After the head, the post-states the node can rebuild go: each imported block above F's slot with a post-state, other than the head and the justified root, with an imported child, gets a `NODE_ACT_STATE_FREE` and `state_id` 0, when its slot is not the first of its epoch, its slot + `NODE_STATE_KEEP_SLOTS` (4) is at most the store's slot, and every imported child is of its epoch; with `NODE_FLAG_FEW_STATES`, with no rule of the last slots. So the node keeps the post-states of the blocks a checkpoint names, of the last slots (but with `NODE_FLAG_FEW_STATES`), and of the blocks with no child: a justified root keeps its post-state, which on_attester_slashing reads. Then a head with no post-state above F's slot gets it again.
- Then the proposer states of gossip that no work uses go: each `gossip_states` entry with a state, `uses` 0 and a slot + 2 at most the store's slot, when the actions have room for a `NODE_ACT_STATE_FREE`, gets one, and the entry becomes zero.
- The rebuild of the post-state of an imported block above F's slot: its path, by `parent_root`, to the nearest ancestor with a post-state, each block of it with bytes, in a list at the end of `scratch` (8 bytes for each `NodeBlock` entry); a `NODE_ACT_STATE_COPY` of the ancestor's post-state; then for each block of the path from the ancestor's child, in slot order, the copy crosses the fork boundaries to its slot (as an import's copy does) and gets a `NODE_WORK_REPLAY` with the block's bytes; the block takes the copy as its post-state. A path the node cannot follow rebuilds nothing.
- The base state: the anchor's post-state, `anchor_state_id`, at `base_slot`, the anchor's slot. The node keeps it for its life: a `NODE_ACT_STATE_FREE` of it is no action.
- The replay (beacon-api.md, the state of a `state_id`): the post-state of a block B of the chain at or below F's slot with no post-state, above `base_slot`, or at or above `archive_first`.
  - B the block of `replay_root` with `replay_state` not 0: a `NODE_ACT_STATE_COPY` of `replay_state`.
  - Else, with no replay in flight (`replay_copy` 0), one starts: a `NODE_ACT_STATE_FREE` of any `replay_state`, which takes 0; `replay_root` and `replay_slot` B's; a `NODE_ACT_STATE_COPY` of the base state as `replay_copy`, and the replay's base: the nearest at or below B's slot of the base state (with `base_slot` at most B's slot) and the `Db`'s state records (the `DbSlot` entries from B's slot down to `archive_first`). The base state: `replay_copy_slot` `base_slot`, `replay_next` `base_slot` + 1. A state record of slot s: a `NODE_WORK_ARCHIVE_LOAD` of `replay_copy` as `state_a`, `data` the record's `NODE_DB_REF`, and for a `DB_STATE_DIFF` `state_b` the `NODE_DB_REF` of offset 0 of its segment, else 0; `replay_copy_slot` s, `replay_next` s + 1, `replay_loading` 1. The request waits (`API_STREAM_REPLAY`, below).
  - With one in flight for another block, the request waits too, and starts its own when it runs again.
- Each step, at the quiet point after the produce entries: a replay in flight with `replay_loading` 0 queues the blocks of the chain with a slot from `replay_next` to `replay_slot`, in slot order, at most `NODE_REPLAY_CHUNK` (64) a step and while the actions have room for 1024 bytes more.
  - The blocks: with `NODE_FLAG_DB`, each slot below `db_next_slot` whose `DbSlot` has a block, its record's `NODE_DB_REF`; then the `NodeBlock` entries with bytes on the path from the block of `replay_root` by `parent_root`, from `replay_next`.
  - Each: the copy crosses the fork boundaries to its slot, then a `NODE_WORK_REPLAY` of the copy with its bytes; `replay_copy_slot` takes its slot and `replay_next` its slot + 1.
  - Once `replay_next` is past `replay_slot`: `replay_state` takes the copy and `replay_copy` 0. Then each `NodeApi` entry with `API_STREAM_REPLAY` runs again (below).
  - A block of the path the node does not hold (no `DbSlot` block and no `NodeBlock` with bytes at the next slot of the path): the replay ends, `replay_copy` freed and 0, `replay_root` zero; each waiting entry runs again with no replay: 404.
- `NODE_EV_WORK_DONE` of `NODE_WORK_ARCHIVE_LOAD` of `replay_copy`: `replay_loading` takes 0; a result other than `LANTERN_VALID` ends the replay as a block the node does not hold does.
- The reconstruction (fulu `das-core.md`), at the quiet point after the replay, when `recon_state` is 0: the first root, by the order of the `NodeBlob` entries, whose `NODE_BLOB_VALID` entries are column sidecars of a slot of fulu or later, `NUMBER_OF_COLUMNS` / 2 or more and fewer than `NUMBER_OF_COLUMNS`, and not `recon_failed`, when `time_ms` is at least the slot's start + `SLOT_DURATION_MS` / 3, and the actions have room for 1024 bytes and 8 for each of those entries: a `NODE_ACT_BYTES_JOIN` of their bytes by index into a new id, a `NODE_ACT_BYTES_NEW` of `NUMBER_OF_COLUMNS` times 24 + their length (each a ByteList, a multiple of 8) as `recon_buffer`, a `NODE_WORK_RECONSTRUCT` with the joined bytes as `data` and `recon_buffer` as `state_b`, and a `NODE_ACT_BYTES_FREE` of the joined bytes; `recon_root` and `recon_slot` take the root and slot, `recon_state` 1.
  - With fewer than `NUMBER_OF_COLUMNS` / 2 columns in `columns`, no root: an entry is `NODE_BLOB_VALID` only for a column of `columns`.
  - An entry of the root of the last entry weighed is not weighed again, as its root, slot and count are the same.
  - `NODE_EV_WORK_DONE` of `NODE_WORK_RECONSTRUCT`: `LANTERN_VALID`, `recon_state` 2 and `recon_next` 0; else a `NODE_ACT_BYTES_FREE` of `recon_buffer`, `recon_failed` the root and `recon_state` 0.
  - `recon_state` 2, at the same point: the first column c from `recon_next` with no `NODE_BLOB_VALID` entry of `recon_root`: a `NODE_WORK_PUBLISH_SIDECAR` of `recon_buffer` as `state_b`, `arg` c and `target` 2^64 - 1; `recon_next` c + 1, `recon_state` 3. With none left: a `NODE_ACT_BYTES_FREE` of `recon_buffer` and `recon_state` 0.
  - `NODE_EV_WORK_DONE` of a `NODE_WORK_PUBLISH_SIDECAR` of `target` 2^64 - 1, `LANTERN_VALID`: a `NODE_ACT_BYTES_PUT` of its bytes as a `NodeBlob` in `NODE_BLOB_VALID` of `recon_root`, its index and `recon_slot`, when the blobs part has room; with `NODE_FLAG_SUBSCRIBED`, a column of `columns` and `recon_slot` above F's slot, the publish of them on the topic of its subnet (the publish of SSZ bytes, below). `recon_state` 2.
- A waiting block whose parent is imported and whose slot is the store's slot or before: a `NODE_ACT_STATE_COPY` of the parent's post-state and a `NODE_WORK_IMPORT_BLOCK`; the block is `NODE_BLOCK_IMPORTING`. One of a later slot stays `NODE_BLOCK_WAITING` until a tick of its slot (`NODE_EV_TICK`): phase0 `fork-choice.md`, on_block, "Blocks cannot be in the future. If they are, their consideration must be delayed until they are in the past", and the beacon_block topic lets a block come `MAXIMUM_GOSSIP_CLOCK_DISPARITY` early. A parent with no post-state above F's slot gets it again first; one at or below F's slot is an ancestor of F, as below. When the fork of the block's slot is later than that of the parent's slot, the copy first crosses each fork boundary between them, and the import gets the last state.
- The crossing of a fork boundary by a state copy `a` of a fork to the next fork: a `NODE_WORK_SLOTS` of `a` to the next fork's first slot, when `a` is before it; a `NODE_ACT_STATE_COPY` of the copied state as `b`, a buffer for the upgrade; a `NODE_WORK_UPGRADE` of `a` into `b` with the next fork as `arg`; a `NODE_ACT_STATE_FREE` of `a`. Then `b` is the copy. The shell does the actions in order, so a work reads what the works before it wrote. A waiting block whose parent is invalid becomes `NODE_BLOCK_INVALID`.
- With `NODE_FLAG_ENGINE`, a waiting block of bellatrix or later whose parent is imported takes `NODE_BLOCK_PAYLOAD` instead, with `retry` its slot: its import waits for the execution engine's answer, and its engine_newPayload for its slot.
- `NODE_EV_ATTESTATION`: a `NODE_ACT_BYTES_PUT` of the bytes and a `NODE_WORK_ATTESTATION` with the target checkpoint state, or 0 when the node has none.
- `NODE_EV_ATTESTER_SLASHING`: a `NODE_ACT_BYTES_PUT` of the bytes and a `NODE_WORK_ATTESTER_SLASHING` with the post-state of the justified root.
- The votes of an imported block (phase0 `fork-choice.md`: on_attestation and on_attester_slashing run whenever an attestation or an attester slashing is received, those of a block too): for each attestation of its body, by index, a `NODE_WORK_BLOCK_ATTESTATION` with the block's bytes and the index as `arg`; then for each attester slashing of its body, by index, a `NODE_WORK_BLOCK_SLASHING` with the block's bytes, the index as `arg` and the post-state of the justified root. The counts are those of the import's event: attestations at `NodeEvent_index`, attester slashings at `NodeEvent_root`. Each of these works adds 1 to `event_votes`, and its `NODE_EV_WORK_DONE` takes 1 off.
- `NODE_EV_WORK_DONE` of `NODE_WORK_BLOCK_ATTESTATION` with `LANTERN_NEED_TARGET_STATE`: the target checkpoint state, then the same work again with it. The block's bytes stay.
- `NODE_EV_POW_BLOCK`: adds the `PowBlock` to the node.
- `NODE_EV_WORK_DONE` of `NODE_WORK_IMPORT_BLOCK`: valid, the block is `NODE_BLOCK_IMPORTED`, a block event goes (the events, below), a `NODE_WORK_LC_BLOCK` of its post-state as `state_a`, its bytes as `data` and the light client store (`BufferId` 2) as `state_c` (light-client.md: lantern_lc_on_block at each import), its votes go to fork choice, and its waiting children are imported; `LANTERN_NEED_JUSTIFIED_STATE`, a `NODE_WORK_JUSTIFIED_STATE` and the same import again; `LANTERN_INVALID_FUTURE_SLOT` (on_block before the block's slot), `NODE_BLOCK_WAITING` and a `NODE_ACT_STATE_FREE` of its state: it imports at a tick of its slot; else `NODE_BLOCK_INVALID` and a `NODE_ACT_STATE_FREE` of its state.
- Gloas: a block whose bid builds on its parent's payload (is_parent_node_full: its bid's `parent_block_hash` is the `block_hash` of the parent's store node) waits in `NODE_BLOCK_WAITING` while the parent's payload is not verified (no envelope of the parent imported); the import of the parent's envelope tries it again. The envelope fetch (below) asks a peer for that envelope. A gloas block has no payload: it takes no `NODE_BLOCK_PAYLOAD` and waits for no blobs or columns; its envelope carries them.
- `NODE_EV_ENVELOPE` (gloas): a `SignedExecutionPayloadEnvelope` joins the `NodeBlock` of its `beacon_block_root` when the block's slot is of gloas, the block is not `NODE_BLOCK_INVALID`, and it has no envelope (`NODE_ENVELOPE_NONE`): a `NODE_ACT_BYTES_PUT` of the bytes as `envelope_id`, their count as `envelope_length`, the event's `arg` as `data_available`, and `NODE_ENVELOPE_WAITING`. Other bytes are dropped: fewer than 180, a message offset other than 100, or a root of no such block.
- An envelope in `NODE_ENVELOPE_WAITING` whose block is `NODE_BLOCK_IMPORTED` with a post-state, at its event and at its block's import: with `NODE_FLAG_ENGINE`, `NODE_ENVELOPE_PAYLOAD` with `retry` the block's slot; else its import with `PAYLOAD_STATUS_VALID` (`PAYLOAD_STATUS_NOT_VALIDATED` with `NODE_FLAG_OPTIMISTIC`).
- The import of an envelope with a payload status: the entry's `payload_status` takes the status, the envelope `NODE_ENVELOPE_IMPORTING`, and a `NODE_WORK_IMPORT_ENVELOPE` goes with the block's post-state as `state_a`, the envelope as `data`, the block's index as `target` and the status as `arg`.
- `NODE_EV_WORK_DONE` of `NODE_WORK_IMPORT_ENVELOPE` of an envelope in `NODE_ENVELOPE_IMPORTING`: `LANTERN_VALID`, `NODE_ENVELOPE_IMPORTED`, its events (The events, below), and the waiting children of its block are tried; another result drops the envelope.
- A dropped envelope: `NODE_ENVELOPE_INVALID` and a `NODE_ACT_BYTES_FREE` of its bytes. A block that becomes `NODE_BLOCK_INVALID` drops its envelope. A block entry that is freed or pruned frees its envelope's bytes, and takes `NODE_ENVELOPE_NONE`.
- `NODE_EV_PAYLOAD_ATTESTATION` (gloas): a `PayloadAttestationMessage` of 146 bytes whose `data.beacon_block_root` is a `NODE_BLOCK_IMPORTED` block with a post-state: a `NODE_ACT_BYTES_PUT` of the bytes and a `NODE_WORK_PTC_MESSAGE` with that post-state as `state_a`. Other bytes are dropped. `NODE_EV_WORK_DONE` of `NODE_WORK_PTC_MESSAGE`: a `NODE_ACT_BYTES_FREE` of its bytes.
- `NODE_EV_WORK_DONE` of `NODE_WORK_ATTESTATION` with `LANTERN_NEED_TARGET_STATE`: the target checkpoint state, then the same attestation again with it.
- A checkpoint state the node does not have: a `NODE_ACT_STATE_COPY` of the post-state of the checkpoint's root, a `NodeCheckpoint`, and a `NODE_WORK_TARGET_STATE`. A root's block with no post-state above F's slot gets it again first. When the fork of the checkpoint epoch's first slot is later than that of the root's slot, the copy first crosses each fork boundary between them, and the `NodeCheckpoint` and the work get the last state.
- An attestation or slashing done: a `NODE_ACT_BYTES_FREE` of its bytes.
- The head, when `head_due` is 1 or the store's slot is not `head_slot`: `head_due` takes 0 and `head_slot` the store's slot; get_head of the fork of the store's slot into `head_root`; with another status, `head_due` takes 1 again, and `LANTERN_NEED_JUSTIFIED_STATE` gives a `NODE_WORK_JUSTIFIED_STATE`.
  - A new `head_root`: `metrics.reorgs` (metrics.md, `NodeMetrics`) takes 1 when the block at the old head's slot or below on the new head's chain, by `parent_root` among the node's `NodeBlock` entries, is not the old head (get_ancestor; beacon-metrics `beacon_reorgs_total`, as Lighthouse v8.3.3 counts it). With either head not among them, or a gap in the walk, it stays.
  - get_head reads only the store, and its time only by its slot (on_tick clears the proposer boost and moves the checkpoints at the start of a slot), so a head of the same store and slot is the same.
  - `head_due` takes 1 at lantern_node_init, at each `NODE_EV_WORK_DONE` of a work that writes the store (`NODE_HEAD_WORKS`: `NODE_WORK_IMPORT_BLOCK`, `NODE_WORK_JUSTIFIED_STATE`, `NODE_WORK_ATTESTATION`, `NODE_WORK_ATTESTER_SLASHING`, `NODE_WORK_BLOCK_ATTESTATION`, `NODE_WORK_BLOCK_SLASHING`, `NODE_WORK_GOSSIP_VOTE`), after each lantern_store_payload_status and after the prune's lantern_store_prune.
- The events (beacon-api.md, eventstream), each to the `NodeApi` entries of eventstream whose topics have its bit (`API_TOPIC_*`):
  - block: at the import of a block, its text: the block's slot and root, `execution_optimistic` from its `payload_status`.
  - head and finalized_checkpoint at a quiet point: after the head, once the head's post-state is back (the rule of the post-states the node lets go, above), with `event_votes` 0, so that the votes of each block the node imports are in fork choice first.
  - chain_reorg: at a quiet point, when `head_root` is not `event_head`, before the head event, with an entry of the topic: the walk of the two chains by `parent_root` among the node's `NodeBlock` entries, from the old head (`event_head`) and the new head, the one at the higher slot first, to their common block. With the old head that common block, at a slot below the new head's, no event. Else a `NODE_WORK_API_EVENT` with the new head's post-state as `state_a`, the old head's block bytes as `data`, and as `arg` `API_TOPIC_CHAIN_REORG` + 2^8 times the values (2 `execution_optimistic`) + 2^16 times the depth (beacon-api.md): the old head's slot less the lowest of the two heads' slots, the slot before the old chain's first block after the common block, and the slot before the new chain's. An old head the node no longer holds, or whose walk does not meet the new head's, gives no event.
  - The light client data first: at a quiet point, when `head_root` is not `event_head`, before the head event, a `NODE_WORK_LC_HEAD` with the light client store as `state_c` (light-client.md: lantern_lc_on_head at each new head, with the store's finalized checkpoint).
  - head: at a quiet point, when `head_root` is not `event_head`: `event_head` and `event_slot` take the head's root and slot; with an entry of the topic, a `NODE_WORK_API_EVENT` with the head's post-state as `state_a` and as `arg` `API_TOPIC_HEAD` + 2^8 times the values: 1 `epoch_transition` (the epoch of the head's slot above that of the old `event_slot`), 2 `execution_optimistic`, 4 `API_EVENT_FULL` (head_v2 `payload_status` `full`: lantern_node_api_head_full, which also sets `event_status`). Then, with an entry of `head_v2`, a second `NODE_WORK_API_EVENT` of the same state and values with `API_TOPIC_HEAD_V2`. Gloas: when `head_root` is `event_head` and lantern_node_api_head_full gives `became_full`, only the `head_v2` event, of the values 2 and 4.
  - finalized_checkpoint: then, when the store's finalized epoch is above `event_epoch`: `event_epoch` takes it; with an entry of the topic, a `NODE_WORK_API_EVENT` with the bytes of the finalized root's block as `data` (its `NODE_DB_REF` when the `Db` holds them), else its post-state as `state_a`, and as `arg` `API_TOPIC_FINALIZED_CHECKPOINT` + 2^8 times the values (2 `execution_optimistic`) + 2^16 times the epoch. A block with neither gives no event.
  - light_client_finality_update and light_client_optimistic_update: when the node publishes or forwards an update on the gossip topic of the same name (the light client gossip, below), with an entry of the topic a `NODE_WORK_API_EVENT` with the light client store as `state_c` and as `arg` the topic.
  - block_gossip: at the `NODE_EV_WORK_DONE` of a `NODE_WORK_GOSSIP` of `LANTERN_VALID` of beacon_block, its text from the root at `NodeEvent_root` and the message's slot; at the `NODE_EV_WORK_DONE` of a `NODE_WORK_PUBLISH_CHECK` of `LANTERN_VALID`, from the entry's root and slot. Each written as the block event's, with an entry of the topic.
  - blob_sidecar and data_column_sidecar: at the `NODE_EV_WORK_DONE` of a `NODE_WORK_GOSSIP` of `LANTERN_VALID` of blob_sidecar or data_column_sidecar, as for the operation topics (below); at the `NODE_EV_WORK_DONE` of a valid `NODE_WORK_PUBLISH_SIDECAR`, with an entry of the topic of the entry's fork (blob_sidecar before fulu, data_column_sidecar from fulu): a `NODE_WORK_API_EVENT` of the sidecar's bytes as for the operation topics, those of its new `NodeBlob` when the node keeps it, else a `NODE_ACT_BYTES_PUT` of them to a new id before the work and a `NODE_ACT_BYTES_FREE` of it after.
  - The operation topics: at the `NODE_EV_WORK_DONE` of a `NODE_WORK_GOSSIP` of `LANTERN_VALID`, and for each `LANTERN_VALID` record of a `NODE_WORK_API_SUBMIT`, of the gossip topic voluntary_exit, bls_to_execution_change, proposer_slashing, attester_slashing, beacon_attestation, sync_committee_contribution_and_proof, payload_attestation_message, execution_payload_bid or proposer_preferences (and, from the network only, blob_sidecar, data_column_sidecar and execution_payload): with an entry of its event topic (beacon_attestation: `API_TOPIC_ATTESTATION` before electra, `API_TOPIC_SINGLE_ATTESTATION` from electra, by the fork of the validation; execution_payload: `API_TOPIC_EXECUTION_PAYLOAD_GOSSIP`), a `NODE_WORK_API_EVENT` with its bytes as `data` and as `arg` the event topic + 2^16 times the fork of the validation (proposer_preferences: gloas when that fork is before it, for the messages of the epoch before the gloas fork). It goes before any `NODE_ACT_BYTES_FREE` of those bytes: the shell runs it first.
  - execution_payload_gossip of a published envelope (beacon-api.md, publishExecutionPayloadEnvelope): at the `NODE_EV_WORK_DONE` of its `NODE_WORK_PUBLISH_CHECK` of `LANTERN_VALID`, before the publish, as for the operation topics, of the entry's envelope bytes and fork.
  - execution_payload, then execution_payload_available: when an envelope becomes `NODE_ENVELOPE_IMPORTED`, each with an entry of its topic: a `NODE_WORK_API_EVENT` with the envelope's bytes as `data` and as `arg` the topic + 2^8 times the values (2 `execution_optimistic`, from the block's `payload_status`) (lantern_node_envelope_import_event).
  - `NODE_EV_WORK_DONE` of `NODE_WORK_API_EVENT`: `LANTERN_VALID`, the text at `NodeEvent_chunk` goes to the entries of the topic of `arg` % 2^8. Another result: no event.
  - To an entry: a `NODE_ACT_API_SEND` of the text with `last` 0, in one chunk of RFC 9112 section 7.1 with `API_STREAM_CHUNKED`; its `sent` grows by the bytes sent. When `sent` would pass `NODE_API_CHUNK`, the stream falls behind: a `NODE_ACT_API_CLOSE` of the connection in its place, and the stream ends.
- libp2p first, before the node's events: libp2p_step with the queued events, then the `NODE_EV_P2P` events, after them in the queue. The first libp2p_step takes at most half the action room left, when that half is enough, so the notices have room. The notices of the first libp2p_step keep the action room the Room rule asks for the node's events: while they run, that room is not free to them (`lantern_node_room`). When it accepts k of n P2P events, with k < n, the P2P events it did not take leave the queue, the step handles the node's events before the next P2P event, and gives that count as `accepted`. A status of libp2p_step leaves the queue as it was.
- The peer room: the capacity of the peers part. Its spare room is the capacity / 8, rounded down; the open room is the capacity less the spare room. Only the column dials (`NODE_EV_ENR`, below) take the spare room.
- The short columns, when the fork of the store's slot is fulu or later: the columns of `columns` that fewer than `NODE_COLUMN_PEERS` (2) peers with `NODE_PEER_METADATA` that serve the store's slot hold in their `custody`.
- A peer serves a slot when it has `NODE_PEER_STATUS`, its `head_slot` + `SLOTS_PER_EPOCH` is at least the slot, and its `earliest_slot` is at most the slot. The epoch's margin: a `head_slot` is as old as the Status it came from, at most half an epoch with the Status refresh (below).
- The reason: a peer whose chain is behind, or that keeps no data for the slot, answers a request of the slot with nothing, and its custody gives no columns of new blocks. Lighthouse v8.3.3 counts the peers of a sampling column subnet only when they are synced or advanced (`has_good_peers_in_custody_subnet`; behind: a lower finalized epoch, or a head more than `SLOT_IMPORT_TOLERANCE` (32) slots below its own) and asks columns of those with data at the slot (`good_custody_subnet_peer`); Prysm v7.3.2 asks a column of a block only of peers whose Status head slot + `SLOTS_PER_EPOCH` is at least the block's slot and whose earliest available slot is at most it (`computeIndicesByRootByPeer`); Lodestar v1.51.0 asks a range only of peers whose Status head is at least its start slot and whose earliest available slot is at most it; Teku 26.10.3 and Nimbus v26.10.2 check the earliest available slot.
- The case it fixes (lantern on mainnet, 2026-11-24): of the 3 peers with column 92, 2 had a Status head 74000 and 99000 slots back, read at their connection; the column was not short, the requests for it went to them in turn and gave nothing, and the node imported each block 2 to 3 minutes late, by its range sync only.
- The reason for both: a block with blobs imports only with each column of `columns` (fulu `das-core.md`, Custody sampling: sampling is successful only if the node retrieves all selected columns), and a peer serves only the columns of its custody. Lighthouse v8.3.3 looks for peers of each sampling column subnet with fewer than 2 peers (`MIN_SAMPLING_COLUMN_SUBNET_PEERS`), and may dial them past its peer limit (`PRIORITY_PEER_EXCESS`).
- The case it fixes (lantern on mainnet, 2026-11-23): 64 inbound peers took every entry, none of them held one of the node's 8 columns, and the node imported no block for hours.
- `PEER_CONNECTED`: a `NodePeer` with the notice's handle, direction, peer ID, address and transport. A `DISCONNECT` instead when the peers part is full, or for `LIBP2P_INBOUND` when `dialing` + the peers are at least the open room. `PEER_DISCONNECTED`: the peer and its streams go.
- `PEER_CONNECTED` and `DIAL_FAILED` of a tag with `NODE_DIAL_TAG`: `dialing` takes 1 less. A `PEER_CONNECTED` of `LIBP2P_OUTBOUND` that gets a `NodePeer`: a Status request (v2 from fulu, v1 before) with the node's Status, as a request of the node.
- `NODE_EV_ENR`, with `p2p`: the record of discv5_enr_decode, with an `ip`, a `tcp` pair of 1 or 2 bytes, an `eth2` pair whose first 4 bytes are compute_fork_digest of the store's epoch, and a `secp256k1` key whose peer ID (the identity multihash of the protobuf secp256k1 public key) no `NodePeer` has, gets a `DIAL` over TCP to that address with that peer ID and a tag with `NODE_DIAL_TAG`, when `p2p_out` has room and `dialing` + the peers are below the open room, or below the capacity when the record's custody holds a short column (a column dial); `dialing` takes 1 more. Another record changes nothing.
- The custody of a record: the columns of get_custody_groups(its node ID, its `cgc`), or of `CUSTODY_REQUIREMENT` groups for a record with no `cgc`. A `cgc` of more than 8 bytes, or above `NUMBER_OF_CUSTODY_GROUPS`, gives no columns.
- With `NODE_FLAG_DISCV5`, at each subscription to a new `fork_digest`: a `NODE_ACT_DISCV5` of `SET_ENTRY` events: `eth2`, lantern_compute_enr_fork_id at the store's epoch; `attnets`, the bits of `attnets` (bit i of byte i / 8 for subnet i); from altair `syncnets`, 1 zero byte; from fulu `cgc`, the node's custody group count in big-endian bytes with no leading zero, and `nfd`, lantern_compute_next_fork_digest.
- With `NODE_FLAG_DISCV5`, after the head: when `dialing` + the peers are below the open room or the node has short columns, and `time_ms` is at least `lookup_ms` + `NODE_LOOKUP_MS` or `lookup_ms` is 0, a `NODE_ACT_DISCV5` of a `LOOKUP` event whose target is the tick's 32 entropy bytes; `lookup_ms` takes `time_ms`.
- At that lookup, with short columns and `dialing` + the peers at the capacity or more: a `DISCONNECT` of the last peer of the peers part with `NODE_PEER_METADATA` whose `custody` holds no column of `columns`, when there is one. Its entry goes at its `PEER_DISCONNECTED`, and a column dial may take it.
- `STREAM_INBOUND`: a `NodeStream` of the protocol's method and version, or a `STREAM_RESET` when the streams part is full. `STREAM_DATA`: the bytes join the stream's list (for a request of the node with a `response`, the list of that `NodeResponse`, whose `used` takes max(`time_ms`, 1)), or a `STREAM_RESET` when they pass its room. `STREAM_EOF`: the request is complete. `STREAM_RESET`: the stream goes.
- A Status the node reads, of a request or a response, is kept in the `NodePeer`, with `status_ms` the `time_ms`; then the peer gets a `DISCONNECT` and loses `NODE_PEER_STATUS` when its `fork_digest` is not compute_fork_digest of the store's epoch, `next_digest` or `old_digest`, or when its finalized epoch is not `GENESIS_EPOCH`, is at most the store's finalized epoch, and its finalized root is not the store's finalized root (the same epoch) or the root of the `Db`'s last block at or before the epoch's first slot (an earlier epoch, when the `Db` holds one).
- A request is read when its bytes are complete: Status is kept in the `NodePeer` and answered with the node's Status of the same version; Ping is answered with `metadata_seq`; MetaData, on the stream's opening, with the node's MetaData of the same version; Goodbye gets a `STREAM_CLOSE`. A request that is not valid gets result 1, InvalidRequest; a method of no answer below gets result 3, ResourceUnavailable.
- BeaconBlocksByRange: a `start_slot` before the lower of `earliest_slot` and `backfill_slot` gets ResourceUnavailable. Otherwise, in slot order, the blocks of the `Db` with a slot in `start_slot` to `start_slot` + `count` below `db_next_slot`, as `NODE_DB_REF`s, then the blocks of the chain of `head_root`, by `parent_root`, with a slot from `db_next_slot` in that range; `count` is at most `MAX_REQUEST_BLOCKS_DENEB` from deneb on, else `MAX_REQUEST_BLOCKS`, and at most the BufferIds a stream's request room holds.
- BeaconBlocksByRoot: the imported blocks of the roots the node knows, or else the `Db`'s blocks of those roots (lantern_db_find_root), in the request's order; the request has at most that many roots.
- The light client methods (altair light-client `p2p-interface.md`, The Req/Resp domain), served from the light client store: GetLightClientBootstrap, a request of 32 bytes (the block root); LightClientUpdatesByRange, a request of 16 bytes (`start_period`, `count`); GetLightClientFinalityUpdate and GetLightClientOptimisticUpdate, with no request bytes. Each: a `NODE_ACT_BYTES_PUT` of the request's bytes to a new id (none with no bytes), and a `NODE_WORK_LC_SERVE` of that id as `data`, the light client store as `state_c`, the stream's handle as `target` and the method as `arg`; the stream takes `NODE_STREAM_SERVING`.
- `NODE_EV_WORK_DONE` of `NODE_WORK_LC_SERVE`: a `NODE_ACT_BYTES_FREE` of its `data`; `LANTERN_VALID`, the bytes at `NodeEvent_chunk` go out in a `STREAM_WRITE` and a `STREAM_CLOSE`, else a `STREAM_RESET`, or nothing with no room in `p2p_out`; then the stream goes.
- The light client gossip (altair light-client `p2p-interface.md`, The gossip domain): the topics light_client_finality_update and light_client_optimistic_update, from altair (the topics of a fork, below).
  - New for its topic: an update of finalized slot F, attested slot A and supermajority S (the fields of `NODE_WORK_LC_HEAD`) is new for light_client_finality_update when F is above `lc_finality_slot`, or equal with S 1 and `lc_finality_super` 0; new for light_client_optimistic_update when A is above `lc_optimistic_slot`. These are the IGNORE checks of the slots of each topic: the fields hold the last update the node published or forwarded.
  - Due: an update may go on gossip from genesis time + its signature slot times `SLOT_DURATION_MS` + get_sync_message_due_ms() ((`SYNC_MESSAGE_DUE_BPS` times `SLOT_DURATION_MS` + `BASIS_POINTS` / 2) / `BASIS_POINTS`, rounded to the nearest ms), the IGNORE check of the time of each topic.
  - `NODE_EV_WORK_DONE` of `NODE_WORK_LC_HEAD` of `LANTERN_VALID` with a latest update (`NodeEvent_root` + 16 is 1): the bit of each topic it is new for joins `lc_pending` (1 finality, 2 optimistic), and `lc_due` becomes its due time.
  - After the head, when `lc_pending` is not 0, `time_ms` is at least `lc_due`, and the actions have room for two works and 4096 bytes: a `NODE_WORK_LC_PUBLISH` for each bit, with the light client store as `state_c` and the topic as `arg`; `lc_pending` becomes 0.
  - `NODE_EV_WORK_DONE` of `NODE_WORK_LC_PUBLISH` of `LANTERN_VALID`, of an update new for its topic: it sets the topic's fields; with `NODE_FLAG_SUBSCRIBED` the publish of its bytes at `NodeEvent_chunk` on the topic; its event (The events).
  - `NODE_EV_WORK_DONE` of `NODE_WORK_LC_GOSSIP`: `LANTERN_VALID` of an update new for its topic, with `time_ms` + `MAXIMUM_GOSSIP_CLOCK_DISPARITY` at least its due time: a `VALIDATION` of `LIBP2P_ACCEPT`; it sets the topic's fields; its event. Else a `VALIDATION` of `LIBP2P_IGNORE`. Then a `NODE_ACT_BYTES_FREE` of its `data`, and the message's entry goes.
- BeaconBlocksByHead, when the fork of the store's slot is fulu or later; before it, ResourceUnavailable. A request of 40 bytes: `beacon_root`, `count`. The ancestry of `beacon_root`, from its block, in descending slot order: the node's imported blocks with bytes, by `parent_root`; from the first block the node keeps with no bytes, or the first root it does not keep, the `Db`'s blocks from that root's slot (lantern_db_find_root) down. At most `count`, the limit of BeaconBlocksByRange and the BufferIds a stream's request room holds; the walk stops at a block before the first slot of the epoch max(0, the store's epoch - compute_min_epochs_for_block_requests), the range a node must serve. A root of no imported block and none in the `Db`: no block.
- BlobSidecarsByRange and BlobSidecarsByRoot, when the fork of the store's slot is deneb or later; before it, ResourceUnavailable. The sidecar limit is `MAX_REQUEST_BLOCKS_DENEB` times `MAX_BLOBS_PER_BLOCK` (deneb) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra and later), and at most the BufferIds a stream's request room holds.
- BlobSidecarsByRange: a `start_slot` before `earliest_slot` gets ResourceUnavailable. Otherwise the `Db`'s sidecars of the slots in `start_slot` to `start_slot` + `count` below `db_next_slot`, then the `NODE_BLOB_VALID` sidecars of the imported blocks of the chain of `head_root` with a slot from `db_next_slot` in that range, whose fork is deneb or electra, in (slot, index) order, up to the limit; the indices of a block are those below the larger of `MAX_BLOBS_PER_BLOCK` and `MAX_BLOBS_PER_BLOCK_ELECTRA`, and below `NODE_BLOB_MAX`.
- BlobSidecarsByRoot: the `NODE_BLOB_VALID` sidecars of the request's (block_root, index) pairs whose block is not `NODE_BLOCK_INVALID`, or else the `Db`'s sidecars of those, whose slot's fork is deneb or electra, in the request's order; the request has at most the limit of pairs, a multiple of 40 bytes.
- DataColumnSidecarsByRange and DataColumnSidecarsByRoot, when the fork of the store's slot is fulu or later; before it, ResourceUnavailable. The sidecar limit is compute_max_request_data_column_sidecars, and at most the BufferIds a stream's request room holds. A request with a column at or above `NUMBER_OF_COLUMNS` is not valid.
- DataColumnSidecarsByRange: a request of 20 bytes and 8 bytes for each column, at most `NUMBER_OF_COLUMNS`, with the offset 20. A `start_slot` before `earliest_slot` gets ResourceUnavailable. Otherwise the `Db`'s sidecars of the slots in `start_slot` to `start_slot` + `count` below `db_next_slot`, then the `NODE_BLOB_VALID` sidecars of the imported blocks of the chain of `head_root` with a slot from `db_next_slot` in that range, whose fork is fulu or later, of the request's columns that `columns` holds, in (slot, index) order, up to the limit.
- DataColumnSidecarsByRoot: a `DataColumnsByRootIdentifiers` of at most `MAX_REQUEST_BLOCKS_DENEB` identifiers, each of 36 bytes and 8 bytes for each column, at most `NUMBER_OF_COLUMNS`, with the offset 36, and of at most the limit of columns in all. For each identifier in order, and each of its columns in order, the `NODE_BLOB_VALID` sidecar of its `block_root` and that index whose block is not `NODE_BLOCK_INVALID`, or else the `Db`'s sidecar of those, whose slot's fork is fulu or later.
- ExecutionPayloadEnvelopesByRange and ExecutionPayloadEnvelopesByRoot, when the fork of the store's slot is gloas or later; before it, ResourceUnavailable. The envelope limit is `MAX_REQUEST_PAYLOADS`, and at most the BufferIds a stream's request room holds.
- ExecutionPayloadEnvelopesByRange: a request of 16 bytes: `start_slot`, `count`. A `start_slot` before `envelope_slot` gets ResourceUnavailable. Otherwise, in slot order, the envelopes of the `Db` with a slot in `start_slot` to `start_slot` + `count` below `db_next_slot`, as `NODE_DB_REF`s (lantern_node_db_envelope); then those of the imported blocks of the chain of `head_root`, from the head down to the first block below `db_next_slot`, with a slot in that range: an envelope in `NODE_ENVELOPE_IMPORTED` whose payload is of the chain (the next block of the chain has its `block_hash` as `parent_block_hash`; the head's when `head_status` is `PAYLOAD_STATUS_FULL`); up to the limit.
- ExecutionPayloadEnvelopesByRoot: a multiple of 32 bytes, at most the limit of roots. For each root in order, the envelope of its block in `NODE_ENVELOPE_IMPORTED`, or else the `Db`'s envelope of the slot of its block (lantern_db_find_root).
- `envelope_slot`: the anchor's slot, + 1 when its fork is gloas or later and its slot is not 0 (the node does not hold the anchor's envelope); each `DB_ENVELOPE` record of a `Db` scan below it makes it that record's slot. A backfill fills no envelopes.
- The anchor, with no bytes, is not sent. No block, sidecar or envelope: a `STREAM_CLOSE` with no chunk. Else the stream keeps the BufferIds and takes `NODE_STREAM_SERVE`.
- After the head, each `NodeMessage` in `NODE_MESSAGE_VOTE` whose slot is below the store's slot gets a `NODE_WORK_GOSSIP_VOTE` with its bytes and its handle as `target`, and takes `NODE_MESSAGE_VOTING`, while the actions have room for the work and 4096 bytes; an entry left waiting makes `wakeup` the tick's time.
- `NODE_EV_WORK_DONE` of `NODE_WORK_GOSSIP_VOTE`: `LANTERN_NEED_TARGET_STATE`, the target checkpoint state, then the same work again; `LANTERN_INVALID_FUTURE_SLOT`, the entry takes `NODE_MESSAGE_VOTE` again; else the entry and its bytes go. With no entry of its handle (a later status took it, with its bytes), nothing.
- After the head, each stream in `NODE_STREAM_SERVE` gets a `NODE_WORK_SERVE` of its next block or sidecar, with the protocol version + 256 times the method as `arg`, and takes `NODE_STREAM_SERVING`, while the actions have room for the work and 4096 bytes; a stream left waiting makes `wakeup` the tick's time.
- `NODE_EV_WORK_DONE` of `NODE_WORK_SERVE`: the chunk goes out in a `STREAM_WRITE`, then the stream's next block, or a `STREAM_CLOSE` after the last; a result other than `LANTERN_VALID`, or no room in `p2p_out`, gives a `STREAM_RESET`.
- An answer is one chunk of lantern_reqresp_write_chunk in a `STREAM_WRITE`, then a `STREAM_CLOSE`; then the stream goes.
- The node's Status: compute_fork_digest of the store's epoch, the store's finalized checkpoint (with a zero root when its epoch is `GENESIS_EPOCH`: p2p-interface.md, "defaults to `Root(b'\x00' * 32)` for the genesis finalized checkpoint"), `head_root` and its slot, and `earliest_slot`, or `custody_slot` while it is above `earliest_slot` and the first slot of the column window (the node serves its new custody columns from it on). Its MetaData: `metadata_seq`, the subnets of `attnets`, the sync subnets of `syncnets`, and `custody_count`.
- After the head, with `p2p`, one change a step, when `p2p_out` has 8192 bytes free (altair `p2p-interface.md`, Transitioning the gossip: a node SHOULD subscribe to the post-fork topics in advance of the fork, and SHOULD unsubscribe from the pre-fork topics two epochs after it):
  - When compute_fork_digest of the store's epoch is not `fork_digest`: it becomes `fork_digest`, `attnets` the subnets of the store's epoch (below) and `subnets` the subnets the node keeps (below), then the record entries below; a `SUBSCRIBE` of each topic of the fork of that epoch at that digest, unless it is `next_digest`, whose topics are there; `next_digest` becomes 0. A `fork_digest` before it becomes `old_digest`, with the fork of the epoch before as `old_fork` and the store's epoch + `NODE_SUBSCRIBE_AHEAD` (2) as `old_epoch`.
  - Else, when compute_fork_digest of the store's epoch + `NODE_SUBSCRIBE_AHEAD` is neither `fork_digest` nor `next_digest`: it becomes `next_digest`, with a `SUBSCRIBE` of each topic of the fork of that epoch at that digest.
  - Else, when the subnets of the store's epoch are not `attnets`: `attnets` takes them, with the record entries below.
  - Else, when the subnets the node keeps are not `subnets`: an `UNSUBSCRIBE` of beacon_attestation of each subnet of `subnets` not among them and a `SUBSCRIBE` of each new one, at `fork_digest` and at `next_digest` when it is not 0; `subnets` takes them. The subnets the node keeps: those of `attnets`, and each i whose `subnet_until[i]` is above the store's slot (an aggregator's subscription, beacon-api.md, prepareBeaconCommitteeSubnet).
  - Else, from fulu, when `custody_need` is above `custody_count` (validator custody, below): `custody_count` takes it and `custody_slot` the store's slot; `columns` becomes those of max(`SAMPLES_PER_SLOT`, `custody_count`) groups (lantern_node_init's rule), with a `SUBSCRIBE` of data_column_sidecar of each subnet of a new column that no former column had, at `fork_digest` and at `next_digest` when it is not 0; `metadata_seq` grows by 1, with the record entries below.
  - Else, from altair, when the sync subnets the node keeps are not `syncnets`: the same events of sync_committee; `syncnets` takes them, `metadata_seq` grows by 1, with the record entries below. The sync subnets the node keeps: each i whose `sync_until[i]` is above the store's epoch (beacon-api.md, prepareSyncCommitteeSubnets; altair p2p-interface.md, MetaData: `syncnets` the sync subnets the node is subscribed to).
  - The subnets of an epoch: those of lantern_compute_subscribed_subnet(the node ID, the epoch, index) for each index below `SUBNETS_PER_NODE` (phase0 `p2p-interface.md`, Attestation subnet subscription: a beacon node should stay subscribed to `SUBNETS_PER_NODE` subnets, chosen from its node ID, for `EPOCHS_PER_SUBNET_SUBSCRIPTION` epochs, and set their bits in its record's `attnets`). Each change of `attnets` adds 1 to `metadata_seq` (MetaData: `seq_number` grows when `attnets` changes).
  - Else, from `old_epoch` on, an `UNSUBSCRIBE` of each topic of `old_fork` at `old_digest`, which becomes 0.
  - The topics of a fork: beacon_block, beacon_aggregate_and_proof, beacon_attestation of each subnet of `subnets`, voluntary_exit, proposer_slashing and attester_slashing; from altair sync_committee_contribution_and_proof, sync_committee of each subnet of `syncnets`, light_client_finality_update and light_client_optimistic_update; from capella bls_to_execution_change; in deneb and electra blob_sidecar of each subnet; from fulu data_column_sidecar of compute_subnet_for_data_column_sidecar of each column of `columns`, once for each subnet; from gloas execution_payload_bid, execution_payload, payload_attestation_message and proposer_preferences, each with no subnet.
- `MESSAGE`: a `MESSAGE_ID` of compute_message_id of the fork of the store's slot, then a `NodeMessage` when the messages part has room. Its data uncompressed with Snappy goes in a `NODE_ACT_BYTES_PUT`, and for a block, a blob sidecar or a column sidecar the slot and parent root of its block header go in the entry; for a beacon_aggregate_and_proof the slot of its aggregate's data, by the offsets of its bytes (the message's at byte 0, the aggregate's at byte 8 of the message, the slot at byte 4 of the aggregate), or 2^64 - 1 when the bytes do not hold one. Data that is no Snappy block of at most `MAX_PAYLOAD_SIZE` bytes makes the entry `NODE_MESSAGE_CORRUPT`; data that does not fit in `scratch` or the actions makes it `NODE_MESSAGE_NO_ROOM`. A topic whose ForkDigest is not `fork_digest` makes it `NODE_MESSAGE_OTHER_DIGEST`, its data unread, for an IGNORE (altair `p2p-interface.md`, Transitioning the gossip: after a fork, peers on the pre-fork topics MUST NOT be scored down; before it, messages on the post-fork topics can be IGNORED); a topic of no name counts as of `fork_digest`, and so does proposer_preferences at `next_digest` while the fork of the store's slot is before gloas and `next_digest` is not 0 (gloas p2p-interface.md, proposer_preferences: nodes SHOULD subscribe to the topic at least one epoch before the fork, and proposers SHOULD broadcast their preferences in the epoch before it).
  - The slot and root of a gloas topic in the entry, by the offsets of its bytes, none when the bytes are too short:
    - data_column_sidecar, when the epoch of the store's slot is at least `GLOAS_FORK_EPOCH`: its `slot` (byte 16) and its `beacon_block_root` (byte 24), from 56 bytes.
    - execution_payload: the slot 0 and its envelope's `beacon_block_root` (the message's offset 100 at byte 0, the root at byte 16 of the message), from 148 bytes.
    - execution_payload_bid: its bid's `slot` and `parent_block_root` (the message's offset 100 at byte 0, the slot at byte 164 and the root at byte 32 of the message), from 324 bytes.
    - proposer_preferences: compute_shuffling_lookahead_start_slot of the epoch of its `proposal_slot` (byte 32), the first slot of that epoch less `MIN_SEED_LOOKAHEAD` epochs or 0, and its `dependent_root` (byte 0), from 172 bytes.
    - payload_attestation_message: its `data.slot` (byte 40) and `data.beacon_block_root` (byte 8), from 146 bytes.
- The builder calls (builder-specs v0.6.1, the Builder API), with `NODE_FLAG_BUILDER`: each call takes a free entry of `builder_calls` (`NODE_BUILDER_CALLS`, 4), its kind, the `NodeApi` entry it answers (2^64 - 1 for none) and `time_ms`, and goes out in a `NODE_ACT_BUILDER` of the entry's index; with no free entry, no call. Its request: HTTP/1.1 to `builder_host`, with `Host`, `Accept: application/json`, `Connection: close`, and with a body `Content-Type: application/json` and `Content-Length`.
  - `NODE_BUILDER_REGISTER` (1): registerValidator, `POST /eth/v1/builder/validators`, the body a JSON array of `SignedValidatorRegistrationV1`.
  - `NODE_BUILDER_HEADER` (2): getHeader of a produceBlockV3 entry (block production, below), `GET /eth/v1/builder/header/<slot>/<parent_hash>/<pubkey>`, the slot in decimal, the hash and the key `0x` and lower case hex; no body.
  - `NODE_BUILDER_SUBMIT` (3): submitBlindedBlockV2 of a publishBlindedBlockV2 entry (blinded block publishing, below), `POST /eth/v2/builder/blinded_blocks`, with `Eth-Consensus-Version: <fork>` after `Connection`, the body the block's JSON.
  - `NODE_EV_BUILDER` of a call: the entry goes free. Of `NODE_BUILDER_REGISTER`: nothing more (the API answer went before). Of `NODE_BUILDER_HEADER` and `NODE_BUILDER_SUBMIT`: to its entry (below), when it still waits for the call.
- `MESSAGE_STATUS` of `LIBP2P_MSG_NEW` for an entry of light_client_finality_update or light_client_optimistic_update with bytes: a `NODE_WORK_LC_GOSSIP` of its bytes as `data`, with the light client store as `state_c`, its handle as `target` and the topic as `arg`; the entry takes `NODE_MESSAGE_VALIDATING`.
- `MESSAGE_STATUS` of `LIBP2P_MSG_NEW` for an entry of another topic with bytes: a `NODE_WORK_GOSSIP` with the head's post-state, the post-state of the justified root, and for a block, a blob sidecar, a column sidecar, an execution_payload_bid or a proposer_preferences whose parent (the entry's `parent_root`) is imported at a slot before the entry's slot of the same fork a proposer state (networking.md: the caller makes it once for each parent and slot); the entry takes `NODE_MESSAGE_VALIDATING`. A proposer_preferences of the entry's slot 0 takes a proposer state of a parent at slot 0 too (its dependent slot is 0).
  - The gossip states of gloas, in place of those above: an execution_payload, and a data_column_sidecar when the epoch of the store's slot is at least `GLOAS_FORK_EPOCH`, has as `state_c` the post-state of the entry's root (lantern_node_post_state), or 0. An execution_payload_bid has as `state_a` the post-state of the entry's root, or 0, and as `state_c` the `envelope_id` of that root's `NodeBlock` in `NODE_ENVELOPE_IMPORTED`, or 0 (the spec's `store.payloads`). The spec reads these states only of a block the store holds.
  - The proposer state: the state of the `gossip_states` entry of that parent root and slot, whose `uses` grows by 1.
  - Else, in the first `gossip_states` entry with `uses` 0: a `NODE_ACT_STATE_FREE` of any state it holds, then a `NODE_ACT_STATE_COPY` of the parent's post-state, which a parent above F's slot with none gets again first; the entry takes the copy, the root, the slot and `uses` 1.
  - Else (every entry in use), a `NODE_ACT_STATE_COPY` of the parent's post-state for this message alone. With no bytes, or no room in the actions for the work, a state copy and a state free, a `VALIDATION` of `LIBP2P_IGNORE`, or `LIBP2P_REJECT` for `NODE_MESSAGE_CORRUPT`. Any other status: the bytes and the entry go.
- Local messages (publishExecutionPayloadBid and submitProposerPreferences, beacon-api.md): at the `NODE_EV_WORK_DONE` of a `NODE_WORK_API_SUBMIT` of `LANTERN_VALID` of one of them, each record becomes a message of the node itself on the gossip path (lantern_node_api_local_start).
  - The entry: the first free `NodeApi` entry, else the next, of the connection `target`, the operation, `API_STREAM_BUSY` with `API_STREAM_CLOSE` and `API_STREAM_HTTP10` of the answer flags, the fork of `arg` / 2^16, and the count of records as `left` and as `records`.
  - No record: 200, with no entry. More records than `NODE_LOCAL_PLACES` (4800), or than the free entries of the messages part: 500, with no entry.
  - Each record, in order: a `NodeMessage` of the operation's topic whose `handle` is 2^63 + 2^32 times the entry's index + the record's place, with the slot, root and bytes of lantern_node_message_bytes, then the `MESSAGE_STATUS` path of `LIBP2P_MSG_NEW` (lantern_node_message_run).
  - Its `NODE_WORK_GOSSIP`: of `LANTERN_VALID`, its bytes in a ByteList at `NodeEvent_chunk` of the event (lantern_node_run). At its `NODE_EV_WORK_DONE` of `LANTERN_VALID` with `NODE_FLAG_SUBSCRIBED`, the publish of those bytes on its topic, then the rest of a `NODE_WORK_GOSSIP`'s end.
  - A `VALIDATION` of a handle with bit 63 goes to its entry, in place of libp2p (lantern_node_api_local): `LIBP2P_REJECT` sets the place's bit in `failures`; after the last record, the answer and the entry's end. The answer: 200 with no bit set; else 400, an `ErrorMessage` for a bid, the IndexedErrorMessage of the places for preferences. A connection gone (`API_STREAM_GONE`) gets no answer.
- After the subscriptions and the serving, with `p2p`: the response bytes of each stream in `NODE_STREAM_RESPONSE` are read. Then, when the fork of the store's slot is fulu or later, each peer whose Status the node read and that has neither `NODE_PEER_METADATA` nor `NODE_PEER_METADATA_ASKED` gets a GetMetaData v3 request, as a request of the node with no request bytes, while the streams part has room for it and two more entries, and takes `NODE_PEER_METADATA_ASKED`. Then, with no `NODE_FLAG_SYNCING`, no block in `NODE_BLOCK_HASHING`, and a block in `NODE_BLOCK_WAITING` at a slot below `sync_slot` whose parent root no block of the node has (a gap a peer left), set `sync_slot` to the known head's slot plus one if that successor exists. Then, with no `NODE_FLAG_SYNCING`, a BeaconBlocksByRange (v2 from altair, v1 before) to the first peer from `sync_peer`, in the order of the peers part and around, with a Status of the node's `fork_digest` whose `head_slot` is at least the start slot and whose `earliest_slot` is at most it, and when the fork of the store's slot is fulu or later with `NODE_PEER_METADATA`: the start slot is the head's slot + 1, or `sync_slot` when that is higher; the count is at most `NODE_SYNC_BATCH` and reaches the peer's `head_slot`; the step is 1. The node takes `NODE_FLAG_SYNCING`; `sync_start` takes the start slot, `sync_got` 0, `sync_peer` the peer's index + 1, and `sync_slot` the start slot + the count. A response that waits for room makes `wakeup` the tick's time.
- The request timeout, with `p2p`, after the response bytes are read and before the GetMetaData requests: each request of the node in `NODE_STREAM_OPENING` or `NODE_STREAM_RESPONSE` whose `NodeResponse` has a `used` at least `NODE_REQUEST_MS` (10000) before `time_ms`, or with no `NodeResponse` (Status and GetMetaData) whose `opened_ms` is, goes, as at its `STREAM_RESET`, with a `STREAM_RESET` of its handle when it is in `NODE_STREAM_RESPONSE`. The rules for a stream that goes then ask the next peer, and ask again the slots of a sync or backfill request.
- The reason: phase0 `p2p-interface.md`, "If a timeout occurs or the response is no longer relevant, the requester SHOULD reset the stream". The pinned spec leaves the time to the client; Lighthouse v8.3.3 resets an outbound request after 10 s with no response chunk (`RESP_TIMEOUT`).
- The case it fixes (lantern on mainnet, 2026-11-24): two peers took a BeaconBlocksByRange each and never opened the stream; the sync and the backfill waited until their connections were closed by hand.
- A Status or GetMetaData request with no answer kept its entry of the streams part until its peer went; the Status refresh asks each peer twice an epoch, so such entries would fill the part and hold back every other request (lantern's node-p2p cases, 2026-11-24).
- With no `NODE_FLAG_SYNCING` and no peer for that request, when the store's slot is above the start slot and `time_ms` is at least `status_ms` + `NODE_STATUS_MS` (12000), or `status_ms` is 0: a Status request (v2 from fulu, v1 before) with the node's Status to the first peer from `status_peer`, in the order of the peers part and around, with a Status of the node's `fork_digest`, as a request of the node, when the streams part has room for it; `status_ms` takes `time_ms`, and `status_peer` the peer's index + 1. The answer is the peer's Status now, so the sync goes on as the chain grows: a peer sends its Status at connection, and then only when it chooses.
- The Status refresh, with `p2p`, after that and before the sidecar retry: the first peer of the peers part with `NODE_PEER_STATUS` whose `status_ms` + `NODE_STATUS_REFRESH` (half an epoch: `SLOTS_PER_EPOCH` / 2 times `SLOT_DURATION_MS`) is at most `time_ms` gets a Status request (v2 from fulu, v1 before) with the node's Status, as a request of the node, when the streams part has room for it; its `status_ms` takes `time_ms`. At most one in a step.
- The reason: a peer's Status holds its head and its earliest available slot, the facts of serving a slot. Prysm v7.3.2 asks each peer again when its Status is half an epoch old (`maintainPeerStatuses`); Lighthouse v8.3.3, Teku 26.10.3 and Lodestar v1.51.0 every 300 s; Nimbus v26.10.2 every 5 slots while synced, sooner for a peer behind the network. Half an epoch keeps a `head_slot` within the epoch's margin of serving on every preset.
- Backfill (phase0 `p2p-interface.md`, BeaconBlocksByRange: a node that starts from a weak subjectivity checkpoint MUST backfill its blocks to epoch `current_epoch` - compute_min_epochs_for_block_requests, checking the proposer signatures and that the blocks form a chain to the checkpoint's block). The backfill target: the first slot of the epoch max(0, the store's epoch - compute_min_epochs_for_block_requests).
- With `NODE_FLAG_DB` and `p2p`, after the sync's requests: when `backfill_handle` is 0, `backfill_start` is 2^64 - 1, `backfill_root` is not zero, `backfill_next` is above the backfill target, `time_ms` is at least `backfill_ms`, and the streams part has room for three entries: a BeaconBlocksByRange (v2 from altair, v1 before) as a request of the node, of the slots from max(the backfill target, `backfill_next` - `NODE_SYNC_BATCH`) below `backfill_next`, step 1, to the first peer with a Status of the node's `fork_digest` whose `earliest_slot` is at most the start slot, and from fulu with `NODE_PEER_METADATA`, in the order of the peers part and around from `backfill_peer`; with none, the first such peer of any `earliest_slot` (fulu `p2p-interface.md`, Status v2: a node that serves every block of the sidecar retention period but not every sidecar advertises the first slot of its sidecars); after the sidecar requests of the same range as the sync's below (deneb `p2p-interface.md`, BlobSidecarsByRange, and fulu, DataColumnSidecarsByRange: a node that starts from a weak subjectivity checkpoint MUST backfill its sidecars over their serve range; fulu `das-core.md`: those of all its custody groups); with no room for them, no request. `backfill_handle` takes the request's tag, `backfill_start` the start slot, `backfill_got` 0, and `backfill_peer` the peer's index. Each block chunk of its stream adds 1 to `backfill_got`.
- Before that request, when the streams part has room for two entries and two `NodeResponse` entries are free: a BlobSidecarsByRange v1 to the same peer of the slots of the range in the blob window whose fork is deneb or electra, when there are any. The blob window: the slots of the epochs from max(the store's epoch - `MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS`, `DENEB_FORK_EPOCH`) on. With no room for it, no request.
- Before that request, from fulu: a DataColumnSidecarsByRange v1 of the slots of the range in the column window whose fork is fulu or later, when there are any, to each peer with `NODE_PEER_METADATA` that serves the first slot of those, in the order of the peers part and around from `sidecar_peer`, of the columns of `columns` in its `custody` that no earlier peer of the range was asked for, in ascending order. A peer gets none when that list is empty. With no room in the streams part for these and the BeaconBlocksByRange, fewer free `NodeResponse` entries, or a request the node cannot open, no further request goes in the step. The column window: the slots of the epochs from max(the store's epoch - `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS`, `FULU_FORK_EPOCH`) on.
- The sidecar retry, with `p2p`, after the sync's requests and before the backfill's: when no BlobSidecarsByRange or DataColumnSidecarsByRange request of the node is open, no `NodeBlob` is in `NODE_BLOB_VERIFYING`, a block below the store's slot is in `NODE_BLOCK_BLOBS` or has its envelope in `NODE_ENVELOPE_BLOBS`, and `time_ms` is at least `sidecar_ms` + `NODE_SIDECAR_RETRY_MS` (4000): the sidecar requests above, of the slots from the lowest slot of those blocks to the highest, at most `NODE_SYNC_BATCH`, with the blob request to the first peer from `sidecar_peer` that the sync could ask for that start slot. `sidecar_ms` takes `time_ms`, and `sidecar_peer` 1 more. With no such peer, no request.
- The envelope fetch, with `p2p`, after the sidecar retry and before the backfill's: when the fork of the store's slot is gloas or later, no ExecutionPayloadEnvelopesByRoot request of the node is open, and `envelope_ms` is 0 or `time_ms` is at least `envelope_ms` + `NODE_SIDECAR_RETRY_MS`: an ExecutionPayloadEnvelopesByRoot v1 of the roots of the parents whose payloads the blocks of gloas slots in `NODE_BLOCK_WAITING` wait for (the parent's store node has `payload_verified` 0 and the block's `parent_block_hash` as `block_hash`), whose entry is not `NODE_BLOCK_INVALID` with its envelope `NODE_ENVELOPE_NONE` or `NODE_ENVELOPE_INVALID`, each root once, at most the limit, to the first peer from `envelope_peer` with a Status of the node's fork_digest and a `head_slot` at least their highest slot. On its opening `envelope_ms` takes `time_ms` and `envelope_peer` the peer's index + 1. With no such root or peer, no request. When its stream goes before its bytes are read to the end after `STREAM_EOF` (a reset, a failure to open, a chunk whose result is not 0, a chunk that is not valid, its peer's disconnection), `envelope_ms` takes 0: the next fetch goes at once, from the next peer, as the sync's next request does.
- The reason: gloas `fork-choice.md`, on_block asserts is_payload_verified of the parent for a block that builds on its parent's payload, so such a block waits for that envelope; a node that missed it on gossip asks for it by root. An envelope that failed (`NODE_ENVELOPE_INVALID`) is asked for again, so a bad envelope from one peer does not hold the block for ever.
- The column requests of the retry ask only for the columns of `columns` that a block of those, in the range, lacks: it has no `NODE_BLOB_VALID` entry of its root and that index. Asking again for the columns a block holds gives copies that each cost a check and give nothing.
- A request of the node: a `NodeStream` in `NODE_STREAM_OPENING` whose list holds the request chunk, its `handle` a tag with bit 63 set, and an `OPEN_STREAM` of the protocol ID. Each request but Status and GetMetaData takes a free `NodeResponse`: its `used` max(`time_ms`, 1), its list empty, and the stream's `response` its index + 1; with none free, the node cannot open it. A stream that goes frees its `NodeResponse`. `STREAM_OPENED` of the tag: the stream takes its handle and `NODE_STREAM_RESPONSE` (and `backfill_handle`, when it is the tag, takes the handle), its request goes in a `STREAM_WRITE` with a `STREAM_CLOSE`, and its list (its `NodeResponse`'s, when it has one) then holds the response. `STREAM_OPENED` of a tag of no stream of the node: a `STREAM_RESET` of the stream. `STREAM_FAILED` of the tag: the stream goes.
- A response chunk is read when its bytes are complete, with a ForkDigest context for BeaconBlocksByRange v2 and ExecutionPayloadEnvelopesByRoot. A Status is kept in the `NodePeer`, as a Status request is. A block of at least 184 and at most `MAX_PAYLOAD_SIZE` bytes, when the actions and the blocks part have room: a `NodeBlock` in `NODE_BLOCK_HASHING` with root 0, the slot and parent root of its bytes and `data_available` 1, a `NODE_ACT_BYTES_PUT` of its bytes, and a `NODE_WORK_SYNC_BLOCK` of its index. A blob sidecar, with a ForkDigest context, of the SSZ size of `BlobSidecar`, when the actions and the blobs part have room: a `NodeBlob` in `NODE_BLOB_VERIFYING` with block root 0, the index and slot of its bytes, a `NODE_ACT_BYTES_PUT` of its bytes, and a `NODE_WORK_BLOB` of its index. A column sidecar, with a ForkDigest context, whose size is within the SSZ size bounds of `DataColumnSidecar` of fulu or gloas, when the actions and the blobs part have room: a `NodeBlob` in `NODE_BLOB_VERIFYING` with block root 0, the index and slot of its bytes, a `NODE_ACT_BYTES_PUT` of its bytes, and a `NODE_WORK_BLOB` of its index with `arg` 1. A gloas column sidecar (its first offset `NODE_COLUMN_GLOAS_FIXED`, 56) goes so only when its `beacon_block_root` is a `NODE_BLOCK_IMPORTED` block with a post-state, which is the work's `state_a`; else it is dropped. An envelope of ExecutionPayloadEnvelopesByRoot of at least `NODE_ENVELOPE_FIXED` and at most `MAX_PAYLOAD_SIZE` bytes, when the actions have room: with a message offset of 100, it joins the entry of its `beacon_block_root` when that block's slot is of gloas, the block is not `NODE_BLOCK_INVALID` and its envelope is `NODE_ENVELOPE_NONE` or `NODE_ENVELOPE_INVALID`: a `NODE_ACT_BYTES_PUT` of the bytes as `envelope_id`, their count as `envelope_length`, `NODE_ENVELOPE_WAITING`, and `envelope_ms` 0; `data_available` 1 and the envelope moves on as one of gossip does (lantern_node_envelope_go) when the bid has no commitment or the node holds every column it samples of the root; else `data_available` 0 and `NODE_ENVELOPE_BLOBS`. Else it is dropped. A MetaData v3 of 25 bytes: the peer takes `NODE_PEER_METADATA`, and as `custody` the columns of the groups of get_custody_groups(its node ID, `custody_group_count`), when `custody_group_count` is at most `NUMBER_OF_CUSTODY_GROUPS` and its peer ID holds a secp256k1 key; else its `custody` is 0. The stream goes after a Status or MetaData chunk, after its last chunk and `STREAM_EOF`, after a chunk whose result is not 0, and with a `STREAM_RESET` after a chunk that is not valid. A stream of the node's BeaconBlocksByRange that goes ends `NODE_FLAG_SYNCING`, unless it is the stream of `backfill_handle`, which then takes 0. Each block of the sync's stream makes `sync_got` its slot + 1 when that is higher. When the sync's stream goes with `sync_got` not 0, `sync_slot` takes max(`sync_start`, min(`sync_got`, `sync_slot`)): the next request starts after its last block, as a peer may answer with the first blocks of a range only (phase0 `p2p-interface.md`, BeaconBlocksByRange: the response MUST hold at least the first block of the range, if the peer has it). With `sync_got` 0, when the stream goes before its bytes are read to the end after `STREAM_EOF` (a reset, a failure to open, a chunk whose result is not 0, a chunk that is not valid, its peer's disconnection), `sync_slot` takes `sync_start`. A block of that stream goes the same way, but in `NODE_BLOCK_BF_CHECKING` with a `NODE_WORK_BACKFILL` of its index whose `state_a` is the post-state of F, the block of the store's finalized root.
- A peer ID holds a secp256k1 key when it is 39 bytes: 0x00 0x25 0x08 0x02 0x12 0x21 and the 33-byte compressed key. The peer's node ID is then the node ID of that key, with crypto_secp256k1_decompress of asm-crypto; a key that does not decompress gives the peer no `custody`.
- `NODE_EV_WORK_DONE` of `NODE_WORK_SYNC_BLOCK` for a block in `NODE_BLOCK_HASHING`: `LANTERN_VALID` and a root the node does not know, the block takes the root and the blob count at `NodeEvent_index`, then waits for its blobs; else `NODE_BLOCK_INVALID` and a `NODE_ACT_BYTES_FREE` of its bytes.
- `NODE_EV_WORK_DONE` of `NODE_WORK_BACKFILL` for a block in `NODE_BLOCK_BF_CHECKING`: `LANTERN_VALID`, the block takes the root at `NodeEvent_root`, the blob count at `NodeEvent_index`, and `NODE_BLOCK_BACKFILL`; else `NODE_BLOCK_INVALID` and a `NODE_ACT_BYTES_FREE` of its bytes.
- With `NODE_FLAG_DB`, after the head: while a block in `NODE_BLOCK_BACKFILL` has the root `backfill_root` and a slot below `backfill_slot`, and has the blobs or columns it needs (as a block from the network does), its record goes to the `Db` as the archive's do (lantern_db_add of its `DbRecord` at the end of the segment of its slot, and a `NODE_ACT_DB_APPEND`), then each of its `NODE_BLOB_VALID` sidecars by index as the archive's, their bytes freed and their entries free; `backfill_slot` and `earliest_slot` take its slot, and `backfill_root` its `parent_root`; its bytes are freed and its entry is free. A block that waits for its sidecars ends this until the next step, as does a record lantern_db_add refuses. Then, when `backfill_handle` is 0, no block is in `NODE_BLOCK_BF_CHECKING`, no `NodeBlob` below `backfill_slot` is in `NODE_BLOB_VERIFYING`, and no BlobSidecarsByRange or DataColumnSidecarsByRange request of the node is open, each block left in `NODE_BLOCK_BACKFILL` goes the same way without a record: it is no block of the chain. And the last request is weighed, when `backfill_start` is not 2^64 - 1: with `backfill_slot` below `backfill_next` (blocks joined), `backfill_next` takes `backfill_slot`; else with `backfill_got` 0 and `backfill_start` above the backfill target (no block in the range: skipped slots, or a peer without them), `backfill_next` takes `backfill_start`; else `backfill_next` takes `backfill_slot`, `backfill_ms` `time_ms` + `NODE_STATUS_MS`, and `backfill_peer` 1 more. `backfill_start` takes 2^64 - 1.
- A block from the network (gossip or a response) needs blobs when its slot's fork is deneb or electra, its blob count is above 0 and at most the fork's `MAX_BLOBS_PER_BLOCK` (deneb) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra) and `NODE_BLOB_MAX`, and its slot is in the blob window. It has them when the node holds a `NODE_BLOB_VALID` entry of its root for each index below the count.
- A block from the network needs columns when its slot's fork is fulu or later, its blob count is above 0, and its slot is in the column window. It has them when the node holds a `NODE_BLOB_VALID` entry of its root for each column of `columns`.
- A block that waits for its blobs: in `NODE_BLOCK_BLOBS` while it needs blobs or columns it does not have; else `data_available` 1 and `NODE_BLOCK_WAITING`, then it imports as a `NODE_EV_BLOCK` does.
- `NODE_EV_WORK_DONE` of `NODE_WORK_BLOB` for an entry in `NODE_BLOB_VERIFYING`: `LANTERN_VALID`, no `NODE_BLOB_VALID` entry of the same root and index, and for a slot whose fork is fulu or later an index that is a column of `columns`, the entry takes the root at `NodeEvent_root` and `NODE_BLOB_VALID`; else a `NODE_ACT_BYTES_FREE` of its bytes, and the entry is free.
- An entry that becomes `NODE_BLOB_VALID`: the block of its root in `NODE_BLOCK_BLOBS`, if there is one, waits for its blobs again.
- With `NODE_FLAG_ENGINE`, after the head: with no call in flight (`engine_method` 0) and the store's slot at least `engine_wait`, the first block in `NODE_BLOCK_PAYLOAD` whose `retry` is at most the store's slot gets a `NODE_WORK_NEW_PAYLOAD` with the id `engine_id`, takes `NODE_BLOCK_EXECUTING`, and is the call in flight; with none, and the store's slot at least `fcu_wait`: when the preparation of a payload is due (below) and the head's post-state is held, the preparation; with none, and `NODE_FLAG_FCU`, a `NODE_WORK_FORKCHOICE` when the fork of the store's slot is bellatrix or later. Each call takes the next id.
- A `head_root` that changes, or in gloas a `head_status` that changes (the payload status of the head's node of get_head), with `NODE_FLAG_ENGINE` sets `NODE_FLAG_FCU` and makes `fcu_wait` 0; a `NODE_WORK_FORKCHOICE` clears `NODE_FLAG_FCU`.
- Payload preparation (bellatrix `validator.md`, ExecutionPayload: a proposer calls prepare_execution_payload as soon as its inputs are known, and again when one changes). With the store's slot S, the preparation of slot S + 1 is due when all of these hold:
  - The fork of S + 1 is bellatrix or later.
  - A `proposers` entry has `until_epoch` above the store's epoch.
  - The slot of the block of `head_root` is S, or `time_ms` is at least the start of slot S plus get_attestation_due_ms (phase0 `validator.md`): genesis_time * 1000 + S * `SLOT_DURATION_MS` + (`SLOT_DURATION_MS` * `ATTESTATION_DUE_BPS` + 5000) / 10000, rounded to the nearest ms; for a slot S of gloas or later, `ATTESTATION_DUE_BPS_GLOAS` in place of `ATTESTATION_DUE_BPS` (gloas `fork-choice.md`, get_attestation_due_ms).
  - `payload_slot` is not S + 1, or `payload_root` is not `head_root`, or with the fork of S + 1 gloas or later and `payload_status` `NODE_PAYLOAD_READY` lantern_node_build_on_full of the store's node of `head_root` with `head_status` and S + 1 is not `payload_full` (gloas `validator.md`: prepare again once the parent's payload attestations are in).
- The preparation: `payload_slot` takes S + 1, `payload_root` `head_root`, and `payload_status` `NODE_PAYLOAD_PREPARING`; a `NODE_ACT_STATE_COPY` of the head's post-state, the copy across the fork boundaries to S + 1 (the crossing), a `NODE_WORK_SLOTS` of the copy to S + 1 when it is below it, a `NODE_WORK_PREPARE_PAYLOAD` of the copy as `state_a` with the id `engine_id` as `arg` and, as `target`, 2 with an entry of eventstream of payload_attributes (+ 1 for a preparation of produceBlockV3, below; + 4 in gloas when `head_status` is `PAYLOAD_STATUS_FULL`, with the head's envelope bytes as `data`), and a `NODE_ACT_STATE_FREE` of the copy. It is the call in flight, `engine_method` `ENGINE_METHOD_FORKCHOICE_UPDATED` with `engine_target` 1 (0 for a `NODE_WORK_FORKCHOICE`), and takes the next id.
- `NODE_EV_WORK_DONE` of `NODE_WORK_PREPARE_PAYLOAD`: `LANTERN_VALID`, with the text of a payload_attributes event after its request, the text goes to the entries of the topic (the events, below); its request goes out in a `NODE_ACT_ENGINE`, `NODE_FLAG_FCU` clears, `payload_proposer` takes `NodeEvent_index`, `payload_full` `NodeEvent_checkpoint` and `payload_status` `NODE_PAYLOAD_SENT`. Another result ends the call with `payload_status` `NODE_PAYLOAD_NONE`; `payload_slot` and `payload_root` stay, so the same head is not prepared again.
- Block production (beacon-api.md, produceBlockV3): a `NodeApi` entry of `API_OP_PRODUCE_BLOCK_V3`, its `member` the phase, `slot` the block's slot, `state` its state, `data` its body draft, `filter_index` the engine's result; `cursor` keeps `randao_reveal` (96 bytes), `graffiti` (32 bytes), at byte 128 1 with `skip_randao_verification`, at byte 136 `builder_boost_factor` (100 without it), at byte 152 the index + 1 of its `NODE_BUILDER_HEADER` call while that is in flight (else 0), at byte 160 the id of the builder's answer or bid (else 0), and at byte 168 the fee recipient of the proposer's registration (20 bytes). The phases, in order:
  - `NODE_PRODUCE_STATE` (1): a `NODE_ACT_STATE_COPY` of the head's post-state, the copy across the fork boundaries to `slot` and a `NODE_WORK_SLOTS` of it to `slot` when it is below it (as a lookup does), then a `NODE_WORK_PRODUCE_CHECK` of the copy. With no head post-state: 500.
  - The check's event: the proposer at `NodeEvent_root` and at byte 8 of it 1 when the chain is healthy (lantern_node_produce_check).
  - `NODE_PRODUCE_PAYLOAD` (2), from bellatrix when the head's store node has a `block_hash` that is not zero. On the way in, with `NODE_FLAG_BUILDER`: a `NODE_BUILDER_HEADER` call for the entry, of `slot`, that `block_hash` and the `pubkey` of the proposer's `NodeProposer` entry, when `builder_boost_factor` is not 0, that entry has `registered` 1, the head's `NodeBlock` has a `payload_status` other than `PAYLOAD_STATUS_NOT_VALIDATED`, and the chain is healthy; the entry keeps the call and the registration's fee recipient. Then, with no engine call in flight, first of all engine calls: when `payload_status` is `NODE_PAYLOAD_READY` with `payload_slot` `slot` and `payload_root` `head_root`, a `NODE_WORK_GET_PAYLOAD` of `payload_id` with the id `engine_id`, the call `ENGINE_METHOD_GET_PAYLOAD` with `engine_target` the entry's index; else the preparation of `slot` (as above) with 1 in its work's `target`, which takes the fee recipient zero when the proposer has no `NodeProposer` entry. A preparation that ends with no `payloadId`: 500.
  - `NODE_PRODUCE_FOLD` (3): a `NODE_ACT_BYTES_NEW` of `ProduceDraft__size` bytes, the draft; then one `NODE_WORK_PRODUCE_FOLD` at a time for each kept pool entry, with the draft as `data` and the entry's bytes as `state_b`: each work adds the entry to the draft in place. The kinds in turn (proposer slashings, attester slashings, voluntary exits, BLS changes, attestations, sync committee messages, payload attestation messages), the entries of each in the pool's order; `cursor` keeps the kind's turn at byte 144 and `filter_slot` the next pool index.
  - While a work of the entry, or its engine_getPayload, is in flight, the entry has `API_STREAM_BUSY`; when it is done, `API_STREAM_BUSY` clears, and with `API_STREAM_GONE` the entry ends with its draft, engine result and state, and answers nothing.
  - `NODE_PRODUCE_ETH1` (6), after the last fold: a `NODE_ACT_BYTES_PUT` of an `Eth1Snapshot` to a new id: with `eth1_state` 1 the `eth1_blocks` entries, the `eth1_deposits` entries from `eth1_deposit_index`, at most `MAX_DEPOSITS`, and every `eth1_leaves` root; else none. Then a `NODE_WORK_PRODUCE_ETH1` of the copy as `state_a`, the draft as `data` and the snapshot as `state_b`. When it is done the snapshot's bytes go; its result `LANTERN_INVALID_DEPOSITS`: 500; else the entry goes on to `NODE_PRODUCE_BID` or the build.
  - `NODE_PRODUCE_BID` (5), after the eth1 phase, while the header call is in flight: the entry waits, with no work.
    - `NODE_EV_BUILDER` of the call: its index + 1 at byte 152 becomes 0; without the failure bit and with room in the actions, a `NODE_ACT_BYTES_PUT` of the answer's bytes to a new id, at byte 160.
    - After the head, each entry in `NODE_PRODUCE_BID` with no work in flight: when its call is in flight and `time_ms` is at least the call's `time_ms` + `BUILDER_PROPOSAL_DELAY_TOLERANCE` (1000 ms), the call answers no entry (its `NodeApi` index 2^64 - 1) and byte 152 becomes 0; then, with no call in flight and room in the actions for two works and 4096 bytes, the entry goes on.
    - Going on: with an answer at byte 160, a `NODE_WORK_PRODUCE_BID` of the copy as `state_a` and the answer as `data`. Its result `LANTERN_OK`: the bid, the event's bytes, in a `NODE_ACT_BYTES_PUT` to a new id at byte 160; another result: 0 there. Then the answer's bytes go (`NODE_ACT_BYTES_FREE`). Then the build; with no answer, the build at once.
  - `NODE_PRODUCE_BUILD` (4): a `NODE_WORK_PRODUCE_BLOCK` of the copy as `state_a`, the draft as `data`, the engine's result as `state_b` and the bid at byte 160 as `state_c` (0 for none); its result's bytes become `data`, execution_payload_value goes to `root` and consensus_block_value to `filter_slot`, 1 at `NodeEvent_checkpoint` sets `API_STREAM_PRODUCE_BLINDED`, `cursor` becomes zero, and the entry answers them as getBlockV2 answers a block's bytes, with the headers and the JSON of beacon-api.md. The copy, the draft, the result and the bid then go (`NODE_ACT_STATE_FREE`, `NODE_ACT_BYTES_FREE`).
  - An entry that ends in another way loses the same ids; with its header call in flight, the call answers no entry.
- Block production of gloas (beacon-api.md, produceBlockV4): an entry of `API_OP_PRODUCE_BLOCK_V3` with `API_STREAM_PRODUCE_V4`, and `API_STREAM_PRODUCE_INCLUDED` with `include_payload` true, through the phases of produceBlockV3 with these changes:
  - `cursor`: `builder_boost_factor` 0 at byte 136, so no header call; at byte 200 (`PRODUCE_BODY`) the id of the body's bytes while the check is in flight, else 0; at byte 208 (`PRODUCE_PARENT`) the `head_root` of the entry's start, the root of the block its state is the post-state of (32 bytes).
  - `NODE_PRODUCE_STATE`: the body's bytes go in a `NODE_ACT_BYTES_PUT` to a new id at byte 200; the `NODE_WORK_PRODUCE_CHECK` has them as `data` and `arg` 1 for an SSZ body (`Content-Type`), else 0. Its result `LANTERN_INVALID_ENCODING`: 400. When it is done, the body's bytes go.
  - `NODE_PRODUCE_PAYLOAD`: the ready payload is taken when also `payload_full` is lantern_node_build_on_full of the store's node of `head_root` with `head_status` and `slot`; else the preparation of `slot`, once, as for no ready payload. After it, the ready payload is taken whatever its `payload_full`.
  - `NODE_PRODUCE_BUILD`: `state_c` the `envelope_id` of the `NodeBlock` of the root at byte 208, 0 for none; the result's bytes are the gloas `BlockContents`.
  - The cache, when the build is done: the result's bytes also go in a `NODE_ACT_BYTES_PUT` to a new id, `produced_id`, with `produced_slot` `slot`, `produced_root` the envelope's `beacon_block_root` and `produced_blobs` the count of its `blobs`; the `produced_id` before goes (`NODE_ACT_BYTES_FREE`).
  - The answer: `data` the result's bytes with `API_STREAM_PRODUCE_INCLUDED`, else in a `NODE_ACT_BYTES_PUT` the bytes of its block alone (from the offset in the first 4 bytes of the `BlockContents` to the offset in the next 4); with the headers and the JSON of beacon-api.md (produceBlockV4).
- engine_getPayload answered: lantern_engine_json_decode of the `result` (`result_offset` and `result_length` in the body) as the fork's `ExecutionPayload` (bellatrix) or `GetPayloadResult`, its SSZ bytes in a `NODE_ACT_BYTES_PUT` as the entry's `filter_index`; the entry goes on to `NODE_PRODUCE_FOLD`. A failed call, or a result that does not decode: 500. The call ends.
- Block publishing (beacon-api.md, publishBlockV2): a `NodeApi` entry of `API_OP_PUBLISH_BLOCK_V2`, its `member` the phase, `fork` the fork of `consensus_version`, `cursor` the level of `broadcast_validation` at byte 0, the answer flags at byte 8 and the blob count at byte 16, `data` the body's bytes, `filter_slot` the block's bytes, `filter_index` the sidecars' buffer, `root` the block's root and `slot` its slot (each id 0 until it is made). While a work of it is in flight it has `API_STREAM_BUSY`. A closed connection ends it as a produceBlockV3's (above), its ids gone and no answer, before its check passes; once its check passes, the publish and the import go on and the entry ends with no answer. The phases, in order:
  - `NODE_PUBLISH_DECODE` (1): a `NODE_ACT_BYTES_PUT` of the request's body to a new id, the entry's `data`, and a `NODE_WORK_PUBLISH_DECODE` of it, `arg` the fork + 2^8 with an SSZ body. Its result but `LANTERN_VALID`: 400. Else the event's bytes, the `SignedBeaconBlock`, go in a `NODE_ACT_BYTES_PUT` to a new id, the entry's `filter_slot`; the entry takes `root` from `NodeEvent_root`, `slot` from `NodeEvent_index` and the blob count from `NodeEvent_checkpoint` (gloas: its bid's). A slot of another fork than `fork`: 400. A root of a `NodeBlock` but `NODE_BLOCK_INVALID`: 200, and the entry ends with its ids.
  - `NODE_PUBLISH_SIDECARS` (2), from deneb to fulu with a blob count above 0: a `NODE_ACT_BYTES_NEW` of the room of the sidecars (deneb and electra the count times the SSZ size of `BlobSidecar`, each with a 24-byte ByteList header; fulu `NUMBER_OF_COLUMNS` column sidecars of the count), its id the entry's `filter_index`, and a `NODE_WORK_PUBLISH_SIDECARS` with the body as `data` and that id as `state_b`. Its result but `LANTERN_VALID`: 400.
  - `NODE_PUBLISH_CHECK` (3): with no post-state of the block's parent: 400. Else a `NODE_ACT_STATE_COPY` of that post-state, crossed to the block's slot as a lookup's (`NODE_WORK_SLOTS` when the parent is below the slot), and a `NODE_WORK_PUBLISH_CHECK` of the copy as `state_a`, the block's bytes as `data`, the sidecars as `state_b` (0 before deneb or with no blob), the head's post-state as `state_c`, and the level as `arg`; then the copy's `NODE_ACT_STATE_FREE`. Its result but `LANTERN_VALID`: 400.
  - `NODE_PUBLISH_IMPORT` (4): the check's event holds the block's bytes. With `NODE_FLAG_SUBSCRIBED`, the publish of them on beacon_block (below, the publish of SSZ bytes); then the block's bytes (`filter_slot`) become a `NodeBlock` of the root in `NODE_BLOCK_WAITING` with `data_available` 1 and `blobs` the blob count, as a `NODE_EV_BLOCK`'s, and it may import. Then for each sidecar i in order, one at a time, a `NODE_WORK_PUBLISH_SIDECAR` of the sidecars as `state_b` with `arg` i: its event holds the sidecar's bytes, its block root at `NodeEvent_root`, its index at `NodeEvent_index` and its slot at `NodeEvent_checkpoint`; with `NODE_FLAG_SUBSCRIBED` they go out on the topic of its subnet, and a sidecar the node keeps (each blob sidecar; the column sidecars of `columns`) goes in a `NODE_ACT_BYTES_PUT` as a `NodeBlob` in `NODE_BLOB_VALID` of the root, index and slot. After the last, the body's bytes and the sidecars' buffer go. After the head, each entry in this phase with no work in flight looks for the `NodeBlock` of its root: `NODE_BLOCK_IMPORTED`, 200; `NODE_BLOCK_INVALID`, or none, 202; another status, it waits.
- Blinded block publishing (beacon-api.md, publishBlindedBlockV2): before bellatrix, an entry of publishBlockV2. From bellatrix, an entry of `API_OP_PUBLISH_BLOCK_V2` with 1 at byte 64 of `cursor` (its parent root is at bytes 32 to 64), through the phases above with these changes:
  - `NODE_PUBLISH_DECODE`: its work's `arg` has 2^9 for a blinded block; its bytes are a `SignedBlindedBeaconBlock`. No sidecars: the builder has the blobs.
  - `NODE_PUBLISH_CHECK`: its work's `arg` has 2^8 for a blinded block. Its result `LANTERN_VALID` gives the block's JSON in the event; without `NODE_FLAG_BUILDER`, 500.
  - `NODE_PUBLISH_SUBMIT` (5), in place of the import: a `NODE_BUILDER_SUBMIT` call of the entry, its index + 1 at byte 72 of `cursor`; with no free call or no room in the actions, 500. `NODE_EV_BUILDER` of the call: when the entry still waits for it, byte 72 becomes 0, and lantern_http_parse_response of the answer with `eof` 1 gives a status of 202: 200, else, or with the failure bit, 500. The block goes to no `NodeBlock`: the full block comes over gossip.
  - A closed connection ends the entry as a publishBlockV2's before its check passes; after, the call goes out and the entry ends with no answer. A close while the call is in flight ends the entry with its ids, and the call answers no entry (its `NodeApi` index 2^64 - 1).
- Envelope publishing (beacon-api.md, publishExecutionPayloadEnvelope), from gloas: an entry of `API_OP_PUBLISH_BLOCK_V2` with 2 at byte 64 of `cursor`, through the phases of publishBlockV2 with these changes:
  - `NODE_PUBLISH_DECODE`: its work's `arg` has 2^10 for an envelope, and 2^11 with `blob_data_included` 1 (a `SignedExecutionPayloadEnvelopeContents`); its bytes are the `SignedExecutionPayloadEnvelope`. The entry's `root` is the envelope's `beacon_block_root`, its `slot` the payload's `slot_number`, its blob count that of the Contents' `blobs` (0 for an envelope alone). After the fork's check: a `NodeBlock` of `root` whose `envelope_status` is neither `NODE_ENVELOPE_NONE` nor `NODE_ENVELOPE_INVALID`: 200, and the entry ends with its ids.
  - `NODE_PUBLISH_SIDECARS`: with a blob count above 0, `NUMBER_OF_COLUMNS` column sidecars of the count.
  - `NODE_PUBLISH_CHECK`: no `NodeBlock` of `root`, or none with a post-state: 400. Else a `NODE_WORK_PUBLISH_CHECK` of that post-state as `state_a`, with no copy (the check changes no state), the envelope as `data`, and 2^9 in `arg`.
  - `NODE_PUBLISH_IMPORT`: with `NODE_FLAG_SUBSCRIBED`, the publish of the envelope on execution_payload; then lantern_node_envelope_gossip of `root` and the envelope's bytes, as a valid execution_payload from the network, whose bytes go when it does not take them. Then the sidecars, one at a time, as publishBlockV2's. After the head, each entry in this phase with no work in flight looks for the `NodeBlock` of its root: `envelope_status` `NODE_ENVELOPE_IMPORTED`, 200; `NODE_ENVELOPE_NONE` or `NODE_ENVELOPE_INVALID`, or no block, 202; another status, it waits.
  - `cursor` has 0 at byte 152 (`PUBLISH_CACHED`). At the `NODE_PUBLISH_DECODE` of an envelope alone (`blob_data_included` 0, no 2^11 in `arg`): when `produced_id` is not 0, `produced_slot` is the entry's `slot` and `produced_root` its `root`, the blob count is `produced_blobs` and byte 152 takes 1.
  - `NODE_PUBLISH_SIDECARS` with 1 at byte 152: `produced_id` is the work's `data`, and its `arg` has 2^8 and 2^12 (the cache's `BlockContents`).
- `NODE_EV_WORK_DONE` of `NODE_WORK_GET_PAYLOAD`: as of `NODE_WORK_FORKCHOICE`, its request goes out in a `NODE_ACT_ENGINE`; another result ends the call with 500 to the entry.
- `NODE_EV_WORK_DONE` of `NODE_WORK_NEW_PAYLOAD` or `NODE_WORK_FORKCHOICE`: `LANTERN_VALID`, its request goes out in a `NODE_ACT_ENGINE`. Another result ends the call; for engine_newPayload, `LANTERN_NO_PAYLOAD` imports the block with `PAYLOAD_STATUS_VALID`, and any other makes it `NODE_BLOCK_INVALID` with a `NODE_ACT_BYTES_FREE` of its bytes.
- `NODE_EV_ENGINE` with arg 0: its bytes join `engine_in`. When they hold a whole response of lantern_http_parse_response, the response leaves `engine_in` and lantern_engine_parse_response of the method in flight reads its body. A status other than 200, a body that is no answer of the method, a JSON-RPC error or another id is a failed call. arg 1: the call in flight failed, and `engine_in` empties.
- A failed engine_newPayload: the block takes `NODE_BLOCK_PAYLOAD` with `retry` the store's slot + 1 (optimistic-sync.md: no optimistic import, the block MAY be queued). A failed engine_forkchoiceUpdated, of a preparation or not, makes `fcu_wait` the store's slot + 1, so only the next forkchoiceUpdated and preparation wait; another failed call makes `engine_wait` the store's slot + 1. A failed engine_forkchoiceUpdated sets `NODE_FLAG_FCU` again, and of a preparation makes `payload_slot` 0 and `payload_status` `NODE_PAYLOAD_NONE`. The call ends.
- Gloas: an envelope in `NODE_ENVELOPE_PAYLOAD` whose `retry` is at most the store's slot takes `NODE_ENVELOPE_EXECUTING` and a `NODE_WORK_NEW_PAYLOAD` with its block's post-state as `state_a` and the envelope as `data`, as a block in `NODE_BLOCK_PAYLOAD` does. The engine's answer: `VALID`, its import with `PAYLOAD_STATUS_VALID`; `SYNCING` or `ACCEPTED`, its import with `PAYLOAD_STATUS_NOT_VALIDATED` (gloas optimistic-sync.md); another status drops the envelope, and so does a result of the work other than `LANTERN_VALID`. A failed call: `NODE_ENVELOPE_PAYLOAD` with `retry` the store's slot + 1.
- The reason a failed engine_forkchoiceUpdated holds back no engine_newPayload: Lighthouse v8.3.3, Prysm v7.3.2, Teku 26.10.3, Nimbus v26.10.2 and Lodestar v1.51.0 hold back no call after one. An execution engine MUST answer `-38006: Too deep reorg` to a head deeper than its own limit (execution-apis 981aa66, paris.md, engine_forkchoiceUpdated rule 6), as Geth does past 32 blocks. After a restart the node replays blocks below the engine's head; engine_newPayload of a payload the engine holds answers `VALID` at once, so the replay goes on while the forkchoiceUpdated waits.
- engine_newPayload answered: `VALID`, the block is imported with `PAYLOAD_STATUS_VALID`. `SYNCING` or `ACCEPTED`, the block is imported with `PAYLOAD_STATUS_NOT_VALIDATED` when it is an optimistic candidate: its parent's `BlockNode.block_hash` is not zero, or its slot + `SAFE_SLOTS_TO_IMPORT_OPTIMISTICALLY` is at most the store's slot; else it takes `NODE_BLOCK_PAYLOAD` with `retry` the store's slot + 1. `INVALID` or `INVALID_BLOCK_HASH`, the block is `NODE_BLOCK_INVALID`, its bytes go, and `latestValidHash` applies from its parent. The call ends.
- engine_forkchoiceUpdated answered: of a preparation (`engine_target` 1), a `payloadId` sets `payload_id` and `payload_status` `NODE_PAYLOAD_READY`, and a null one `payload_status` `NODE_PAYLOAD_NONE`. `VALID`, lantern_store_payload_status of the head's node with `PAYLOAD_STATUS_VALID`; `INVALID` or `INVALID_BLOCK_HASH`, `latestValidHash` applies from the head, the head included. The call ends.
- The eth1 follower (eth1.md; phase0 `validator.md`, Eth1 Data; electra `validator.md`), with `NODE_FLAG_ENGINE` and `NODE_FLAG_ETH1`:
  - The check: after the head, when the store's epoch + 1 is above `eth1_check_epoch` and the head's post-state is held, a `NODE_WORK_ETH1_CHECK` of it, and `eth1_check_epoch` takes the epoch + 1. Its event: `NodeEvent_index` 1 when the deposit bridge is open, then `eth1_state` 1, else 2; `NodeEvent_checkpoint` the state's `eth1_deposit_index`, then `eth1_deposit_index`.
- Validator custody (fulu `validator.md`), from fulu: after the head, when the store's epoch + 1 is above `custody_epoch`, a `NodeProposer` entry's `until_epoch` is above the store's epoch, and F has a post-state: a `NODE_WORK_CUSTODY` of it, and `custody_epoch` takes the epoch + 1. `NODE_EV_WORK_DONE` of it: `custody_need` takes its `NodeEvent_index` when that is more.
  - The calls: with `eth1_state` 1, after the engine's calls (above) when none is in flight, the first of these goes out, its JSON-RPC request with the id `engine_id` in lantern_http_post with the JWT of lantern_jwt_token of `time_ms` / 1000, in a `NODE_ACT_ENGINE`; `engine_method` `ENGINE_METHOD_ETH_BLOCK` or `ENGINE_METHOD_ETH_LOGS`:
    - `eth1_head_ms` 0, or `time_ms` at least `eth1_head_ms` + `SECONDS_PER_ETH1_BLOCK` * 1000: eth_getBlockByNumber of the latest block, `eth1_call` 2^64 - 1.
    - With F the follow head, `eth1_head` - `ETH1_FOLLOW_DISTANCE` (none when below it): `eth1_logs_to` at most F: eth_getLogs of the deposit contract's address (the config's `DEPOSIT_CONTRACT_ADDRESS`) from `eth1_logs_to` to the lower of F and `eth1_logs_to` + `NODE_ETH1_LOG_BLOCKS` (1000) - 1, `eth1_call` that last block.
    - With no `eth1_blocks` entry: eth_getBlockByNumber of F. With its highest entry below F: of the one after it. With its lowest entry above 0 whose timestamp + 2 * `SECONDS_PER_ETH1_BLOCK` * `ETH1_FOLLOW_DISTANCE` is at least the start of the voting period of the store's slot (phase0 voting_period_start_time: with P the slot less its rest modulo `EPOCHS_PER_ETH1_VOTING_PERIOD` * `SLOTS_PER_EPOCH`, (genesis_time * 1000 + P * `SLOT_DURATION_MS`) / 1000): of the one before it. `eth1_call` the number.
  - eth_getBlockByNumber answered, lantern_eth1_block of the `result`: for the latest, `eth1_head` its number and `eth1_head_ms` `time_ms`. Else an `Eth1Block` entry of its number, hash and timestamp, its `deposit_count` and `deposit_root` those of the last `eth1_counts` entry at or below its number, else 0 and the root of no deposits; one after the highest entry, or before the lowest. Then, while the second entry's timestamp + 2 * `SECONDS_PER_ETH1_BLOCK` * `ETH1_FOLLOW_DISTANCE` is below the period's start, the lowest goes: one entry below the window stays, as its floor.
  - eth_getLogs answered, lantern_eth1_deposit_logs of the `result` at the end of `scratch`: each deposit in order whose `index` is the count of `eth1_deposits` joins it (one below it is skipped: a range asked again), its leaf (lantern_deposit_leaf of its `DepositData`) joins `eth1_leaves` and goes in `eth1_tree` (lantern_deposit_tree_push); after the last deposit of each block number, an `eth1_counts` entry of the number, the tree's count and lantern_deposit_tree_root. A deposit above that index ends the answer there, and the call fails. Then `eth1_logs_to` takes the range's last block + 1.
  - A failed eth1 call: a status other than 200, a body that is no answer, a JSON-RPC error, another id, a result lantern_eth1_block or lantern_eth1_deposit_logs refuses, a block of another number than asked, or `engine_in` failing. `eth1_head_ms` takes `time_ms`, so the calls wait for the next head poll; `engine_wait` stays. The call ends.
  - The room: while `eth1_state` is 1, before any change, `eth1_deposits` has room for `NODE_ETH1_ROOM` (1024) entries more, else `LANTERN_BUFFER_TOO_SMALL` with `NODE_SHORT_NODE` and `room` the offset of `eth1_deposits` in `NodeRoom`. A logs answer with more deposits than the room left, or than the scratch holds, fails. No room in `eth1_blocks`: the lowest entry goes first.
- `latestValidHash` applies from a block of the store: up the chain from it, by `parent_root`, each block whose `block_hash` is not `latestValidHash` gets lantern_store_payload_status with `PAYLOAD_STATUS_INVALIDATED`, until the block whose `block_hash` is `latestValidHash`. A zero hash stops at the first block whose `block_hash` is zero. With null, or a hash no block of the chain has, only the block in question (a block of the store) gets it.
- `NODE_EV_WORK_DONE` of `NODE_WORK_GOSSIP`: a `VALIDATION` of `LIBP2P_ACCEPT` for `LANTERN_VALID`, `LIBP2P_REJECT` for `LANTERN_GOSSIP_REJECT`, else `LIBP2P_IGNORE`; of a local message, with `NODE_FLAG_SUBSCRIBED` and `LANTERN_VALID`, first the publish of its bytes at `NodeEvent_chunk` on its topic (Local messages, above). The proposer state: the `gossip_states` entry of its id has 1 use less; a state of no entry gets a `NODE_ACT_STATE_FREE`. A valid beacon_block of a root the node does not know keeps its bytes as a `NodeBlock` with the blob count at `NodeEvent_index`, which waits for its blobs. A valid blob_sidecar keeps its bytes as a `NodeBlob` in `NODE_BLOB_VALID` of the root at `NodeEvent_root`, the index at `NodeEvent_index` and the message's slot, when the node holds no `NODE_BLOB_VALID` entry of that root and index. A valid data_column_sidecar of a column of `columns` keeps its bytes as a `NodeBlob` in `NODE_BLOB_VALID` of the root at `NodeEvent_root`, the index at `NodeEvent_index` and the message's slot, when the node holds no `NODE_BLOB_VALID` entry of that root and index. A valid attester_slashing with a justified state keeps its bytes for a `NODE_WORK_ATTESTER_SLASHING` with that state. A valid voluntary_exit, proposer_slashing, attester_slashing or bls_to_execution_change keeps its bytes as a `NodePool` entry too (the pool, below), when the pool has an entry free. A valid beacon_attestation keeps its bytes as a `NodePool` entry with the slot, the committee index and the member at `NodeEvent_root`, when the pool has an entry free for it. A valid execution_payload joins the entry of the root at `NodeEvent_root` (lantern_node_envelope_gossip), when it is `NODE_BLOCK_IMPORTED` with no envelope; else its bytes go. A valid payload_attestation_message keeps its bytes as a `NodePool` entry with its `data.slot`, when the pool has an entry free for it, and gets a `NODE_WORK_PTC_MESSAGE` with the post-state of its `data.beacon_block_root` (lantern_node_post_state) as `state_a`, as a `NODE_EV_PAYLOAD_ATTESTATION` does; with no post-state, no work. A valid execution_payload_bid keeps its bytes as a `NodePool` entry with its `slot` and its `value` (at `NodeEvent_index`) as `index`, when the pool has an entry free for it. A valid proposer_preferences keeps its bytes as a `NodePool` entry with its `proposal_slot` (at `NodeEvent_index`) as `slot` and its `dependent_root` (the message's `parent_root`) as `root`, when the pool has an entry free for it; its `fork` is gloas when the fork of the store's slot is before it, the type the bytes have. A valid beacon_aggregate_and_proof keeps its bytes and its entry, in `NODE_MESSAGE_VOTE`, for fork choice from the slot after its aggregate's (phase0 `fork-choice.md`: an attestation affects the fork choice of later slots only), when the messages part has more than half its capacity free after it. Else the bytes go. The entry goes, but an entry kept for its vote.
- `NODE_EV_API` (beacon-api.md, lantern_node_api_event): the answer to the request, in one `NODE_ACT_API_SEND` of its connection with `last` 1, then a `NODE_ACT_API_CLOSE` of it when the connection closes after the answer.
  - An `HttpRequest` with a `status`: the error of that status.
  - Else lantern_api_route of the request, its `ApiRoute` in `scratch`. `LANTERN_INVALID_ROUTE`: the error of its `status`.
  - getHealth, getNetworkIdentity, getNodeVersion, getNodeVersionV2, getSyncingStatus, getPeerCount, getPeers, getPeer, getGenesis, getForkSchedule and getDepositContract: the answer of the node, the store and the config.
  - getSpec, getDebugChainHeadsV2, getDebugForkChoice and getDebugForkChoiceV2: a `NODE_WORK_API_ENCODE` with no state and no `data`, the connection as `target`, and as `arg` the operation + 2^8 times the answer flags.
  - The block of a `block_id` and the state of a `state_id`, as beacon-api.md gives them: the walk of the chain by `parent_root` from the head's `NodeBlock`; below its lowest block, the `Db`'s `DbSlot` of a slot or lantern_db_find_root of a root; the bytes of a `Db` block a `NODE_DB_REF` of its record.
  - A state at a slot past its post-state's, or past its `NodeCheckpoint`'s: a `NODE_ACT_STATE_COPY` of it, the copy across the fork boundaries to the slot (the crossing), then a `NODE_WORK_SLOTS` of the copy to the slot when it is below it; after the copy's last use, a `NODE_ACT_STATE_FREE` of it.
  - getBlockRoot: the answer at once.
  - getBlockHeader, getStateRoot, getStateFork, getStateFinalityCheckpoints, getStateRandao, getEpochSyncCommittees, getProposerLookahead and getStatePtc: a `NODE_WORK_API_ENCODE`, the connection as `target`, and as `arg` the operation + 2^8 times the answer flags (`API_ANSWER_CLOSE` 1, `API_ANSWER_HTTP10` 2) + 2^16 times the values (`API_VALUE_CANONICAL` 1, `API_VALUE_FINALIZED` 2, `API_VALUE_OPTIMISTIC` 4) + 2^24 times: for getBlockHeader the block's `NodeBlock` index + 1, or 0 for a block of the `Db`; for the others the state's slot. getBlockHeader: the block's bytes as `data`, or 0; with none, its post-state as `state_a`. The others: the state as `state_a`.
  - getBlockV2 and getStateV2: a stream (below).
  - getSignedExecutionPayloadEnvelope: the block, as for getBlockV2; a stream (below) of its envelope.
  - getBlockHeaders: a stream (below) of the blocks of its query.
  - getBlobSidecars and getDebugDataColumnSidecars: the block, as for getBlockV2; the error 400 for a block whose slot's fork is not the operation's (beacon-api.md), and no stream; else a stream (below) of the block's sidecars.
  - getBlobs: the block, as for getBlockV2; a blob stream (below) of it, or the error 404 that the blob stream gives, and no stream.
  - getLightClientBootstrap: a `NODE_ACT_BYTES_PUT` of the route's `block_root` (32 bytes) to a new id; a `NODE_WORK_API_ENCODE` with the light client store as `state_c` and that id as `data`, the connection as `target`, and as `arg` the operation + 2^8 times the answer flags (`API_ANSWER_SSZ` for an SSZ `response`); after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id. getLightClientFinalityUpdate and getLightClientOptimisticUpdate: the same with no `data`.
  - getLightClientUpdatesByRange: a `NODE_ACT_BYTES_PUT` of `start_period` and `start_period` + the lower of `count` and `MAX_REQUEST_LIGHT_CLIENT_UPDATES` (2^64 - 1 past it), 16 bytes, to a new id, and the same work with that id as `data`; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id.
  - getPendingDeposits, getPendingPartialWithdrawals and getPendingConsolidations: a stream (below) of the state; the error 400 for a state whose slot's fork is before electra, and no stream. getBuilderPendingPayments and getBuilderPendingWithdrawals: the same, with gloas in place of electra.
  - getStateRandao and getEpochSyncCommittees: as `data` a `NODE_ACT_BYTES_PUT` of the route's `epoch` (8 bytes; 2^64 - 1 when it is not given) to a new id; after the `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id. getProposerLookahead: `API_ANSWER_SSZ` among the answer flags for an SSZ `response`.
  - getStatePtc: as `data` a `NODE_ACT_BYTES_PUT` of the route's `slot` (8 bytes) to a new id when it is given, else 0; after the `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id. `API_ANSWER_SSZ` among the answer flags for an SSZ `response`.
  - getStateValidator: a `NODE_ACT_BYTES_PUT` of the route's `validator` (a `ValidatorRef`) to a new id; a `NODE_WORK_API_ENCODE` as above with the state as `state_a` and that id as `data`; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id.
  - getStateValidators, postStateValidators, getStateValidatorBalances, postStateValidatorBalances and postStateValidatorIdentities: a stream (below) of the state.
  - getStateBuilders: a stream (below) of the state, as the validator streams; the error 400 for a state whose slot's fork is before gloas, and no stream, with a `NODE_ACT_STATE_FREE` of the lookup's copy and a `NODE_ACT_BYTES_FREE` of its ids.
  - getEpochCommittees: the error 400 for an epoch or a slot that beacon-api.md refuses, from the state's slot; else a stream (below) of the state.
  - eventstream: the first free `NodeApi` entry, else the next, with the connection, the operation, `API_STREAM_STARTED`, `API_STREAM_CHUNKED` over HTTP/1.1 (and `API_STREAM_CLOSE` with `Connection: close`), `API_STREAM_CLOSE` and `API_STREAM_HTTP10` over HTTP/1.0, the route's `topics` at byte 0 of `cursor`; a `NODE_ACT_API_SEND` of the head (beacon-api.md, eventstream) with `last` 0, and `sent` its bytes. The entry stays to the stream's end.
  - getPoolVoluntaryExits, getPoolBLSToExecutionChanges, getPoolProposerSlashings, getPoolAttesterSlashingsV2 and getPoolAttestationsV2: a stream (below) of the pool.
  - submitPoolVoluntaryExit, submitPoolProposerSlashings, submitPoolAttesterSlashingsV2, submitPoolBLSToExecutionChange, submitPoolAttestationsV2, publishAggregateAndProofsV2, submitPoolSyncCommitteeSignatures, publishContributionAndProofs, submitPayloadAttestationMessages, publishExecutionPayloadBid, submitProposerPreferences, prepareBeaconCommitteeSubnet, prepareSyncCommitteeSubnets and prepareBeaconProposer: a `NODE_ACT_BYTES_PUT` of the request's body to a new id, and a `NODE_WORK_API_SUBMIT` with the head's post-state as `state_a`, that id as `data`, the connection as `target`, and as `arg` the operation + 2^8 times the answer flags (and `API_ANSWER_SSZ` for an SSZ `body`) + 2^16 times the fork of the store's slot (submitProposerPreferences: gloas when that fork is before it). submitPoolAttesterSlashingsV2 whose `consensus_version` names a fork of another `AttesterSlashing` type than the fork of the store's slot (electra's from electra on, phase0's before), and submitPoolAttestationsV2 and publishAggregateAndProofsV2 whose `consensus_version` is electra or later before electra or before electra from electra (`Attestation` against `SingleAttestation`, phase0's `SignedAggregateAndProof` against electra's), and submitPayloadAttestationMessages, publishExecutionPayloadBid and submitProposerPreferences whose `consensus_version` or the fork of the store's slot is before gloas: the error 400, and no work; but not submitProposerPreferences of a `consensus_version` of gloas or later when the epoch of the store's slot + 1 is at least `GLOAS_FORK_EPOCH` (gloas p2p-interface.md, proposer_preferences: proposers SHOULD broadcast their preferences in the epoch before the fork). A body of no bytes: the error 400, and no work. A head with no post-state: the error 500, and no work.
  - getProposerDuties and getProposerDutiesV2: 503 with `NODE_FLAG_SYNCING`; 400 for an epoch above the epoch of the store's slot + 1; then the state of the epoch's first slot, as for a `state_id` of that slot, or past the store's slot the head's post-state brought to it; a `NODE_WORK_API_ENCODE` of it, `arg` as for the state operations with that slot.
  - produceAttestationData: 503 with `NODE_FLAG_SYNCING`; 400 for a `slot` past the store's slot; then the state of `slot`, as for a `state_id` of that slot (none: 400); 503 when it is optimistic; a `NODE_ACT_BYTES_PUT` of `committee_index` (8 bytes) to a new id, and a `NODE_WORK_API_ENCODE` of the state as `state_a` and that id as `data`, `arg` as for the state operations with that slot, and `API_ANSWER_SSZ` (4) among the answer flags for an SSZ `response`; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id.
  - getSyncCommitteeDuties: 503 with `NODE_FLAG_SYNCING`; 400 for an epoch whose sync committee period is above that of the store's slot + 1, for no `ValidatorRef` item or one of a public key; then, when the head's post-state is of altair or later and the epoch's period is that of the head's slot (or the next), that state, and `API_VALUE_NEXT_PERIOD` (8) among the values for the next; else the state as for getAttesterDuties; then the `NODE_ACT_BYTES_PUT` of the items and the `NODE_WORK_API_ENCODE` as for getAttesterDuties, `arg` with the state's slot.
  - getAttesterDuties: 503 with `NODE_FLAG_SYNCING`; 400 for an epoch above the epoch of the store's slot + 1, for no `ValidatorRef` item or one of a public key; then the state of the epoch's first slot, as for getProposerDuties (none: 400); a `NODE_ACT_BYTES_PUT` of the route's `ValidatorRef` items to a new id, and a `NODE_WORK_API_ENCODE` of the state as `state_a` and that id as `data`, `arg` as for the state operations with that slot; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id.
  - getPtcDuties: as getAttesterDuties, with 400 too for an epoch whose first slot is of a fork before gloas.
  - producePayloadAttestationData: 503 with `NODE_FLAG_SYNCING`; 400 for a slot other than the store's, or of a fork before gloas; 204 with no body when the head's slot is not the slot; else 200 with `Eth-Consensus-Version` of the slot's fork and the `PayloadAttestationData` of the head (gloas validator.md): its root, the slot, `payload_present` 1 when its envelope is neither `NODE_ENVELOPE_NONE` nor `NODE_ENVELOPE_INVALID` and its `envelope_ms` is below the slot's start + get_payload_due_ms() (rounded to the nearest ms; past 2^64, all of time), and `blob_data_available` 1 when its `blobs` is 0 or lantern_node_columns_held of its root is 1; in SSZ for `response` `API_TYPE_SSZ`.
  - getLiveness: 503 with `NODE_FLAG_SYNCING`; 400 for an epoch below the previous epoch of the store's slot (get_previous_epoch: 0 at epoch 0) or above its next, for no `ValidatorRef` item or one of a public key; then the head's post-state at its slot, as for a `state_id` of `head` (none: 500); a `NODE_ACT_BYTES_PUT` of the route's `ValidatorRef` items to a new id, and a `NODE_WORK_API_ENCODE` of the state as `state_a` and that id as `data`, `arg` as for the state operations with the route's `epoch` in place of the slot; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_BYTES_FREE` of the id.
  - getBlockRewards and getSyncCommitteeRewards: the block, as for getBlockV2, must be a `NodeBlock` with bytes; a block of the `Db`, or none: the error 404. getSyncCommitteeRewards of a block whose slot's fork is phase0: the error 400. Then the `NodeBlock` of its `parent_root`, with a post-state, which one above F's slot with none gets again first; with none, the error 404. P: a `NODE_ACT_STATE_COPY` of that post-state brought to the block's slot, as a lookup's state (the crossing, then `NODE_WORK_SLOTS`).
    - getBlockRewards of a phase0 block of epoch b: as `state_b` when b is above 0, the state of the chain at the last slot of b; as `state_c` when the fork of epoch b + 1 is phase0, that at the last slot of b + 1. Each as for a `state_id` of its slot, and past the store's slot the head's post-state brought to it; with none, the error 404.
    - getSyncCommitteeRewards: a `NODE_ACT_BYTES_PUT` of the route's `ValidatorRef` items to a new id, as `state_b`.
    - Then a `NODE_WORK_API_ENCODE` of P as `state_a` and the block's bytes as `data`, `arg` as for the state operations with the block's slot and the values of the block, as getBlockHeader has them; after its `NODE_EV_WORK_DONE`, a `NODE_ACT_STATE_FREE` of each copy and a `NODE_ACT_BYTES_FREE` of the id.
  - A `state_id` of a root: a `NodeApi` entry with `API_STREAM_LOOKUP`, the connection, the operation, the answer flags and `API_STREAM_SSZ` for `response` `API_TYPE_SSZ`, the root in the first 32 bytes of its `cursor`, the route's `statuses` at byte 32 of it, its `validator` at byte 40, and its `epoch`, `slot`, `index` and `present` at bytes 104, 112, 120 and 128; for the six validator operations and getStateBuilders the ids as for their stream (below), and for getAttesterDuties and getPtcDuties their ids as for their work, as `data` with `API_STREAM_OWN`; and a `NODE_WORK_API_LOOKUP` with the head's post-state as `state_a`, the connection as `target` and the entry's index as `arg`.
- A `state_id` whose state needs the replay (above), for a `NODE_EV_API`, and so the state of the first slot of the epoch of getProposerDuties, getAttesterDuties and getPtcDuties: a `NodeApi` entry as for a root, with `API_STREAM_LOOKUP` and `API_STREAM_REPLAY`, the slot of the `state_id` at byte 136 of its `cursor`, and no work. When it runs again: the entry loses `API_STREAM_REPLAY` and goes on as a `NODE_WORK_API_LOOKUP` done with that slot (below); with `API_STREAM_GONE` it ends. A getAttesterDuties or getPtcDuties entry whose state is none then answers 400 for the 404, as its operation does.
- `NODE_EV_WORK_DONE` of `NODE_WORK_API_LOOKUP`, of the `NodeApi` entry at index `arg`: the entry ends; with a slot whose state needs the replay, it waits instead, as above. Without `API_STREAM_GONE`: with a slot at `NodeEvent_index`, the answer of the entry's operation for the `state_id` of that slot, as for a `NODE_EV_API` with its answer flags, `statuses`, `validator`, `epoch`, `slot`, `index`, `present` and ids, whose `data` the answer takes; with 2^64 - 1 there, the error 404 (and the ids' `NODE_ACT_BYTES_FREE`).
  - Every other operation: 501.
- A stream: the first free `NodeApi` entry, else the next, with the connection, the operation, the answer flags (`API_STREAM_CLOSE`, `API_STREAM_HTTP10`), `API_STREAM_SSZ` for `response` `API_TYPE_SSZ`, `API_STREAM_OPTIMISTIC` and `API_STREAM_FINALIZED` as beacon-api.md gives `execution_optimistic` and `finalized`, the slot of the block or the state and its fork, and `sent` and `cursor` zero; then a `NODE_WORK_API_CHUNK` of it, and `API_STREAM_BUSY`.
  - getBlockV2, getBlindedBlock and getBlockAttestationsV2: `data` the block's bytes; with none, the error 404 and no stream.
  - getSignedExecutionPayloadEnvelope: `data` the bytes of the block's envelope (lantern_node_api_envelope); with none, the error 404 and no stream.
  - getExecutionPayloadEnvelope: `data` the cache (`produced_id`) of beacon-api.md, without `API_STREAM_OWN`; a BYTES_FREE of a new cache's gives it to the entry (lantern_node_ids). Each chunk takes the envelope of those `BlockContents` bytes, from the offset at byte 4 to the offset at byte 8, as its bytes; offsets past the bytes or out of order give the result `LANTERN_INVALID_ENCODING`.
  - getStateV2: a `NODE_ACT_STATE_BYTES` of the state (the copy at its slot, then the copy's `NODE_ACT_STATE_FREE`) to a new id, which is `data`, with `API_STREAM_OWN`.
  - The pending streams: `state` the state's id, with `API_STREAM_OWN_STATE` when it is the lookup's copy; `data` 0; `fork` the fork of the state's slot.
  - The five validator streams: `state` the state's id, with `API_STREAM_OWN_STATE` when it is the lookup's copy; the route's `statuses` at byte 8 of `cursor`; with `id` items, `data` a `NODE_ACT_BYTES_PUT` of the route's list of `ValidatorRef` items to a new id, with `API_STREAM_OWN`; else `data` 0.
  - getStateBuilders: as the validator streams; its `ValidatorRef` items name builders, and its `statuses` are bits of `API_BUILDER_*`.
  - getBlockHeaders: `filter_slot` the route's `slot`, the head's slot with neither `slot` nor `parent_root`, else 2^64 - 1; with `parent_root`, it at byte 32 of `cursor` and 1 at byte 64; the flags `API_STREAM_OPTIMISTIC` and `API_STREAM_FINALIZED` of all its items (beacon-api.md, getBlockHeaders); then its first item.
  - The sidecar streams, of getBlobSidecars and getDebugDataColumnSidecars: `fork` the fork of the block's slot, `slot` its slot, `root` its root; `filter_slot` and `filter_index` the bits of the `indices` given (index i: bit i of `filter_slot` for i below 64, else bit i - 64 of `filter_index`; others none), both 2^64 - 1 with none; `API_STREAM_OPTIMISTIC` and `API_STREAM_FINALIZED` of the block; then its first sidecar.
  - A sidecar of a sidecar stream, from the index i on, below 128, of a bit of the filters: `member` i, `data` its bytes, the `NodeBlob` entry's in `NODE_BLOB_VALID` of `root` and index i, else, with `NODE_FLAG_DB`, the `NODE_DB_REF` of the `Db`'s sidecar record of `slot` and index i; `sent` 0 and `cursor` zero. With none, `data` 0.
  - The blob stream, of getBlobs: `fork`, `slot`, `root`, `API_STREAM_OPTIMISTIC` and `API_STREAM_FINALIZED` as for a sidecar stream; with `versioned_hashes` items, `state` a `NODE_ACT_BYTES_PUT` of the route's list of them (Root items) to a new id, with `API_STREAM_OWN_STATE`; else `state` 0.
    - A fork before deneb: `data` 0.
    - Deneb and electra: the sidecars of a sidecar stream with every index (`filter_slot` and `filter_index` 2^64 - 1), from index 0; after a chunk with `API_STREAM_ITEM_DONE`, the sidecar from `member` + 1 on.
    - Fulu and later: the column sidecar of column c of the block is the `NodeBlob` entry's in `NODE_BLOB_VALID` of `root` and index c, else, with `NODE_FLAG_DB`, the `NODE_DB_REF` of the `Db`'s record of `slot` and index c. With one of each column from 0 to `NUMBER_OF_COLUMNS` / 2 - 1: the pairs of a blob b and a column c, from b 0 and c 0, `filter_slot` b and `member` c, `data` the sidecar of column c. With none of any column: `data` 0. Else the error 404.
    - Fulu, after a chunk with `API_STREAM_ITEM_DONE`: with `API_STREAM_BLOB_SKIP`, or at c `NUMBER_OF_COLUMNS` / 2 - 1, blob b + 1 and column 0; else column c + 1; `data` the sidecar of that column (0 when the node holds none), `sent` 0.
  - An item of getBlockHeaders: `slot` 0 for the `Db`'s block, i + 1 for the `NodeBlock` at index i; its root at byte 0 of `cursor`; `member` 1 when it is on the chain; `data` the block's bytes, its `NodeBlock`'s, else the `NODE_DB_REF` of its `Db` record (lantern_db_find_root of its root); with none, `state` its post-state. With no item, `data` and `state` 0.
  - getAggregatedAttestationV2: a pool stream of the attestations of `slot` and `committee_index` (`filter_slot`, `filter_index`), with `attestation_data_root` at byte 0 of `cursor` and `API_STREAM_FOLD`, and `API_STREAM_SSZ` for an SSZ `response`; with no entry, the error 404 and no stream.
  - produceSyncCommitteeContribution: a pool stream of the sync committee messages of `slot` (`filter_slot`) valid on the subnet `subcommittee_index` (`filter_index`: bit `filter_index` of the entry's `index`), with `beacon_block_root` at byte 0 of `cursor`, `API_STREAM_FOLD`, and `state` the head's post-state; a `subcommittee_index` not below `SYNC_COMMITTEE_SUBNET_COUNT`, the error 400; a head with no post-state, the error 500; with no entry, the error 404; each with no stream.
  - getPoolPayloadAttestations: a pool stream of the payload attestation messages of `slot` (`filter_slot`) when it is given, with `API_STREAM_FOLD`, `API_STREAM_SSZ` for an SSZ `response`, and `state` the head's post-state; a head with no post-state, the error 500 and no stream. With no entry the stream runs too: its one pass gives the empty answer.
  - getProposerPreferences: a pool stream of the proposer preferences of `slot` (`filter_slot`) and of `dependent_root` when they are given, `fork` at least `FORK_GLOAS`, `API_STREAM_SSZ` for an SSZ `response`; with `dependent_root`, the root in `root` and `filter_index` 0.
  - A chunk of getAggregatedAttestationV2 with `API_STREAM_FOLD` and without `API_STREAM_DONE` sends nothing, and its next `NODE_WORK_API_CHUNK` goes at once. With `data`, it folded its entry into the aggregate in `cursor`, with `API_STREAM_ITEM_DONE`: the entry goes to its next pool entry, `cursor` kept. With `data` 0 and no bytes, the fold's end: `API_STREAM_OPTIMISTIC` is set when the `BlockNode` of the store's `blocks` with the aggregate's `beacon_block_root` (fork-choice.md; a contribution's, at byte 0 of `cursor`) has `payload_status` `NOT_VALIDATED`. With `data` 0 and bytes, they are the `Attestation`'s SSZ bytes: a `NODE_ACT_BYTES_PUT` of them to a new id, which becomes `data`, with `API_STREAM_OWN`; `API_STREAM_FOLD` clears, `sent` is 0 and `cursor` zero, and the chunks after it are the answer.
  - The pool streams: `fork` the fork of the store's slot; `slot` the index of the pool's first entry the stream answers, `data` its bytes, `sent` its fork and `member` its member; with none, `data` 0. getPoolAttestationsV2: `filter_slot` the route's `slot` and `filter_index` its `committee_index`, each 2^64 - 1 when not given; getPoolPayloadAttestations: `filter_slot` the route's `slot`, 2^64 - 1 when not given, and `filter_index` 2^64 - 1; getProposerPreferences: `filter_slot` the route's `slot`, 2^64 - 1 when not given, and `filter_index` 0 with a `dependent_root`, else 2^64 - 1; the other pool streams: both 2^64 - 1.
  - The entries a pool stream answers: those of the operation's topic; for getPoolAttesterSlashingsV2, of an `AttesterSlashing` type that is that of `fork`; for getPoolAttestationsV2, of the attestation type of `fork` (electra's from electra, phase0's before), with `slot` equal to `filter_slot` and `index` equal to `filter_index` when those are not 2^64 - 1; for getPoolPayloadAttestations, of a fork on the same side of electra as `fork`, with `slot` equal to `filter_slot` when that is not 2^64 - 1; for getProposerPreferences, with `slot` equal to `filter_slot` when that is not 2^64 - 1, and `root` equal to the stream's `root` when `filter_index` is not 2^64 - 1.
  - getEpochCommittees: `state` as for the validator streams, `data` 0; in `cursor`, the first slot (`slot`, else the epoch's first) at byte 0, the epoch at 24, `slot` at 40 and `index` at 48 (2^64 - 1 for one not given).
- `NODE_EV_WORK_DONE` of `NODE_WORK_API_CHUNK`, of the `NodeApi` entry at index `arg`: `API_STREAM_BUSY` clears.
  - A getBlockHeaders stream whose event has `API_STREAM_ITEM_DONE`, with `LANTERN_VALID`: its next item after `slot`.
  - A sidecar stream whose event has `API_STREAM_ITEM_DONE`, with `LANTERN_VALID`: its sidecar from `member` + 1 on.
  - A pool stream whose event has `API_STREAM_ITEM_DONE`, with `LANTERN_VALID`: the next pool entry after `slot` that the stream answers becomes `slot`, its bytes `data`, its fork `sent`, its member `member`, and `cursor` zero (kept with `API_STREAM_FOLD`); with none, `data` 0. Bytes of the entry before that the stream owns (`API_STREAM_OWN`) get a `NODE_ACT_BYTES_FREE`, and `API_STREAM_OWN` clears.
  - With `API_STREAM_GONE`: the stream ends.
  - getPoolPayloadAttestations, with `LANTERN_VALID` and without `API_STREAM_DONE`: with `API_STREAM_ITEM_DONE` (a fold), no send and its next `NODE_WORK_API_CHUNK` at once. Else the chunk ended a pass: `slot` 2^64 - 1, then the pool's first entry the stream answers as at `API_STREAM_ITEM_DONE` (`cursor` kept), and a `NODE_ACT_API_SEND` of the chunk's bytes, or with none its next `NODE_WORK_API_CHUNK` at once.
  - `LANTERN_VALID`: the entry takes `sent`, `flags` and `cursor` of the event; with `API_STREAM_FOLD` and without `API_STREAM_DONE`, no send (getAggregatedAttestationV2 and getPoolPayloadAttestations, above), else a `NODE_ACT_API_SEND` of the chunk at `NodeEvent_api_bytes` to the connection, with `last` 1 when `API_STREAM_DONE` is set, else 0. With `API_STREAM_DONE`: a `NODE_ACT_API_CLOSE` after it when `API_STREAM_CLOSE` is set, and the stream ends.
  - Another result: before `API_STREAM_STARTED`, the error 500 to the connection; after it, a `NODE_ACT_API_CLOSE` of the connection (the answer stops short). The stream ends.
- `NODE_EV_WORK_DONE` of `NODE_WORK_API_SUBMIT`: a `NODE_ACT_BYTES_FREE` of the body's id (`data`). With `LANTERN_INVALID_ENCODING`, or another result than `LANTERN_VALID`: the error 400 to the connection `target`. Else, of publishExecutionPayloadBid and submitProposerPreferences: the local messages of its records (Local messages, above). Else, for each operation of the event (the run, below), in order:
  - `LANTERN_VALID`: a `NODE_ACT_BYTES_PUT` of its SSZ bytes to a new id, kept, but an aggregate or a contribution, as a `NodePool` entry of its topic and of the fork of `arg` / 2^16 when the pool has an entry free for it (an attestation with its `data.slot` and committee index from its bytes, and the member of its record; a payload attestation message with its `data.slot`); then with `NODE_FLAG_SUBSCRIBED` the publish of the bytes on its topic (an attestation on beacon_attestation of its subnet); an attester slashing also gets a `NODE_WORK_ATTESTER_SLASHING` of that id with the post-state of the justified root, and a payload attestation message a `NODE_WORK_PTC_MESSAGE` of that id with the post-state of its `data.beacon_block_root` (lantern_node_post_state), with no post-state no work, as one from gossip does. An id no entry keeps and no work reads gets its `NODE_ACT_BYTES_FREE`.
  - A registration of `LANTERN_VALID`: the registration of its validator's `NodeProposer` entry (beacon-api.md, registerValidator). After the last record, with `NODE_FLAG_BUILDER` and one or more: a `NODE_BUILDER_REGISTER` call, its body `[`, for each such record in order the JSON of its `SignedValidatorRegistrationV1` `{"message":{"fee_recipient":"0x…","gas_limit":"…","timestamp":"…","pubkey":"0x…"},"signature":"0x…"}` (lower case hex, decimal in quotes) with `,` between, then `]`.
  - A subscription: with `is_aggregator`, `subnet_until` of compute_subnet_for_attestation(`committees_at_slot`, `slot`, `committee_index`) (phase0 validator.md) takes `slot` + 1 when that is more; a sync subscription: for each index i, `sync_until` of the subnet i / (SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT) takes `until_epoch` when that is more; a proposer preparation: the `NodeProposer` of its `validator_index` takes its `fee_recipient` and the store's epoch + 3 as `until_epoch`, else the first entry whose `until_epoch` is at most the store's epoch, else a new entry while the part has room (its bytes up to `p2p_out`), else none. No bytes are kept.
  - `LANTERN_GOSSIP_REJECT`: a failure, with the operation's place in the body.
  - Another result: nothing.
  - Then the answer (beacon-api.md, the pool POSTs) to the connection, with the answer flags of `arg`: 200, or 400 with the failures.
- The pool: the `NodePool` entries, each a voluntary_exit, proposer_slashing, attester_slashing, bls_to_execution_change, beacon_attestation, sync_committee, payload_attestation_message, execution_payload_bid or proposer_preferences that passed its gossip validation; a new entry takes the first free entry. A `NODE_ACT_BYTES_FREE` of an id a pool entry has as `data` does not go: the entry keeps the bytes until it goes.
  - An attestation, a sync committee message, a payload attestation message, a bid or preferences take a free entry only at an index below 3/4 of the pool's capacity, so that the other operations always have the last quarter.
  - At the quiet point of a head event (above), when `head_root` changes: an attestation entry whose slot's epoch + 1 is below the epoch of the store's slot goes (as at a check that fails, below), and a sync committee message entry whose slot + 1 is below the store's slot (its gossip validation holds for the current slot only), a payload attestation message entry whose slot + 1 is below the store's slot, a bid entry whose slot is below the store's slot, and a preferences entry whose `proposal_slot` is below the store's slot (their gossip validations hold for the current slot only, the next slot for a bid, and a proposal slot not yet started for preferences); then each other entry in `NODE_POOL_KEPT` gets a `NODE_WORK_POOL_CHECK` with the head's post-state as `state_a`, its bytes as `data`, its index as `target` and its topic as `arg`, and takes `NODE_POOL_CHECKING`; with no head post-state, none. An attestation gets no check: its gossip validation holds for its epoch and the next only (`ATTESTATION_PROPAGATION_SLOT_RANGE`, the current or previous epoch), and the pool keeps it that long. A payload attestation message, a bid and preferences get no check either: the pool keeps them only for the slots their gossip validation holds.
  - `NODE_EV_WORK_DONE` of `NODE_WORK_POOL_CHECK`, of the entry at index `target` in `NODE_POOL_CHECKING`: `LANTERN_VALID`, it takes `NODE_POOL_KEPT`; else a `NODE_ACT_BYTES_FREE` of its bytes, and it is free (topic 0).
- The publish of SSZ bytes on a topic, with `NODE_FLAG_SUBSCRIBED` (phase0 `p2p-interface.md`, Topics and messages: the data of a message is the SSZ bytes compressed with Snappy's block format): a `LIBP2P_EVENT_PUBLISH` at the end of `p2p_out`, the topic lantern_gossip_topic of `fork_digest` (of `next_digest` for proposer_preferences while the fork of the store's slot is before gloas and `next_digest` is not 0) and the topic's name, the data snappy_compress of the bytes, and the ID compute_message_id of the fork of the store's slot of that topic and the bytes; none when `p2p_out` has no room for it. libp2p's `LIBP2P_ACTION_PUBLISHED` that answers it changes nothing.
- `NODE_EV_API_SENT` of the connection of a `NodeApi` entry of eventstream: its `sent` is 0. Of another entry without `API_STREAM_BUSY`: a `NODE_WORK_API_CHUNK` of it, and `API_STREAM_BUSY`. Another `NODE_EV_API_SENT` is skipped.
- `NODE_EV_API_CLOSED` of the connection of a `NodeApi` entry: with `API_STREAM_BUSY`, the entry takes `API_STREAM_GONE`; else the stream ends, and a produceBlockV3 entry's draft, engine result, builder answer or bid go with it, and its header call in flight answers no entry. Another is skipped.
- The end of a stream: with `API_STREAM_OWN`, a `NODE_ACT_BYTES_FREE` of its `data`; with `API_STREAM_OWN_STATE`, a `NODE_ACT_STATE_FREE` of its `state`; its entry is free (connection 0), and the api part's count drops past the free entries at its end.
- A `NODE_ACT_BYTES_FREE` of an id that a `NodeApi` entry has as `data` without `API_STREAM_OWN` does not go: the entry takes `API_STREAM_OWN`, and frees the bytes at its end. So with a `NODE_ACT_STATE_FREE` of an id that an entry has as `state` without `API_STREAM_OWN_STATE`: the entry takes `API_STREAM_OWN_STATE`. The node changes no state it keeps, so the entry reads the same state to its end. A produceBlockV3 entry in `NODE_PRODUCE_FOLD` whose `root` is the id (the pool bytes of its fold in flight) takes `API_STREAM_PRODUCE_OWN` instead, and frees them when the fold is done; in another phase `root` holds no id.
- `NODE_EV_API_IDENTITY`: the node's `api_identity` takes the event's `ApiIdentity`.
- `NODE_EV_WORK_DONE` of `NODE_WORK_API_ENCODE`: `LANTERN_VALID`, the response at `NodeEvent_chunk` in a `NODE_ACT_API_SEND` of the connection `target` with `last` 1; another result, the error 500. With `API_ANSWER_CLOSE` in `arg`, a `NODE_ACT_API_CLOSE` after it.
- With `NODE_FLAG_ENGINE`: a `NODE_EV_ENGINE` with arg 1 sets `NODE_FLAG_EL_OFFLINE`; a whole response of lantern_http_parse_response in `engine_in` clears it.
- Reads no beacon state: work on beacon states and stored bytes is a `NODE_ACT_WORK` action.
- Calls `libp2p_step` with the node's libp2p state: first with the libp2p events of the `NODE_EV_P2P` events and the events the node queued, then with the events the node queued in that step, up to `NODE_P2P_ROUNDS` times.
- libp2p's actions go out in a `NODE_ACT_P2P_LIST` action. The shell does its shell requests in order; the node took its application notices.
- Calls the functions of the fork of the block, the attestation, the state or the store's slot it works on: the fork of a slot is the last fork whose epoch in the node's config is at most the slot's epoch.
- After subscribing, skip serving when the stream stride is below 96 bytes. Pass the maximum cursor for that stride to [lantern_node_serve](#function-lantern_node_serve) with each remaining stream suffix. Stop on failure or a missing index.
- For each match, check room for a work action with 4096 bytes left in reserve. If full, report pending work. Check the cursor against the list length in words before reading the next ID. For a valid cursor, enqueue SERVE with the ID, stream handle and encoded method and version, then mark the stream `NODE_STREAM_SERVING`. Resume one row after the match.
- After serving requests, read the store slot with [lantern_node_store_slot](#function-lantern_node_store_slot). Skip voting on failure or slot zero. Use the preceding slot as the inclusive limit for [lantern_node_vote_due](#function-lantern_node_vote_due). Check status and stop on a missing index.
- For each match, check action space with [lantern_node_room](#function-lantern_node_room). If full, report pending work. Otherwise queue a GOSSIP_VOTE with the data ID and message handle via [lantern_node_work](#function-lantern_node_work), mark the row `NODE_MESSAGE_VOTING` and continue at the next row.

### Function never

- Reads a beacon state or keeps an argument's address.
- Makes an OS call.

### Limits

- Stack of its own: 400 bytes on x86-64 (return address included), 384 bytes on ARM64, 400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_step`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node`, `store`, `p2p`, `tick`, `events`, `scratch`, `actions`, `result`.

## Function `lantern_node_run`

One `NODE_ACT_WORK` with its buffers. It writes the `NODE_EV_WORK_DONE` event of the work.

### Signature

```
lantern_node_run(node, store, seen, work, state_a, state_b, state_c, data, settings, scratch, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | `Node` |
| `store` | state | `Store` |
| `seen` | state | `Seen` |
| `work` | input | `NodeAction` of kind `NODE_ACT_WORK` |
| `state_a` | state | `BeaconState`: the buffer of the work's `state_a`, or 0 |
| `state_b` | state | `BeaconState`: the buffer of the work's `state_b`, or 0; for a `NODE_WORK_ARCHIVE_LOAD`, the ByteList of the record of its `NODE_DB_REF`, or 0 |
| `state_c` | state | `BeaconState`: the buffer of the work's `state_c`, or 0 |
| `data` | input | ByteList: the buffer of the work's `data`, or 0 |
| `settings` | input | asm-crypto `KzgSettings`, or 0 |
| `scratch` | scratch | `Scratch` |
| `event` | output | `NodeEvent`: its `size` set by the caller to the bytes of the buffer, `NODE_EV_WORK_DONE_SIZE` or more |

### Returns

- `LANTERN_OK`: `event` holds the work's fields and its `result`.
- `LANTERN_BUFFER_TOO_SMALL`: the store, `state_a`, `scratch`, `seen` or `event` has too little room. Nothing is changed.
- `LANTERN_INVALID_EVENT`: the work is of no kind, or names no `NodeCheckpoint`; a `NODE_WORK_API_ENCODE` of another operation, of a block index past the blocks part, getBlockHeader with neither `data` nor `state_a` or with neither `data` nor a block index, another but getSpec, getDebugChainHeadsV2, getDebugForkChoice and getDebugForkChoiceV2 with no `state_a`; a `NODE_WORK_API_CHUNK` of an index past the api part, of a free entry or one of another operation, with no `data` for getBlockV2 and getStateV2, or with no `state_a` for the validator streams; a `NODE_WORK_API_LOOKUP` with no `state_a`; a `NODE_WORK_API_EVENT` of another topic, of head with no `state_a`, or of finalized_checkpoint with neither `data` nor `state_a`; a `NODE_WORK_API_SUBMIT` of another operation, or with no `state_a` or `data`; a `NODE_WORK_POOL_CHECK` of another topic, or with no `state_a` or `data`.

### Caller must

- On `LANTERN_BUFFER_TOO_SMALL`, grow the store with lantern_store_copy, or `state_a` with lantern_beacon_state_copy, or for a `NODE_WORK_LC_BLOCK` or `NODE_WORK_LC_HEAD` the light client store `state_c` with lantern_lc_store_copy, or `scratch`, or for a SERVE, LC_SERVE, LC_PUBLISH, NEW_PAYLOAD, FORKCHOICE, API_ENCODE, API_CHUNK, API_EVENT, PREPARE_PAYLOAD, GET_PAYLOAD, PRODUCE_BID, PRODUCE_BLOCK, PUBLISH_DECODE, PUBLISH_CHECK or PUBLISH_SIDECAR work, or a GOSSIP work of a local message, `event`, then call again.
- Give a `NODE_WORK_ARCHIVE_LOAD` whose `state_b` is a `NODE_DB_REF` the record's ByteList as `state_b`, as a `data` of a `NODE_DB_REF` gets it.
- Give a `NODE_WORK_PUBLISH_DECODE` or `NODE_WORK_PUBLISH_CHECK`, a `NODE_WORK_PRODUCE_CHECK` with `data` (the SSZ bytes of a `BuilderConfig` are fewer than its JSON's), and a `NODE_WORK_GOSSIP` of a local message (its `target` has bit 63), an `event` with room for `NodeEvent_chunk` + 24 + the bytes of `data`; a `NODE_WORK_PUBLISH_CHECK` of a blinded block (`arg` bit 8) one with room for `NodeEvent_chunk` + 24 + 4 times them + 4096 + `JSON_CURSOR_SIZE` (its JSON, and the cursor at the event's end): the check changes `state_a`, so it asks for the room before it starts.

### Function does

- `NODE_WORK_IMPORT_BLOCK`: lantern_node_import of the fork of the block's slot, with `BlockOptions` of `PAYLOAD_STATUS_VALID` (`PAYLOAD_STATUS_NOT_VALIDATED` with `NODE_FLAG_OPTIMISTIC`; the block's `payload_status` with `NODE_FLAG_ENGINE`), the block's `data_available`, and `slots_done` 1 when `state_a` is at the block's slot and that slot is the first of its fork. `LANTERN_NEED_JUSTIFIED_STATE` becomes the result. A `state_a` whose slot's fork is not that of the block's slot gives the result `LANTERN_INVALID_SLOT`.
- `NODE_WORK_SLOTS`: lantern_process_slots of the fork of the slot of `state_a`, of `state_a` to the slot `arg`.
- `NODE_WORK_REPLAY`: lantern_node_replay of the fork of the block's slot, of the block in `data` (its bytes, or a `NODE_DB_REF`) on `state_a`; a `state_a` whose slot's fork is not the block's gives `LANTERN_INVALID_SLOT`.
- `NODE_WORK_ARCHIVE_LOAD`: the state of a `Db` state record (db.md) into `state_a`. Its bytes: those of `data`, a full state, or with `state_b` the patch of the full state's bytes in `state_b` by the diff in `data` (lantern_db_state_patch, in `scratch`). The state: of the fork of the slot at bytes 40 to 47, decoded as lantern_node_anchor_block decodes its state, with the room of `state_a`. The result: `LANTERN_VALID`; `LANTERN_INVALID_ENCODING` for a diff that breaks a rule or bytes of no state of that fork; `LANTERN_BUFFER_TOO_SMALL` is the status, for a short `state_a` or `scratch`.
- `NODE_WORK_UPGRADE`: lantern_node_upgrade of the fork `arg`, of `state_a` into `state_b`, with a `StateRoom` of 1024 validators, 2048 eth1_data_votes, 64 historical_summaries, 1024 pending_deposits, 64 pending_partial_withdrawals, 64 pending_consolidations, 4 historical_roots, 4096 pending_attestations, 1024 builders and 1024 builder_pending_withdrawals, as the binary's anchor has, and the node's config. A fork `arg` outside altair to gloas, or a `state_a` not at that fork's first slot, gives the result `LANTERN_INVALID_SLOT`.
- `NODE_WORK_JUSTIFIED_STATE`: lantern_store_justified_checkpoint_state with `state_a`.
- `NODE_WORK_TARGET_STATE`: lantern_store_target_checkpoint_state of `state_a` to the `NodeCheckpoint` at index `target`.
- `NODE_WORK_ATTESTATION`: lantern_node_attestation of the fork of the attestation's slot; `is_from_block` is the work's `arg`.
- `NODE_WORK_GOSSIP_VOTE`: the aggregate of the `SignedAggregateAndProof` in `data` (the message's offset at byte 0, the aggregate's at byte 8 of the message, to the end of the bytes), as a ByteList at the end of `scratch`, then as `NODE_WORK_ATTESTATION` with `is_from_block` 0. Bytes that do not hold it give `LANTERN_INVALID_ENCODING`.
- `NODE_WORK_BLOCK_ATTESTATION` and `NODE_WORK_BLOCK_SLASHING`: the attestation or attester slashing at index `arg` of the body of the `SignedBeaconBlock` in `data`, its SSZ bytes as a ByteList at the end of `scratch`, then as `NODE_WORK_ATTESTATION` with `is_from_block` 1, or as `NODE_WORK_ATTESTER_SLASHING`. The body's attester_slashings and attestations are its fields 4 and 5 in every fork: offsets at bytes 204 and 208 of the body, after randao_reveal, eth1_data and graffiti. An index past the list, or bytes that do not hold it, give `LANTERN_INVALID_ENCODING`.
- `NODE_WORK_IMPORT_BLOCK` of a valid block: the counts of its body's attestations at `NodeEvent_index` and attester slashings at `NodeEvent_root`.
- `NODE_WORK_IMPORT_ENVELOPE` (gloas): lantern_node_import_envelope of gloas with the `SignedExecutionPayloadEnvelope` in `data`, the block's post-state `state_a`, and options of the payload status `arg` and the `data_available` of the `NodeBlock` at `target`. A `state_a` whose slot's fork is before gloas gives the result `LANTERN_INVALID_SLOT`.
- `NODE_WORK_PTC_MESSAGE` (gloas): lantern_node_ptc_message of gloas with the `PayloadAttestationMessage` in `data` and its block's post-state `state_a`; `LANTERN_INVALID_SLOT` as for `NODE_WORK_IMPORT_ENVELOPE`.
- `NODE_WORK_LC_BLOCK`: lantern_lc_on_block of the `LcStore` `state_c` with the node's config, `state_a`, `data` and the `StateCache` of the node's config (the import's state root check brings it up to `state_a`, so the branches need few hashes); its status but `LANTERN_BUFFER_TOO_SMALL` is the result. No `state_a`, `data` or `state_c`: `LANTERN_INVALID_EVENT`.
- `NODE_WORK_LC_HEAD`: lantern_lc_on_head of the `LcStore` `state_c` with the node's config, `head_root` and the store's finalized checkpoint; its status but `LANTERN_BUFFER_TOO_SMALL` is the result. Then, with a latest finality update in the store: its `finalized_header.beacon.slot` at `NodeEvent_index`, and at `NodeEvent_root` its `attested_header.beacon.slot`, then 1 when its participants times 3 are at least `SYNC_COMMITTEE_SIZE` times 2 (the supermajority of is_better_update), then 1, then its `signature_slot`; else zero. No `state_c`: `LANTERN_INVALID_EVENT`.
- `NODE_WORK_ATTESTER_SLASHING`: lantern_node_attester_slashing of the fork of the store's slot; a state whose slot's fork is another gives the result `LANTERN_GOSSIP_IGNORE`. With no `state_a` (the justified root had no post-state when the work went), it and `NODE_WORK_BLOCK_SLASHING` give the result `LANTERN_NEED_JUSTIFIED_STATE`, and the store does not change.
- `NODE_WORK_LC_SERVE`: the response of the light client method `arg` from the `LcStore` `state_c`, as a ByteList at `NodeEvent_chunk` of the event, each chunk by lantern_reqresp_write_chunk with the context bytes compute_fork_digest of the epoch of the object's `attested_header.beacon.slot` (a bootstrap's `header.beacon.slot`), the node's `genesis_validators_root` and config: GetLightClientBootstrap, the bootstrap of the root in `data` (lantern_lc_read); GetLightClientFinalityUpdate and GetLightClientOptimisticUpdate, the latest; LightClientUpdatesByRange, the best update of each period from `start_period`, at most the lower of `count` and `MAX_REQUEST_LIGHT_CLIENT_UPDATES`, from the first it holds to the first period of none. With no bootstrap, finality or optimistic update: one chunk of result 3 (ResourceUnavailable) and no payload. The event's `size` then covers the bytes.
- `NODE_WORK_LC_PUBLISH`: lantern_lc_read of the `LcStore` `state_c` of the kind of the topic `arg` (light_client_finality_update `LC_OBJECT_FINALITY_UPDATE`, light_client_optimistic_update `LC_OBJECT_OPTIMISTIC_UPDATE`), as a ByteList at `NodeEvent_chunk` of the event, and the latest update's fields as `NODE_WORK_LC_HEAD` gives them. The result: `LANTERN_VALID`; `LANTERN_GOSSIP_IGNORE` with no update, or when compute_fork_digest of the object's fork for the epoch of its `attested_header.beacon.slot` is not `fork_digest` (the `ForkDigest` context of the topics). The event's `size` then covers the bytes. Another topic or no `state_c`: `LANTERN_INVALID_EVENT`.
- `NODE_WORK_LC_GOSSIP`: the same object, at the end of `scratch`, and the same fields and result, but `LANTERN_GOSSIP_IGNORE` when `data` is not its bytes exactly (the full node's IGNORE check: the update matches the locally computed one), and when `scratch` has no room for the object.
- `NODE_WORK_SERVE`: the response chunk of the block, blob sidecar, column sidecar or envelope in `data`, with lantern_reqresp_write_chunk, as a ByteList at `NodeEvent_chunk` of the event; its context bytes are compute_fork_digest of the epoch of the block's slot (blocks of version 2, and BeaconBlocksByHead), of the sidecar's block header slot (the blob and column methods; the `slot` of a gloas column sidecar), or of the payload's `slot_number`, its block's slot (the envelope methods), none for blocks of version 1. The event's `size` then covers the chunk.
- `NODE_WORK_SYNC_BLOCK`: lantern_node_block_root of the fork of the block's slot, its root at `NodeEvent_root` and its blob count at `NodeEvent_index`.
- `NODE_WORK_BACKFILL`: lantern_node_block_root of the fork of the block's slot, its root at `NodeEvent_root`; then, for `LANTERN_VALID`, lantern_node_backfill of the fork of the slot of `state_a`, of the block in `data` and that root.
- `NODE_WORK_NEW_PAYLOAD`: with no `state_a`, lantern_node_new_payload of the fork of the block's slot (bellatrix to fulu; before bellatrix and from gloas `LANTERN_NO_PAYLOAD`); with `state_a` (gloas), lantern_node_new_payload of gloas of the envelope in `data` with `state_a` its block's post-state (a `state_a` before gloas: `LANTERN_NO_PAYLOAD`). Its request is a ByteList at `NodeEvent_chunk`. The event's `size` then covers it.
- `NODE_WORK_PREPARE_PAYLOAD`: of the fork of the slot of `state_a`: the `proposers` entry of get_beacon_proposer_index of `state_a` whose `until_epoch` is above the epoch of the state's slot, else the result `LANTERN_NO_PAYLOAD`; lantern_get_payload_attributes of `state_a` with its `fee_recipient` and the node's config (gloas: lantern_node_payload_attributes of gloas with the store, `state_a`, `data` and a `NodePrepare` of the head the store's node of `payload_root` with the payload status `PAYLOAD_STATUS_FULL` when `target` has 4, else `PAYLOAD_STATUS_EMPTY`, the proposer's `fee_recipient` and the node's seen); then engine_forkchoiceUpdated with those attributes and the id `arg`, its head the `block_hash` of the store's node of `payload_root` (the state's `latest_execution_payload_header.block_hash`, prepare_execution_payload's `parent_hash`; gloas: lantern_node_el_hash of that node with the `full` of the `NodePrepare`; `LANTERN_INVALID_UNKNOWN_BLOCK` when the store has no such node, `LANTERN_NO_PAYLOAD` when it is zero), its safe and finalized hashes as for `NODE_WORK_FORKCHOICE`, as a ByteList at `NodeEvent_chunk` in an HTTP POST as `NODE_WORK_FORKCHOICE` writes it; the proposer's index at `NodeEvent_index`, and at `NodeEvent_checkpoint` the `full` of the `NodePrepare` in gloas, else 0. With 2 in `target`: after the request's ByteList, at its size rounded up to 8, the text of the payload_attributes event (beacon-api.md, eventstream) as a ByteList, its parent block number and hash from lantern_node_payload_parent of the fork of the state's slot (gloas: the hashes of the request's `ForkchoiceState`). The event's `size` then covers the request and the text. With 1 in `target`, a proposer with no `proposers` entry takes a fee recipient of zero bytes. In gloas, `LANTERN_BUFFER_TOO_SMALL` before lantern_node_payload_attributes when `event` has fewer than `PREPARE_EVENT_ROOM` bytes (`NodeEvent_chunk` + 2 times `FCU_JSON_ATTRIBUTES` + 2048: the request and the text), since that call changes `state_a`.
- `NODE_WORK_GET_PAYLOAD`: lantern_engine_get_payload of the fork of the slot of the `NodeApi` entry at `target` with `payload_id` and the id `arg`, in an HTTP POST as `NODE_WORK_FORKCHOICE` writes it, as a ByteList at `NodeEvent_chunk`.
- `NODE_WORK_PRODUCE_CHECK`: lantern_node_produce_check of the fork of the slot of `state_a`, for the `NodeApi` entry at `target`: get_beacon_proposer_index of the state at `NodeEvent_root`, and at byte 8 of it 1 when the chain is healthy, else 0; with `skip_randao_verification` a `randao_reveal` that is not the point at infinity, else one that fails process_randao's check for that proposer: the result `LANTERN_INVALID_RANDAO_REVEAL` (400). With `data` (produceBlockV4) first lantern_node_builder_config of gloas with `data`, JSON with `arg` 0 and SSZ with `arg` 1, its value at `NodeEvent_chunk`; a body that is no `BuilderConfig`: the result `LANTERN_INVALID_ENCODING` (400).
- `NODE_WORK_ETH1_CHECK`: lantern_node_eth1_check of the fork of the slot of `state_a`: its two u64 at `NodeEvent_index` and `NodeEvent_checkpoint`.
- `NODE_WORK_CUSTODY`: lantern_node_custody of the fork of the slot of `state_a`, with the store's epoch: its count at `NodeEvent_index`.
- `NODE_WORK_RECONSTRUCT`: lantern_node_reconstruct of `data` into the ByteList `state_b` in place, with `settings`; its status for a short `scratch`, else the result.
- `NODE_WORK_PRODUCE_ETH1`: lantern_node_produce_eth1 of the fork of the slot of `state_a`, with the draft `data`, the snapshot `state_b` and the node's config; its status is the result.
- `NODE_WORK_PRODUCE_FOLD`: lantern_node_produce_fold of the fork of the slot of `state_a`, with the node's config: the pool entry `state_b` joins the draft `data` in place when the rules of beacon-api.md take it at `state_a`; `arg` its topic, + 2^8 times its `NodePool` `fork`, + 2^16 times its `member`.
- `NODE_WORK_PRODUCE_BLOCK`: lantern_node_produce_block of the fork of the slot of `state_a`, from the draft `data`, the engine's result `state_b` and the bid `state_c` (a ByteList, or 0; gloas: the envelope of the parent block, or 0), with the request of the entry at `target` and the node's config: the fork's `BeaconBlock`, `BlockContents` or `BlindedBeaconBlock` in SSZ bytes as a ByteList at `NodeEvent_chunk`, execution_payload_value at `NodeEvent_root` (32 bytes), consensus_block_value in Gwei at `NodeEvent_index`, and 1 at `NodeEvent_checkpoint` for a blinded block, else 0.
- `NODE_WORK_PRODUCE_BID`: of the builder's answer `data` (beacon-api.md, produceBlockV3, the builder): lantern_http_parse_response with `eof` 1, its body unchunked at the end of `scratch` (`LANTERN_INVALID_HTTP` when it gives no response); a status other than 200, the result `LANTERN_NO_BID`; the body an object whose first member `version` is a string and whose first member `data` is a value, other members skipped (else `LANTERN_INVALID_JSON`); `version` the name of the fork of the slot of `state_a` (else `LANTERN_INVALID_BID`). Then lantern_node_produce_bid of that fork, of the text of `data`, with the request of the entry at `target` and the node's config: the `SignedBuilderBid` in SSZ bytes as a ByteList at `NodeEvent_chunk`.
- `NODE_WORK_PUBLISH_DECODE`: lantern_node_publish_decode of the fork `arg` & 255, of the body in `data`, JSON or with `arg` bit 8 SSZ, with bit 9 a blinded block, with bit 10 an envelope and bit 11 its Contents: the `SignedBeaconBlock` in SSZ bytes as a ByteList at `NodeEvent_chunk`, its hash_tree_root of the message at `NodeEvent_root`, its slot at `NodeEvent_index`, and the `blobs` of lantern_node_block_root at `NodeEvent_checkpoint` (from deneb the count of its body's `blob_kzg_commitments`, in gloas its bid's). An envelope: the `SignedExecutionPayloadEnvelope` at `NodeEvent_chunk`, its `beacon_block_root` at `NodeEvent_root`, its payload's `slot_number` at `NodeEvent_index`, and the blob count of its Contents at `NodeEvent_checkpoint`. `LANTERN_INVALID_ENCODING` for a body that is no value of the fork's type, or whose counts do not match (beacon-api.md).
- `NODE_WORK_PUBLISH_SIDECARS`: lantern_node_publish_sidecars of the fork of the entry, of the body in `data`, JSON or with `arg` bit 8 SSZ, with bit 12 the gloas `BlockContents` of the produce cache (`json` + 2), into the ByteList `state_b` in place: the sidecars of beacon-api.md, each a ByteList, back to back.
- `NODE_WORK_PUBLISH_CHECK`: lantern_node_publish_check of the fork of the slot of `state_a`: the checks of the level `arg` & 255 (beacon-api.md) of the block `data` and the sidecars `state_b`, with `state_a` the parent's post-state at the slot (process_block runs on it), `state_c` the head's, `seen` and the store, as lantern_node_gossip has them, and with `arg` bit 8 of a blinded block, bit 9 of an envelope (`data` the envelope, `state_a` its block's post-state, not a copy); its result, and with `LANTERN_VALID` the block's bytes as a ByteList at `NodeEvent_chunk`; for a blinded block its JSON there (lantern_node_json of `NODE_JSON_BLINDED_BLOCK`).
- `NODE_WORK_PUBLISH_SIDECAR`: the sidecar `arg` of the sidecars `state_b`, as a ByteList at `NodeEvent_chunk`, its block root at `NodeEvent_root`, its index at `NodeEvent_index` and its slot at `NodeEvent_checkpoint`; `LANTERN_INVALID_EVENT` past the last. With `target` 2^64 - 1, the block root and slot are `recon_root` and `recon_slot` (the reconstruction).
- `NODE_WORK_FORKCHOICE`: engine_forkchoiceUpdated of the fork of the store's slot with the `block_hash` of the store's nodes of `head_root`, the justified checkpoint's root (safe) and the finalized checkpoint's root (lantern_node_el_hash of each: the head's with its payload when `head_status` is `PAYLOAD_STATUS_FULL`, the others without), and in gloas the node's `columns` (engine-api.md, ForkchoiceState), in an HTTP POST to `engine_host` with a JWT of `jwt_secret` and the time `time_ms` / 1000, a ByteList at `NodeEvent_chunk`; `LANTERN_INVALID_UNKNOWN_BLOCK` when the store has no node of one of those roots, `LANTERN_NO_PAYLOAD` before bellatrix or when the head's `block_hash` is zero (no call).
- `NODE_WORK_BLOB`: with `arg` 0, a `BlobSidecar`: lantern_node_blob_sidecar of the fork of its slot when it is deneb or electra; with `arg` 1, a `DataColumnSidecar`: lantern_node_column_sidecar when the fork of its slot is fulu; a gloas `DataColumnSidecar` (its first offset 56): lantern_node_column_sidecar of gloas with `state_a`, when the fork of its slot is gloas or later and `state_a` is not 0. Each with the node's config and `settings`, the root at `NodeEvent_root`; a slot of another fork gives the result `LANTERN_INVALID_ENCODING`.
- `NODE_WORK_GOSSIP`: lantern_node_gossip of the fork of the store's slot, with `seen`, the store, a `NodeGossip` of `time_ms` and the topic and subnet of `arg` (an execution_payload_bid or a proposer_preferences: with `fc_head` the store's node index of `head_root` and `head_status`; a bid: with `state_c` as `envelope`, and no justified state), `state_a` as head, `state_b` as proposer, `state_c` as justified, `settings` and the node's config, its `root` at `NodeEvent_root` and its `index` at `NodeEvent_index`. A proposer or justified state whose slot's fork is not that of the store's slot is passed as 0; a head state whose slot's fork is not that of the store's slot gives the result `LANTERN_GOSSIP_IGNORE`, as at a fork's first slots, before the node imports a block of the new fork. A local message (its `target` has bit 63; lantern_node_step, Local messages): `LANTERN_BUFFER_TOO_SMALL` before the check when `event` has room for fewer than `NodeEvent_chunk` + 24 + the bytes of `data`, to a multiple of 8; of `LANTERN_VALID`, the bytes of `data` in a ByteList at `NodeEvent_chunk`, zero after them to a multiple of 8, the event's `size` covering it.
- `NODE_WORK_API_ENCODE`: the response of the operation in `arg` (beacon-api.md, lantern_node_api_event), with the answer flags and the values of `arg`, as a ByteList at `NodeEvent_chunk` of the event; the event's `size` then covers it.
  - getLightClientBootstrap, getLightClientFinalityUpdate and getLightClientOptimisticUpdate: lantern_lc_read of `state_c` (the bootstrap of the root in `data`, the latest finality or optimistic update) into the end of `scratch`; as JSON, then lantern_node_json of the object's fork into the end of `scratch`, room for 4 times its bytes and 4096. No object: the error 404. No `state_c`, or no root of 32 bytes in `data` for the bootstrap: `LANTERN_INVALID_EVENT`.
  - getLightClientUpdatesByRange: for each period from the first 8 bytes of `data` below the next 8: lantern_lc_read of `state_c` (`LC_OBJECT_UPDATE`) into the end of `scratch`; from the first period with an update, up to the first with none; each as JSON with lantern_node_json of its fork, `NODE_JSON_LC_UPDATE`, into the end of `scratch`, or as SSZ with compute_fork_digest of the fork of its attested slot, the node's `genesis_validators_root` and config. No `state_c`, or `data` of other than 16 bytes: `LANTERN_INVALID_EVENT`.
  - getBlockHeader: the header of the block in `data` with lantern_node_block_header of the fork of its slot; with no `data`, the `latest_block_header` of `state_a`, its `state_root` lantern_state_root of the fork of the state's slot (with the `StateCache` of the node's config) when it is zero, and a zero signature. The root: that of the `NodeBlock` at index `arg` / 2^24 - 1, else lantern_node_block_root of `data`. Bytes that do not hold a block give the result `LANTERN_INVALID_ENCODING`.
  - getStateRoot: lantern_state_root of the fork of the state's slot, with the `StateCache` of the node's config. getStateFork: the state's `fork`. getStateFinalityCheckpoints: lantern_node_state_checkpoints of `state_a`.
  - getStateRandao: lantern_node_randao of the fork of the state's slot, of `state_a` and the u64 at byte 0 of `data`. getEpochSyncCommittees: lantern_node_sync_committee of the fork of the state's slot, of `state_a` and the u64 at byte 0 of `data`, into `scratch`. getProposerLookahead: lantern_node_proposer_lookahead of the fork of the state's slot, of `state_a`; the answer's version the fork of the state's slot. getStatePtc: lantern_node_ptc of the fork of the state's slot, of `state_a`, the u64 at byte 0 of `data` (with `data` 0, the state's slot) and the node's `config`, its `out` 8 + 8 * PTC_SIZE bytes at the end of `scratch`. `LANTERN_NO_STATE_ANSWER` of any of them: the error 400 as the answer. `data` of fewer than 8 bytes gives `LANTERN_INVALID_ENCODING`.
  - getSpec: of the node's config, the preset and the constants (include/api_spec.inc); it reads no state.
  - getDebugChainHeadsV2: of the store's `blocks`, with 2 bits a node in `scratch`: a node is out when its `payload_status` is `PAYLOAD_STATUS_INVALIDATED` or its `parent` is out (a parent comes before its children); a leaf is a node not out that is the `parent` of no node not out. It reads no state.
  - getDebugForkChoice: lantern_node_weights of the fork of the head's slot, of the store, into `scratch`; a status of it but `LANTERN_BUFFER_TOO_SMALL` gives the error 500 as the answer. It reads no state.
  - getDebugForkChoiceV2: as getDebugForkChoice, with `all` 1, 24 bytes a node, and the Node at `ApiView_node`.
  - getProposerDuties: lantern_node_proposers of the fork of the state's slot, of `state_a`, with the node's config.
  - getProposerDutiesV2: as getProposerDuties; then, for an epoch from 1, the dependent root is lantern_get_block_root_at_slot of the fork, of `state_a` at the slot max(the epoch's first slot - `SLOTS_PER_EPOCH` - 1, 0) (beacon-api.md).
  - produceAttestationData: lantern_node_attestation_data of the fork of the state's slot, of `state_a` and the u64 at byte 0 of `data`, with the node's config; `data` of fewer than 8 bytes gives `LANTERN_INVALID_ENCODING`.
  - getAttesterDuties: lantern_node_attester_duties of the fork of the state's slot, of `state_a` and the `ValidatorRef` items of `data`, with the node's config, into `scratch`; then the answer of each item in order.
  - getPtcDuties: lantern_node_ptc_duties, as getAttesterDuties' lantern_node_attester_duties.
  - getSyncCommitteeDuties: lantern_node_sync_committee of the fork of the state's slot, of `state_a` and the epoch of its slot (+ `EPOCHS_PER_SYNC_COMMITTEE_PERIOD` with `API_VALUE_NEXT_PERIOD`), its out at the end of `scratch`; then the answer of each `ValidatorRef` item of `data` in order. `LANTERN_NO_STATE_ANSWER`: the error 400 as the answer.
  - getLiveness: lantern_node_liveness of the fork of the state's slot, of `state_a`, the node's config, `seen`, the `ValidatorRef` items of `data` and the epoch `arg` / 2^24, its out at the end of `scratch`; then the answer of each item in order.
  - getBlockRewards: lantern_node_block_rewards of the fork of the block's slot (the u64 at byte 100 of `data`), of `state_a`, the block in `data`, `state_b`, `state_c` and the node's config, its out at the end of `scratch`; then the answer of its values. getSyncCommitteeRewards: lantern_node_sync_rewards of that fork, of `state_a` and the block in `data`, its out at the end of `scratch`; then the answer of each of its items, with `ValidatorRef` items in `state_b` only of those whose validator one names (beacon-api.md). A status of either but `LANTERN_OK` and `LANTERN_BUFFER_TOO_SMALL` is the result.
  - getStateValidator: the validator of the `ValidatorRef` in `data`, in `state_a`: the one of its index, or the first whose `pubkey` is its public key; with none, the error 404 in place of the response.
  - A `state_a` of these three whose slot is not `arg` / 2^24 gives the result `LANTERN_INVALID_SLOT`: the work that brought it to that slot failed. getLiveness takes `state_a` at its own slot, with the epoch in `arg` / 2^24.
- `NODE_WORK_API_SUBMIT`: the operations of the body in `data` (beacon-api.md, the pool POSTs), as a ByteList at `NodeEvent_chunk` of the event, the event's `size` covering it, and their count at `NodeEvent_index`.
  - The body: lantern_json_decode of the type of the operation `arg` % 2^8, of the fork `arg` / 2^16, into `scratch` (the subscriptions and prepareBeaconProposer: a JSON array of lantern's `BeaconCommitteeSubscription`, `SyncCommitteeSubscription` or `ProposerPreparation`, include/types.inc); for submitPoolBLSToExecutionChange, a JSON array, each item decoded so (from capella; before, the fork has no such type: `LANTERN_INVALID_ENCODING`). A body that is no such text: the result `LANTERN_INVALID_ENCODING`.
  - submitPoolAttestationsV2 and publishAggregateAndProofsV2: with `API_ANSWER_SSZ`, the SSZ list of the body: attestations from electra items of 240 bytes, the size of `SingleAttestation`; attestations before electra, and `SignedAggregateAndProof` items, found by the 4-byte offsets of the list (the first offset, a multiple of 4, gives the count; each at most the next and the body's length). A body that is no such list: `LANTERN_INVALID_ENCODING`. Else a JSON array, each item decoded as `Attestation` before electra and `SingleAttestation` from electra, or as the fork's `SignedAggregateAndProof` (`NODE_JSON_AGGREGATE_AND_PROOF`), `SyncCommitteeMessage` (`NODE_JSON_SYNC_COMMITTEE_MESSAGE`) or `SignedContributionAndProof` (`NODE_JSON_CONTRIBUTION_AND_PROOF`).
  - registerValidator: a JSON array of `SignedValidatorRegistrationV1`, or with `API_ANSWER_SSZ` the SSZ list of them (items of 180 bytes; a length that is no multiple of 180: `LANTERN_INVALID_ENCODING`). One scan of the validators of `state_a` finds each item's `pubkey`, through a table of the items at the end of `scratch` (a `scratch` without room for it: `LANTERN_BUFFER_TOO_SMALL`). Each item's record: `LANTERN_VALID` when it is eligible (beacon-api.md, registerValidator), else `LANTERN_GOSSIP_IGNORE`; its validator index as the second u64 (0 when it has none); then its SSZ bytes, as for an operation.
  - Each operation in order: lantern_node_gossip of the fork `arg` / 2^16, with `seen`, the store, a `NodeGossip` of `time_ms`, the operation's topic and its subnet, `state_a` as head, no proposer or justified state, and the node's config. Its record: the result's code (u64), the subnet + 2^32 times the member (u64; the member at byte 16 of lantern_node_gossip's `root` for a valid attestation, else 0), then a ByteList of its SSZ bytes (offset 24, `size` 24 + the bytes to a multiple of 8, zero bytes after them).
  - The subscriptions (prepareBeaconCommitteeSubnet, prepareSyncCommitteeSubnets) and prepareBeaconProposer: no gossip validation; each record's code is `LANTERN_VALID` and its subnet 0. An item of `BeaconCommitteeSubscription` whose `committees_at_slot` is 0 or above `MAX_COMMITTEES_PER_SLOT`, or whose `committee_index` is not below it, an item of `SyncCommitteeSubscription` with an index not below `SYNC_COMMITTEE_SIZE`, and a `ProposerPreparation` of another size than 28 bytes give the result `LANTERN_INVALID_ENCODING`.
  - The subnet: 0, but for an attestation compute_subnet_for_attestation(get_committee_count_per_slot(`state_a`, `data.target.epoch`), `data.slot`, the committee index: `data.index` before electra, `committee_index` from electra), as phase0 validator.md places it; an item whose bytes do not hold those fields has subnet 0, and its gossip validation rejects it.
  - Before the first: `seen` with fewer free `keys` entries than the operations (sync committee messages: `SYNC_COMMITTEE_SUBNET_COUNT` times their count) gives `LANTERN_BUFFER_TOO_SMALL`, so that no check of a list adds to `seen` before one is short.
- `NODE_WORK_POOL_CHECK`: lantern_node_gossip of the fork of the store's slot of the topic `arg` for the bytes in `data`, as for `NODE_WORK_API_SUBMIT`, with an empty `Seen` at the end of `scratch` (lantern_seen_init of a `SeenRoom` of `keys` the bytes' length / 8 + 1, and no other room): its result's code is the event's result. A `scratch` without room for that `Seen` and `LANTERN_SCRATCH_FIXED` bytes before it, a lantern_node_gossip of `LANTERN_BUFFER_TOO_SMALL`, and a `state_a` of another fork than the store's slot give `LANTERN_GOSSIP_IGNORE`.
- `NODE_WORK_API_EVENT`: the text of the event of the topic `arg` % 2^8 (beacon-api.md, eventstream), `event: <topic>` LF `data: <JSON>` LF LF, as a ByteList at `NodeEvent_chunk` of the event; the event's `size` then covers it.
  - blob_sidecar and data_column_sidecar: from the sidecar's bytes in `data`: `block_root` lantern_node_sidecar_root of the fork `arg` / 2^16, `index` and the header's `slot` from the bytes; for blob_sidecar `kzg_commitment` and `versioned_hash` (0x01, then the last 31 bytes of crypto_sha256 of the commitment); for data_column_sidecar each commitment of `kzg_commitments`; a gloas data_column_sidecar: `block_root` its `beacon_block_root`, then `index` and `slot`. Bytes of no sidecar of the fork give the result `LANTERN_INVALID_ENCODING`.
  - execution_payload, execution_payload_gossip and execution_payload_available: lantern_api_envelope_event_text of the envelope's bytes in `data` and the values `arg` / 2^8 % 2^8.
  - chain_reorg: `slot`, `new_head_block` and `new_head_state` from lantern_node_event_roots of `state_a`; `old_head_block` lantern_node_block_root of `data` and `old_head_state` its message's `state_root`; `depth` `arg` / 2^16.
  - The operation topics: the JSON of lantern_node_json of the fork `arg` / 2^16, of `data` and the kind of the topic: `NODE_JSON_ATTESTATION`, `NODE_JSON_SINGLE_ATTESTATION`, `NODE_JSON_EXIT`, `NODE_JSON_BLS_CHANGE`, `NODE_JSON_PROPOSER_SLASHING`, `NODE_JSON_ATTESTER_SLASHING`, `NODE_JSON_CONTRIBUTION_AND_PROOF`, `NODE_JSON_PAYLOAD_ATTESTATION_MESSAGE`, `NODE_JSON_EXECUTION_PAYLOAD_BID` or `NODE_JSON_PROPOSER_PREFERENCES`, with a `JsonCursor` in `scratch`; the last three in `{"version":"<fork>","data":…}`. A status of it but `LANTERN_OK` and `LANTERN_BUFFER_TOO_SMALL` gives the result `LANTERN_INVALID_ENCODING`.
  - light_client_finality_update and light_client_optimistic_update: `{"version":"<fork>","data":<data>}` of lantern_lc_read of `state_c` (`LC_OBJECT_FINALITY_UPDATE`, `LC_OBJECT_OPTIMISTIC_UPDATE`), the data the JSON of its bytes by lantern_node_json of its fork (`NODE_JSON_LC_FINALITY_UPDATE`, `NODE_JSON_LC_OPTIMISTIC_UPDATE`), in `scratch`. No update gives the result `LANTERN_NO_STATE_ANSWER`.
  - head: lantern_node_event_roots of the fork of the slot of `state_a`, with the node's config: `block`, `state` and the two dependent roots; `slot` the state's; `epoch_transition` and `execution_optimistic` from `arg` / 2^8 (1 and 2).
  - finalized_checkpoint: with `data`, the block's root by lantern_node_block_root of the fork of its slot and its message's `state_root`; else the block root and state root of lantern_node_event_roots of `state_a`. `epoch` `arg` / 2^16; `execution_optimistic` from `arg` / 2^8 % 2^8 (2). Bytes that do not hold a block give `LANTERN_INVALID_ENCODING`.
- `NODE_WORK_API_LOOKUP`: the slot whose state on the chain of `state_a` has the root in the first 32 bytes of the `cursor` of the `NodeApi` entry at index `arg`, at `NodeEvent_index`: the slot of `state_a` when it is lantern_state_root of the fork of its slot (with the `StateCache` of the node's config), else the slot s below it, at most `SLOTS_PER_HISTORICAL_ROOT` below, whose entry s % `SLOTS_PER_HISTORICAL_ROOT` of its `state_roots` it is, the highest; else 2^64 - 1. An index past the api part, or of an entry without `API_STREAM_LOOKUP`, gives 2^64 - 1.
- `NODE_WORK_API_CHUNK`: the next chunk of the answer of the `NodeApi` entry at index `arg` (beacon-api.md, lantern_node_api_event, the streamed answers), from the SSZ bytes in `data`, at `NodeEvent_api` of the event: the entry's `sent` and `flags` and its `cursor` after the chunk, then a ByteList of the chunk's bytes at `NodeEvent_api_bytes`, offset 24; the event's `size` then covers it.
  - A chunk is at most `NODE_API_CHUNK` (65536) bytes, and at most the room of the event after the ByteList's header. With less than `NODE_API_FIRST_ROOM` (1024) bytes of room for the first chunk, or 64 for a later one (1024 for a validator stream, which writes an item in each chunk): `LANTERN_BUFFER_TOO_SMALL`.
  - The first chunk, without `API_STREAM_STARTED`: the head of the answer, then as much of the body as fits; it sets `API_STREAM_STARTED`. A later chunk goes on with the body.
  - `data` of no bytes, or whose slot is not the entry's `slot` (a state's u64 at byte 40, a `SignedBeaconBlock`'s at byte 100, a `SignedExecutionPayloadEnvelope`'s its payload's `slot_number` at byte `NODE_ENVELOPE_SLOT_END` - 8, an `ExecutionPayloadEnvelope`'s at byte `NODE_ENVELOPE_SLOT_END` - 108; of produceBlockV3 a `BeaconBlock`'s at byte 0, and from deneb at the offset in the first 4 bytes of the `BlockContents`, and with `API_STREAM_PRODUCE_BLINDED` a `BlindedBeaconBlock`'s at byte 0; of produceBlockV4 with `API_STREAM_PRODUCE_INCLUDED` at the offset in the first 4 bytes of the gloas `BlockContents`, else a `BeaconBlock`'s at byte 0), gives the result `LANTERN_INVALID_ENCODING`.
  - The pending streams: the items of lantern_node_pending of the fork `fork` of `state_a` (`kind` lantern_api_pending_kind: 0 for getPendingDeposits, 1 getPendingPartialWithdrawals, 2 getPendingConsolidations, 3 getBuilderPendingPayments, 4 getBuilderPendingWithdrawals). JSON: the head and `{"version":"<fork>","execution_optimistic":…,"finalized":…,"data":[`, then from the index at byte 0 of the cursor (`position`) the JSON of each item as many as fit, with `,` between, then `]}`; `position` then the next index. SSZ: the items' bytes, as the SSZ bytes of a getStateV2 (their count times their size is the `Content-Length`), from `sent`. A `state_a` whose slot is not the entry's gives the result `LANTERN_INVALID_SLOT`, and `LANTERN_NO_STATE_ANSWER` of lantern_node_pending the result `LANTERN_INVALID_ENCODING`.
  - The validator streams: the items of the validators of `state_a` from the index at byte 0 of the cursor (`position`), with the status bits at byte 8 of it and the `ValidatorRef` items of `data` (none with `data` 0), as many as fit; `position` then the next index. A `state_a` whose slot is not the entry's gives the result `LANTERN_INVALID_SLOT`.
  - Their `scratch`: 8 bytes for every 64 validators, a bit for each that the items name; with public keys among the items, 8 bytes more for each slot of a table of the keys, the least power of two at least twice their count.
  - getStateBuilders: as the validator streams, of the builders of lantern_node_builders of the entry's fork of `state_a` (lantern_api_builders_json), each with its status at the state's finalized epoch; its `scratch` as theirs, with builders in place of validators. Each chunk uses the live state and scratch for this entry. The builder cursor keeps offsets into those extents across chunks.
  - getEpochCommittees: the committees of `state_a` (lantern_get_beacon_committee of the fork of the state's slot, with the node's `CommitteeCache`) from the slot at byte 0 of the cursor and the index at byte 8, and within a committee from the member at byte 16, as many as fit; get_committee_count_per_slot of the epoch at byte 56. In the first chunk, an `index` at or past that count gives the error 400 as the whole answer. Its `scratch`: a list of (validators / (SLOTS_PER_EPOCH * the count) + 1) u64, then that of lantern_get_beacon_committee.
  - The sidecar streams: as JSON, the head and `{"version":"<fork>","execution_optimistic":…,"finalized":…,"data":[`, the fork `fork`; then, with `data`, the JSON of its bytes by lantern_node_json of the fork `fork`, `NODE_JSON_BLOB_SIDECAR` or `NODE_JSON_DATA_COLUMN_SIDECAR`, from `cursor`, after `,` when `API_STREAM_ITEMS` is set and the cursor is at its start; once it is whole, `API_STREAM_ITEMS` and `API_STREAM_ITEM_DONE`. With `data` 0: `]}`. As SSZ, the head, then the bytes of `data` from `sent`; at their end `API_STREAM_ITEM_DONE`; with `data` 0, nothing more. The answer, whole after the first chunk or not, as a JSON answer; a chunk holds one sidecar at most.
  - The blob stream: as JSON, the head and `{"execution_optimistic":…,"finalized":…,"data":[`, with no `Eth-Consensus-Version`; as SSZ, the head. With `data` 0: as JSON `]}`, as SSZ nothing more, and `API_STREAM_DONE`. `state_a`: the versioned hashes (Root items of a ByteList), or 0 for every blob. A blob starts with `,` when `API_STREAM_ITEMS` is set, then `"0x`, as JSON; its bytes follow, as lower case hex as JSON; as JSON `"` follows its last byte; at its end, `API_STREAM_ITEMS`.
    - Deneb and electra: `data` a `BlobSidecar`. At `sent` 0, with `state_a`, when lantern_kzg_commitment_to_versioned_hash of its `kzg_commitment` is none of the items: no bytes, and `API_STREAM_ITEM_DONE`. Else its `blob` from `sent`, as many bytes as fit; at its end `API_STREAM_ITEM_DONE`.
    - Fulu: `data` a `DataColumnSidecar`, b `filter_slot`, c `member`. At c 0 and `sent` 0: b at or past the count of its `kzg_commitments`, the answer's end, as with `data` 0; with `state_a`, when the versioned hash of commitment b is none of the items, no bytes, `API_STREAM_ITEM_DONE` and `API_STREAM_BLOB_SKIP`. Else cell b of its `column` from `sent`, as many bytes as fit; at its end `API_STREAM_ITEM_DONE`. Cells 0 to `NUMBER_OF_COLUMNS` / 2 - 1 in turn are the blob (beacon-api.md, getBlobs). A b past the cells of `column` gives the result `LANTERN_INVALID_ENCODING`.
    - A first chunk with the whole answer has `Content-Length`; else the coding of the sidecar streams. A chunk holds the bytes of one sidecar at most.
  - getBlockHeaders: the head and `{"execution_optimistic":…,"finalized":…,"data":[`, the flags of the entry; then, with `data` or `state_a`, the item `{"root":…,"canonical":…,"header":…}` after `,` when `API_STREAM_ITEMS` is set, its root at byte 0 of `cursor`, `canonical` `member`, and the header as getBlockHeader's of `data`, else of `state_a`, at the end of `scratch`; then `API_STREAM_ITEMS` and `API_STREAM_ITEM_DONE` in the event. With neither: `]}`, and `API_STREAM_DONE`. A chunk holds one item at most.
  - The pool streams: the head and `{"data":[` (getPoolAttesterSlashingsV2, getPoolAttestationsV2 and getProposerPreferences: `{"version":"<fork>","data":[`, the fork `fork`); then, with `data`, the JSON of the bytes of the pool entry at `slot` by lantern_node_json of the entry's fork (`sent`) and the kind of the GET's topic, from `cursor`, after `,` when `API_STREAM_ITEMS` is set; once it is whole, `API_STREAM_ITEMS` and `API_STREAM_ITEM_DONE` in the event. With `data` 0: `]}`, and `API_STREAM_DONE`. A chunk holds the JSON of one entry at most.
  - A pool stream with `API_STREAM_SSZ` (getProposerPreferences): the head, then with `data` the bytes of the pool entry at `slot` from the count in the first word of `cursor`, as many as the chunk holds, the count after them; once it is the bytes' length, `API_STREAM_ITEMS` and `API_STREAM_ITEM_DONE` in the event. With `data` 0: no bytes, and `API_STREAM_DONE`. The answer has `Content-Length` when its first chunk is the whole answer; else it is chunked, or for HTTP/1.0 ends with the connection's close.
  - getPoolAttestationsV2, an entry of a fork from electra: its bytes are a `SingleAttestation`, and the JSON is that of the electra `Attestation` of it, written at the end of `scratch` (`NODE_POOL_ATTESTATION_ROOM`, 1024 bytes): `aggregation_bits` of the committee's length (`member` / 2^16) with the bit at the attester's place (`member` % 2^16), its `data` and `signature`, and `committee_bits` with the bit of its `committee_index`, as the spec's aggregation of a single attester gives it. Bytes that are no `SingleAttestation`, a member of a place not below the length or of a length above `MAX_VALIDATORS_PER_COMMITTEE`, and a `committee_index` not below `MAX_COMMITTEES_PER_SLOT` give the result `LANTERN_INVALID_ENCODING`.
  - SSZ: the bytes of `data` from `sent`; `sent` counts them.
  - JSON: the body's start, then lantern_json_encode_ssz of `cursor` (lantern_node_json of the fork of the entry, `SignedBeaconBlock` for getBlockV2, `SignedExecutionPayloadEnvelope` (`NODE_JSON_ENVELOPE`) for getSignedExecutionPayloadEnvelope, `ExecutionPayloadEnvelope` (`NODE_JSON_EXECUTION_PAYLOAD_ENVELOPE`) for getExecutionPayloadEnvelope and `BeaconState` for getStateV2), then `}` once the cursor is whole. getBlindedBlock: lantern_node_blinded_block of the fork of the entry, of `data`, into a ByteList at the end of `scratch` with room for the bytes of `data` + 1024 (a header's SSZ bytes, at most 616, are at most 108 more than its payload's), then its SSZ bytes, or its JSON by lantern_node_json of `NODE_JSON_BLINDED_BLOCK`, as the bytes of getBlockV2; each chunk makes it again from `data`. getBlockAttestationsV2: the fork's `Attestations` (`NODE_JSON_ATTESTATIONS`) of the bytes of the body's `attestations` in `data`, the same in every fork: the message from the 4-byte offset at byte 0, its body from the offset at byte 80 of the message, the list from the offset at byte 208 of the body to the offset at byte 212 (`deposits`), its bytes copied into a ByteList at the end of `scratch`. Offsets past the bytes or out of order give the result `LANTERN_INVALID_ENCODING`; a `scratch` without room for that ByteList, `LANTERN_BUFFER_TOO_SMALL`. A first chunk that holds the whole body has `Content-Length`; else, with `API_STREAM_HTTP10`, it sets `API_STREAM_CLOSE`, and else `API_STREAM_CHUNKED`, and each chunk then holds the body's bytes in one chunk of RFC 9112 section 7.1, the last also `0` CRLF CRLF.
  - produceBlockV3: the JSON of lantern_node_json of `NODE_JSON_BEACON_BLOCK`, from deneb `NODE_JSON_BLOCK_CONTENTS`, and with `API_STREAM_PRODUCE_BLINDED` `NODE_JSON_BLINDED_BEACON_BLOCK`; the head's fields and the body's start of beacon-api.md, `true` for the blinded block.
  - produceBlockV4: the JSON of `NODE_JSON_BLOCK_CONTENTS` with `API_STREAM_PRODUCE_INCLUDED`, else of `NODE_JSON_BEACON_BLOCK`; the head's fields and the body's start of beacon-api.md.
  - The chunk that ends the body sets `API_STREAM_DONE`.
  - getAggregatedAttestationV2: the room of a pool stream's chunk. The aggregate in `cursor`: the root at byte 0, the count at 32, the committee length at 40, `data` at 48, `signature` at 176, the bits from 272.
  - With `API_STREAM_FOLD` and `data`: no bytes, and `API_STREAM_ITEM_DONE`. `data` is the pool entry's: of the fork `sent` from electra a `SingleAttestation` (240 bytes) with its place `member` % 2^16 and its committee's length `member` / 2^16, before electra an `Attestation` (the offset 228, at most 228 + MAX_VALIDATORS_PER_COMMITTEE / 8 + 1 bytes) with its first bit set as its place and its bits' length. The entry joins when lantern_node_data_root of the fork `fork` of its `data` is the root, and, after the first, its length is the aggregate's and its place's bit is clear: the first gives the length, `data` and `signature`; a later one's signature is added by crypto_bls_aggregate of a `BlsSignatureList` of the two at the end of `scratch`. Its place's bit is set and the count goes up. Bytes that are no such attestation, a length above `MAX_VALIDATORS_PER_COMMITTEE`, a place not below the length, and a signature crypto_bls_aggregate rejects give the result `LANTERN_INVALID_ENCODING`.
  - With `API_STREAM_FOLD` and `data` 0: a count of 0, the error 404; `API_STREAM_OPTIMISTIC`, the error 503; each as the whole answer, with `API_STREAM_DONE`. Else the chunk's bytes are the SSZ bytes of the `Attestation` of the fork `fork`: `aggregation_bits` of the length with the aggregate's bits, `data`, `signature`, from electra `committee_bits` with the bit of `filter_index` (one not below `MAX_COMMITTEES_PER_SLOT` gives the result `LANTERN_INVALID_ENCODING`); they fit the first chunk's room (the build checks it).
  - produceSyncCommitteeContribution, with `API_STREAM_FOLD` and `data`: no bytes, and `API_STREAM_ITEM_DONE`. `data` is a `SyncCommitteeMessage` (144 bytes) whose `beacon_block_root` is that at byte 0 of `cursor`: its places in the subcommittee `filter_index` (lantern_node_sync_positions of the fork `fork` of `state_a`, its `slot` and its `validator_index`), when none is set in the bits at byte 144 of `cursor`, are set there, and for each its `signature` joins the one at byte 48 (the first is copied, a later one added by crypto_bls_aggregate of a `BlsSignatureList` of the two at the end of `scratch`); byte 32 counts the places. Bytes of another size, no `state_a`, and a signature crypto_bls_aggregate rejects give the result `LANTERN_INVALID_ENCODING`. With `data` 0, as for getAggregatedAttestationV2, the bytes of the `SyncCommitteeContribution`: `slot` `filter_slot`, the root, `subcommittee_index` `filter_index`, the bits, the signature.
  - getPoolPayloadAttestations: every chunk has the room of a pool stream's first chunk. It folds in passes, each over the pool's entries from the first, one item for each pass. The pass in `cursor`: the target `PayloadAttestationData` at byte 0, the flags at 48 (bit 0 a target, bit 1 a next, bit 2 the last pass), the next at 56, the count at 104, the bits from 112, `signature` at 176.
  - getPoolPayloadAttestations with `data`: no bytes, and `API_STREAM_ITEM_DONE`. `data` is a `PayloadAttestationMessage` (146 bytes). With get_ptc of `state_a` at its `data.slot` (lantern_node_ptc of the fork of the state's slot) at `scratch` + 8, one of a slot it does not give, or whose `validator_index` is at no position of it, is left out. With the target and a `data` equal to it: each position of its `validator_index` not set in the bits is set there, and for each its `signature` joins the one at 176 (the first is copied, a later one added by crypto_bls_aggregate of a `BlsSignatureList` of the two at the end of `scratch`); the count goes up once for each. With no target or a `data` above it, in the order of `slot`, the bytes of `beacon_block_root`, `payload_present` and `blob_data_available` (lantern_api_ptc_cmp): it becomes the next when there is none or it is below the next. Bytes of another size, no `state_a`, and a signature crypto_bls_aggregate rejects give the result `LANTERN_INVALID_ENCODING`.
  - getPoolPayloadAttestations with `data` 0, a pass's end: with a count, the item, the SSZ bytes of the `PayloadAttestation` of the bits, the target and the signature, in a ByteList at the end of `scratch` after a zero JsonCursor; then the next becomes the target, or with none the pass is the last; the rest of the fold is zero. As JSON the first chunk has the head and `{"version":"<fork>","data":[`, the fork `fork`; as SSZ, the head. Then the item: as SSZ its bytes; as JSON after `,` when `API_STREAM_ITEMS` is set, its JSON by lantern_node_json of the fork `fork` and `NODE_JSON_PAYLOAD_ATTESTATION`, then `API_STREAM_ITEMS`. After the last pass, as JSON `]}`, and `API_STREAM_DONE`. A pass with no item that is not the last gives no bytes. The answer, whole after the first chunk or not, as a JSON answer; the first chunk's room holds the head and an item as JSON (the build checks it).
  - Without `API_STREAM_FOLD`: the answer from `data`, as getBlockV2's: as SSZ its bytes with `Content-Length`; as JSON the head and `{"version":"<fork>","data":`, the JSON by lantern_node_json of the fork `fork` and `NODE_JSON_ATTESTATION` from `cursor`, and `}`; produceSyncCommitteeContribution: `{"data":`, `NODE_JSON_SYNC_CONTRIBUTION`, and no `Eth-Consensus-Version`. `data` 0 gives the result `LANTERN_INVALID_ENCODING`.
- Bytes too short for their type give the result `LANTERN_INVALID_ENCODING`.
- On a successful block import, obtain both list-reader results from [lantern_node_body_item](#function-lantern_node_body_item). Pass the slashing and attestation results and the event view at `NodeEvent_root` to [lantern_node_vote_counts](#function-lantern_node_vote_counts) and propagate its status.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 448 bytes on x86-64 (return address included), 448 bytes on ARM64, 432 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_run`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node`, `store`, `seen`, `work`, `state_a`, `state_b`, `state_c`, `data`, `settings`, `scratch`, `event`.

## Function `lantern_node_protocols`

The protocol IDs of every req/resp method and version of [req-resp.md](req-resp.md), by method, then by version: the protocol list of the node's libp2p config. A `STREAM_INBOUND` names its protocol by its index here.

### Signature

```
lantern_node_protocols(out, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | ByteList of asm-libp2p `ProtocolEntry` values, its `size` set |
| `count` | output | u64 |

### Returns

- `LANTERN_OK`: `out` holds the entries and `count` their number.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer entries.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 288 bytes on x86-64 (return address included), 288 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_protocols`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `out`, `count`.

## Function `lantern_node_import`

Decodes a `SignedBeaconBlock` with the fork's types, then lantern_on_block.

### Signature

```
lantern_node_import(store, node, data, state, options, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `node` | input | `Node` |
| `data` | input | ByteList: the block's SSZ bytes |
| `state` | state | `BeaconState`: a copy of the parent's post-state |
| `options` | input | The first 40 bytes of a [`BlockOptions`](fork-choice.md#type-blockoptions): `payload_status`, `data_available`, `slots_done` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is that of lantern_on_block, or `LANTERN_INVALID_ENCODING` when `data` is no `SignedBeaconBlock`.
- `LANTERN_BUFFER_TOO_SMALL` and `LANTERN_NEED_JUSTIFIED_STATE`: as lantern_on_block, or `scratch` cannot hold the decoded block.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Decodes into the end of `scratch` and passes the rest to lantern_on_block; the scratch `size` is restored on return.
- Passes lantern_on_block a `BlockOptions` of its own: the 40 bytes of `options`, then the PowBlocks.
- Bellatrix: `has_pow_block`, `has_pow_parent` and the PowBlocks from the node's `PowBlock` entries; other forks: `has_pow_block` and `has_pow_parent` 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 400 bytes on x86-64 (return address included), 400 bytes on ARM64, 400 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_import` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_import` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `node`, `data`, `state`, `options`, `scratch`, `result`.

## Function `lantern_node_import_envelope`

Decodes a `SignedExecutionPayloadEnvelope`, then lantern_on_execution_payload_envelope.

### Signature

```
lantern_node_import_envelope(store, data, state, options, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `data` | input | ByteList: the `SignedExecutionPayloadEnvelope`'s SSZ bytes |
| `state` | input | `BeaconState`: the post-state of the envelope's block |
| `options` | input | The first 16 bytes of a [`BlockOptions`](fork-choice.md#type-blockoptions): `payload_status`, `data_available` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is that of lantern_on_execution_payload_envelope, or `LANTERN_INVALID_ENCODING` when `data` is no `SignedExecutionPayloadEnvelope`.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_on_execution_payload_envelope, or `scratch` cannot hold the decoded envelope.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Decodes into the end of `scratch` and passes the rest to lantern_on_execution_payload_envelope with `options`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_import_envelope` in the object of gloas, with `_` before it on macOS; `lantern_node_import_envelope` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `data`, `state`, `options`, `scratch`, `result`.

## Function `lantern_node_ptc_message`

Decodes a `PayloadAttestationMessage` from the wire, then lantern_on_payload_attestation_message.

### Signature

```
lantern_node_ptc_message(store, data, state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `data` | input | ByteList: the `PayloadAttestationMessage`'s SSZ bytes |
| `state` | input | `BeaconState`: the post-state of the message's block |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is that of lantern_on_payload_attestation_message, or `LANTERN_INVALID_ENCODING` when `data` is no `PayloadAttestationMessage`.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_on_payload_attestation_message, or `scratch` cannot hold the decoded message.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Decodes into the end of `scratch` and passes the rest to lantern_on_payload_attestation_message with `is_from_block` 0; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_ptc_message` in the object of gloas, with `_` before it on macOS; `lantern_node_ptc_message` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `data`, `state`, `scratch`, `result`.

## Function `lantern_node_payload_attributes`

The `PayloadAttributes` of prepare_execution_payload of gloas `validator.md`, for a state at the slot of the block to propose, with the proposer's preferences from the node's seen.

### Signature

```
lantern_node_payload_attributes(store, prepare, state, data, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | `Store` |
| `prepare` | state | `NodePrepare` |
| `state` | state | `BeaconState`: a copy of the head's post-state at the slot of the block to propose; the call changes it |
| `data` | input | ByteList: the SSZ bytes of the `SignedExecutionPayloadEnvelope` of the head's block, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | `PayloadAttributes` (engine-api.md), `PAYLOAD_ATTRIBUTES_ROOM` bytes |

### Returns

- `LANTERN_OK`: `out` holds the attributes, and `prepare` its outputs.
- `LANTERN_INVALID_UNKNOWN_BLOCK`: the head builds on its payload and `data` is 0.
- `LANTERN_INVALID_ENCODING`: `data` is no `SignedExecutionPayloadEnvelope`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded envelope, or as lantern_get_payload_attributes.
- Another status: as lantern_get_payload_attributes.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- The node index of `prepare.head` is a node of `store`.

### Function does

- A head whose block's epoch is before `GLOAS_FORK_EPOCH`: it builds on the payload (lantern_node_build_on_full), with the requests `ExecutionRequests.empty()`.
- Else lantern_node_build_on_full(store, head, state.slot); on the payload: the requests are the `execution_requests` of the envelope in `data`.
- `full` takes 1 when it builds on the payload, else 0.
- The preferences: the `SeenRoot` of seen (`prepare.seen`) of kind `SEEN_ROOT_PREFERENCES`, its slot `state.slot` and its root get_shuffling_dependent_root(store, head root, the epoch of `state.slot`). With one: `fee_recipient` and `target_gas_limit` take its own. With none, or a dependent slot before the store's oldest node: `target_gas_limit` takes the `gas_limit` of `state.latest_execution_payload_bid`, and `fee_recipient` stays.
- Then lantern_get_payload_attributes of `state`, the preferences at `prepare.fee_recipient`, the store's config, `scratch`, `out` and the requests when it builds on the payload (else 0).
- Decodes into the end of `scratch`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 368 bytes on x86-64 (return address included), 384 bytes on ARM64, 368 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_payload_attributes` in the object of gloas, with `_` before it on macOS; `lantern_node_payload_attributes` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `prepare`, `state`, `data`, `scratch`, `out`.

## Function `lantern_node_build_on_full`

Whether a proposer builds on the payload of the head's block, for gloas.

### Signature

```
lantern_node_build_on_full(store, head, slot) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | `Store` |
| `head` | input | `ForkChoiceNode` of the head: its node index, its payload status (`PAYLOAD_STATUS_EMPTY` or `PAYLOAD_STATUS_FULL`) |
| `slot` | input | u64: the slot of the block to propose |

### Returns

- 1 when the proposer builds on the payload, else 0.

### Caller must

- The node index of `head` is a node of `store`.

### Function does

- A head whose block's epoch is before `GLOAS_FORK_EPOCH`: 1, its payload is in its block.
- Otherwise prepares the [Gloas decision query](fork-choice.md#function-lantern_should_build_on_full) from the resolved block and negative vote results. Returns the answer on success and 0 on slot overflow.

### Function never

- Makes an OS call.
- Writes outside its own stack and the stack of its callees.

### Limits

- Stack of its own: 304 bytes on x86-64 (return address included), 352 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_build_on_full` in the object of gloas, with `_` before it on macOS; `lantern_node_build_on_full` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64.
- Argument order: `store`, `head`, `slot`.

## Function `lantern_node_builder_config`

The `BuilderConfig` of a produceBlockV4 body (beacon-api.md), for gloas.

### Signature

```
lantern_node_builder_config(body, json, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | ByteList: the request's body |
| `json` | input | u64: 1 for a JSON body, 0 for SSZ |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set: the SSZ bytes of the `BuilderConfig` |

### Returns

- `LANTERN_OK`: `out` holds the value.
- `LANTERN_INVALID_ENCODING`: the body is no `BuilderConfig`: JSON that lantern_json_decode refuses, or SSZ bytes that are no value of the type.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.

### Function does

- JSON: lantern_json_decode of `BuilderConfig` (types.inc, beacon-APIs v5.0.0-beta.0 `types/gloas`) into `out`; SSZ: the body's bytes copied into `out`.
- Then lantern_node_decode of `out`: a value of the type.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_builder_config` in the object of gloas, with `_` before it on macOS; `lantern_node_builder_config` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64.
- Argument order: `body`, `json`, `scratch`, `out`.

## Function `lantern_node_block_root`

hash_tree_root of the message of a `SignedBeaconBlock` in SSZ bytes.

### Signature

```
lantern_node_block_root(data, scratch, root, result, blobs, bid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList |
| `scratch` | scratch | `Scratch` |
| `root` | output | Root |
| `result` | output | `Result` |
| `blobs` | output | u64 |
| `bid` | output | `NODE_BID_BYTES` (72) bytes |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `root` holds the root `blobs` the length of the body's `blob_kzg_commitments` (0 before deneb; gloas: of its bid's), and `bid` the bid's `parent_block_hash`, `block_hash` and `builder_index` (gloas; zero bytes before), or `result` is `LANTERN_INVALID_ENCODING`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded block.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_block_root` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_block_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `scratch`, `root`, `result`, `blobs`, `bid`.

## Function `lantern_node_proposers`

The proposers of the epoch of a state at the epoch's first slot, and the epoch's dependent root (beacon-api.md, getProposerDuties).

### Signature

```
lantern_node_proposers(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork, at the first slot of an epoch |
| `config` | input | `Config`: its `StateCache` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 32 bytes, the dependent root; then `SLOTS_PER_EPOCH` u64, the proposer of each slot |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_INVALID_SLOT`: the state's slot is not the first of an epoch.
- `LANTERN_INVALID_VALIDATOR_INDEX`: from fulu, an entry of `proposer_lookahead` names no validator of the state.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes.
- The statuses of lantern_get_beacon_proposer_indices and lantern_state_root.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The dependent root: get_block_root_at_slot(state, slot - 1); at slot 0, hash_tree_root of `latest_block_header` with lantern_state_root of the state as `state_root` when it is zero.
- The proposers: from fulu, the first `SLOTS_PER_EPOCH` entries of `proposer_lookahead`; before, lantern_get_beacon_proposer_indices of the epoch, which every fork object exports for this function.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_proposers` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_proposers` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `scratch`, `out`.

## Function `lantern_node_attestation_data`

The `AttestationData` that a validator of the state's slot makes (beacon-api.md, produceAttestationData).

### Signature

```
lantern_node_attestation_data(state, config, index, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork: the state of the chain at the assigned slot |
| `config` | input | `Config`: its `StateCache` |
| `index` | input | u64: the committee index |
| `scratch` | scratch | `Scratch` |
| `out` | output | 128 bytes: the SSZ encoding of the `AttestationData` |

### Returns

- `LANTERN_OK`: `out` holds it.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes.
- The statuses of lantern_node_event_roots.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- `slot`: the state's slot. `index`: `index` before electra, 0 from electra.
- `beacon_block_root`: the block root of lantern_node_event_roots of the state.
- `source`: the state's `current_justified_checkpoint`.
- `target`: the epoch of the state's slot; its root the block root when the slot is the epoch's first, else get_block_root(state, epoch), the `block_roots` entry of the epoch's first slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attestation_data` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attestation_data` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `index`, `scratch`, `out`.

## Function `lantern_node_attester_duties`

The committee assignments of validators in the epoch of a state at the epoch's first slot (beacon-api.md, getAttesterDuties).

### Signature

```
lantern_node_attester_duties(state, config, ids, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork, at the first slot of an epoch |
| `config` | input | `Config`: its `StateCache` and `CommitteeCache` |
| `ids` | input | ByteList of `ValidatorRef` items of `API_VALIDATOR_INDEX` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 32 bytes, the dependent root; u64 the committees at a slot; then for each item of `ids`, 6 u64: 1 with an assignment else 0, its slot, committee index, committee length, place in the committee, and the validator index |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_INVALID_SLOT`: the state's slot is not the first of an epoch.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes, a bit for each validator, and the room of lantern_get_beacon_committee.
- The statuses of lantern_node_event_roots, lantern_get_committee_count_per_slot and lantern_get_beacon_committee.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The dependent root: the previous duty dependent root of lantern_node_event_roots of the state.
- The committees at a slot: get_committee_count_per_slot(state, epoch).
- Each committee of each slot of the epoch, in order, with lantern_get_beacon_committee and the `CommitteeCache`; each member that an item names (a bit set for each item's index below the validator count) gives each such item its assignment, as get_committee_assignment finds it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 304 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attester_duties` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attester_duties` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `ids`, `scratch`, `out`.

## Function `lantern_node_ptc_duties`

The PTC assignments of validators in the epoch of a state at the epoch's first slot (beacon-api.md, getPtcDuties).

### Signature

```
lantern_node_ptc_duties(state, config, ids, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork, at the first slot of an epoch |
| `config` | input | `Config`: its `StateCache` |
| `ids` | input | ByteList of `ValidatorRef` items of `API_VALIDATOR_INDEX` |
| `scratch` | scratch | `Scratch` |
| `out` | output | The layout of lantern_node_attester_duties's `out`: the dependent root; u64 0; then for each item of `ids`, 6 u64: 1 with an assignment else 0, its slot, 0, 0, 0, and the validator index |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_INVALID_EVENT`: the fork is before gloas.
- `LANTERN_INVALID_SLOT`: the state's slot is not the first of an epoch.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes and a bit for each validator.
- The statuses of lantern_node_event_roots and the slot rejection reported by lantern_ptc_at.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The dependent root: the previous duty dependent root of lantern_node_event_roots of the state.
- Each slot of the epoch, in order: its PTC with lantern_ptc_at; each member that an item names (a bit set for each item's index below the validator count) gives each such item with no assignment yet the slot, as get_ptc_assignment (gloas validator.md) finds it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 368 bytes on x86-64 (return address included), 368 bytes on ARM64, 352 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_ptc_duties` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_ptc_duties` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `ids`, `scratch`, `out`.

## Function `lantern_node_liveness`

Whether validators were seen live in an epoch, from a state and a `Seen` (beacon-api.md, getLiveness).

### Signature

```
lantern_node_liveness(state, config, seen, ids, epoch, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `config` | input | `Config`: its `CommitteeCache` |
| `seen` | input | `Seen` of [networking.md](networking.md#type-seen) |
| `ids` | input | ByteList of `ValidatorRef` items of `API_VALIDATOR_INDEX` |
| `epoch` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | A byte for each item of `ids`: 1 when its validator is live in `epoch`, else 0 |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short of the room under Limits.
- In phase0, the statuses of lantern_get_attesting_indices.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- A byte for each validator of the state, in `scratch`, starts at 0.
- `epoch` the state's current epoch (get_current_epoch): from altair, the byte of each validator whose `current_epoch_participation` flags are not 0 is set; in phase0, the byte of each index of lantern_get_attesting_indices of each entry of `current_epoch_attestations`, with the `CommitteeCache`.
- `epoch` the state's previous epoch (get_previous_epoch): the same with `previous_epoch_participation` and `previous_epoch_attestations`. At epoch 0 both rules apply.
- Each `SeenKey` of `seen` whose `b` is below the state's validator count sets the byte of `b` when its kind is `SEEN_ATTESTATION` or `SEEN_AGGREGATOR_EPOCH` and `a` is `epoch`, or its kind is `SEEN_PROPOSER_SLOT` and compute_epoch_at_slot(`a`) is `epoch`.
- Each item of `ids`: the byte of its index; 0 for an index at or past the validator count.

### Function never

- Writes `seen` or `state`.
- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(1) from altair; S(6) in phase0, the bytes and the attesting indices of one attestation, then the S(4) of lantern_get_attesting_indices.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_liveness` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_liveness` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `seen`, `ids`, `epoch`, `scratch`, `out`.

## Function `lantern_node_block_rewards`

The proposer's rewards of a block, part by part, on its pre-state (beacon-api.md, getBlockRewards).

### Signature

```
lantern_node_block_rewards(pre, block, early, late, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork at the block's slot: P |
| `block` | input | ByteList of the SSZ bytes of a `SignedBeaconBlock` of the fork |
| `early` | input | Phase0: the `BeaconState` E of the attestations of the epoch before the block's, at the last slot of the block's epoch; 0 at epoch 0. From altair: 0 |
| `late` | input | Phase0: the E of the attestations of the block's epoch, at the last slot of the next epoch, when that epoch is of phase0; else 0. From altair: 0 |
| `config` | input | `Config`: its fork epochs and its `CommitteeCache` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 48 bytes: `proposer_index`, `total`, `attestations`, `sync_aggregate`, `proposer_slashings` and `attester_slashings`, each a u64 |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_INVALID_ENCODING`: `block` holds no `SignedBeaconBlock` of the fork, or a validator index of it is not below the validator count of `pre`.
- `LANTERN_INVALID_SLOT`: `pre` is not at the block's slot. In phase0: an attestation's target epoch is neither the block's epoch nor the one before; or the E it needs is 0, or not at the last slot of its epoch, while the fork of the slot after it is phase0.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short of the room under Limits.
- The statuses of lantern_get_attesting_indices.
- From Altair, propagate errors from lantern_get_total_active_balance and lantern_get_base_reward_per_increment.

### Function does

- The values of beacon-api.md, getBlockRewards.
- A byte for each validator of `pre`, in `scratch`, marks the validators the body's slashings slash, in the body's order: the proposer slashings, then the attester slashings.
- From altair: a copy of `previous_epoch_participation` and of `current_epoch_participation`, in `scratch`, takes the flags of each attestation in order, as process_attestation sets them.
- In phase0: a byte for each validator of `pre`, in `scratch`, marks the attesters the block rewarded already; and for each of `early` and `late` that is not 0, a byte for each validator holds the lowest `inclusion_delay` of the attestations of its `previous_epoch_attestations` that have the validator among their attesting indices, or 255 for none.
- Gloas: the flags of each attestation are those of lantern_attestation_flags, with the block's parent slot (`latest_block_header.slot` of `pre`) and 1 for the parent's payload when the bid's `parent_block_hash` is the `block_hash` of `pre`'s `latest_execution_payload_bid` (process_parent_execution_payload makes it available before the attestations).

The two accessors supply a pair of u64 words on the stack. After checking both statuses, pass the pair to lantern_node_sync_values and read its separate output only on success.

### Function never

- Writes `pre`, `early`, `late` or `block`.
- Makes an OS call.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 304 bytes on RISC-V.
- Scratch: S(6) of the validator count of `pre`, and in phase0 of each of `early` and `late` that is not 0: S(1) for the bytes of the validators, S(1) for the attesting indices of one attestation, and the S(4) of lantern_get_attesting_indices. The decoded block takes the end of `scratch` first.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_block_rewards` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_block_rewards` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `pre`, `block`, `early`, `late`, `config`, `scratch`, `out`.

## Function `lantern_node_sync_rewards`

The balance changes of a block's sync aggregate, on its pre-state (beacon-api.md, getSyncCommitteeRewards).

### Signature

```
lantern_node_sync_rewards(pre, block, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork at the block's slot: P |
| `block` | input | ByteList of the SSZ bytes of a `SignedBeaconBlock` of the fork |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set by the caller: 16 bytes for each member, each once, in validator index order: its index (u64) and its reward (two's complement i64) |

### Returns

- `LANTERN_OK`: `out` holds the items.
- `LANTERN_NO_STATE_ANSWER`: the fork is phase0, which has no sync committee.
- `LANTERN_INVALID_ENCODING`: `block` holds no `SignedBeaconBlock` of the fork, or a pubkey of `current_sync_committee` is that of no validator.
- `LANTERN_INVALID_SLOT`: `pre` is not at the block's slot.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than 24 + 16 * `SYNC_COMMITTEE_SIZE` bytes, or `scratch` is short of the room under Limits.
- From Altair, propagate errors from lantern_get_total_active_balance and lantern_get_base_reward_per_increment.

### Function does

- The values of beacon-api.md, getSyncCommitteeRewards.
- The places' validators: as process_sync_aggregate's committee_indices (block-processing.md).
- The members' balances: entries of 16 bytes in `scratch`, each a member's index and its balance, the proposer's once more when it is a member.

The two accessors supply a pair of u64 words on the stack. After checking both statuses, pass the pair to lantern_node_sync_values and read its separate output only on success.

### Function never

- Writes `pre` or `block`.
- Makes an OS call.

### Limits

- Stack of its own: from Altair, 224 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V. Phase 0 only returns the status for an unavailable answer.
- Scratch: S(1), then at its end, before the decoded block, 8 * `SYNC_COMMITTEE_SIZE` bytes for the places and `SYNC_TABLE_BYTES` + 24 for the hash table of process_sync_aggregate's committee_indices, where the entries go after it.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_sync_rewards` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_sync_rewards` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `pre`, `block`, `scratch`, `out`.

## Function `lantern_node_reward_totals`

The totals of the attestation rewards that process_rewards_and_penalties pays for the previous epoch of a state (beacon-api.md, getAttestationsRewards).

### Signature

```
lantern_node_reward_totals(state, config, mode, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork: S |
| `config` | input | `Config`: its `INACTIVITY_SCORE_BIAS`, `INACTIVITY_SCORE_RECOVERY_RATE` and `CommitteeCache` |
| `mode` | input | u64: 0, the state as it is; 1, the steps of process_epoch before process_rewards_and_penalties too |
| `scratch` | scratch | `Scratch` |
| `out` | output | 96 bytes, the totals: below |

### Returns

- `LANTERN_OK`: `out` holds the totals.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short of the room under Limits.
- The statuses of the functions it calls, as lantern_get_block_root's.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- `out`, each a u64: at 0 get_previous_epoch; at 8 get_finality_delay; at 16 1 in an inactivity leak (that delay above `MIN_EPOCHS_TO_INACTIVITY_PENALTY`), else 0; at 24 get_total_active_balance; at 32 from altair get_base_reward_per_increment, in phase0 integer_squareroot of the total active balance; at 40, 48 and 56 the balances of the source, target and head votes of the previous epoch (from altair get_total_balance of get_unslashed_participating_indices of each flag; in phase0 lantern_get_attesting_balance of the matching source, target and head attestations); at 64 `mode`; at 72 the largest effective balance of the fork of the previous epoch (`MAX_EFFECTIVE_BALANCE_ELECTRA` from electra, else `MAX_EFFECTIVE_BALANCE`; in electra, a previous epoch below the epoch of the state's `fork` is deneb's); at 80 and 88 `INACTIVITY_SCORE_BIAS` and `INACTIVITY_SCORE_RECOVERY_RATE` of the config.
- Mode 1: the finality delay of the finalized checkpoint that process_justification_and_finalization would leave, from the state's justification bits and checkpoints and the target balances of the previous and current epochs; the state keeps its bytes.

### Function never

- Writes `state`.
- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.
- Scratch: S(3); in phase0 S(6) and the matching attestations.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_reward_totals` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_reward_totals` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `mode`, `scratch`, `out`.

## Function `lantern_node_attestation_rewards`

The attestation rewards of the validators `first` to `first` + `count` - 1 of a state, with its totals (beacon-api.md, getAttestationsRewards).

### Signature

```
lantern_node_attestation_rewards(state, config, totals, first, count, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork: S |
| `config` | input | `Config`: its `CommitteeCache` |
| `totals` | input | The 96 bytes of lantern_node_reward_totals of `state` |
| `first` | input | u64 |
| `count` | input | u64 |
| `scratch` | scratch | `Scratch` |
| `out` | output | 48 bytes for each validator: `head`, `target` and `source` (i64), `inclusion_delay` (u64), `inactivity` (i64), and 1 when it is eligible, else 0 (u64) |

### Returns

- `LANTERN_OK`: `out` holds the items.
- `LANTERN_INVALID_ENCODING`: `first` + `count` is past the validators.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short of the room under Limits.
- In phase0, the statuses of lantern_get_attesting_indices and lantern_get_block_root.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The values of beacon-api.md, getAttestationsRewards, `total_rewards`; all 0 for a validator that is not eligible (get_eligible_validator_indices).
- Mode 1, from altair: the inactivity score of each eligible validator as process_inactivity_updates leaves it, from its score, its timely target flag and whether the totals are in a leak.
- Phase0: for the validators of the window, a byte each of the matching source, target and head attestations of the previous epoch that hold them, and a byte of the lowest `inclusion_delay` among the source ones, from one walk of `previous_epoch_attestations`.

### Function never

- Writes `state` or `totals`.
- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.
- Scratch: S(1) from altair; in phase0 S(6), 2 bytes for each validator of the window, and the matching attestations.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attestation_rewards` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attestation_rewards` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `totals`, `first`, `count`, `scratch`, `out`.

## Function `lantern_node_ideal_reward`

The attestation rewards of a validator of an effective balance that voted for all three in time, with the totals of a state (beacon-api.md, getAttestationsRewards, `ideal_rewards`).

### Signature

```
lantern_node_ideal_reward(totals, effective_balance, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `totals` | input | The 96 bytes of lantern_node_reward_totals |
| `effective_balance` | input | u64 |
| `out` | output | 48 bytes: as an item of lantern_node_attestation_rewards, with the effective balance in place of eligible |

### Returns

- `LANTERN_OK`: `out` holds the item.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_ideal_reward` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_ideal_reward` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `totals`, `effective_balance`, `out`.

## Function `lantern_node_payload_parent`

The parent of the next payload: the `block_number` and `block_hash` of a state's `latest_execution_payload_header` (beacon-api.md, eventstream: payload_attributes).

### Signature

```
lantern_node_payload_parent(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `out` | output | 40 bytes: u64 the block number, then the 32 bytes of the block hash |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_INVALID_EVENT`: a fork before bellatrix, or gloas, whose state has no `latest_execution_payload_header`.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Align state and output to 8 bytes. Provide a writable 40-byte output disjoint from state. When present, the header offset must be 8-byte aligned and the block hash must fit inside state.

### Function does

- Read the header offset from the state, then copy the number and hash on Bellatrix through Fulu. Phase0, Altair and Gloas return 57 without writing memory.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 14 instructions on x86-64, 15 on ARM64 and 17 on RISC-V, including return.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_payload_parent` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_payload_parent` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- [NodePayloadParent.spec](../../lean/Reference/LanternReference/NodePayloadParent.lean) uses pinned ETHLIB’s `BeaconState.latestExecutionPayloadHeader`. The `available`, `corresponds` and `unavailable` theorems relate the block number, hash and fork availability to ETHLIB.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_payload_parent/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_payload_parent/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_payload_parent/Statement.lean) cover the status, output number and hash or unchanged memory on failure, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_node_payload_parent_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/node_payload_parent.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the 32-byte hash copy with four 8-byte transfers and removes the temporary stack frame. Measurements compare linked Fulu code from `0c6a28e6` with the candidate. Each trial used a hot state and output buffer with a varying block number, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 2.810 to 1.349 and 2.824 to 1.356.
- Apple M5, macOS ARM64, four million calls per trial — 9.669 to 0.983 and 9.348 to 0.821.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 31.568 to 14.716 and 31.279 to 14.589. These times measure emulation.


## Function `lantern_node_sidecar_root`

The block root of a sidecar: hash_tree_root of its `signed_block_header.message`; in gloas its `beacon_block_root` (beacon-api.md, eventstream: blob_sidecar and data_column_sidecar).

### Signature

```
lantern_node_sidecar_root(ssz, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ssz` | input | ByteList: the SSZ bytes of a `BlobSidecar` (deneb, electra) or a `DataColumnSidecar` (from fulu) |
| `scratch` | scratch | `Scratch` |
| `out` | output | 32 bytes: the root |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_INVALID_ENCODING`: a `BlobSidecar` of another length than its fixed size; a `DataColumnSidecar` shorter than its fixed part (in gloas `NODE_COLUMN_GLOAS_FIXED`).
- `LANTERN_INVALID_EVENT`: a fork before deneb.
- The statuses of ssz_hash_tree_root.

### Function does

- The header: at byte 8 + `BYTES_PER_BLOB` + 96 of a `BlobSidecar`; at byte 20 of a `DataColumnSidecar`, after its index and three offsets.
- ssz_hash_tree_root of `BeaconBlockHeader` of its 112 bytes, whose layout is that of the value.
- Gloas: the root is the sidecar's `beacon_block_root`, at byte `NODE_COLUMN_GLOAS_ROOT`, after its index, two offsets and its slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_sidecar_root` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_sidecar_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `ssz`, `scratch`, `out`.

## Function `lantern_node_randao`

The RANDAO mix of an epoch in a state (beacon-api.md, getStateRandao).

### Signature

```
lantern_node_randao(state, epoch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `epoch` | input | u64: the epoch, or 2^64 - 1 for the epoch of the state's slot |
| `out` | output | 32 bytes: the mix |

### Returns

- `LANTERN_OK`: `out` holds get_randao_mix(state, epoch).
- `LANTERN_NO_STATE_ANSWER`: the epoch is above the state's epoch, or EPOCHS_PER_HISTORICAL_VECTOR or more below it.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- get_randao_mix reads `randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR]`, which holds the mix of `epoch` only from the state's epoch - EPOCHS_PER_HISTORICAL_VECTOR + 1 to the state's epoch; Lighthouse v8.3.3 takes the same range (get_randao_mix_index).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_randao` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_randao` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `out`.

## Function `lantern_node_sync_committee`

The validator indices of a state's sync committee of an epoch (beacon-api.md, getEpochSyncCommittees).

### Signature

```
lantern_node_sync_committee(state, epoch, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `epoch` | input | u64: the epoch, or 2^64 - 1 for the epoch of the state's slot |
| `scratch` | scratch | `Scratch` |
| `out` | output | SYNC_COMMITTEE_SIZE u64: the index of each member, in the committee's order |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_NO_STATE_ANSWER`: the fork is phase0, or the epoch's sync committee period is neither that of the state's epoch nor the next.
- `LANTERN_INVALID_ENCODING`: a member's key is the key of no validator of the state.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than the bytes of the key table below.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The committee: `current_sync_committee` for the period of the state's epoch, `next_sync_committee` for the next (compute_sync_committee_period); Lighthouse v8.3.3 takes the same two (get_built_sync_committee).
- Each member's index: all_pubkeys.index(pubkey), the first validator with the key, as process_sync_aggregate finds it (block-processing.md), with the key table at the end of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_sync_committee` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_sync_committee` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `epoch`, `scratch`, `out`.

## Function `lantern_node_proposer_lookahead`

A state's `proposer_lookahead` (beacon-api.md, getProposerLookahead).

### Signature

```
lantern_node_proposer_lookahead(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `out` | output | (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH u64: the proposer of each slot from the state's epoch's first |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_NO_STATE_ANSWER`: the fork is before fulu, whose `BeaconState` has no `proposer_lookahead`.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Align state and output to 8 bytes. From Fulu onward, provide a disjoint writable output of 512 bytes on mainnet or 128 bytes on minimal.

### Function does

- Copy the schedule in slot order on Fulu and Gloas. Earlier forks return 66 without writing memory.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 130 instructions on x86-64, 36 on ARM64 and 133 on RISC-V, including return.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_proposer_lookahead` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_proposer_lookahead` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- [NodeProposerLookahead.spec](../../lean/Reference/LanternReference/NodeProposerLookahead.lean) uses pinned ETHLIB’s `BeaconState.proposerLookahead`. The `available`, `corresponds` and `unavailable` theorems relate the schedule length, slot order and fork availability to ETHLIB.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_proposer_lookahead/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_proposer_lookahead/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_proposer_lookahead/Statement.lean) cover the status, output schedule or unchanged memory on failure, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_node_proposer_lookahead_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/node_proposer_lookahead.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the schedule copy with 32-byte SIMD pairs on ARM64 and 8-byte transfers on x86-64 and RISC-V and removes the temporary stack frame. Measurements compare linked Gloas code from `0d26a72e` with the candidate. Each trial used a hot state and output buffer with a varying first validator index, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 10.685 to 6.514 and 9.430 to 1.837.
- Apple M5, macOS ARM64, four million calls per trial — 5.086 to 4.851 and 2.293 to 2.031.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 49.431 to 26.883 and 32.977 to 17.394. These times measure emulation.


## Function `lantern_node_ptc`

A slot and its payload timeliness committee in a state (beacon-api.md, getStatePtc).

### Signature

```
lantern_node_ptc(state, slot, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `slot` | input | u64: the slot |
| `config` | input | `Config` |
| `out` | output | 8 + 8 * PTC_SIZE bytes: the SSZ bytes of getStatePtc's `Container{slot, validators}`, the slot and then get_ptc(state, slot) |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_NO_STATE_ANSWER`: the fork is before gloas, whose `BeaconState` has no `ptc_window`; or get_ptc asserts on the slot: its epoch is before `GLOAS_FORK_EPOCH` of `config`, or outside the state's epoch - 1 to its epoch + MIN_SEED_LOOKAHEAD.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- get_ptc reads `ptc_window` by lantern_ptc_at (block-processing.md), as process_payload_attestation does.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 80 bytes on ARM64, 80 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_ptc` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_ptc` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `slot`, `config`, `out`.

## Function `lantern_node_builders`

The builder registry of a state for getStateBuilders (beacon-api.md).

### Signature

```
lantern_node_builders(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `out` | output | Three u64 values holding the builders' byte offset from `state`, their count, and their stride |

### Returns

- `LANTERN_OK` from Gloas. The offset and count are the two words of the state's `builders` PartRef. The stride is 96, including when the list is empty.
- `LANTERN_NO_STATE_ANSWER` before Gloas. All 24 bytes of `out` are preserved and the helper reads no state bytes.

### Caller must

- Supply a live, aligned `BeaconState` for the selected fork and preset, with every PartRef in its accessible extent. The builder range starts at the aligned offset given by the PartRef and occupies exactly count times 96 bytes.
- Supply a writable, 8-byte-aligned 24-byte output disjoint from the state. On x86-64 the output is also disjoint from the return slot.
- Check the status before reading the view. Resolve a builder address only while borrowing the same state, after confirming that the index is below the returned count. The offset alone carries no borrow.

### Function does

- Reads the Gloas builder registry’s offset and count. The registry corresponds to `BeaconState.builders` in ETHLIB's Glamsterdam state. The registry is an ETHLIB `Builders` progressive list of `Builder`.
- Describes the in-place layout of each builder: `pubkey` at 0, `version` at 48, `execution_address` at 49, `balance` at 72, `deposit_epoch` at 80, and `withdrawable_epoch` at 88. These offsets describe the internal 96-byte value in include/types.inc.

### Function never

- Mutates the state or calls another function.

### Limits

- Stack: 8 bytes on x86-64 for the return address, and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_builders` in the object of Phase0 to Gloas, with `_` before it on macOS. Each fork object calls it as `lantern_node_builders`.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `out`.

### Reference

- Pinned ETHLIB [`BeaconState.builders`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L191) and [`Builder` and `Builders`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Builder.lean). The [portable storage adapter](../../lean/Reference/LanternReference/NodeBuilders.lean) relates the ordered ETHLIB registry entries to the fork and preset's layout.

### Proofs

- The registered `equal` claims cover fork-specific status, exact output and memory preservation, ordered accesses, modeled register preservation, stack bound, absence of calls and effects, and return within the stated step bound. The two-run claims compare retired PCs and visible data access traces. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_node_builders/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_node_builders/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_node_builders/Statement.lean).
- The [linked-image check](../../tests/runner/check_node_builders_linked.py) verifies the exact bodies, preset layout constants and eight signed direct calls from `lantern_node_api_validators_prep` on each supported target. It checks scalar and LX profiles where available and supplies admissible witnesses for the checked placements.
- The x86-64 proof preserves XMM, MXCSR and MMX, and its modeled return reads the eight-byte return slot. The ARM64 proof preserves vector registers and FPSR. The pinned models omit the x87 control word and FPCR. Scalar RISC-V Sail preserves its modeled non-GPR state and places the code, data and stack in the board's RAM window. The binder checks two additional readable bytes beyond the body for the compressed-instruction fetch.

### Test vectors

- The [generator](../../tests/generator/node_builders.py) writes one binary corpus per preset. Each has 31 vectors spanning all eight forks, empty and populated Gloas views at several aligned offsets, two paint settings, and seven caller fixtures. Each vector supplies the initial state bytes, status and complete 24-byte expected output. The expected results follow the pinned ETHLIB fork availability and the portable layout documented above.
- The [reference replay](../../tests/runner/node_builders_reference.sh) checks every generated vector against the Lean entry and result predicates. Its admission check constructs witnesses using ETHLIB's typed `Builders` and `Builder` fields. It checks fork-specific status and all output bytes, including the painted output before Gloas. CI sends the checked corpus to the native runners.
- The [direct ABI and caller suite](../../tests/runner/node_builders.sh) tests every fork, both presets, empty and populated Gloas states, chunk continuation with relocated state and scratch buffers, filtering by index and public key, and scratch exhaustion before and after allocating the selection bitmap. Guarded checks exercise the leaf bytes mapped from each linked target against read-only state with red zones around the output. The ABI harness verifies the x87 control word and FPCR with non-default settings.

## Function `lantern_node_weights`

get_weight of each node of a store (beacon-api.md, getDebugForkChoice).

### Signature

```
lantern_node_weights(store, scratch, out, all) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | input | `Store` |
| `scratch` | scratch | `Scratch`: 8 bytes a node, at its end; gloas: 32 bytes a node |
| `out` | output | a u64 for each node of the store's `blocks`, in their order; with `all`, 24 bytes for each |
| `all` | input | 1: the weights of all three payload statuses of each block; else 0 |

### Returns

- `LANTERN_OK`: `out` holds get_weight of each node; gloas: of each block's `PAYLOAD_STATUS_PENDING` node.
- `LANTERN_BUFFER_TOO_SMALL`: scratch is short.
- `LANTERN_NEED_JUSTIFIED_STATE`: the store's balances are not those of its justified checkpoint (fork-choice.md, Store).
- `LANTERN_INVALID_UNKNOWN_BLOCK`, `LANTERN_INVALID_OVERFLOW`: a failure of the proposer boost's node or get_proposer_score, or a weight past 2^64 - 1.

### Caller must

- Keep `out` apart from `scratch`.

### Function does

- The weights of all nodes at once, as lantern_get_head computes them (fork-choice.md), for every node of the store: each the weight lantern_get_weight gives the node.
- Gloas: lantern_weights gives 24 bytes a block, the weights of its `PENDING`, `EMPTY` and `FULL` nodes; `out` takes the first of each. A block's pending node holds the weight of every vote for the block (get_weight).
- Gloas with `all`: `out` takes the 24 bytes of each block, with 0 as the weight of the `EMPTY` and `FULL` nodes of a block of the slot before the store's, as get_weight gives (is_previous_slot_payload_decision); a weight past 2^64 - 1 of any of the three, or of the store's slot + 1, fails with `LANTERN_INVALID_OVERFLOW`.
- Before gloas with `all`: `out` takes for each node its weight and two zeros.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_weights` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_weights` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `scratch`, `out`, `all`.

## Function `lantern_node_data_root`

hash_tree_root of an `AttestationData` in SSZ bytes (beacon-api.md, getAggregatedAttestationV2).

### Signature

```
lantern_node_data_root(data, scratch, root) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | the 128 SSZ bytes of an `AttestationData` |
| `scratch` | scratch | `Scratch` |
| `root` | output | Root |

### Returns

- `LANTERN_OK`: `root` holds hash_tree_root of the `AttestationData`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short for ssz_hash_tree_root.

### Function does

- ssz_hash_tree_root of the fork's `AttestationData` type, whose value is its 128 SSZ bytes (the build checks the layout).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_data_root` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_data_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `scratch`, `root`.

## Function `lantern_node_sync_subnets`

compute_subnets_for_sync_committee (altair validator.md) of a validator (beacon-api.md, submitPoolSyncCommitteeSignatures).

### Signature

```
lantern_node_sync_subnets(state, slot, validator_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64: the message slot |
| `validator_index` | input | u64 |
| `out` | output | u64: bit i for subnet i |

### Returns

- `LANTERN_OK`: `out` holds the subnets: the sync committee is `current_sync_committee` when the period of the state's epoch is that of the epoch of `slot` + 1, else `next_sync_committee`; subnet i for each place p of the validator's public key in its `pubkeys` with p / (SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT) = i. 0 for an index past the validators, and before altair.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_sync_subnets` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_sync_subnets` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `slot`, `validator_index`, `out`.

## Function `lantern_node_sync_positions`

The places of a validator in the sync committee that compute_subnets_for_sync_committee reads (altair validator.md; beacon-api.md, produceSyncCommitteeContribution).

### Signature

```
lantern_node_sync_positions(state, slot, validator_index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `slot` | input | u64: the message slot |
| `validator_index` | input | u64 |
| `out` | output | SYNC_COMMITTEE_SIZE / 8 bytes: bit p for place p |

### Returns

- `LANTERN_OK`: `out` holds bit p, of byte p / 8 at bit p % 8, for each place p of the validator's public key in the sync committee of lantern_node_sync_subnets; none for an index past the validators, and before altair.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_sync_positions` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_sync_positions` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `slot`, `validator_index`, `out`.

## Function `lantern_node_produce_check`

The proposer of a block to produce and the checks that come before its body (beacon-api.md, produceBlockV3).

### Signature

```
lantern_node_produce_check(state, request, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: at the slot of the block |
| `request` | input | 136 bytes: `randao_reveal` (96), `graffiti` (32), then u64 1 with `skip_randao_verification` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 16 bytes: get_beacon_proposer_index of the state (u64), then u64 1 when the chain is healthy for a builder, else 0 |

### Returns

- `LANTERN_OK`: `out` holds the proposer and the health.
- `LANTERN_INVALID_RANDAO_REVEAL`: with skip 1, a reveal other than the point at infinity (`0xc0` and 95 zero bytes); with skip 0, a reveal that fails the bls.Verify of process_randao for the proposer, the state's current epoch and get_domain(state, DOMAIN_RANDAO).
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.
- Another `LANTERN_INVALID_*` code: a check of a callee failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The state is not changed: the reveal is checked without mixing it in.
- For the builder health view, scan the historical roots, supply both slots and epochs and the skip count to [lantern_produce_health](#function-lantern_produce_health), and check status before continuing. Its flag goes in the second output word.
- The health (beacon-api.md, produceBlockV3, the builder): with S the state's slot, all of these hold:
  - max(S - 1 - the slot of `latest_block_header`, 0) is at most `BUILDER_FALLBACK_SKIPS` (3).
  - max(compute_epoch_at_slot(S) - `finalized_checkpoint.epoch`, 0) is at most `BUILDER_FALLBACK_EPOCHS_SINCE_FINALIZATION` (3).
  - Of the slots s from max(S - `SLOTS_PER_EPOCH`, 0) below S, at most `BUILDER_FALLBACK_SKIPS_PER_EPOCH` (8) are skipped: s above 0 and `block_roots[s % SLOTS_PER_HISTORICAL_ROOT]` equal to `block_roots[(s - 1) % SLOTS_PER_HISTORICAL_ROOT]` (Lighthouse's block_root_at_slot_skips_none).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_produce_check` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_produce_check` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `request`, `scratch`, `out`.

## Function `lantern_node_payload_result`

The `result` of an engine_getPayload of the fork's version (engine-api.md) as the SSZ bytes of the fork's result type.

### Signature

```
lantern_node_payload_result(json, scratch, out, fault) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `json` | input | ByteList: the JSON text |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch): at least `JSON_DECODE_SCRATCH` bytes |
| `out` | output | ByteList, its `size` set: the SSZ encoding goes from its offset 24 |
| `fault` | output | [`JsonFault`](beacon-api.md#type-jsonfault) |

### Returns

- As lantern_engine_json_decode of the fork's `ExecutionPayload` (bellatrix) or `GetPayloadResult` (capella and later).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_payload_result` in the object of bellatrix to gloas, with `_` before it on macOS; `lantern_node_payload_result` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `json`, `scratch`, `out`, `fault`.

## Function `lantern_node_produce_fold`

A pool entry added to the `ProduceDraft` of a block to produce, when the rules of beacon-api.md (produceBlockV3) take it.

### Signature

```
lantern_node_produce_fold(state, entry, draft, arg, scratch, config) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: at the slot of the block |
| `entry` | input | ByteList: the pool entry's SSZ bytes |
| `draft` | state | ByteList: a `ProduceDraft` from offset 24 |
| `arg` | input | u64: the entry's topic, + 2^8 times its `NodePool` `fork`, + 2^16 times its `member` |
| `scratch` | scratch | `Scratch` |
| `config` | input | `Config`; read in gloas only |

### Returns

- `LANTERN_OK`: the entry joined the draft.
- `LANTERN_INVALID_ENCODING`: the rules left it out, or the bytes are no entry of the topic; the draft is not changed.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- A voluntary exit, proposer slashing, BLS change (from capella) or attester slashing of the fork's type: a record in the operations area while the kind has fewer than its limit, and when it does not clash with the draft's records (the kinds before it fold first): an attester slashing needs an index in both attestations (sorted, as is_valid_indexed_attestation holds them) that is no proposer slashing's proposer; a voluntary exit's validator must be no proposer slashing's proposer and in both attestations of no attester slashing.
- An attestation of the fork's type (`SingleAttestation` from electra, its place and length from `member`; an `Attestation` before, its place its one bit): when process_attestation's checks of slot, target and source hold at the state, its place joins the `DraftAggregate` of its data and committee index, a new one when there is none; a place already set, or another length, leaves it out. Its signature joins the aggregate's by crypto_bls_aggregate.
- A sync committee message (from altair) of the state's slot - 1 with the block's parent root: each place of its validator's public key in the state's `current_sync_committee` not set yet is set, and for each its signature joins the aggregate's.
- A payload attestation message (gloas `validator.md`, Payload attestations), when its `data.slot` is the state's slot - 1, its `data.beacon_block_root` the block's parent root (hash_tree_root of the state's `latest_block_header`), and that header's `slot` the state's slot - 1: each position of its `validator_index` in get_ptc(state, `data.slot`) (lantern_ptc_at) not set yet in the draft's `ptc` entry of its data is set, and for each its signature joins the entry's; a validator at no position, or no position left, leaves it out.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_produce_fold` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_produce_fold` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `entry`, `draft`, `arg`, `scratch`, `config`.

## Function `lantern_node_reconstruct`

Every column sidecar of a block from half of them or more (fulu `das-core.md`, recover_matrix).

### Signature

```
lantern_node_reconstruct(data, settings, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: ByteLists one after another, each at a multiple of 8, of the SSZ bytes of valid `DataColumnSidecar`s of one block, by ascending index |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList: room for `NUMBER_OF_COLUMNS` ByteLists of the sidecars' size |

### Returns

- `LANTERN_OK`: `out` holds the `NUMBER_OF_COLUMNS` sidecars, by index, each a ByteList whose `size` is 24 + its length rounded up to a multiple of 8.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` holds fewer than `CRYPTO_KZG_SCRATCH` + 540672 bytes, or `out` has no room for the sidecars.
- `LANTERN_INVALID_ENCODING`: fewer than `NUMBER_OF_COLUMNS` / 2 sidecars, sidecars of other sizes, indices not ascending or of `NUMBER_OF_COLUMNS` or more, or bytes of no `DataColumnSidecar`; or recover_cells_and_kzg_proofs fails.

### Function does

- The blob count n: the length of the first sidecar's `kzg_commitments`; each sidecar must have n cells and n proofs.
- For each blob r, crypto_kzg_recover_cells_and_kzg_proofs of the held sidecars' indices and their cell r: the 128 cells and proofs of row r.
- Sidecar c: `index` c, `column` cell c of each row, `kzg_commitments`, `signed_block_header` and `kzg_commitments_inclusion_proof` of the first sidecar, `kzg_proofs` proof c of each row.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_reconstruct`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `settings`, `scratch`, `out`.

## Function `lantern_node_custody`

The custody group count of the node's validators (fulu `validator.md`, Validator custody).

### Signature

```
lantern_node_custody(state, node, epoch, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: the latest finalized state |
| `node` | input | `Node` |
| `epoch` | input | u64: the store's epoch |
| `count` | output | u64 |

### Returns

- `LANTERN_OK` means `count` holds the number of groups.
- `LANTERN_INVALID_OVERFLOW` means the balance sum exceeds the u64 limit.
- `LANTERN_INVALID_CONFIG` means at least one entry is active and `BALANCE_PER_ADDITIONAL_CUSTODY_GROUP` is zero. Overflow takes precedence.
- On either failure the function leaves `count` unchanged. The node reports the status in the event result.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- The node's proposer array and the state's validator array start at 8-byte aligned offsets after their headers and fit in their respective buffers.
- All four pointers are 8-byte aligned. The writable 8 bytes of `count` are disjoint from the three input buffers.

### Function does

- Select every proposer entry with `until_epoch` greater than `epoch`, preserving order and duplicates. Return zero if the selection is empty.
- For a nonempty selection, apply ETHLIB's `EthLib.Consensus.getValidatorsCustodyRequirement` to the corresponding validator indices with the node's config. An out-of-range index adds zero to the sum of effective balances.
- Divide the checked sum by `BALANCE_PER_ADDITIONAL_CUSTODY_GROUP` with integer division. Raise the quotient to at least `VALIDATOR_CUSTODY_REQUIREMENT` and then cap it at `NUMBER_OF_CUSTODY_GROUPS`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_custody` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_custody` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `node`, `epoch`, `count`.

## Function `lantern_node_eth1_check`

Reports whether the state still uses the Eth1 deposit bridge and returns its deposit index.

### Signature

```
lantern_node_eth1_check(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `out` | output | 16 bytes: u64 1 when the bridge is open, else 0; then the state's `eth1_deposit_index` |

### Returns

- `LANTERN_OK`: `out` holds them.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range. The caller supplies an aligned writable output region of 16 bytes disjoint from the state.

### Function does

- Phase0 through Deneb always return the open flag. Electra closes the bridge when the two 64-bit indices are equal. Fulu and Gloas always return the closed flag. Every fork returns the current `eth1_deposit_index` in the second word.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_eth1_check` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_eth1_check` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- The [storage adapter](../../lean/Reference/LanternReference/NodeEth1Check.lean) relates both words to the pinned ETHLIB state fields and the Electra proposer vote. [`eth1DepositIndex`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L119), [`depositRequestsStartIndex`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L169), [proposer operations](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/HonestProposer.lean#L210).

### Proofs

- The registered `equal` claims cover both output words, state and non-output memory preservation outside the stack, the 96-byte stack bound, register preservation, the ABI return, and the ordered access and retired PC traces. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_node_eth1_check/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_node_eth1_check/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_node_eth1_check/Statement.lean).
- The linked check verifies the archived layout, the fork selection and buffer arguments at `lantern_node_run`, each signed call and executable body, and the two words copied into the Node event. It emits Lean placement witnesses for all seven targets and the scalar and LX builds where available. [Linked-image check](../../tests/runner/check_node_eth1_check_linked.py).
- The x86-64 proof uses the pinned instruction semantics and covers the modeled XMM, MXCSR and MMX registers and the eight-byte return slot. ARM64 covers the modeled vector registers and FPSR. RISC-V checks Sail fetch, decode and retirement and preserves the modeled non-GPR state. The native ABI probes exercise the x87 control word and FPCR, which are absent from their respective pinned models.

### Test vectors

- The portable corpus includes both directions of the Electra inequality, equality, the unsigned maximum and differences confined to the upper 32 bits. Both presets are checked against the pinned Lean reference. Guarded ABI checks exercise the leaves directly, their Node caller, and the exact bodies mapped from linked products. [Runtime suite](../../tests/runner/node_eth1_check.sh), [reference replay](../../tests/runner/check_node_eth1_check_vectors.py).

## Function `lantern_node_produce_eth1`

The `eth1_data` vote and the `deposits` of a block to produce (phase0 and electra `validator.md`), into its draft.

### Signature

```
lantern_node_produce_eth1(state, draft, snapshot, config, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: at the slot of the block |
| `draft` | state | ByteList: a `ProduceDraft` from offset 24 |
| `snapshot` | input | ByteList: an `Eth1Snapshot` from offset 24 |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |

### Returns

- `LANTERN_OK`: the draft holds the vote and the deposits, `eth1_set` 1.
- `LANTERN_INVALID_DEPOSITS`: the block needs a deposit the snapshot lacks: one of `eth1_deposit_index` to the expected count is not among its deposits, or its leaves are fewer than the deposit count.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is short.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The vote: get_eth1_vote of the fork (phase0; electra's in electra) with `eth1_chain` the snapshot's blocks in number order and get_eth1_data of a block its `deposit_root`, `deposit_count` and `hash`. From fulu, which deprecates get_eth1_vote, the state's `eth1_data`.
- The deposit data after the vote: the vote's when its count in `eth1_data_votes`, plus 1, times 2 is above `EPOCHS_PER_ETH1_VOTING_PERIOD` * `SLOTS_PER_EPOCH` (process_eth1_data), else the state's `eth1_data`.
- The deposits: their count, with that deposit data, phase0's min(`MAX_DEPOSITS`, `deposit_count` - `eth1_deposit_index`), electra's get_eth1_pending_deposit_count, none from fulu; each the snapshot's deposit of index `eth1_deposit_index` + i, its proof lantern_deposit_proof of the snapshot's leaves, `deposit_count` and its index.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_produce_eth1` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_produce_eth1` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `draft`, `snapshot`, `config`, `scratch`.

## Function `lantern_node_produce_block`

The block of produceBlockV3 (beacon-api.md) from a state at its slot, its `ProduceDraft` and the engine's payload, or with a builder's bid that wins the choice the blinded block.

### Signature

```
lantern_node_produce_block(state, draft, request, config, result, bid, scratch, out, values) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState`: at the slot of the block; process_block runs on it |
| `draft` | input | ByteList: a `ProduceDraft` from offset 24 |
| `request` | input | The 188 bytes of the entry's `cursor`: lantern_node_produce_check's `request`, `builder_boost_factor` at byte 136, the registration's fee recipient at byte 168 |
| `config` | input | `Config` |
| `result` | input | ByteList: the SSZ bytes of the engine's result, or 0 |
| `bid` | input | ByteList: the SSZ bytes of a valid `SignedBuilderBid` of the fork, or 0; gloas: of the `SignedExecutionPayloadEnvelope` of the parent block, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set: the SSZ bytes of the fork's `BeaconBlock`, from deneb of `BlockContents`; a blinded block: of `BlindedBeaconBlock` |
| `values` | output | [`ProduceValues`](#type-producevalues) |

### Returns

- `LANTERN_OK`: `out` holds the block and the values are written.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.
- Another code: the engine's result does not decode, or process_block rejects the block (its result).

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The body of beacon-api.md: the operations in the draft's record order; the attestations of the draft's aggregates by `data.slot` descending, then `order`, at most the fork's limit, from electra those of one data joined; the draft's sync aggregate; the payload, commitments and requests of the result (bellatrix: the result is the payload; with no result, before the merge, the empty payload).
- `eth1_data` and `deposits`: the draft's when its `eth1_set` is 1, else the state's `eth1_data` and none.
- `state_root`: hash_tree_root of the state after process_block with an execution_valid of 1, or 3 with `skip_randao_verification` (no check of the reveal's signature).
- From deneb, before process_block, which changes `state`: `out` has room for the `BlockContents` (the block, its offsets, the bundle's proofs and blobs), else `LANTERN_BUFFER_TOO_SMALL` with `state` unchanged; a blinded block needs no such room.
- `execution_payload_value`: the result's `block_value`, 0 in bellatrix. `consensus_block_value`: the proposer's balance after less before, plus the payload's withdrawals to the proposer, at least 0.
- With a `bid` (from bellatrix): the choice of beacon-api.md, from the result's `block_value` (0 in bellatrix), the request's `builder_boost_factor` and the bid's `value`. The local block as above; else the blinded block:
  - The payload in the body is the stand-in: the header's fields from `parent_hash` to `block_hash`, then from deneb `blob_gas_used` and `excess_blob_gas`, its `extra_data`, no transactions, and from capella the withdrawals of lantern_get_expected_withdrawals of the state; from deneb the bid's `blob_kzg_commitments`, from electra its `execution_requests`.
  - process_block of that block. `out` then holds the `BlindedBeaconBlock`: the block's bytes with the header's SSZ bytes in place of the stand-in's, and the body's offsets after the payload's (from capella) grown by the difference.
  - `state_root`: the state's `latest_block_header.body_root` becomes the hash_tree_root of the blinded body (that of the builder's full body), its `latest_execution_payload_header.transactions_root` the header's; then hash_tree_root of the state.
  - `execution_payload_value`: the bid's `value`; `consensus_block_value` as above, with the stand-in's withdrawals; 1 at `blinded`.
  - The bid is not checked again: lantern_node_produce_bid checks it.
- Gloas (beacon-api.md, produceBlockV4): the body's operations, attestations and sync aggregate as above, then:
  - The payload: the result's `execution_payload`. On the parent's payload (full) when its `parent_hash` is the `block_hash` of the state's `latest_execution_payload_bid`; on the empty parent when it is that bid's `parent_block_hash`; else `LANTERN_INVALID_PARENT_PAYLOAD`.
  - `signed_execution_payload_bid` the self-build bid (gloas `validator.md` and `builder.md`): `parent_block_hash` the payload's `parent_hash`, `parent_block_root` the block's `parent_root`, `block_hash`, `prev_randao`, `fee_recipient` and `gas_limit` the payload's, `builder_index` `BUILDER_INDEX_SELF_BUILD`, `slot` the state's, `value` and `execution_payment` 0, `blob_kzg_commitments` the bundle's `commitments`, `execution_requests_root` the hash_tree_root of lantern_get_execution_requests of the result's request list; the signature the point at infinity (`0xc0` and 95 zero bytes).
  - `payload_attestations`: the draft's `ptc` entries with a message, in entry order.
  - `parent_execution_requests`: on full, the `execution_requests` of the envelope in `bid`, or `ExecutionRequests.empty()` when the parent block (the state's `latest_block_header`) is of a slot before gloas; on empty, `ExecutionRequests.empty()`. On full with neither: `LANTERN_INVALID_UNKNOWN_BLOCK`.
  - The envelope: `payload` the result's, `execution_requests` those of the bid's root, `builder_index` `BUILDER_INDEX_SELF_BUILD`, `beacon_block_root` the hash_tree_root of the block, `parent_beacon_block_root` the block's `parent_root`.
  - `out`: the gloas `BlockContents`: the block, the envelope, the bundle's `proofs` as `kzg_proofs` and its `blobs`.
  - The values as above. No choice of a bid: gloas has no builder-specs bids.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 464 bytes on x86-64 (return address included), 464 bytes on ARM64, 464 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_produce_block` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_produce_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `draft`, `request`, `config`, `result`, `bid`, `scratch`, `out`, `values`.

## Function `lantern_node_produce_bid`

The bid of a builder's answer to getHeader, when it is valid for a block to produce (beacon-api.md, produceBlockV3, the builder).

### Signature

```
lantern_node_produce_bid(state, bid, request, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState`: at the slot of the block |
| `bid` | input | ByteList: the JSON text of the `data` of the builder's getHeader answer |
| `request` | input | The 188 bytes of the entry's `cursor`, as lantern_node_produce_block's `request` |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set: the SSZ bytes of the fork's `SignedBuilderBid` |

### Returns

- `LANTERN_OK`: `out` holds a valid bid.
- `LANTERN_INVALID_JSON`: `bid` is no JSON of the fork's `SignedBuilderBid` (lantern_json_decode).
- `LANTERN_INVALID_BID`: a check of beacon-api.md fails; before bellatrix and from gloas always, with no change (gloas has no builder-specs bids).
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.
- Another code: a callee's check failed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The checks of beacon-api.md (process_bid, and those of process_execution_payload that need no transactions), in that order; the fee recipient is that at byte 168 of the request.
- Its `scratch`: `JSON_DECODE_SCRATCH`, the decoded bid, and that of lantern_get_expected_withdrawals.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 432 bytes on x86-64 (return address included), 432 bytes on ARM64, 592 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_produce_bid` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_produce_bid` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `bid`, `request`, `config`, `scratch`, `out`.

## Type `ProduceValues`

The values lantern_node_produce_block writes besides the block.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `blinded` | u64 | 1 for a blinded block, else 0 |
| 8 | `payload_value` | 32 bytes, little endian | execution_payload_value |
| 40 | `block_value` | u64 | consensus_block_value, in Gwei |

### Rules

- 48 bytes: the node passes its `NodeEvent` at `NodeEvent_checkpoint`, whose fields `checkpoint`, `root` and `index` hold them.
## Function `lantern_node_publish_decode`

The signed block of a publishBlockV2 body (beacon-api.md); in gloas also the signed envelope of a publishExecutionPayloadEnvelope body.

### Signature

```
lantern_node_publish_decode(body, json, scratch, out, facts) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | ByteList: the request's body |
| `json` | input | u64: 1 for a JSON body, 0 for SSZ; + 2 for a blinded block (publishBlindedBlockV2, bellatrix to fulu); in gloas + 4 for an envelope (publishExecutionPayloadEnvelope), and + 8 with it for a `SignedExecutionPayloadEnvelopeContents` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set: the SSZ bytes of the `SignedBeaconBlock`, of the `SignedBlindedBeaconBlock`, or of the `SignedExecutionPayloadEnvelope` |
| `facts` | output | 56 bytes: the block's slot, its blob count (0 before deneb and in gloas), 0, and for a blinded block the hash_tree_root of its message; an envelope: its payload's `slot_number`, the count of the Contents' `blobs` (0 for an envelope alone), 0, and its `beacon_block_root` |

### Returns

- `LANTERN_OK`: `out` and `facts` are written.
- `LANTERN_INVALID_ENCODING`: the body is no value of the fork's type (`SignedBeaconBlock` before deneb and in gloas, lantern's `SignedBlockContents` deneb to fulu, `SignedBlindedBeaconBlock` for a blinded block, `SignedExecutionPayloadEnvelope` or `SignedExecutionPayloadEnvelopeContents` for an envelope), or deneb to fulu its counts of `kzg_proofs` and `blobs` do not fit the body's `blob_kzg_commitments` (beacon-api.md), or a Contents' count of `kzg_proofs` is not `CELLS_PER_EXT_BLOB` times that of `blobs`, or a blinded block's header has a `block_hash` of zero.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_publish_decode` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_publish_decode` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `body`, `json`, `scratch`, `out`, `facts`.

## Function `lantern_node_publish_sidecars`

The sidecars of a publishBlockV2 body (beacon-api.md), deneb to fulu; in gloas, of a publishExecutionPayloadEnvelope body.

### Signature

```
lantern_node_publish_sidecars(body, json, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | ByteList: the request's body, which lantern_node_publish_decode took; in gloas a `SignedExecutionPayloadEnvelopeContents`, or with `json` + 2 the SSZ bytes of a gloas `BlockContents` (the produce cache) |
| `json` | input | u64: 1 for a JSON body, 0 for SSZ; in gloas + 2 for a `BlockContents` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList: the sidecars, each a ByteList of its SSZ bytes, back to back from offset 24 |

### Returns

- `LANTERN_OK`: `out` holds the sidecars.
- `LANTERN_INVALID_ENCODING`: the body does not decode.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or `out` is short.

### Function does

- Deneb and electra: get_blob_sidecars of the block, `blobs` and `kzg_proofs`, each `kzg_commitment_inclusion_proof` by ssz_build_proof of the body.
- Fulu: get_data_column_sidecars_from_block of the block and, for each blob, crypto_kzg_compute_cells of it and its `CELLS_PER_EXT_BLOB` proofs; `NUMBER_OF_COLUMNS` sidecars, and none for a block without commitments (fulu validator.md, get_data_column_sidecars).
- Gloas: get_data_column_sidecars (gloas builder.md) of the envelope's `beacon_block_root`, its payload's `slot_number` and, for each blob, crypto_kzg_compute_cells of it and its `CELLS_PER_EXT_BLOB` proofs of `kzg_proofs`; `NUMBER_OF_COLUMNS` sidecars, and none without blobs.
- Gloas with `json` + 2: the envelope is the `BlockContents`' `execution_payload_envelope`, the proofs and blobs its `kzg_proofs` and `blobs`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: deneb to fulu 512 bytes on x86-64 (return address included), 496 bytes on ARM64, 496 bytes on RISC-V; gloas 272 bytes on x86-64, 256 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_publish_sidecars` in the object of deneb to gloas, with `_` before it on macOS; `lantern_node_publish_sidecars` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `body`, `json`, `scratch`, `out`.

## Function `lantern_node_publish_check`

The checks of `broadcast_validation` (beacon-api.md, publishBlockV2) of a block and its sidecars; in gloas also of an envelope and its sidecars (publishExecutionPayloadEnvelope).

### Signature

```
lantern_node_publish_check(seen, store, gossip, head, proposer, justified, settings, config, block, sidecars, level, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | `Seen` |
| `store` | input | `Store` |
| `gossip` | input | [`NodeGossip`](#type-nodegossip): its `topic` and `subnet` are not read |
| `head` | input | `BeaconState`: the head's post-state |
| `proposer` | state | `BeaconState`: the parent's post-state, changed by process_block with level 2 or 3; for an envelope its block's post-state, not changed |
| `justified` | input | `BeaconState`: the post-state of the justified root, or 0 |
| `settings` | input | asm-crypto `KzgSettings`, or 0 |
| `config` | input | `Config` |
| `block` | input | ByteList: the `SignedBeaconBlock`, or the `SignedExecutionPayloadEnvelope` |
| `sidecars` | input | ByteList of lantern_node_publish_sidecars, or 0 |
| `level` | input | u64: 1 gossip, 2 consensus, 3 consensus_and_equivocation; + 256 for a blinded block, a `SignedBlindedBeaconBlock` with no sidecars (bellatrix to fulu); + 512 for an envelope (gloas) |
| `scratch` | scratch | `Scratch` |

### Returns

- `LANTERN_OK`: every check holds.
- The result of the first check that fails: the beacon_block topic's, then each sidecar's topic's (lantern_node_gossip; `LANTERN_GOSSIP_IGNORE` or `LANTERN_GOSSIP_REJECT`), then from level 2 process_block's, and `LANTERN_INVALID_STATE_ROOT` for another state root.
- An envelope: the execution_payload topic's, then each sidecar's topic's; `LANTERN_INVALID_DATA_UNAVAILABLE` for no sidecars while the bid of `proposer` has `blob_kzg_commitments`; at level 3 `LANTERN_EQUIVOCATION` for another `BlockNode` of the store with the slot and proposer of the envelope's block.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` or the state's room is short.

### Function does

- A check that does not hold gives seen back the bytes it had (lantern_seen_restore): the checks of a block to publish add nothing to seen unless all hold.
- Level 3 adds no check: the beacon_block topic's checks already ignore a second block of a proposer and slot.
- An envelope: the execution_payload topic's checks with `proposer` as the state of the envelope's block, then each column sidecar's data_column_sidecar topic's checks on its subnet (its index modulo `DATA_COLUMN_SIDECAR_SUBNET_COUNT`). Level 2 adds no check: verify_execution_payload_envelope (gloas fork-choice.md) changes no state, and the topic's checks hold each of its checks but the execution engine's. Level 3 looks for another block of the store with the same slot and proposer (beacon-APIs: the envelope's beacon block is not an equivocation).
- A blinded block: lantern_validate_blinded_block_gossip in place of the beacon_block topic's checks; from level 2 the blinded transition of beacon-api.md (the block with the stand-in payload, in scratch, decoded, then process_block; the state's `latest_block_header.body_root` and `latest_execution_payload_header.transactions_root` then the roots of the blinded block's body and header). The checks leave `seen` as it was in every case, so the full block passes the beacon_block topic's checks when the builder's broadcast brings it.
- A status or result but `LANTERN_OK` leaves `seen` as it was: the counts of its parts (`keys`, `bits`, `blocks`, `headers`, `header_bytes`, `roots`) go back to those before the call, so the entries the checks added go. The checks of these topics only add entries.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 368 bytes on x86-64 (return address included), 368 bytes on ARM64, 368 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_publish_check` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_publish_check` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `seen`, `store`, `gossip`, `head`, `proposer`, `justified`, `settings`, `config`, `block`, `sidecars`, `level`, `scratch`.

## Function `lantern_node_pending`

Borrows a view of a pending queue or the pending payment vector in a BeaconState.

### Signature

```
lantern_node_pending(state, kind, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | portable `BeaconState` of the selected fork and preset |
| `kind` | input | little-endian u64, with 0 for `pending_deposits`, 1 for `pending_partial_withdrawals`, 2 for `pending_consolidations`, 3 for `builder_pending_payments`, and 4 for `builder_pending_withdrawals` |
| `out` | output | 24 bytes containing the state-relative byte offset, item count and item stride as little-endian u64s at bytes 0, 8 and 16 |

### Returns

- `LANTERN_OK` when the requested field exists at the selected fork. Empty queues have count zero with their current offset and the same stride as nonempty queues.
- `LANTERN_NO_STATE_ANSWER` for kinds 0 to 2 before Electra, kinds 3 and 4 before Gloas, and every u64 value above 4. All 24 output bytes are preserved on this status.

### Caller must

- Supply an eight-byte aligned, readable, non-wrapping `BeaconState` with its full accessible extent for the selected fork and preset. The embedded size fits that extent. Each PartRef points to a part within the state. The variable pending arrays start at eight-byte aligned offsets at or beyond the fixed prefix. The selected array's count times its stride fits in the part's extent.
- Supply a readable, eight-byte aligned, non-wrapping kind buffer and a writable, eight-byte aligned, non-wrapping output buffer. Keep the full output extent byte-disjoint from both input extents, code, constants and stack.
- Check status before reading the view. Resolve it against a live state in the same layout, and check the count or nonempty requested byte range before forming a native item address. Keep state-relative offsets across chunks and use the current state buffer when consuming the view. State mutation that changes the pending layout or count invalidates a previously borrowed view.

### Function does

- Before Electra, returns without reading either input. Starting at Electra it reads the kind word. For each available variable queue it reads only its two PartRef words. Gloas builder payments use a fixed offset and a count of twice `SLOTS_PER_EPOCH`.
- The first three item types are in SSZ order. `PendingDeposit` has stride 192 with pubkey, withdrawal credentials, amount, signature and slot at bytes 0, 48, 80, 88 and 184. `PendingPartialWithdrawal` has stride 24 with validator index, amount and withdrawable epoch at bytes 0, 8 and 16. `PendingConsolidation` has stride 16 with source and target validator indices at bytes 0 and 8. ETHLIB's preset-specific limits apply before Gloas. Gloas uses progressive lists for the three queues.
- Gloas stores a `BuilderPendingPayment` with stride 56, weight at byte 0, withdrawal at byte 8 and proposer index at byte 48. A `BuilderPendingWithdrawal` has stride 40 with fee recipient at byte 0, amount at byte 24 and builder index at byte 32. The in-place builder types have four padding bytes after the fee recipient.
- The kind and fork are public. Queue contents, descriptor values and pre-call output contents may be private. Both inputs remain byte-for-byte unchanged.

### Function never

- Calls another function, makes an OS call or records an external effect.

### Limits

- Own stack usage is eight bytes on x86-64, including the return slot, and zero bytes on ARM64 and RISC-V.
- The function executes a bounded sequence independent of the item counts. There is no item traversal.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_pending` in the objects for Phase 0 through Gloas, with `_` before it on macOS, and `lantern_node_pending` inside each object. Each x86-64 and ARM64 accelerated object provides its corresponding `lx_` entry.
- Convention: the core ABI for each ISA. Each argument is one pointer, and the return register holds an unsigned 64-bit status.
- Argument order: `state`, `kind`, `out`.

### Reference

- The pinned ETHLIB [BeaconState field definitions](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L180) give the fork gates and [queue types and limits](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/State.lean#L55). The element types are defined in [Requests.lean](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Requests.lean#L41) and [Builder.lean](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Builder.lean#L54).
- [Lantern.Reference.NodePending](../../lean/Reference/LanternReference/NodePending.lean) projects the pinned fields and relates their values to the portable layout.

### Proofs

- The registered `equal` claims cover status, all three output words and frame preservation for both presets and every fork and kind. They establish the modeled ABI, stack and step bounds, permitted reads and writes, and absence of calls and effects. The two-run proofs compare retired PCs and the ordered visible access traces for public kind words. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_node_pending/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_node_pending/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_node_pending/Statement.lean).
- The linked-image checker verifies the two caller dispatches, each exact executable leaf body, its preset constants and signed branches, and admissibility at the checked addresses. It covers scalar and LX profiles where available. RISC-V placement uses a uniform public load bias when an ELF image starts below the board's RAM window. The checker also verifies two readable bytes past the RISC-V leaf for compressed-instruction fetch. [Linked-image checker](../../tests/runner/check_node_pending_linked.py).
- The x86-64 model preserves XMM, MXCSR and MMX and accounts for the return-address read. The ARM64 model preserves vector registers and FPSR. The guarded ABI checks cover the x87 control word and FPCR, which the respective formal models omit. The RISC-V proof preserves Sail's modeled non-GPR state.

### Test vectors

- The shared corpus checks the same 960 cases against the Lean reference and the native harness. It covers empty and populated fields, full-width unknown kinds, and kind and state reads at each fork gate. The native and mapped suite checks protected input extents, output bounds and floating-point control registers. Its caller cases exercise the actual JSON and SSZ entry points with relocated state and scratch buffers, short scratch and empty queues. [Vector generator](../../tests/generator/node_pending.py), [runtime runner](../../tests/runner/node_pending.sh), [reference runner](../../tests/runner/node_pending_reference.sh).

## Function `lantern_node_blinded_block`

The blinded block of a block's SSZ bytes (beacon-api.md, getBlindedBlock).

### Signature

```
lantern_node_blinded_block(block, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | ByteList: the SSZ bytes of a `SignedBeaconBlock` of the fork |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList: the SSZ bytes of the `SignedBlindedBeaconBlock` of the fork; before bellatrix the bytes of `block` |

### Returns

- `LANTERN_OK`: `out` holds them, its `count` set.
- `LANTERN_INVALID_ENCODING`: `block` is no SSZ encoding of the type.
- `LANTERN_INVALID_EVENT`: gloas, whose blocks have no blinded form (beacon-APIs v5.0.0-beta.0).
- `LANTERN_BUFFER_TOO_SMALL`: `out` has too little room, or `scratch` fewer bytes than the decoded block, `LANTERN_SCRATCH_FIXED`, the header and its hash lists take.

### Function does

- From bellatrix: the `ExecutionPayloadHeader` of the body's `execution_payload`, as process_execution_payload builds it (its `transactions_root` and, from capella, `withdrawals_root` the hash_tree_root of the payload's lists), of the block that ssz_deserialize gives in `scratch`; its SSZ bytes in the payload's place.
- The other bytes are those of `block`: the `SignedBlindedBeaconBlock` has the fields of the `SignedBeaconBlock` in their order, the body's `execution_payload_header` where its `execution_payload` is. The offsets in the body's fixed part of the fields after it (from capella `bls_to_execution_changes`, from deneb `blob_kzg_commitments`, from electra `execution_requests`) grow by the header's bytes less the payload's.
- So the blinded block has the block's hash_tree_root.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_blinded_block` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_blinded_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `block`, `scratch`, `out`.

## Function `lantern_node_event_roots`

The roots of a head event (beacon-api.md, eventstream) of a block's post-state.

### Signature

```
lantern_node_event_roots(state, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork: a block's post-state |
| `config` | input | `Config`: its `StateCache` |
| `scratch` | scratch | `Scratch` |
| `out` | output | 4 roots of 32 bytes: the block root, the state root, the previous and the current duty dependent roots |

### Returns

- `LANTERN_OK`: `out` holds them.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` has fewer than S(2) bytes.
- The statuses of lantern_get_block_root_at_slot and lantern_state_root.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The state root: the `state_root` of `latest_block_header`; when it is zero, lantern_state_root of the state.
- The block root: hash_tree_root of `latest_block_header` with the state root as `state_root`.
- With e the epoch of the state's slot: get_block_root_at_slot(state, compute_start_slot_at_epoch(e - 1) - 1) and get_block_root_at_slot(state, compute_start_slot_at_epoch(e) - 1). Each that underflows is the genesis block root: get_block_root_at_slot(state, 0) when the state's slot is above 0, else the block root.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_event_roots` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_event_roots` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `config`, `scratch`, `out`.

## Function `lantern_node_attestation`

validate_on_attestation of an `Attestation` in SSZ bytes, then on_attestation with its target checkpoint state.

### Signature

```
lantern_node_attestation(store, data, is_from_block, state, scratch, result, target) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `data` | input | ByteList |
| `is_from_block` | input | u64: 1 or 0 |
| `state` | input | `BeaconState`: `store.checkpoint_states[attestation.data.target]`, or 0 |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |
| `target` | output | Checkpoint |

### Returns

- `LANTERN_OK`: `result` is a code of lantern_validate_on_attestation, `LANTERN_NEED_TARGET_STATE` with the target in `target` when `state` is 0, that of lantern_on_attestation, or `LANTERN_INVALID_ENCODING`.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_on_attestation, or `scratch` cannot hold the decoded attestation.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attestation` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attestation` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `data`, `is_from_block`, `state`, `scratch`, `result`, `target`.

## Function `lantern_node_attester_slashing`

on_attester_slashing of an `AttesterSlashing` in SSZ bytes.

### Signature

```
lantern_node_attester_slashing(store, data, state, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `store` | state | `Store` |
| `data` | input | ByteList |
| `state` | input | `BeaconState`: `store.block_states[store.justified_checkpoint.root]` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is that of lantern_on_attester_slashing, or `LANTERN_INVALID_ENCODING`.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_on_attester_slashing, or `scratch` cannot hold the decoded slashing.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attester_slashing` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attester_slashing` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `store`, `data`, `state`, `scratch`, `result`.

## Function `lantern_node_gossip`

The gossip validation of the topic of a `NodeGossip` for SSZ bytes, decoded with the fork's types, with the stores and states the topic reads.

### Signature

```
lantern_node_gossip(seen, store, gossip, head, proposer, justified, settings, config, data, scratch, result, root, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `seen` | state | `Seen` |
| `store` | input | `Store` |
| `gossip` | input | [`NodeGossip`](#type-nodegossip): its 48 bytes from `time_ms`; `fc_head` and `envelope` are read for execution_payload_bid and proposer_preferences only |
| `head` | input | `BeaconState`: the head's post-state; execution_payload_bid: the post-state of the bid's parent, or 0 |
| `proposer` | state | `BeaconState`: a copy of the parent's post-state, or 0 |
| `justified` | input | `BeaconState`: the post-state of the justified root, or 0; gloas execution_payload and data_column_sidecar: the post-state of the message's block, or 0 |
| `settings` | input | asm-crypto `KzgSettings`, or 0 |
| `config` | input | `Config` |
| `data` | input | ByteList: the uncompressed message |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |
| `root` | output | Root |
| `index` | output | u64, then `NODE_BID_BYTES` (72) bytes |

### Returns

- `LANTERN_OK`: `result` is that of the topic's lantern_validate_<topic>_gossip, `LANTERN_GOSSIP_REJECT` when `data` is no value of the topic's type, or `LANTERN_GOSSIP_IGNORE` for a topic of no type in the fork or a proposer state whose slots do not run.
- `LANTERN_BUFFER_TOO_SMALL`: as the topic's function or lantern_process_slots, or `scratch` cannot hold the decoded value.

### Function does

- The types: beacon_block `SignedBeaconBlock`, beacon_aggregate_and_proof `SignedAggregateAndProof`, beacon_attestation `Attestation` (`SingleAttestation` from electra), voluntary_exit `SignedVoluntaryExit`, proposer_slashing `ProposerSlashing`, attester_slashing `AttesterSlashing`, sync_committee_contribution_and_proof `SignedContributionAndProof`, sync_committee `SyncCommitteeMessage`, bls_to_execution_change `SignedBLSToExecutionChange`, blob_sidecar `BlobSidecar`, data_column_sidecar `DataColumnSidecar`; from fulu proposer_preferences `SignedProposerPreferences` (in fulu, the messages of the epoch before the gloas fork: gloas p2p-interface.md, proposer_preferences); from gloas execution_payload_bid `SignedExecutionPayloadBid`, execution_payload `SignedExecutionPayloadEnvelope`, payload_attestation_message `PayloadAttestationMessage`; lantern's `GOSSIP_BLINDED_BLOCK` (64, no gossip topic: publishBlindedBlockV2's checks) `SignedBlindedBeaconBlock` from bellatrix to fulu, of lantern_validate_blinded_block_gossip, as beacon_block in every other way, with nothing in `root` and `index`.
- beacon_block, the blinded block, blob_sidecar and data_column_sidecar (to fulu): lantern_process_slots of the proposer state to the slot of the message's block header, when the state is before it. With no proposer state, the head state is the proposer state.
- execution_payload_bid: lantern_process_slots of the proposer state to the bid's `slot`; proposer_preferences: to compute_shuffling_lookahead_start_slot of the epoch of its `proposal_slot`; each when the state is before it.
- Gloas data_column_sidecar: lantern_validate_data_column_sidecar_gossip of gloas with the post-state of the sidecar's block (`justified`); a valid one gives its `beacon_block_root` in `root` and its `index` in `index`.
- execution_payload: lantern_validate_execution_payload_envelope_gossip with the post-state of its block (`justified`); a valid one gives its `beacon_block_root` in `root`.
- payload_attestation_message: lantern_validate_payload_attestation_message_gossip with the head state.
- execution_payload_bid: lantern_validate_execution_payload_bid_gossip with `fc_head`, the post-state of the bid's parent (`head`), the proposer state and the parent's envelope (`envelope`, decoded; bytes of no envelope count as none); a valid one gives its `value` in `index`.
- proposer_preferences: lantern_validate_proposer_preferences_gossip with `fc_head` and the proposer state. With no proposer state, `LANTERN_GOSSIP_IGNORE` with no check when lantern_block_lookup finds the `dependent_root` in the store at a slot at most compute_shuffling_dependent_slot of the epoch of `proposal_slot` (the spec reads the state there); else the checks run with none. Valid ones give their `proposal_slot` in `index`.
- Gloas: a state of the check that is 0 (of another fork, or not held), for a root the store holds, gives `LANTERN_GOSSIP_IGNORE` with no check (lantern_node_gossip_held); the spec reads that state there.
- Bellatrix beacon_block: the justified state, or the head state with none.
- A valid beacon_block: hash_tree_root of its message in `root`, the length of its body's `blob_kzg_commitments` (0 before deneb; gloas: of its bid's) in `index`, and at `index` + 8 its bid's `parent_block_hash`, `block_hash` and `builder_index` (gloas). The 72 bytes after `index` are zero for every other message and fork.
- A valid blob_sidecar or data_column_sidecar: hash_tree_root of its `signed_block_header.message` in `root`, its `index` in `index`.
- A valid sync_committee message: in `root` four u64, its `slot`, 2^`subnet`, 0 and 0.
- A valid beacon_attestation: in `root` four u64, its `data.slot`, its committee index (`data.index` before electra, `committee_index` from electra), its member and 0. The member, from electra: the place of `attester_index` in lantern_get_beacon_committee of the head state, that slot and that committee index (with the `CommitteeCache` of the config) + 2^16 times the committee's length; before electra 0. The spec's validation reads that committee of the head state too.
- Decodes into the end of `scratch`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_gossip` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_gossip` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `seen`, `store`, `gossip`, `head`, `proposer`, `justified`, `settings`, `config`, `data`, `scratch`, `result`, `root`, `index`.

## Function `lantern_node_sig_input`

The inputs of the signature check of a beacon_attestation message, as a SigEntry for a SigTable.

### Signature

```
lantern_node_sig_input(node, store, head, data, scratch, entry) -> status, written
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | `Node` |
| `store` | input | `Store` |
| `head` | input | `BeaconState`: the head's post-state of the GOSSIP work |
| `data` | input | ByteList: the message's SSZ bytes |
| `scratch` | scratch | `Scratch` |
| `entry` | output | [`SigEntry`](block-processing.md#type-sigentry) of one key |

### Returns

- `LANTERN_OK`: `written` 1 when `entry` holds the inputs, else 0.
- A status of get_domain or compute_signing_root.

### Function does

- With the fork of the store's slot and of head's slot the same: lantern_node_attestation_sig of that fork. Else nothing, `written` 0: as for lantern_node_gossip, such a head gives IGNORE.

### Function never

- Makes an OS call.
- Writes outside `entry`, `scratch` and its own stack.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sig_input`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- `written` is returned in x1, rdx, a1.
- Argument order: `node`, `store`, `head`, `data`, `scratch`, `entry`.

## Function `lantern_node_attestation_sig`

The inputs of the signature check of a SingleAttestation's SSZ bytes, as validate_beacon_attestation_gossip makes it.

### Signature

```
lantern_node_attestation_sig(head, data, scratch, entry) -> status, written
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `head` | input | `BeaconState` |
| `data` | input | ByteList |
| `scratch` | scratch | `Scratch` |
| `entry` | output | `SigEntry` of one key |

### Returns

- `LANTERN_OK`: `written` 1 when `entry` holds the inputs, else 0.
- A status of get_domain or compute_signing_root.

### Function does

- From electra: with 240 bytes (a SingleAttestation, whose SSZ bytes are its value) and an attester below the validators of head: the attester's pubkey of head as the key, compute_signing_root(data, get_domain(head, DOMAIN_BEACON_ATTESTER, data.target.epoch)) as the message, the signature, `keys` 1 and `valid` `SIG_UNKNOWN`.
- Before electra, or other bytes: `written` 0.
- The entry's inputs are those of the attester's check of validate_beacon_attestation_gossip with head; when they are not, no check reads the entry: lantern_sig_find compares them byte for byte.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_attestation_sig` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_attestation_sig` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- `written` is returned in x1, rdx, a1.
- Argument order: `head`, `data`, `scratch`, `entry`.

## Function `lantern_node_blob_sidecar`

The checks a reader of a BlobSidecarsByRange or BlobSidecarsByRoot response makes on a `BlobSidecar` in SSZ bytes, then the root of its block.

### Signature

```
lantern_node_blob_sidecar(data, config, settings, scratch, result, root) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList |
| `config` | input | `Config` |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |
| `root` | output | Root |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` and `root` holds hash_tree_root of `signed_block_header.message`; `LANTERN_INVALID_ENCODING` when `data` is no `BlobSidecar`; or `LANTERN_INVALID_BLOB_SIDECAR` when a check fails.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded sidecar, or has less than `CRYPTO_KZG_SCRATCH` of asm-crypto after it.

### Function does

- The checks, in order: `index` is below `MAX_BLOBS_PER_BLOCK` (deneb) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (electra) of `config`; lantern_verify_blob_sidecar_inclusion_proof; `crypto_kzg_verify_blob_kzg_proof` of `blob`, `kzg_commitment` and `kzg_proof`. A blob, commitment or proof it cannot decode fails.
- Decodes into the end of `scratch`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_blob_sidecar` in the object of deneb to electra, with `_` before it on macOS; `lantern_node_blob_sidecar` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `config`, `settings`, `scratch`, `result`, `root`.

## Function `lantern_node_column_sidecar`

The checks a reader of a DataColumnSidecarsByRange or DataColumnSidecarsByRoot response makes on a `DataColumnSidecar` in SSZ bytes, then the root of its block.

### Signature

```
lantern_node_column_sidecar(data, config, settings, scratch, result, root, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList |
| `config` | input | `Config` |
| `settings` | input | asm-crypto `KzgSettings` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |
| `root` | output | Root |
| `state` | input | Gloas: `BeaconState`, the post-state of the sidecar's block; not read before gloas |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` and `root` holds hash_tree_root of `signed_block_header.message` (gloas: its `beacon_block_root`); `LANTERN_INVALID_ENCODING` when `data` is no `DataColumnSidecar`; or `LANTERN_INVALID_COLUMN_SIDECAR` when a check fails.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded sidecar, or the room the checks need after it.

### Function does

- The checks, in order: lantern_verify_data_column_sidecar with `config`; lantern_verify_data_column_sidecar_inclusion_proof; lantern_verify_data_column_sidecar_kzg_proofs with `settings`.
- Gloas: lantern_verify_data_column_sidecar, then lantern_verify_data_column_sidecar_kzg_proofs, each with the `blob_kzg_commitments` of `state.latest_execution_payload_bid` (the sidecar has no header, inclusion proof or commitments).
- Decodes into the end of `scratch`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_column_sidecar` in the object of fulu to gloas, with `_` before it on macOS; `lantern_node_column_sidecar` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `config`, `settings`, `scratch`, `result`, `root`, `state`.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.

## Function `lantern_node_db_scan`

Adds the records of a segment file to the node's `Db`, as a start does with the files of an earlier run.

### Signature

```
lantern_node_db_scan(node, segment, segment_kind, bytes, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | state | `Node` |
| `segment` | input | u64: the segment's number |
| `segment_kind` | input | u64: 0 for a block segment, 1 for a sidecar segment, 2 for a state segment |
| `bytes` | input | ByteList: the file's bytes from its start |
| `valid` | output | u64: the bytes of the whole records added |

### Returns

- `LANTERN_OK`, or a status of lantern_db_scan of the node's `Db` ([db.md](db.md#function-lantern_db_scan)).

### Caller must

- Pass each segment once, in ascending order, the block segments before the sidecar segments and those before the state segments, before the node's first step; cut each file to `valid` before the node appends to it.

### Function does

- lantern_db_scan of the node's `Db`.
- The segment is then the one of its kind the node appends to, at `valid`, unless the one it has is higher.
- `db_next_slot` takes the `Db`'s `end_slot` when that is more, and `earliest_slot` the `Db`'s first slot with a block when that is less.
- A state segment: it is `archive_segment`, at `valid` (`archive_end`), unless that one is higher; `archive_slot` takes the highest slot of its state records when that is more, and `archive_first` the lowest when that is less.
- A sidecar segment: it is the backfill's sidecar segment, at `valid`, when `backfill_sidecar_segment` is 2^64 - 1. A block segment: it is the backfill's segment, at `valid`, when `backfill_segment` is 2^64 - 1. Each of its envelope records with a slot below `envelope_slot`: `envelope_slot` takes the slot. Each of its block records with a slot below `backfill_slot`: `backfill_slot` and `backfill_next` take the slot and `backfill_root` the record's `parent_root` (bytes 116 to 147 of its SSZ bytes).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_scan`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `node`, `segment`, `segment_kind`, `bytes`, `valid`.

## Function `lantern_node_anchor`

The anchor of a node that starts at a genesis state: the state with room, and its block.

### Signature

```
lantern_node_anchor(data, room, scratch, state, block) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: the SSZ bytes of a `BeaconState` of the fork |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `scratch` | scratch | `Scratch` |
| `state` | output | `BeaconState`, its `size` set by the caller |
| `block` | output | `BeaconBlock`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `state` and `block` hold the anchor.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded state and the block's bytes, `state` is below lantern_beacon_state_copy_size of the decoded state and `room`, or `block` cannot hold the block.
- `LANTERN_INVALID_ENCODING`: `data` is not the SSZ bytes of a `BeaconState` of the fork.
- `LANTERN_INVALID_ANCHOR`: the `body_root` of the state's `latest_block_header` is not hash_tree_root of the default `BeaconBlockBody` of the fork (gloas: nor of the body of the test genesis, below), so the state is not at a block with the default body, such as genesis.
- `LANTERN_INVALID_OVERFLOW` if the required state copy size exceeds the largest u64.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- `state`: the decoded state, as lantern_beacon_state_copy gives it with `room`.
- `block`: the `slot`, `proposer_index` and `parent_root` of the state's `latest_block_header`; its `state_root` when not zero, else hash_tree_root of the state, as process_slot fills it; and the default `BeaconBlockBody` of the fork (the SSZ default value: zero fixed fields and empty lists).
- Restores the `size` field of `scratch`.
- Gloas: when the header's `body_root` is not that of the default body, the body of the test genesis of consensus-specs (tests/core/pyspec/eth_consensus_specs/test/helpers/genesis.py): the default body with the state's `latest_execution_payload_bid` as its bid's `message`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_anchor` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_anchor` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `room`, `scratch`, `state`, `block`.

## Function `lantern_node_anchor_block`

The anchor of a node that starts again from its own history: a finalized block's post-state and the block, as a `NODE_ACT_DB_STATE` named them.

### Signature

```
lantern_node_anchor_block(data, room, scratch, state, block) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: two ByteLists, the second at the first multiple of 8 after the first: the SSZ bytes of a `BeaconState` of the fork, then those of its block's `BeaconBlock` |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `scratch` | scratch | `Scratch` |
| `state` | output | `BeaconState`, its `size` set by the caller |
| `block` | output | `BeaconBlock`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `state` and `block` hold the anchor.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_node_anchor, or `block` cannot hold the block's message.
- `LANTERN_INVALID_ENCODING`: `data` is not of that form (each ByteList with `offset` 24 and `size` 24 + `count`, inside `data`), or a part is not the SSZ bytes of its type.
- `LANTERN_INVALID_ANCHOR`: the block's slot is not the state's, or its `state_root` is not hash_tree_root of the state.
- `LANTERN_INVALID_OVERFLOW` if the required state copy size exceeds the largest u64.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- `state`: the decoded state, as lantern_beacon_state_copy gives it with `room`.
- `block`: the decoded block.
- Restores the `size` field of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_anchor_block` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_anchor_block` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `room`, `scratch`, `state`, `block`.

## Function `lantern_node_state_bytes`

The SSZ bytes of a beacon state of the fork.

### Signature

```
lantern_node_state_bytes(state, scratch, out, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set by the caller |
| `size` | output | u64: 24 + the bytes of the state's SSZ encoding |

### Returns

- `LANTERN_OK`: `out` holds the encoding at offset 24.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is below `size`, or `scratch` is short; `size` is written all the same when `scratch` holds what ssz_serialize_size needs.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- ssz_serialize_size, then ssz_serialize of asm-ssz with the fork's `BeaconState` type.
- Restores the `size` field of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_state_bytes` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_state_bytes` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `scratch`, `out`, `size`.

## Function `lantern_node_upgrade`

upgrade_to_<fork> of the object's fork: the state of the fork from a state of the fork before, at the fork's first slot.

### Signature

```
lantern_node_upgrade(pre, room, config, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pre` | input | `BeaconState` of the fork before, at the fork's first slot |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `out` | output | `BeaconState`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the upgraded state.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is below what lantern_upgrade_size gives for `pre` and `room`, or `scratch` is short. Checked before `out` is written.
- `LANTERN_INVALID_SLOT`: phase0, which has no upgrade.
- The statuses of lantern_upgrade_to_<fork>.

### Function does

- lantern_upgrade_size, then lantern_upgrade_to_<fork> of [fork-upgrades.md](fork-upgrades.md).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_upgrade` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_upgrade` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `pre`, `room`, `config`, `scratch`, `out`.

## Function `lantern_node_replay`

The post-state again of a block the node imported: state_transition with validate_result 0, as the node checked the block when it imported it.

### Signature

```
lantern_node_replay(data, state, config, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: the `SignedBeaconBlock`'s SSZ bytes |
| `state` | state | `BeaconState` of the fork: the post-state of the block's parent, which becomes the block's |
| `config` | input | `Config` |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is that of lantern_state_transition, or `LANTERN_INVALID_ENCODING` when `data` is no `SignedBeaconBlock`.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_state_transition, or `scratch` cannot hold the decoded block.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- lantern_state_transition with `TransitionOptions` of validate_result 0, execution_valid 1 and slots_done 1.
- Restores the `size` field of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_replay` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_replay` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `state`, `config`, `scratch`, `result`.

## Function `lantern_node_backfill`

The proposer signature of a block older than a state, as a backfill checks it (phase0 `p2p-interface.md`: the signature is not part of the block's hash chain).

### Signature

```
lantern_node_backfill(data, state, config, root, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: the `SignedBeaconBlock`'s SSZ bytes, of any fork |
| `state` | input | `BeaconState` of the fork: a state at or after the block's slot |
| `config` | input | `Config` |
| `root` | input | Root: hash_tree_root of the block's message |
| `scratch` | scratch | `Scratch` |
| `result` | output | `Result` |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID`, `LANTERN_INVALID_ENCODING` for fewer than 184 bytes, `LANTERN_INVALID_PROPOSER_INDEX` for a `proposer_index` of no validator, or `LANTERN_INVALID_BLOCK_SIGNATURE`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the check.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- The block's `slot` and `proposer_index` are bytes 100 and 108 of `data`, and its signature bytes 4 to 99, in every fork.
- A block at `GENESIS_SLOT`: `LANTERN_VALID`; the genesis block has no proposer.
- Else `LANTERN_VALID` when `proposer_index` is below the length of the state's validators and bls.Verify(the validator's pubkey, compute_signing_root(`root`, domain), signature), with domain compute_domain(`DOMAIN_BEACON_PROPOSER`, compute_fork_version(the epoch of the slot), the state's `genesis_validators_root`): the block's own fork version, as its proposer signed it. A validator's index and pubkey never change, so a later state has them.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 240 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_backfill` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_backfill` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `state`, `config`, `root`, `scratch`, `result`.

## Function `lantern_node_block_header`

The SignedBeaconBlockHeader of a `SignedBeaconBlock` in SSZ bytes: the message's fields, hash_tree_root of its body, and the signature.

### Signature

```
lantern_node_block_header(data, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: the SSZ bytes of a `SignedBeaconBlock` of the fork |
| `scratch` | scratch | `Scratch` |
| `out` | output | `SignedBeaconBlockHeader`: 208 bytes |

### Returns

- `LANTERN_OK`: `out` holds the header.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the decoded block.
- `LANTERN_INVALID_ENCODING`: `data` is not the SSZ bytes of a `SignedBeaconBlock` of the fork.

### Function does

- Restores the `size` field of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_block_header` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_block_header` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `scratch`, `out`.

## Function `lantern_node_state_checkpoints`

The `previous_justified_checkpoint`, `current_justified_checkpoint` and `finalized_checkpoint` of a state, in that order: the finality checkpoints of the Beacon API.

### Signature

```
lantern_node_state_checkpoints(state, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` of the fork |
| `out` | output | 3 Checkpoint values: 120 bytes |

### Returns

- `LANTERN_OK`, always.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.
- Align state and output to 8 bytes. Provide 120 writable output bytes disjoint from the input state.

### Function does

- Copies the previous justified, current justified and finalized checkpoints to output offsets 0, 40 and 80 respectively. Each copy preserves all 40 bytes.
- Returns `LANTERN_OK` and leaves the state unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 32 instructions on x86-64, 33 on ARM64 and 35 on RISC-V, including return.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_state_checkpoints` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_state_checkpoints` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `state`, `out`.

### Reference

- [NodeStateCheckpoints.spec](../../lean/Reference/LanternReference/NodeStateCheckpoints.lean) uses the three checkpoint fields of pinned ETHLIB’s `BeaconState`. The `corresponds` theorem identifies the result with those fields in order. Each checkpoint consists of a little-endian epoch and a 32-byte root.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_state_checkpoints/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_state_checkpoints/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_state_checkpoints/Statement.lean) cover the status, three output checkpoints, frame, ABI, access permissions, stack, effects and termination. Each ISA also checks non-vacuity and both traces.
- [Linked checks](../../tests/runner/check_node_state_checkpoints_linked.py) compare public fork entries with the proved bytes. [Vectors](../../tests/runner/node_state_checkpoints.c) check both presets and all eight forks.

### Performance

The section 9 candidate inlines the 120-byte copy in fifteen load/store pairs and removes the temporary stack frame. Measurements compare linked Gloas code from `b62c2c40` with the candidate. Each trial used a hot state and output buffer with a varying first epoch, alternating the order of the two versions. The candidate was faster in all 15 paired trials per preset. Median nanoseconds per call, mainnet followed by minimal, were as follows.

- AMD EPYC 4345P, Linux x86-64, four million calls per trial — 4.297 to 1.874 and 4.061 to 1.842.
- Apple M5, macOS ARM64, four million calls per trial — 15.088 to 2.101 and 15.051 to 2.110.
- QEMU RISC-V on the EPYC host, 450,000 calls per trial — 35.927 to 18.122 and 35.493 to 18.012. These times measure emulation.


## Function `lantern_node_new_payload`

The HTTP/1.1 request of engine_newPayload for the execution payload of a `SignedBeaconBlock` in SSZ bytes, or in gloas of a `SignedExecutionPayloadEnvelope`.

### Signature

```
lantern_node_new_payload(data, node, id, scratch, out, result, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: a `SignedBeaconBlock`; gloas: a `SignedExecutionPayloadEnvelope` |
| `node` | input | `Node`: its `jwt_secret`, `engine_host` and `time_ms` |
| `id` | input | u64: the JSON-RPC id |
| `scratch` | scratch | `Scratch` |
| `out` | output | ByteList, its `size` set by the caller |
| `result` | output | `Result` |
| `state` | input | Gloas: `BeaconState`, the post-state of the envelope's block; not read before gloas |

### Returns

- `LANTERN_OK`: `result` is `LANTERN_VALID` and `out` holds the request; `LANTERN_NO_PAYLOAD` when the payload's `block_hash` and `parent_hash` are both zero; or `LANTERN_INVALID_ENCODING` when `data` is no value of its type.
- `LANTERN_BUFFER_TOO_SMALL`: `out` or `scratch` has too little room.

### Function does

- lantern_engine_new_payload of the block with `id` (gloas: of the envelope, with the bid of `state.latest_execution_payload_bid`, engine_newPayloadV5), lantern_jwt_token of `jwt_secret` with the time `time_ms` / 1000, then lantern_http_post to `engine_host`.
- A payload with zero `block_hash` and `parent_hash` is the empty payload before the merge, or one that process_execution_payload rejects after it, since `parent_hash` must then be the header's `block_hash`.
- Decodes into the end of `scratch`; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V; gloas: 128 bytes on each.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_new_payload` in the object of bellatrix to gloas, with `_` before it on macOS; `lantern_node_new_payload` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `data`, `node`, `id`, `scratch`, `out`, `result`, `state`.
- An argument after the sixth is on the stack on x86-64, as the core ABI says.

## Function `lantern_node_json`

The JSON of a block's, a state's or a pool operation's SSZ bytes, a chunk at a time, as lantern_json_encode_ssz writes it with the fork's type.

### Signature

```
lantern_node_json(kind, ssz, cursor, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64: `NODE_JSON_BLOCK` (0) `SignedBeaconBlock`, `NODE_JSON_STATE` (1) `BeaconState`, `NODE_JSON_EXIT` (2) `SignedVoluntaryExit`, `NODE_JSON_PROPOSER_SLASHING` (3) `ProposerSlashing`, `NODE_JSON_ATTESTER_SLASHING` (4) `AttesterSlashing`, `NODE_JSON_BLS_CHANGE` (5) `SignedBLSToExecutionChange`, `NODE_JSON_ATTESTATION` (6) `Attestation`, `NODE_JSON_SINGLE_ATTESTATION` (7) `SingleAttestation`, `NODE_JSON_ATTESTATIONS` (8) `Attestations`, `NODE_JSON_BLINDED_BLOCK` (9) `SignedBlindedBeaconBlock` from bellatrix, `SignedBeaconBlock` before, `NODE_JSON_BLOB_SIDECAR` (10) `BlobSidecar` of deneb and electra, `NODE_JSON_DATA_COLUMN_SIDECAR` (11) `DataColumnSidecar` from fulu, `NODE_JSON_AGGREGATE_AND_PROOF` (12) `SignedAggregateAndProof`, `NODE_JSON_SYNC_COMMITTEE_MESSAGE` (13) `SyncCommitteeMessage` from altair, `NODE_JSON_SYNC_CONTRIBUTION` (14) `SyncCommitteeContribution` from altair, `NODE_JSON_CONTRIBUTION_AND_PROOF` (15) `SignedContributionAndProof` from altair, `NODE_JSON_COMMITTEE_SUBSCRIPTION` (16) lantern's `BeaconCommitteeSubscription`, `NODE_JSON_SYNC_SUBSCRIPTION` (17) lantern's `SyncCommitteeSubscription` from altair, `NODE_JSON_PROPOSER_PREPARATION` (18) lantern's `ProposerPreparation`, `NODE_JSON_BEACON_BLOCK` (19) `BeaconBlock`, `NODE_JSON_BLOCK_CONTENTS` (20) lantern's `BlockContents` from deneb, `NODE_JSON_LC_BOOTSTRAP` (21) `LightClientBootstrap`, `NODE_JSON_LC_UPDATE` (22) `LightClientUpdate`, `NODE_JSON_LC_FINALITY_UPDATE` (23) `LightClientFinalityUpdate` and `NODE_JSON_LC_OPTIMISTIC_UPDATE` (24) `LightClientOptimisticUpdate`, from altair, `NODE_JSON_VALIDATOR_REGISTRATION` (25) `SignedValidatorRegistrationV1` of builder-specs, `NODE_JSON_BLINDED_BEACON_BLOCK` (26) `BlindedBeaconBlock` from bellatrix, `BeaconBlock` before, `NODE_JSON_BUILDER_BID` (27) `SignedBuilderBid` of builder-specs from bellatrix, `NODE_JSON_ENVELOPE` (28) `SignedExecutionPayloadEnvelope` from gloas, `NODE_JSON_PAYLOAD_ATTESTATION_MESSAGE` (29) `PayloadAttestationMessage`, `NODE_JSON_PAYLOAD_ATTESTATION` (30) `PayloadAttestation`, `NODE_JSON_EXECUTION_PAYLOAD_BID` (31) `SignedExecutionPayloadBid`, `NODE_JSON_PROPOSER_PREFERENCES` (32) `SignedProposerPreferences` and `NODE_JSON_EXECUTION_PAYLOAD_ENVELOPE` (33) `ExecutionPayloadEnvelope`, from gloas |
| `ssz` | input | ByteList: a valid SSZ encoding of the type |
| `cursor` | state | `JsonCursor` of [beacon-api.md](beacon-api.md#type-jsoncursor) |
| `out` | output | ByteList |

### Returns

- As lantern_json_encode_ssz; `LANTERN_INVALID_EVENT` for another `kind`, or for a type the fork does not have (`SignedBLSToExecutionChange` before capella, `SingleAttestation` before electra, `BlobSidecar` outside deneb and electra, `DataColumnSidecar` before fulu).

### Function does

- lantern_json_encode_ssz with the fork's type of the kind, of include/descriptors.inc.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_json` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_json` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `kind`, `ssz`, `cursor`, `out`.

## Function `lantern_e1v_consider`

Whether an Eth1Data is the data of a block of votes_to_consider.

### Signature

```
lantern_e1v_consider(data) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | `Eth1Data` |

### Function does

- Copies the vote to a private 72-byte key once before scanning the blocks and passes a separate flag word to `lantern_e1v_match`.
- Returns 1 when the data is that of a candidate block (phase0 get_eth1_vote): its timestamp + S * F at most the period start, + 2 * S * F at least it, and its deposit_count at least the state's; else 0.

### Function never

- Writes outside its private stack.
- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 96 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1v_consider`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64: the blocks in x23, their count in x24, the state in x19, and S * F at L+8 of the caller's locals at x28.
- Registers it changes, on ARM64, x86-64, RISC-V: x0 to x2, x9 to x14; rax, rcx, rdx, rdi, rsi, r9 to r11; a0 to a2, t0 to t5.
- Argument order: `data`.

## Function `lantern_e1v_match`

Whether a vote matches the deposit count, block hash and deposit root of a candidate block.

### Signature

```
lantern_e1v_match(a, b, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | pointer to a 72-byte comparison key |
| `b` | input | pointer to a 72-byte comparison key |
| `out` | output | pointer to an eight-byte equality flag |

### Returns

- Returns `LANTERN_OK` (0) on both equality and inequality.

### Caller must

- Pack the vote at `a` as its eight-byte little-endian deposit count, 32-byte block hash and 32-byte deposit root. Pass the address of the deposit count (offset 16) of the candidate [`Eth1Block`](eth1.md#type-eth1block) at `b`. Number and timestamp are outside the key.
- Provide eight-byte-aligned, non-wrapping spans of 72 readable bytes at each input and eight writable bytes at `out`. The two inputs may overlap. Keep the output separate from both inputs, the code and the return address.
- Keep all three spans live and synchronize access through return. All addresses and input bytes are public.

### Function does

- Compare consecutive little-endian words in order. Stop on the first difference or after all 9 words. Write a little-endian 64-bit 1 for equality or 0 for inequality.

### Function never

- Writes outside the output, calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- The instruction bounds are 59 on x86-64, 68 on ARM64 and 77 on RISC-V.
- Stack use is eight bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1v_match`, local to the fork object.
- Convention: the core ABI for each ISA.
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64 and a0 through a2 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0 and x9 through x11 on ARM64 and a0 and t0 through t2 on RISC-V.

### Reference

- [`E1vMatch.spec`](../../lean/Reference/LanternReference/E1vMatch.lean) compares two pinned ETHLIB [`Eth1Data`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Misc.lean) values. [The shared proof](../../lean/Reference/LanternReference/ConsensusEquality.lean) relates roots and unsigned scalars to their little-endian memory representation.
- `from_vote_and_block` relates the packed vote and block slice to the original ETHLIB deposit fields and execution hash. These give the block conversion accepted by [`votesToConsider`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/HonestProposer.lean).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_e1v_match/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_e1v_match/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_e1v_match/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The control trace depends on public input data. The caller establishes the memory, lifetime and synchronization requirements. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_e1v_match_linked.py) bind both presets and all fork bodies, including the vote key permutation, direct call, output address and flag reload. The [vectors](../../tests/runner/consensus_equality.c) cover equal copies, identical pointers and differences at every byte position.

## Function `lantern_e1v_same`

Whether two Eth1Data values are equal.

### Signature

```
lantern_e1v_same(a, b, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | pointer to 72 bytes of `Eth1Data` |
| `b` | input | pointer to 72 bytes of `Eth1Data` |
| `out` | output | pointer to an eight-byte equality flag |

### Returns

- Returns `LANTERN_OK` (0) on both equality and inequality.

### Caller must

- Provide eight-byte-aligned, non-wrapping spans of 72 readable bytes at each input and eight writable bytes at `out`. The two inputs may overlap. Keep the output separate from both inputs, the code and the return address.
- Keep all three spans live and synchronize access through return. All addresses and input bytes are public.

### Function does

- Compare consecutive little-endian words in order. Stop on the first difference or after all 9 words. Write a little-endian 64-bit 1 for equality or 0 for inequality.

### Function never

- Writes outside the output, calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is eight bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1v_same`, local to the fork object.
- Convention: the core ABI for each ISA.
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64 and a0 through a2 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0 and x9 through x11 on ARM64 and a0 and t0 through t2 on RISC-V.

### Reference

- [`E1vSame.spec`](../../lean/Reference/LanternReference/E1vSame.lean) compares two pinned ETHLIB [`Eth1Data`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Misc.lean) values. [The shared proof](../../lean/Reference/LanternReference/ConsensusEquality.lean) relates roots and unsigned scalars to their little-endian memory representation.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_e1v_same/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_e1v_same/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_e1v_same/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The control trace depends on public input data. The caller establishes the memory, lifetime and synchronization requirements. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_consensus_equality_linked.py) bind both presets and all fork bodies, including each direct call, the output address and the flag reload. The [vectors](../../tests/runner/consensus_equality.c) cover equal copies, identical pointers and differences at every byte position.

## Function `lantern_node_act`

Appends a new action to the step's actions.

### Signature

```
lantern_node_act(kind, bytes) -> action
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register |
| `bytes` | input | u64 in a register |

### Function does

- Returns the new action of `bytes` bytes, its size and kind written.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_act`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x11; rax, rcx; a0, t0 to t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `bytes`.

## Function `lantern_node_aggregate`

Locates the aggregate in the bytes of a SignedAggregateAndProof.

### Signature

```
lantern_node_aggregate(bytes, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | ByteList |
| `out` | output | 16 bytes for a little-endian u64 offset and a little-endian u64 length |

### Returns

- `LANTERN_OK` after locating the suffix.
- `2^64 - 1` if either offset field is truncated or points beyond its enclosing range. The output remains unchanged.

### Caller must

- Provide an eight-byte-aligned, well-formed ByteList. Establish its accessible extent independently of its size header. Its byte part starts at an aligned offset of at least 24 and the full byte count fits in the part. The bytes themselves may be arbitrary.
- Keep both regions live and disjoint, the input stable and the aligned output exclusively writable until return.

### Function does

- Reads a four-byte unsigned little-endian message offset from the start of the byte part and an aggregate offset at byte 8 of that message. Checks the space for each offset before reading and the remaining length before using each offset.
- Writes the aggregate offset from the ByteList base at byte 0 of `out` and its byte count at byte 8. The slice ends at the end of the used bytes. An offset exactly at that end yields an empty slice.

### Function never

- Validates the SSZ encoding or the signature. The caller must validate the selected bytes before accepting them.
- Calls another function, retains an address or returns `BUFFER_TOO_SMALL`.

### Effects

- No external effects.

### Limits

- At most 23 instructions on x86-64, 22 on ARM64 and 29 on RISC-V.
- Stack of its own is 8 bytes on x86-64 including the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_aggregate`, local to its object.
- Pass pointers in signature order using the section 6 core ABI. Return status in rax, x0 or a0.
- x86-64 changes rax, rcx, r8 through r10 and flags. ARM64 changes x0, x9 through x12 and flags. RISC-V changes a0, t0 through t3 and t6.

### Reference

- [NodeAggregate.ref](../../lean/Reference/LanternReference/NodeAggregate.lean) selects the suffix using ETHLIB's [SSZ offset width](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Ssz/Type/Desc.lean), [ByteOrder.ofLE](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean) and the [SignedAggregateAndProof and AggregateAndProof field order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Attestation.lean).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_aggregate/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_aggregate/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_aggregate/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the entry conditions and a loader preserving the checked code and execution profile. The ByteList contents, addresses and preset are public. The caller controls preparation, invocation timing and handling of the selected bytes.
- [Linked checks](../../tests/runner/check_node_aggregate_linked.py) cover the status branches, output loads and base additions in `lantern_node_message_bytes` and `lantern_node_run_vote`. [Vectors](../../tests/runner/node_aggregate.c) exercise aligned and unaligned messages, truncated fields, out-of-bounds offsets, empty slices and both presets.

## Function `lantern_node_archive`

Moves the finalized chain into the Db.

### Signature

```
lantern_node_archive(block)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | u64 in a register: the finalized `NodeBlock` |

### Function does

- For a finalized block with a state ID, require a nonzero archive interval and a clear busy flag. Reserve a 120-byte `NODE_ACT_DB_ARCHIVE` when the previous slot is 2^64 − 1 or the new slot divided by the interval exceeds the previous slot divided by the interval. Pass the block and cursor data to [lantern_node_archive_queue](#function-lantern_node_archive_queue) with the reserved payload at offset 16. Set `archive_busy` after the payload is complete.

- When freeing an envelope, pass its ID, status and length as a single descriptor to [lantern_node_free_envelope](#function-lantern_node_free_envelope). Check status before reading the released ID. Hand a nonzero ID directly to lantern_node_ids for BYTES_FREE.

- With `NODE_FLAG_DB`: the canonical blocks from `db_next_slot` to the finalized block and their sidecars go to the Db in slot order: a record of each in the index and in a DB_APPEND action, then their bytes and entries go.
- Gloas: first the envelope of the parent of the chain's lowest block (the former finalized block); then the envelope of each block after its record, when the next block builds on its payload. At both sites pass the two rows and a separate 32-byte stack record to [lantern_node_db_envelope_put](#function-lantern_node_db_envelope_put). Only on success with a nonzero kind pass the record fields and the block root to [lantern_node_db_put](#function-lantern_node_db_put). If the database refuses an envelope, skip that record.
- Keeps the finalized block's entry and envelope, and the bytes and envelopes a stream sends.
- A block record the Db refuses stops the archive until a later prune.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_archive`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `block`.

## Function `lantern_node_archive_base`

The base of a replay among the Db's state records.

### Signature

```
lantern_node_archive_base(slot) -> (slot, state)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |

### Function does

- Returns the highest slot at or below `slot` with a state record, from `archive_first` and above `base_slot` when that is at most `slot`, and its DbSlot's state; 2^64 - 1 with none (node.md, the replay).

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_archive_base`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x15; rax, rcx, rdx, rsi, r8 to r11; a0, a1, a7, t0 to t6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`.

## Function `lantern_node_archive_done`

Publishes the archive cursor after a successful database insertion.

### Signature

```
lantern_node_archive_done(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Four little-endian u64 words holding the slot, previous first slot, record offset and data length |
| `out` | output | Five contiguous little-endian u64 words starting at `Node_archive_slot` |

### Returns

- Returns `OK` (0).

### Caller must

- Lend a readable 32-byte view and a disjoint writable 40-byte output, both aligned to 8 bytes for the call. All values are public.
- Supply the accepted record’s slot, offset below 2^44 and length at most 2^32, and the old value of `Node_archive_first`.

### Function does

- Write the slot, the minimum of the slot and previous first slot, the segment number (slot divided by 8192), the end offset and a zero busy flag.
- Compute the end by adding the 80-byte record header to the data length, rounding up to a multiple of eight and adding the record offset.

### Function never

- Reads the old output, changes the input, retains pointers or calls another function.

### Effects

- Writes exactly the five output words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeArchiveDone.ref` uses ETHLIB slots and little-endian decoding. The theorem `endFits` bounds the end offset under the database limits.

### Proofs

- `Lantern.<ISA>.lantern_node_archive_done.equal` covers the cursor update. The linked checks bind the event handler’s guards, insertion call and argument preparation. Database insertion has its own contract.

## Function `lantern_node_archive_queue`

Fills the payload of a reserved state archive action.

### Signature

```
lantern_node_archive_queue(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Slot, state ID, previous archive segment and end as four little-endian u64 words, followed by the 32-byte block root |
| `out` | output | 104-byte payload following the 16-byte `NODE_ACT_DB_ARCHIVE` header |

### Returns

- Returns `OK` (0).

### Caller must

- Lend a public, readable 64-byte view and an exclusively writable, disjoint 104-byte payload for the call. Align both to 8 bytes.
- For a queued action, provide the finalized block’s slot, live state ID and root and the current archive cursor. The computation accepts every bit pattern.

### Function does

- Write the state ID and the segment number (slot divided by 8192). Use the previous end as the record offset for a matching segment and zero otherwise.
- Set the record kind to `DB_STATE` (4) at offset zero or `DB_STATE_DIFF` (5) elsewhere. Write the slot, a zero index, the complete root and three zero words for the pending data header. All words use little-endian encoding.

### Function never

- Reads the old output, modifies the input, retains either pointer, calls another function or submits I/O.

### Effects

- Writes exactly the thirteen payload words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeArchiveQueue.ref` uses ETHLIB slots and little-endian decoding. The theorem `rootCopied` establishes equality of the two ETHLIB roots across the input and final memories.

### Proofs

- `Lantern.<ISA>.lantern_node_archive_queue.equal` covers all payload bytes. The linked checks bind eligibility, reservation, view construction and publication of the busy flag in the archive caller. That caller owns the interval policy and the action reservation.

## Function `lantern_node_archive_state`

The BeaconState of an archive record's SSZ bytes.

### Signature

```
lantern_node_archive_state(bytes, room, scratch, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | ByteList: the SSZ bytes |
| `room` | input | [`StateRoom`](state.md#type-stateroom) |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `state` | output | `BeaconState`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `state` holds the state.
- `LANTERN_BUFFER_TOO_SMALL`: `state` or `scratch` is short; nothing is changed.
- `LANTERN_INVALID_ENCODING`: the bytes are no state of the fork.
- `LANTERN_INVALID_OVERFLOW` if the required state copy size exceeds the largest u64.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Decodes the state as lantern_node_anchor_block decodes its state, into `state` with `room` (node.md, NODE_WORK_ARCHIVE_LOAD).
- Leaves the size of `scratch` as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_archive_state` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_archive_state` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Argument order: `bytes`, `room`, `scratch`, `state`.

## Function `lantern_node_attnets`

The attestation subnets of the node at an epoch.

### Signature

```
lantern_node_attnets(epoch) -> subnets
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 in a register |

### Function does

- Returns bit i for subnet i: lantern_compute_subscribed_subnet of the node ID for each index below `SUBNETS_PER_NODE`, of the fork of the store's slot; 0 on a failure.
- It is apart from lantern_node_subscribe, as FORK_CALL takes the labels 81 to 89.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_attnets`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `epoch`.

## Function `lantern_node_attnets_set`

Install a resolved 64-bit attestation subnet mask and advance the metadata sequence number on change.

### Signature

```
lantern_node_attnets_set(requested, current, seq) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `requested` | input | pointer to the requested 8-byte attnets bitvector |
| `current` | state | pointer to the node's current 8-byte attnets bitvector |
| `seq` | state | pointer to the node's u64 metadata sequence number |

### Returns

- `LANTERN_OK` if the mask is already current or both fields have been updated.
- `LANTERN_INVALID_OVERFLOW` if the mask differs and the sequence number is 2^64 − 1. Both fields retain their original bytes.

### Caller must

- Establish three disjoint, 8-byte aligned, non-wrapping 8-byte ranges independently. Provide read access to all three and write access to both state words. Keep state separate from code and the return address. Keep the input stable and provide exclusive access to state for this call. All three values are public.

### Function does

- Compare the two masks. If equal, succeed without reading the sequence number or writing either state word.
- Otherwise check that the sequence number can be incremented. On success write the requested mask, then the incremented sequence number.

### Function never

- Modifies the requested mask, wraps the sequence number, retains pointers, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- At most 11 modeled instructions on x86-64 and ARM64, 10 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_attnets_set`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `requested`, `current`, `seq`.

### Reference

- [ETHLIB decoding and checked sequence increment](../../lean/Reference/LanternReference/NodeAttnetsSet.lean), [guarded vectors](../../tests/generator/node_attnets_set.py) and [linked caller checks](../../tests/runner/check_node_attnets_set_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_attnets_set/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_attnets_set/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_attnets_set/Statement.lean).

## Function `lantern_node_await`

Sets the waiting status and availability of a network block.

### Signature

```
lantern_node_await(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Two little-endian u64 words holding the fork number and the missing-sidecar flag |
| `out` | output | Two little-endian u64 words for `NodeBlock.status` and `NodeBlock.data_available` |

### Returns

- Returns `OK` (0) for every input.

### Caller must

- Lend two disjoint 16-byte ranges aligned to 8 bytes for the duration of the call.
- Make `view` readable and `out` writable. The values are public.

### Function does

- Before Gloas (fork number below 7), write `NODE_BLOCK_BLOBS` (6) and 0 for a nonzero missing-sidecar flag.
- Otherwise write `NODE_BLOCK_WAITING` (1) and 1. From Gloas onward the envelope handles missing sidecars.

### Function never

- Reads the old output, changes the input, calls another function or keeps a pointer.

### Effects

- Writes exactly the two output words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeAwait.ref` decodes both words with the pinned ETHLIB byte conversion and uses the fork number of ETHLIB's Glamsterdam.

### Proofs

- `Lantern.<ISA>.lantern_node_await.equal` covers the transition. The linked checks bind the fork, sidecar and import calls in both callers. Their implementations are outside this proof.

## Function `lantern_node_backfill_ask`

Sends the backfill's next BeaconBlocksByRange.

### Signature

```
lantern_node_backfill_ask()
```

### Function does

- With `NODE_FLAG_DB`, after the sync's requests: a request of the slots below `backfill_next` to a peer from `backfill_peer` on, when no request is open or unweighed, from `backfill_ms` on, while `backfill_next` is above the target and the streams part has room for three entries (node.md).
- When choosing the lower bound of a request, read the store slot and select the corresponding fork. Obtain its [minimum block lookback](networking.md#function-lantern_compute_min_epochs_for_block_requests), using the maximum u64 value on overflow. Pass the slot and lookback to [lantern_node_serve_slot](#function-lantern_node_serve_slot). Use slot zero if the slot read or conversion fails.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_backfill_ask`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_backfill_link`

Joins the backfill's blocks to the Db.

### Signature

```
lantern_node_backfill_link()
```

### Function does

- With `NODE_FLAG_DB`: while a block in `NODE_BLOCK_BACKFILL` has the root `backfill_root` and a slot below `backfill_slot`, its record goes at the end of the segment of its slot with a DB_APPEND; `backfill_slot` and `backfill_root` follow, and the entry is free (node.md).
- Then, with no backfill stream and no block in `NODE_BLOCK_BF_CHECKING`, the blocks left in `NODE_BLOCK_BACKFILL` go, and the last request is weighed.
- In both loops retire the prefix with [lantern_node_free_block](#function-lantern_node_free_block), then detach the descriptor with [lantern_node_free_envelope](#function-lantern_node_free_envelope). Check each status before reading its output. Pass each nonzero ID to lantern_node_ids for BYTES_FREE before reusing the output word.
- When weighing an empty range, read the store slot and select the corresponding fork. Obtain its [minimum block lookback](networking.md#function-lantern_compute_min_epochs_for_block_requests), using the maximum u64 value on overflow. Pass the slot and lookback to [lantern_node_serve_slot](#function-lantern_node_serve_slot). Use slot zero if the slot read or conversion fails.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_backfill_link`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_blob_added`

Lets a block wait again for its blobs.

### Signature

```
lantern_node_blob_added(root)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `root` | input | Bytes32 |

### Function does

- For a network block awaiting availability, select the block by index and look up the fork at its slot. Before Gloas, check for missing sidecars. Deneb and Electra require blobs inside the blob window for counts from 1 through both the fork limit and `NODE_BLOB_MAX`. Fulu requires columns inside the column window for a nonzero blob count.
- Pass the fork and missing-sidecar flag to [lantern_node_await](#function-lantern_node_await) with the block's status and availability words as output. Call [lantern_node_try_import](#function-lantern_node_try_import) with the saved index only on success with available data.

- A blob of `root` became `NODE_BLOB_VALID`: the block of that root in `NODE_BLOCK_BLOBS` waits for its blobs again.
- Gloas: a block of that root whose envelope is in `NODE_ENVELOPE_BLOBS`, when the node holds every column it samples of the root (lantern_node_columns_held): `data_available` 1, the envelope `NODE_ENVELOPE_WAITING`, then lantern_node_envelope_go.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_blob_added`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `root`.

## Function `lantern_node_blob_held`

Finds a valid cached sidecar by block root and index.

### Signature

```
lantern_node_blob_held(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Array of sidecar rows |
| `query` | input | 56 bytes with the block root at 0 and u64 count, stride and index at 32, 40 and 48 |
| `out` | output | u64 row number |

### Returns

- `OK` for every valid call.

### Caller must

- Supply 8-byte aligned buffers with independently established accessible extents.
- Provide a table of at least `count * stride` bytes. The stride must be a multiple of 8 and at least 64 for nonempty tables.
- Keep the table and query readable and stable during the call.
- Supply a writable result word disjoint from the inputs, code and callee stack.

### Function does

- Reads the 32-byte root, u64 index at byte 32 and u64 status at byte 56 of each row.
- Writes the one-based row number for a matching root and index with status `NODE_BLOB_VALID` (2).
- Writes zero if the table contains no match.
- Selects the last match if given duplicates. A well-formed node has at most one valid match.
- The ten calls in `lantern_node_db_sidecars`, `lantern_node_archive`, `lantern_node_event`, `lantern_node_request` and `lantern_node_reconstruct_due` use the 72-byte `NodeBlob` stride. Each uses 64 bytes of its existing frame for the query and result, then resolves a nonzero result against the table.

### Function never

- Calls another function or the OS.
- Writes outside the result word.
- Stores a native address in the output.

### Limits

- Uses 8 stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_blob_held`, local to its object.
- Convention: section 6 core ABI.
- Takes `table`, `query` and `out` in that order.

### Reference

- [NodeBlobHeld.spec](../../lean/Reference/LanternReference/NodeBlobHeld.lean) uses ETHLIB root equality and little-endian decoding for the local cache lookup.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_blob_held/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_blob_held/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_blob_held/Statement.lean).

## Function `lantern_node_blobs_held`

Checks whether the cache contains every requested blob for one block root.

### Signature

```
lantern_node_blobs_held(table, root, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first of `n` consecutive 72-byte NodeBlob records |
| `root` | input | pointer to the 32-byte block root |
| `query` | input | pointer to a pair of little-endian u64 words, requested count followed by table length `n` |
| `out` | output | pointer to one little-endian u64 flag |

### Returns

- `LANTERN_OK` (0). The flag is 1 for complete coverage and 0 otherwise.

### Caller must

- Provide readable inputs and a writable output. Align each argument to eight bytes and supply non-wrapping extents. The requested count must be in 1 through 64. The second query word must match the accessible record count.
- Keep the output disjoint from all inputs, code and constants. Keep all arguments separate from the callee stack. Synchronize conflicting accesses and keep the inputs stable until return. All inputs and addresses are public.
- The caller `lantern_node_lacks_sidecars` resolves the node's blob table reference and supplies the two query words and a separate result word on its stack.

### Function does

- For each index below the requested count, check for a record with that index, the full block root and status `NODE_BLOB_VALID` (2). Read the index at byte offset 32 and the status at offset 56.
- Accumulate the matching indices in a 64-bit bitmap. Ignore indices at least 64 before testing the requested low bits. Order and duplicate records do not affect the flag. An empty table returns flag 0.

### Function never

- Reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- For `n` records the step bounds are `28*n+16` on x86-64, `32*n+16` on ARM64 and `29*n+15` on RISC-V.
- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_blobs_held`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointers arrive in the order shown in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rcx, rdi and r8 through r11 on x86-64, x0 and x9 through x14 on ARM64, and a0 and t0 through t4 on RISC-V. The first return register holds the status.

### Reference

- [NodeBlobsHeld.spec](../../lean/Reference/LanternReference/NodeBlobsHeld.lean) tests membership by equality of ETHLIB [BlobIdentifier](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DataAvailability/Blob.lean) values. The node cache records prior validation. The `ref_eq` theorem proves that the bitmap implements this membership test.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_blobs_held/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_blobs_held/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_blobs_held/Statement.lean) cover status, output, frame, stack, return convention, accesses, effects and termination. Separate theorems establish non-vacuity and equality of traces for equal public inputs and placement.
- The loader must preserve checked code, mappings and ISA profile. [Linked-code checks](../../tests/runner/check_node_blobs_held_linked.py) verify both presets, each available profile and the call from `lantern_node_lacks_sidecars`. The [vector runner](../../tests/runner/node_blobs_held.c) checks 264 cases with protected inputs and guarded output, including duplicate indices, high indices, incomplete coverage and a full 64-bit mask.

## Function `lantern_node_block_entry`

The root entry of a BLOCK event.

### Signature

```
lantern_node_block_entry(event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | `NodeEvent` of kind `NODE_EV_BLOCK` |

### Function does

- Writes the root entry: its first u64 0, then the root, the bid's `NODE_BID_BYTES` and the count of its `blob_kzg_commitments` (each zero before gloas) of lantern_node_block_root; or a first u64 not 0 when the bytes are no SignedBeaconBlock.
- Returns the status.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_block_entry`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64: the root entry's address in x28.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `event`.

## Function `lantern_node_body_item`

Locate a slashing or attestation in a serialized signed block.

### Signature

```
lantern_node_body_item(bytes, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | Well-formed ByteList containing arbitrary public SSZ bytes |
| `query` | input | Two little-endian u64 words, field displacement and zero-based item index |
| `out` | output | Three little-endian u64 words, list count, byte offset relative to the ByteList base and byte length |

### Returns

- OK (0) returns the count. For an empty list or an index at least the count, both slice words are zero.
- All ones (2^64 − 1) reports a malformed or unavailable list or item. The output remains unchanged.

### Caller must

- Supply aligned public buffers, a readable 16-byte query and a separate writable 24-byte result.
- Establish the ByteList extent independently. Its size covers the fixed 24-byte header, the byte part starts on an 8-byte boundary at or after byte 24, and the used length fits.
- Pass displacement 0 for attester slashings or 4 for attestations. Use index 2^64 − 1 to request only the count.
- Check status before using the result. During import, map a failed read to the unavailable count used by [vote counts](#function-lantern_node_vote_counts). When extracting a vote, skip the copy on failure or zero length.

### Function does

- Check that the signed block has at least 184 bytes, that the message offset fits and leaves at least 88 bytes, and that the body offset at message byte 80 fits and leaves at least 216 bytes.
- Check the selected pair of offsets beginning at body byte 204 plus the displacement. A nonempty list begins with a nonzero multiple of four no larger than its byte length. Divide that offset by the SSZ offset width to obtain its count.
- For an in-range index, check that the item starts no later than its end and ends within the list. The last item ends at the list boundary.

### Function never

- Reads beyond the used bytes, reads old output, changes inputs, retains buffers, makes calls or validates unrelated offsets or consensus fields.

### Effects

- Writes the three output words on success. No state or resource effects.

### Limits

- Stack including the return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- L0, local to the common object. Pass the three pointers in signature order under the core ABI.

### Reference

- [NodeBodyItem.ref](../../lean/Reference/LanternReference/NodeBodyItem.lean) uses ETHLIB's SSZ offset width and little-endian decoder.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_body_item/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_body_item/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_body_item/Statement.lean) cover the signed block through item selection, including all malformed byte inputs.

## Function `lantern_node_checkpoint_state`

The state id of a checkpoint state.

### Signature

```
lantern_node_checkpoint_state(epoch, root) -> id
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 in a register |
| `root` | input | Bytes32 |

### Function does

- Returns the id of the checkpoint state of (`epoch`, `root`), or 0 when the root's block has no post-state.
- A new checkpoint is a copy of that post-state, across the forks to the epoch's, and a TARGET_STATE work.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_checkpoint_state`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `epoch`, `root`.

## Function `lantern_node_early`

Find the first waiting block whose slot has begun in a suffix of the block table.

### Signature

```
lantern_node_early(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first row's `slot` |
| `query` | input | pointer to three u64 words for the current store slot, count and byte stride |
| `out` | output | pointer to a u64 index relative to the suffix |

### Returns

- `LANTERN_OK` on every admitted call, including a search with no match.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep the 24-byte query and table readable and stable. Hold the 8-byte output exclusively, separate from both inputs, code and the return address. All data is public.
- Obtain the count and stride from the owner of the table before writing the query. For a nonempty table the stride is a multiple of eight of at least 32 bytes and the extent from the first slot is at least `(count - 1) * stride + 32` bytes. For an empty table supply a zero extent and an aligned stride.
- For import scheduling use the `NodeBlock` stride of 248 bytes. Check status before consuming the index.

### Function does

- Search in increasing index order. Select a block when its slot is at or before the store slot and its status 24 bytes after the slot is `NODE_BLOCK_WAITING` (1). Write the first matching relative index, or 2^64 - 1 if none match.

### Function never

- Reads an empty table or prior output, retains pointers, starts an import, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `13 * count + 7` instructions on x86-64, `17 * count + 8` on ARM64 and `13 * count + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_early`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB slot and waiting status search](../../lean/Reference/LanternReference/NodeEarly.lean), [guarded vectors](../../tests/generator/node_early.py) and [linked tick and import loop](../../tests/runner/check_node_early_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_early/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_early/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_early/Statement.lean).

## Function `lantern_node_el_hash`

The execution block hash of a store node for engine_forkchoiceUpdated.

### Signature

```
lantern_node_el_hash(node, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | First 256 bytes of a `BlockNode`, through `parent_block_hash` |
| `query` | input | Two u64 values in order, the fork number at this block's slot and a full-payload flag |
| `out` | output | 32-byte execution block hash |

### Returns

- `LANTERN_OK` on completion.

### Caller must

- Provide 8-byte aligned, nonwrapping buffers. Keep the output disjoint from both inputs.
- For fork choice, `lantern_node_run` uses `lantern_node_fork` on this block's slot. It passes 1 for a full payload, 0 for a missing payload or the safe and finalized hashes. The block fields must encode the corresponding ETHLIB payload or bid hashes.
- Treat both inputs and the returned hash as public.

### Function does

- Copy `parent_block_hash` for Gloas (fork number 7) with flag 0. Otherwise copy `block_hash`, including the bid's hash when the payload is full.

### Function never

- Changes an input, reads the previous output, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_el_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `node`, `query`, `out`.

### Reference

- [ETHLIB execution block hash and Gloas bid fields](../../lean/Reference/LanternReference/NodeElHash.lean)

### Proofs

- `equal` covers all query words and block bytes. Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_el_hash/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_el_hash/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_el_hash/Statement.lean).

## Function `lantern_node_children`

Find the first block with a given parent root and status in a suffix of the block table.

### Signature

```
lantern_node_children(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first row's `parent_root` |
| `query` | input | pointer to a 32-byte parent root and three u64 words for count, byte stride and requested status |
| `out` | output | pointer to a u64 index relative to the suffix |

### Returns

- `LANTERN_OK` on every admitted call, including a search with no match.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep the 56-byte query and table readable and stable. Hold the 8-byte output exclusively, separate from both inputs, code and the return address. All data is public.
- Obtain the count and stride from the owner of the table before writing the query. For a nonempty table the stride is a multiple of eight of at least 64 bytes and the extent from the first parent root is at least `(count - 1) * stride + 64` bytes. For an empty table supply a zero extent and an aligned stride.
- For import scheduling use the `NodeBlock` stride of 248 bytes and `NODE_BLOCK_WAITING` (1). Check status before consuming the index.

### Function does

- Search in increasing index order. Compare all 32 bytes of each parent root and the status word 56 bytes after the start of that root. Write the first matching relative index, or 2^64 - 1 if none match.

### Function never

- Reads an empty table or prior output, retains pointers, starts an import, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `20 * count + 7` instructions on x86-64, `28 * count + 8` on ARM64 and `26 * count + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_children`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB root and status search](../../lean/Reference/LanternReference/NodeChildren.lean), [guarded vectors](../../tests/generator/node_children.py) and [linked import loops](../../tests/runner/check_node_children_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_children/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_children/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_children/Statement.lean).

## Function `lantern_node_column_count`

Count the columns sampled by the node.

### Signature

```
lantern_node_column_count(columns, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `columns` | input | pointer to the 128-bit `Node_columns` mask |
| `out` | output | pointer to one little-endian u64 |

### Returns

- Always returns `LANTERN_OK` (0).

### Caller must

- Supply 16 readable bytes for the public mask and eight disjoint writable bytes
  for the count. Both spans are eight-byte aligned and fit in the address space.
- Keep the input stable and the output exclusive until return. The output is
  separate from the code and stack of this function.

### Function does

- Counts the one bits in the two little-endian words and writes the sum to `out`.
  Every mask is accepted, including all zeroes and all ones.

### Function never

- Changes the input, calls another function or makes an OS call.

### Effects

- Retains no pointers and transfers no ownership.

### Limits

- Clears one bit per iteration and executes at most 128 iterations in total.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_column_count`, local to the common object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- The two pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- Changes rax, rcx and rdx on x86-64, x0 and x9 to x11 on ARM64, and a0 and t0 to t2 on RISC-V.

### Reference

- [`NodeColumnCount.spec`](../../lean/Reference/LanternReference/NodeColumnCount.lean)
  uses [ETHLIB's population count identity](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/BitVec/Popcount.lean).
  The proof relates the sum over 128 bits to the two word counts and proves
  that clearing the low set bit decreases the count by one.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_column_count/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_column_count/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_column_count/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The control trace depends on the public mask. The caller establishes the
  memory and lifetime requirements. The loader preserves the linked code and ISA profile.
- The [linked checks](../../tests/runner/check_node_column_count_linked.py) cover
  both callers and their argument setup. The [vectors](../../tests/runner/node_column_count.c)
  exercise every single set and clear bit, all prefix lengths and alternating masks.

## Function `lantern_node_column_raise_topics`

Select new column topics after projecting custody to subnets.

### Signature

```
lantern_node_column_raise_topics(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Four little-endian u64 subnet masks in order of new low, old low, new high, old high |
| `out` | output | Two little-endian u64 masks for newly required subnets, low then high |

### Returns

- Returns `LANTERN_OK` (0) on every call.

### Caller must

- Provide a public readable 32-byte view and a disjoint exclusively writable 16-byte result, both aligned to eight bytes.
- Map columns to subnets before taking the difference. Bit j in the low half represents subnet j and bit j in the high half represents subnet j + 64.

### Function does

- Select each subnet present in the new set and absent from the old one. Write both halves, including empty halves.

### Function never

- Reads prior output, modifies the input, retains addresses, calls another function or emits events.

### Limits

- Executes 12 instructions on each ISA. Uses 8 bytes of stack on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- [ETHLIB subnet projection and word decoding](../../lean/Reference/LanternReference/NodeColumnRaiseTopics.lean). The theorem `newTopics` proves the set difference for all 128 subnets against `EthLib.Consensus.computeSubnetForDataColumnSidecar` for nonzero subnet counts.

### Proofs

- The `equal` statements cover both halves of the difference on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_column_raise_topics/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_column_raise_topics/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_column_raise_topics/Statement.lean). The [linked checks](../../tests/runner/check_node_column_raise_topics_linked.py) bind the caller's mask projection and both digest transfers.

## Function `lantern_node_columns_held`

Finds the sampled columns missing from the cache for a block root.

### Signature

```
lantern_node_columns_held(table, root, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Array of 72-byte `NodeBlob` records |
| `root` | input | Bytes32 |
| `query` | input | 200 bytes starting at `Node_blobs`, with the record count at 8 and the two `Node_columns` words at 184 and 192 |
| `out` | output | Two u64 words in increasing column order |

### Returns

- `OK` for every valid call.

### Caller must

- Supply 8-byte aligned buffers with independently established accessible extents and a separate writable output. The table covers the entire count of records in the query.
- Keep the public inputs stable throughout the call and grant exclusive access to the output. The caller establishes the table address from the node and its validated part offset.

### Function does

- Sets bit `i % 64` of output word `i / 64` for each sampled column `i` with no valid record of that root and index. A valid record has `NODE_BLOB_VALID` at offset 56, the complete block root at 0 and the column index at 32.
- Ignores duplicate hits and indices outside 0 through 127. The retry path accumulates both words. The other callers test whether their bitwise OR is zero, meaning every sampled column is held.

### Function never

- Calls another function or the OS.
- Writes outside the 16-byte output.

### Limits

- Uses 8 bytes of stack on x86-64 for the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_columns_held`, local to its object.
- Convention: section 6 core ABI.
- Takes `table`, `root`, `query` and `out` in that order.

### Reference

- [NodeColumnsHeld.spec](../../lean/Reference/LanternReference/NodeColumnsHeld.lean) uses ETHLIB block roots, column indices and little-endian decoding to test cache membership for each sampled column.

### Proofs

- `equal` proves both missing masks, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_columns_held/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_columns_held/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_columns_held/Statement.lean).

## Function `lantern_node_cross`

Brings a state copy across the fork boundaries up to a slot's fork.

### Signature

```
lantern_node_cross(copy, state, slot, target) -> id
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `copy` | input | u64 in a register: the copy's BufferId |
| `state` | input | u64 in a register: the BufferId of the state |
| `slot` | input | u64 in a register: the copy's slot |
| `target` | input | u64 in a register: the slot whose fork to reach |

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- For each boundary up to the fork of `target`: a SLOTS work to the next fork's first slot when the copy is before it, a copy of the state as the upgrade's buffer, an UPGRADE work and a STATE_FREE of the copy before (node.md).
- Returns the id of the last copy.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_cross`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `copy`, `state`, `slot`, `target`.

## Function `lantern_node_custody_columns`

The columns of a node's custody groups, as bits.

### Signature

```
lantern_node_custody_columns(node_id, groups, config, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node_id` | input | `NodeID` |
| `groups` | input | u64 in a register |
| `config` | input | [`Config`](helpers.md#type-config) |
| `out` | output | 16 bytes |

### Returns

- `LANTERN_OK`: `out` holds the columns of the groups of get_custody_groups(node_id, groups).
- `LANTERN_INVALID_CUSTODY_GROUP`: `groups` is above `NUMBER_OF_CUSTODY_GROUPS` or 128; `out` holds no bits.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 1168 bytes on x86-64 (return address included), 1168 bytes on ARM64, 1168 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_custody_columns`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `node_id`, `groups`, `config`, `out`.

## Function `lantern_node_custody_due`

Finds the first live proposer preparation for validator custody.

### Signature

```
lantern_node_custody_due(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | First `until_epoch` word of a strided set of expiry epochs |
| `query` | input | One-based epoch marker, entry count and byte stride as three little-endian u64 words |
| `out` | output | One little-endian u64 index |

### Returns

- Returns `OK` (0) for both a match and a miss.

### Caller must

- Supply aligned, public inputs and a disjoint, exclusively writable output for the call. Align all pointers and the stride to 8 bytes.
- Lend a readable 24-byte query. Supply the count and stride from the table owner. For positive count, supply a stride of at least 8 and a readable table spanning (count − 1) × stride + 8 bytes. Zero count requires no table bytes.
- For custody use the store epoch plus one as the marker and the 136-byte `NodeProposer` stride.

### Function does

- Write the first zero-based index with expiry at least the marker, or 2^64 − 1 if none exists. The comparison is unsigned and includes equality.

### Function never

- Reads the old output, changes the table or query, calls another function or retains a pointer.

### Effects

- Writes the index word. No OS effects.

### Limits

- At most count row reads. Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `table`, `query`, `out`.

### Reference

- `Lantern.Reference.NodeCustodyDue.ref` searches ETHLIB little-endian words. The theorem `live` equates the marker test with strict expiry for ETHLIB epochs.

### Proofs

- `Lantern.<ISA>.lantern_node_custody_due.equal` covers the expiry search. The linked checks also bind the slot, fork, search, finalized block lookup and work call sites in the step function.

## Function `lantern_node_db_append`

Queues a DB_APPEND action.

### Signature

```
lantern_node_db_append(actions, id, segment, sidecars, offset, record)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | [`NodeActions`](#type-nodeactions) |
| `id` | input | Pointer to the bytes' `BufferId` (u64) |
| `segment` | input | Pointer to the segment number (u64) |
| `sidecars` | input | Pointer to a u64, 1 for a sidecar segment, 0 for a block segment |
| `offset` | input | Pointer to the byte offset in the segment (u64) |
| `record` | input | Pointer to the 80-byte [`DbRecord`](db.md#type-dbrecord) header |

### Function does

- Appends one 128-byte action at `actions.offset + actions.count` from the start of the buffer. The first six little-endian u64 words hold 128, `NODE_ACT_DB_APPEND` (9), `id`, `segment`, `sidecars` and `offset`. The final 80 bytes copy the record header.
- Increases `actions.count` by 128. All other bytes outside the new action stay unchanged.

### Returns

- Returns `LANTERN_OK`.

### Caller must

- Supply a writable `NodeActions` buffer with its byte extent in `size` and 128 bytes reserved after the used bytes. Its offset is at least 24. Both offset and count are multiples of 8.
- Align every pointer to 8 bytes. Keep each input readable and disjoint from the actions buffer.

### Function never

- Makes an OS call or reads the record payload.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_append`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `actions`, `id`, `segment`, `sidecars`, `offset`, `record`.

## Function `lantern_node_db_block`

The NODE_DB_REF of a slot's block in the Db.

### Signature

```
lantern_node_db_block(slot) -> ref
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |

### Function does

- Returns the `NODE_DB_REF` of the Db record of the block of `slot`, or 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x13; rax, rcx, rsi; a0, t0 to t3.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`.

## Function `lantern_node_db_envelope`

Looks up the envelope record for a slot in the node's database.

### Signature

```
lantern_node_db_envelope(db, slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | input | pointer to the database header and slot index |
| `slot` | input | pointer to a u64 slot number |
| `out` | output | pointer to a u64 record reference |

### Returns

- `OK` for every valid call.

### Caller must

- Supply 8-byte aligned pointers and a readable slot word.
- Provide a readable database with at least 64 header bytes and room for all 104-byte slot rows at the aligned offset in `Db_slots`.
- Supply a writable result word disjoint from both inputs, the code and the callee stack.
- Keep inputs stable throughout the call. The external caller establishes these conditions.

### Function does

- Writes zero if the requested slot is before `Db_first_slot`, at or beyond `Db_end_slot`, or has a zero `DbSlot_envelope` word.
- Otherwise subtracts one from the stored word, combines it with the segment number (`slot >> 13`) shifted left by 44 bits, and sets bit 63 to form the `NODE_DB_REF`. All three operations use 64-bit words.

### Function never

- Calls another function or the OS.
- Writes outside the output word.

### Limits

- Uses 8 stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_envelope`, local to its object.
- Convention: section 6 core ABI.
- Changes x0 and x9 through x13 on ARM64, rax and r8 through r10 on x86-64, and a0 and t0 through t4 on RISC-V.
- Takes `db`, `slot`, and `out` in that order.

### Reference

- [NodeDbEnvelope.spec](../../lean/Reference/LanternReference/NodeDbEnvelope.lean) uses the pinned ETHLIB little-endian reader for Lantern's local database fields. The public descriptors, slot and selected word determine the access and control traces.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_db_envelope/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_db_envelope/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_db_envelope/Statement.lean).

## Function `lantern_node_db_envelope_put`

Prepare the envelope record for a block whose child builds on its execution payload.

### Signature

```
lantern_node_db_envelope_put(view, child, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the 248-byte `NodeBlock` row for the block |
| `child` | input | pointer to the 248-byte `NodeBlock` row for its successor |
| `out` | output | pointer to four u64 words for kind, envelope ID, byte length and slot |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep both input rows readable and stable. Hold the complete 32-byte output exclusively and separate from the inputs, code and return address. All fields are public.
- Check status and the returned kind before submitting the record. Supply the root from the same block row.

### Function does

- Write `DB_ENVELOPE` (6) when the envelope status is `NODE_ENVELOPE_IMPORTED` (6) and the full 32-byte block hash equals the child's parent block hash. Write zero for the kind otherwise.
- In both cases copy the envelope ID, length and block slot from byte offsets 216, 232 and 64 into output words 1 through 3.

### Function never

- Reads old output bytes, retains a pointer, accesses the database, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 31 instructions on x86-64, 30 on ARM64, 31 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_envelope_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `child`, `out`.

### Reference

- [ETHLIB hash comparison and envelope selection](../../lean/Reference/LanternReference/NodeDbEnvelopePut.lean), [guarded vectors](../../tests/generator/node_db_envelope_put.py) and [linked archive and database transfers](../../tests/runner/check_node_db_envelope_put_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_db_envelope_put/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_db_envelope_put/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_db_envelope_put/Statement.lean).

## Function `lantern_node_db_put`

A block or envelope record at the end of the block segment of its slot.

### Signature

```
lantern_node_db_put(kind, id, length, slot, root) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: `DB_BLOCK` or `DB_ENVELOPE` |
| `id` | input | u64 in a register: the bytes' BufferId |
| `length` | input | u64 in a register: the count of the bytes |
| `slot` | input | u64 in a register |
| `root` | input | Root |

### Function does

- A `DbRecord` of `kind`, `slot`, index 0 and `root`, at the end of the block segment of its slot: lantern_db_add of the node's `Db`, then a `NODE_ACT_DB_APPEND` of it and of the bytes `id`.
- `db_block_segment` takes the segment of `slot` and `db_block_end` its end; `db_block_end` takes the record's size more, and `backfill_end` too when `backfill_segment` is that segment.
- Returns `LANTERN_OK`, or the status of lantern_db_add, with nothing written.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `id`, `length`, `slot`, `root`.

## Function `lantern_node_db_sidecar`

The NODE_DB_REF of a sidecar of a slot in the Db.

### Signature

```
lantern_node_db_sidecar(slot, index) -> ref
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |
| `index` | input | u64 in a register |

### Function does

- Returns the `NODE_DB_REF` of the record of the sidecar of `index`: the slot's first sidecar record plus its size times the slot's indices below `index`; or 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_sidecar`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x15; rax, rcx, rdx, r8 to r11; a0, t0 to t6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`, `index`.

## Function `lantern_node_db_sidecars`

Moves the valid sidecars of a block to the Db.

### Signature

```
lantern_node_db_sidecars(block, writer)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | the `NodeBlock` entry |
| `writer` | input | u64 in a register: 0 the archive, 1 the backfill |

### Function does

- Each `NODE_BLOB_VALID` sidecar of the block, by index: its record at the end of the sidecar segment of the block's slot, and a DB_APPEND (node.md).
- The writer takes that segment and each end of it the record's end; the sidecar's bytes and entry go unless a stream sends them.
- A record lantern_db_add refuses stays for the prune.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 240 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_sidecars`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `block`, `writer`.

## Function `lantern_node_db_slot`

The DbSlot of a slot with a block.

### Signature

```
lantern_node_db_slot(slot) -> entry
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |

### Function does

- Returns the DbSlot of `slot` in the node's Db when it holds a block of that slot, else 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_db_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x13; rax, rcx, rdx; a0, t0 to t3.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`.

## Function `lantern_node_decode`

Decodes SSZ bytes into the end of a scratch.

### Signature

```
lantern_node_decode(type, bytes, scratch) -> (status, value)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | the asm-ssz type descriptor |
| `bytes` | input | ByteList |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- 0: the second value is the decoded value.
- 1: `scratch` is too small.
- 2: the bytes are no encoding of the type.

### Function does

- Decodes into the end of `scratch`, whose size field then shrinks by the value's room; the caller restores it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_decode`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `type`, `bytes`, `scratch`.

## Function `lantern_node_drop_message`

Removes a message entry.

### Signature

```
lantern_node_drop_message(entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the `NodeMessage` |

### Function does

- The last entry takes its place.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 32 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_drop_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_drop_peer`

Remove one entry from the occupied peer array.

### Signature

```
lantern_node_drop_peer(index, count, rows) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | pointer to a u64 byte offset from the start of the array |
| `count` | state | pointer to the u64 occupied length in entries |
| `rows` | state | pointer to the occupied array of 240-byte `NodePeer` records |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Supply a nonempty array with a checked length `n` and an offset `240 * i` for an occupied position `i < n`.
- Provide disjoint 8-byte aligned readable extents of 8, 8 and `240 * n` bytes without address wrap. Keep the input stable. Borrow the state exclusively with the count and selected row writable and separate from code and the return address. All fields are public.
- Check status before continuing with the shortened list. The notice handler must end all associated streams before passing the disconnected peer to this operation.

### Function does

- Decrement the count and replace all thirty words of the selected entry with the original last entry. When the selected entry is last, its contents stay unchanged. Preserve every other byte, including the old last slot.

### Function never

- Ends a stream, retains pointers, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 69 modeled instructions on x86-64 and ARM64, 70 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_drop_peer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `index`, `count`, `rows`.

### Reference


- [ETHLIB decoding and peer removal](../../lean/Reference/LanternReference/NodeDropPeer.lean), [guarded vectors](../../tests/generator/node_drop_peer.py) and [linked caller checks](../../tests/runner/check_node_drop_peer_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_drop_peer/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_drop_peer/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_drop_peer/Statement.lean).

## Function `lantern_node_drop_sidecars`

Drops the sidecar segments the node no longer serves.

### Signature

```
lantern_node_drop_sidecars()
```

### Function does

- With `NODE_FLAG_DB`: the drop slot is the first slot of the earlier of the blob window's and the column window's first epochs, at most the Db's end_slot, down to a multiple of `DB_SEGMENT_SLOTS`, at most 16 segments above `sidecar_floor` (node.md).
- Queues a DB_DROP of each sidecar segment below it from `sidecar_floor`'s, calls lantern_db_drop_sidecars, and `sidecar_floor` takes it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_drop_sidecars`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_drop_stream`

Removes a stream entry.

### Signature

```
lantern_node_drop_stream(entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the `NodeStream` |

### Function does

- Frees its NodeResponse; the last entry takes its place.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 32 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_drop_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_end_stream`

Ends a stream and its BeaconBlocksByRange request.

### Signature

```
lantern_node_end_stream(entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the `NodeStream` |

### Function does

- The stream entry goes, and the node's BeaconBlocksByRange request ends with it.
- The sync's request: with blocks, sync_slot = max(sync_start, min(sync_got, sync_slot)); with none and not read to its end, sync_start.
- Gloas: an ExecutionPayloadEnvelopesByRoot of the node not read to its end: `envelope_ms` takes 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 32 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_end_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_engine_consume`

Remove the consumed response bytes from the engine input queue.

### Signature

```
lantern_node_engine_consume(list, amount) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | pointer to the `engine_in` ByteList |
| `amount` | input | pointer to a little-endian u64 byte count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep both buffers valid, separate, synchronized and 8-byte aligned. The amount is readable.
  The queue header and occupied payload are readable and writable. Both ranges must fit in
  the address space. Keep writable bytes separate from code and the return address.
- The byte count must be at most the current payload length.
- The addresses, payload length and requested count are public. `lantern_node_engine_read` passes the
  address of the count on its stack.

### Function does

- Drop exactly the requested number of bytes from the beginning of the payload.
- Store the remaining byte count at offset 16. Move the retained suffix to offset 24
  in increasing address order, preserving the original suffix even when the ranges overlap.
  The first 16 bytes of the header and all bytes beyond the new logical end stay unchanged.

### Function never

- Calls another function or makes an OS call.
- Retains a pointer or writes outside the length word and retained payload.

### Effects

- No ownership transfer or external effects.

### Limits

- The instruction bound is `16 + 6*r` for `r` retained bytes.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_engine_consume`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `list`, `amount`. The status register is x0, rax or a0.
- Integer registers changed are x0, x2, x9, x10, x12 on ARM64, rax, rcx, rdx, rdi, r8 on x86-64 and a0, a2, t0, t1, t3 on RISC-V.

### Reference

- [`NodeEngineConsume.spec`](../../lean/Reference/LanternReference/NodeEngineConsume.lean) uses pinned
  [ETHLIB readBytes](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean)
  for the suffix and ETHLIB little-endian decoding for lengths. Lantern defines the queue layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_engine_consume/Statement.lean),
  [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_engine_consume/Statement.lean) and
  [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_engine_consume/Statement.lean)
  cover status, return, memory, trace, stack, effects and termination. The loader supplies the
  linked instructions and ISA profile. The caller establishes the buffer invariants.
- [Linked checks](../../tests/runner/check_node_engine_consume_linked.py) verify both calls and argument setups.
  [Vectors](../../tests/runner/node_engine_consume.c) cover empty, partial, complete and overlapping moves at byte lengths up to 2,048.

## Function `lantern_node_engine_failed`

Ends an engine call that failed.

### Signature

```
lantern_node_engine_failed()
```

### Function does

- For a failed getPayload check the API target index before selecting its entry. Call [lantern_node_produce_fail_at](#function-lantern_node_produce_fail_at) and, on success with a nonzero HTTP code, pass the same entry and code to lantern_node_produce_fail.

- An engine_newPayload's block takes `NODE_BLOCK_PAYLOAD` with retry the store's slot + 1; an engine_forkchoiceUpdated sets `NODE_FLAG_FCU` again.
- `fcu_wait` for a forkchoiceUpdated, else `engine_wait`, becomes the slot + 1, and the call ends.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_engine_failed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_engine_next`

Starts the next engine call.

### Signature

```
lantern_node_engine_next()
```

### Function does

- With `NODE_FLAG_ENGINE`, when no call is in flight and the store's slot is at least `engine_wait`: a NEW_PAYLOAD work for the first block in `NODE_BLOCK_PAYLOAD` whose retry is at most the slot.
- Else, with the slot at least `fcu_wait`: a preparation, or with `NODE_FLAG_FCU` from bellatrix on a FORKCHOICE work.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_engine_next`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_engine_read`

Reads the engine's response bytes.

### Signature

```
lantern_node_engine_read()
```

### Function does

- A whole HTTP response in `engine_in` of the call in flight ends it, and the node acts on its result.
- Leaves the size of the scratch as it came.
- On envelope rejection pass the ID and status words to [lantern_node_envelope_drop](#function-lantern_node_envelope_drop). Check its status and issue `NODE_ACT_BYTES_FREE` for a nonzero returned ID on success.
- For an envelope import, save the checked index and the payload decision. Pass the decision and the block view to [lantern_node_envelope_import](#function-lantern_node_envelope_import) and check status. On success queue `NODE_WORK_IMPORT_ENVELOPE` with the returned IDs and the saved index and decision.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_engine_read`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_enr`

Dials the node of a record when it is a peer the node wants.

### Signature

```
lantern_node_enr(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | `NodeEvent` of kind `NODE_EV_ENR` |

### Function does

- For the short-column query use two zero masks before Fulu. From Fulu start with the sampled columns short and no columns seen. For each peer with metadata that [serves the store slot](#function-lantern_node_peer_serves), pass both halves separately to [lantern_node_short_columns](#function-lantern_node_short_columns). Check status before consuming each result. Preserve the dial port in the local word at offset 120 during this scan.

- Passes the three short keys `tcp`, `eth2` and `cgc` in an aligned query buffer and reconstructs the payload address from the returned record offset.
- Passes the node header and an aligned local result to `lantern_node_peer_room`. Reads capacity, open room and usage from that result.
- Queues a DIAL of its TCP address when the record has an ip, a tcp pair of 1 or 2 bytes, an eth2 pair of compute_fork_digest at the store's epoch, a peer ID no NodePeer has, and there is room for a peer.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack use is 368 bytes on x86-64 including the return address and 384 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_enr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `event`.

## Function `lantern_node_enr_entries`

Queues the node's record entries for an epoch.

### Signature

```
lantern_node_enr_entries(epoch, fork)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 |
| `fork` | input | u64 in a register |

### Function does

- With `NODE_FLAG_DISCV5`: a NODE_ACT_DISCV5 of SET_ENTRY events: eth2, attnets, from altair syncnets, from fulu cgc and nfd.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_enr_entries`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `epoch`, `fork`.

## Function `lantern_node_enr_pair`

Finds the byte string for a short key in a decoded Ethereum node record.

### Signature

```
lantern_node_enr_pair(enr, bytes, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `enr` | input | 3208-byte decoded Discv5 ENR |
| `bytes` | input | the encoded record, at most 300 bytes |
| `query` | input | u64 length followed by eight bytes, key first |
| `out` | output | u32 record offset followed by u32 length |

### Caller must

- Align all buffers to eight bytes and keep the output disjoint from every input. Provide the record corresponding to the decoded ENR and a key length of at most eight.
- Supply at most 128 pairs. Each 24-byte entry at byte 136 has a key offset, key length, value offset, value length and kind as little-endian u32 fields. The pair count occupies the u64 at byte 128. Both spans must fit the record and each value offset must be positive.

### Function does

- Selects the first exact key match in record order. For a byte string (kind 1), writes the value offset and length, including a positive offset for an empty value. For a missing key or a list, writes two zeros.
- Returns `LANTERN_OK`.

### Function never

- Calls another function, makes an OS call or retains a pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_enr_pair`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `enr`, `bytes`, `query`, `out`.

### Reference

- [ETHLIB Enr.get and the record-relative span](../../lean/Reference/LanternReference/NodeEnrPair.lean)

### Proofs

- Expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_enr_pair/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_enr_pair/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_enr_pair/Statement.lean).

## Function `lantern_node_entry_serving`

Whether a serving stream still lists a block's bytes or its envelope.

### Signature

```
lantern_node_entry_serving(table, layout, entry, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | array of stream records |
| `layout` | input | 32 bytes giving the count at offset 0 and stride at offset 24 |
| `entry` | input | 248-byte `NodeBlock` |
| `out` | output | u64 flag |

### Caller must

- Establish the readable table and layout bounds required by [the stream lookup](#function-lantern_node_serving). The count times the stride must fit. Each nonempty table has stride at least 88, with room in each active record for the indicated bytes.
- Supply a readable entry and a separate writable output word. Align all arguments and the stride to eight bytes. Establish accessible, non-wrapping extents independently of the stored sizes.
- Keep the inputs stable, the output exclusively owned, and all buffers separate from the stack and the output separate from executable code. All inputs are public. The caller controls invocation timing and use of the result.

### Function does

- Check `entry.data_id` with `lantern_node_serving`. If absent, check `entry.envelope_id` in the same table.
- Write 1 if either nonzero ID occurs in a pending suffix of a serving stream. Write 0 otherwise.

### Returns

- `LANTERN_OK` on every admitted call.

### Function never

- Uses the incoming contents of the output word.
- Changes the inputs, makes an OS call or retains pointers.

### Limits

- Its own stack takes 48 bytes on all three ISAs. The full bound including the lookup is 56 bytes on x86-64 and 48 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_entry_serving`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `layout`, `entry`, `out`.

### Verification

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_entry_serving/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_entry_serving/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_entry_serving/Statement.lean) cover both lookup paths. The second lookup runs only when the first result is zero. The initial contents of the output word do not affect the trace.
- The proof assumes the stated caller conditions and the linked code and machine profiles in the statements. [Linked checks](../../tests/runner/check_node_serving_linked.py) verify both calls to the lookup and the four calls from pruning and archiving. [Guarded vectors](../../tests/runner/node_entry_serving.c) check both ID fields, the returned status and the output word.

## Function `lantern_node_envelope_done`

Ends the import of a block's envelope.

### Signature

```
lantern_node_envelope_done(index, result)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the block's index |
| `result` | input | u64 in a register: the result of the `NODE_WORK_IMPORT_ENVELOPE` |

### Function does

- When the envelope is `NODE_ENVELOPE_IMPORTING`, a failed import calls lantern_node_envelope_drop. On `LANTERN_VALID` set the state to `NODE_ENVELOPE_IMPORTED` and check subscriptions for `API_TOPIC_EXECUTION_PAYLOAD` followed by `API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE`. For each subscribed topic call [lantern_node_envelope_import_event](#function-lantern_node_envelope_import_event) and on success queue `NODE_WORK_API_EVENT` with its `data` and `arg` and zero for the remaining work fields.
- On envelope rejection pass the ID and status words to [lantern_node_envelope_drop](#function-lantern_node_envelope_drop). Check its status and issue `NODE_ACT_BYTES_FREE` for a nonzero returned ID on success.
- After successful envelope import, query [lantern_node_children](#function-lantern_node_children) with the imported block's root and `NODE_BLOCK_WAITING`. Stop on failure or a missing index. Add the suffix start to each match, call [lantern_node_try_import](#function-lantern_node_try_import) with that absolute index and resume at the next row, reloading the table and count.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_done`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `index`, `result`.

## Function `lantern_node_envelope_drop`

Reject the envelope of a block and return its detached byte ID.

### Signature

```
lantern_node_envelope_drop(view, released) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | state | pointer to the 16 bytes starting at `NodeBlock_envelope_id`, the ID and status words |
| `released` | output | pointer to a u64 BufferId or zero |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Supply disjoint 8-byte aligned extents of 16 and 8 bytes with no address wrap. Own the readable and writable state exclusively, provide writable output and keep both separate from code and the return address. All fields are public.
- Check status before reading the output. For a nonzero ID on success, issue one `NODE_ACT_BYTES_FREE` action for that ID.

### Function does

- For `NODE_ENVELOPE_NONE`, preserve both words and return zero in `released`, even if the ID is stale.
- Otherwise return the previous ID in `released`, clear the ID and mark the envelope `NODE_ENVELOPE_INVALID`. Preserve the length and all other bytes outside the two extents.

### Function never

- Dereferences the ID, retains any pointer, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 14 modeled instructions on x86-64, 12 on ARM64 and 13 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_drop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `released`.

### Reference

- [ETHLIB decoding and envelope rejection](../../lean/Reference/LanternReference/NodeEnvelopeDrop.lean), [guarded vectors](../../tests/generator/node_envelope_drop.py) and [linked caller checks](../../tests/runner/check_node_envelope_drop_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_drop/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_drop/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_drop/Statement.lean).

## Function `lantern_node_envelope_event`

Selects the envelope status and availability for a matched event.

### Signature

```
lantern_node_envelope_event(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Four little-endian u64 words containing block status, envelope status, fork number and event availability |
| `out` | output | Two little-endian u64 words containing the admission status and availability |

### Returns

- Returns `OK` (0) for every query, including ignored events.

### Caller must

- Lend a public 32-byte readable view and a disjoint exclusively writable 16-byte output, both 8-byte aligned, for the call.
- For an event, supply the statuses for the matched block and its fork at the block slot. The decision is defined for all word values.

### Function does

- Write `NODE_ENVELOPE_WAITING` and the event availability if the block is not invalid, has no envelope and the fork number is at least Gloas.
- Write two zero words in every other case.

### Function never

- Reads previous output, changes the input or node, retains an address, calls another function or stores envelope bytes.

### Effects

- Writes both words without OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 18 instructions on x86-64, 17 on ARM64 and 16 on RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeEnvelopeEvent.ref` uses ETHLIB little-endian words. The theorem `available` relates the numeric fork bound to ETHLIB's `GossipMessage.executionPayloadEnvelope` requirement.

### Proofs

- The `equal` statements cover admission for the matched block on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_event/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_event/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_event/Statement.lean). Linked checks bind the caller's lookup, status guard and publication sequence.

## Function `lantern_node_envelope_fetch`

Asks a peer for the envelopes waiting blocks need.

### Signature

```
lantern_node_envelope_fetch()
```

### Function does

- The envelope fetch of node.md: from `envelope_ms` + `NODE_SIDECAR_RETRY_MS` on, or with `envelope_ms` 0, when the fork of the store's slot is gloas or later and no ExecutionPayloadEnvelopesByRoot of the node is open.
- The roots of the parents whose payloads the blocks in `NODE_BLOCK_WAITING` wait for, not `NODE_BLOCK_INVALID`, with their envelope `NODE_ENVELOPE_NONE` or `NODE_ENVELOPE_INVALID`, each once, at most lantern_node_max_payloads, in an ExecutionPayloadEnvelopesByRoot v1 to the first peer from `envelope_peer` with a `head_slot` at least their highest slot.
- On its opening `envelope_ms` takes `time_ms` and `envelope_peer` the peer's index + 1.
- Puts the roots at the end of scratch; the scratch `size` is restored on return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_fetch`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_envelope_go`

Moves a waiting envelope on once its block is imported.

### Signature

```
lantern_node_envelope_go(index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the block's index |

### Function does

- With the envelope in `NODE_ENVELOPE_WAITING` and the block `NODE_BLOCK_IMPORTED` with a post-state: with `NODE_FLAG_ENGINE`, `NODE_ENVELOPE_PAYLOAD` with `retry` the block's slot; else lantern_node_envelope_import with `PAYLOAD_STATUS_VALID`, or `PAYLOAD_STATUS_NOT_VALIDATED` with `NODE_FLAG_OPTIMISTIC`.
- An index past the blocks part does nothing.
- For an envelope import, save the checked index and the payload decision. Pass the decision and the block view to [lantern_node_envelope_import](#function-lantern_node_envelope_import) and check status. On success queue `NODE_WORK_IMPORT_ENVELOPE` with the returned IDs and the saved index and decision.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_go`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `index`.

## Function `lantern_node_envelope_gossip`

Selects the envelope status and availability for a validated gossip envelope.

### Signature

```
lantern_node_envelope_gossip(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Four little-endian u64 words containing block status, envelope status, blob count and sampled-column flag |
| `out` | output | Two little-endian u64 words containing the admission status and availability |

### Returns

- Returns `OK` (0) for every query, including ignored envelopes.

### Caller must

- Lend a public 32-byte readable view and a disjoint exclusively writable 16-byte output, both 8-byte aligned, for the call.
- Supply the statuses and count for the block matching the validated envelope. For a nonzero blob count pass a nonzero flag exactly when all sampled columns are held.

### Function does

- Admit the envelope exactly when the block is imported and has no envelope. Write two zero words for rejection.
- On admission write `NODE_ENVELOPE_WAITING` and one if there are no blobs or all sampled columns are held. Otherwise write `NODE_ENVELOPE_BLOBS` and zero.

### Function never

- Reads previous output, changes the input or node, retains an address, calls another function or stores envelope bytes.

### Effects

- Writes both words without OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 22 instructions on x86-64, 21 on ARM64 and 19 on RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeEnvelopeGossip.ref` uses ETHLIB little-endian words. The theorem `admitted` characterizes a nonzero result. The theorem `readiness` proves agreement with the by-root response path for a first Gloas envelope after import.

### Proofs

- The `equal` statements cover admission for the matched block on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_gossip/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_gossip/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_gossip/Statement.lean). Linked checks bind the caller's lookup, status guard and publication sequence.

## Function `lantern_node_envelope_import`

Prepare the block and its opaque IDs for an envelope import.

### Signature

```
lantern_node_envelope_import(payload, view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `payload` | input | pointer to a u64 payload status |
| `view` | state | pointer to the 152 bytes from `NodeBlock_state_id` through `NodeBlock_envelope_status` |
| `out` | output | pointer to two u64 words, the state and envelope IDs for the work item |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Check the block index and select the matching entry. Provide disjoint 8-byte aligned extents of 8, 152 and 16 bytes with no address wrap. Keep the input stable and readable. Own the readable state exclusively. The two status words and the output must be writable and separate from code and the return address. All fields are public.
- Check status before using the returned pair. On success queue `NODE_WORK_IMPORT_ENVELOPE` with the post-state ID as `state_a`, the envelope ID as `data`, the index as `target` and the payload status as `arg`.

### Function does

- Set `payload_status` to the supplied word and `envelope_status` to `NODE_ENVELOPE_IMPORTING`. Preserve all other state bytes and return both original IDs in `out`.

### Function never

- Dereferences either ID, retains a pointer, reads the output, queues work, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 10 modeled instructions on each ISA.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_import`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `payload`, `view`, `out`.

### Reference

- [ETHLIB decoding and import preparation](../../lean/Reference/LanternReference/NodeEnvelopeImport.lean), [guarded vectors](../../tests/generator/node_envelope_import.py) and [linked caller checks](../../tests/runner/check_node_envelope_import_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_import/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_import/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_import/Statement.lean).

## Function `lantern_node_envelope_import_event`

Encode the two variable work arguments of an imported envelope event.

### Signature

```
lantern_node_envelope_import_event(topic, view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | pointer to a public u64 topic |
| `view` | input | pointer to the 104-byte span from `NodeBlock_payload_status` through `NodeBlock_envelope_id` |
| `out` | output | pointer to the 16-byte pair of u64 words `data`, `arg` |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Supply disjoint 8-byte aligned extents of 8, 104 and 16 bytes with no address wrap. Both input spans must remain stable and readable. Own the writable output exclusively and keep it separate from code and the return address. All fields are public.
- For dispatch, check the topic subscription before encoding and check the returned status before consuming the pair. The two protocol topics are `API_TOPIC_EXECUTION_PAYLOAD` and `API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE`.

### Function does

- Write the envelope ID as `data` and the topic as `arg`, setting bit 9 of `arg` for `PAYLOAD_STATUS_NOT_VALIDATED`. This encodes the `execution_optimistic` flag. Preserve every other topic bit.
- Define the same operation for every u64 topic, payload status and ID.

### Function never

- Dereferences the ID, retains any pointer, reads the output, queues a work item, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 11 modeled instructions on each ISA.

### ABI

- Role: L0.
- Symbol: `lantern_node_envelope_import_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `topic`, `view`, `out`.

### Reference

- [ETHLIB decoding and event encoding](../../lean/Reference/LanternReference/NodeEnvelopeImportEvent.lean), [guarded vectors](../../tests/generator/node_envelope_import_event.py) and [linked caller checks](../../tests/runner/check_node_envelope_import_event_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_import_event/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_import_event/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_import_event/Statement.lean).

## Function `lantern_node_envelope_response`

Selects the envelope status and availability for a matched by-root response.

### Signature

```
lantern_node_envelope_response(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Four little-endian u64 words containing block status, envelope status, fork number and data availability |
| `out` | output | Two little-endian u64 words containing the admission status and availability |

### Returns

- Returns `OK` (0) for every query, including ignored responses.

### Caller must

- Lend a public 32-byte readable view and a disjoint exclusively writable 16-byte output, both 8-byte aligned, for the call.
- For a response, supply the statuses for the matched block and its fork at the block slot. Supply nonzero availability when the bid has no commitments or the node holds every sampled column. The decision is defined for all word values.

### Function does

- Accept a response only if the block is not invalid, the envelope status is `NODE_ENVELOPE_NONE` or `NODE_ENVELOPE_INVALID` and the fork number is at least Gloas.
- Write `NODE_ENVELOPE_WAITING` and one for an accepted response with available data. Write `NODE_ENVELOPE_BLOBS` and zero for an accepted response with missing data. Write two zero words otherwise.

### Function never

- Reads previous output, changes the input or node, retains an address, calls another function or stores envelope bytes.

### Effects

- Writes both words without OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 24 instructions on x86-64, 23 on ARM64 and 24 on RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeEnvelopeResponse.ref` uses ETHLIB little-endian words. The theorem `available` relates the numeric fork bound to ETHLIB's Gloas lower bound for execution payload envelopes.

### Proofs

- The `equal` statements cover admission for the matched block on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_envelope_response/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_envelope_response/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_envelope_response/Statement.lean). Linked checks bind the caller's lookup, status guard and publication sequence.

## Function `lantern_node_eth1_answer`

Handles the answer of the eth1 call in flight.

### Signature

```
lantern_node_eth1_answer(body, response)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | ByteList in scratch: the response body |
| `response` | input | [`EngineResponse`](engine-api.md#type-engineresponse) |

### Function does

- Reads the block or the deposit logs into the follower (node.md, the eth1 follower).
- A result the follower refuses, or a block of another number, makes `eth1_head_ms` `time_ms`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_answer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `body`, `response`.

## Function `lantern_node_eth1_block_add`

Adds an Eth1Block to the follower's blocks.

### Signature

```
lantern_node_eth1_block_add(block)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `block` | input | [`Eth1Block`](eth1.md#type-eth1block), its number, hash and timestamp set |

### Function does

- The block joins `eth1_blocks` after the highest or before the lowest (node.md, the eth1 follower).
- Its deposit count and root are those of the last `eth1_counts` entry at or below its number.
- If the voting period timestamp or the follow reach overflows, keep the inserted block and skip pruning the queue.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 160 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_block_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `block`.

## Function `lantern_node_eth1_block_drop`

Remove the oldest block from the follower's Eth1 window.

### Signature

```
lantern_node_eth1_block_drop(blocks, length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blocks` | state | pointer to the occupied array of 88-byte Eth1Block entries |
| `length` | state | pointer to the little-endian u64 entry count |

### Returns

- Returns `LANTERN_OK` (0), including when the window is empty.

### Caller must

- Supply separate, synchronized, 8-byte aligned buffers. Keep the occupied array and count
  readable and writable for the duration of the call. Keep all ranges within the address
  space and separate writable bytes from code and the return address.
- Store the blocks in ascending order by number. Addresses and length are public.
  `lantern_node_eth1_block_add` passes the entries and the count word from `Node.eth1_blocks`.

### Function does

- Leave an empty window unchanged. Otherwise decrease the count by one and shift each
  surviving block down by one record. Preserve the bytes of every retained record and
  leave the vacated final slot unchanged.

### Function never

- Calls another function, makes an OS call or retains a pointer.
- Writes outside the count word and the new occupied portion of the array.

### Effects

- No ownership transfer or external effects.

### Limits

- The instruction bound is `10 + 55*r` for `r` remaining records.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_block_drop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `blocks`, `length`. The status register is x0, rax or a0.
- Integer registers changed are x0, x9, x10 and x12 on ARM64, rax, rdi and rcx on x86-64
  and a0, t0, t1 and t3 on RISC-V.

### Reference

- [`NodeEth1BlockDrop.spec`](../../lean/Reference/LanternReference/NodeEth1BlockDrop.lean)
  uses pinned [ETHLIB readBytes](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean)
  to select the retained records from the original window. Lantern defines the array layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_eth1_block_drop/Statement.lean),
  [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_eth1_block_drop/Statement.lean) and
  [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_eth1_block_drop/Statement.lean)
  cover the result, frame, accesses, trace, return, stack, effects and termination.
  The caller supplies valid buffers and the loader preserves code and the ISA profile.
- [Linked checks](../../tests/runner/check_node_eth1_block_drop_linked.py) verify the argument setup at
  both removal sites. [Vectors](../../tests/runner/node_eth1_block_drop.c) cover empty through 46-entry
  windows at both page boundaries and at an interior address.

## Function `lantern_node_eth1_check_due`

Computes the next ETH1_CHECK marker for a store slot.

### Signature

```
lantern_node_eth1_check_due(slot, previous, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | Store slot as a little-endian u64 |
| `previous` | input | Little-endian u64 holding the previous one-based epoch marker, initially zero |
| `out` | output | Little-endian u64 for the proposed marker, zero when no check is due |

### Returns

- Returns `OK` (0).

### Caller must

- Lend three public, 8-byte aligned words for the call. The first two are readable and the last is writable and disjoint from both.

### Function does

- Compute the epoch of the slot for the active preset and add one. Write this value if it exceeds the previous marker. Otherwise write zero.

### Function never

- Reads the old output, changes the inputs, retains pointers, calls another function or queues work.

### Effects

- Writes exactly one output word. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `slot`, `previous`, `out`.

### Reference

- `Lantern.Reference.NodeEth1CheckDue.ref` uses ETHLIB’s `computeEpochAtSlot`. The theorem `representable` proves the increment fits a u64 for both presets.

### Proofs

- `Lantern.<ISA>.lantern_node_eth1_check_due.equal` covers the marker decision. The linked checks bind the flag checks, current-slot call, argument setup, status test, head lookup, publication and work submission in the step. The head lookup and work queue have separate contracts.

## Function `lantern_node_eth1_next`

Starts the follower's next eth1 call.

### Signature

```
lantern_node_eth1_next() -> sent
```

### Function does

- With `eth1_state` 1: the latest block when its poll is due, else the logs up to the follow head, else a block of the window (node.md, the eth1 follower).
- Returns 1 when a call went, else 0. If computing the voting period timestamp or the follow reach overflows, return 0 without requesting an older block.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_next`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_eth1_period`

Computes the start of the store slot’s voting period in whole seconds.

### Signature

```
lantern_node_eth1_period(slot, duration_ms, genesis_ms, seconds) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | pointer to the current store slot |
| `duration_ms` | input | pointer to the configured slot duration in milliseconds |
| `genesis_ms` | input | pointer to the stored genesis timestamp in milliseconds |
| `seconds` | output | pointer to the voting period start in seconds |

### Returns

- `LANTERN_OK` (0) when the period timestamp in milliseconds fits in 64 bits.
- `LANTERN_INVALID_OVERFLOW` (4) if the product or the sum overflows. The output remains unchanged.

### Caller must

- Supply a non-wrapping, 8-byte aligned little-endian u64 for each argument. Keep the three inputs readable and the output writable until return. Synchronize conflicting accesses.
- Keep the output disjoint from all inputs, code and constants. Keep all arguments separate from the callee stack. All addresses, the preset and all inputs are public.
- Check the status before reading the output. The two follower callers compute the store slot first, then reuse the first restored spill word for the result.

### Function does

- Round the slot down to a multiple of 2,048 on mainnet or 32 on minimal. Multiply by the slot duration and add the genesis timestamp with checked unsigned arithmetic. Divide by 1,000, rounding down.

### Function never

- Reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_period`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointers arrive in the order shown in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rdx, r8 and r9 on x86-64, x0 and x9 through x12 on ARM64, and a0 and t0 through t3 on RISC-V. The first return register holds the status.

### Reference

- [`NodeEth1Period.spec`](../../lean/Reference/LanternReference/NodeEth1Period.lean) uses ETHLIB checked arithmetic and conversion to seconds. The `voting_exact` theorem proves agreement with pinned ETHLIB’s [`votingPeriodStartTime`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/HonestProposer.lean#L136) given its conversion of the state’s genesis time to milliseconds.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_eth1_period/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_eth1_period/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_eth1_period/Statement.lean) cover status, output, frame, stack, return convention, accesses, effects and termination. Separate theorems establish non-vacuity and equality of traces for equal public inputs and placement.
- The loader must preserve checked code, mappings and ISA profile. [Linked-code checks](../../tests/runner/check_node_eth1_period_linked.py) verify the leaf and both call sites. The [vector runner](../../tests/runner/node_eth1_period.c) checks success and both overflow conditions with protected input and guarded output.

## Function `lantern_node_eth1_reach`

Computes the follow reach used in the eth1 candidate block time window.

### Signature

```
lantern_node_eth1_reach(config_words, reach) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config_words` | input | pointer to two consecutive little-endian u64 values, `SECONDS_PER_ETH1_BLOCK` followed by `ETH1_FOLLOW_DISTANCE` |
| `reach` | output | pointer to one little-endian u64 containing seconds |

### Returns

- `LANTERN_OK` (0) when the result fits in 64 bits.
- `LANTERN_INVALID_OVERFLOW` (4) when either multiplication overflows. In this case the output remains unchanged.

### Caller must

- Provide disjoint, 8-byte aligned, non-wrapping regions of 16 readable bytes and 8 writable bytes. Keep both available until return and synchronize conflicting access.
- Pass the address of the first field in the node configuration or equivalent borrowed storage. Both addresses and both input values are public.
- Keep the output separate from the code and constants, and both regions separate from the callee stack. Check the status before consuming the result.

### Function does

- Multiply the two unsigned input words and double the product, checking the full precision result before storing the duration in `reach`.

### Function never

- Reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_reach`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Inputs arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax, rcx and rdx on x86-64, x0 and x9 through x11 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`NodeEth1Reach.spec`](../../lean/Reference/LanternReference/NodeEth1Reach.lean) uses ETHLIB checked multiplication. The `candidateExact` theorem relates the duration to the upper time bound in pinned ETHLIB’s [`isCandidateBlock`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/HonestProposer.lean#L155). The caller supplies the timestamp and performs the time comparison separately.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_eth1_reach/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_eth1_reach/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_eth1_reach/Statement.lean) cover status, output, frame, stack, return convention, accesses, effects and termination. Separate theorems establish non-vacuity and equality of traces for equal public inputs and placement.
- The loader must preserve checked code, mappings and ISA profile. [Linked-code checks](../../tests/runner/check_node_eth1_reach_linked.py) verify the leaf and both call sites. The [vector runner](../../tests/runner/node_eth1_reach.c) checks success and both overflow conditions with protected input and guarded output.

## Function `lantern_node_eth1_send`

Sends an eth1 call.

### Signature

```
lantern_node_eth1_send(method, first, last) -> sent
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `method` | input | u64 in a register |
| `first` | input | u64 in a register: the block number, or the logs' first |
| `last` | input | u64 in a register: the logs' last |

### Function does

- Writes the call's request with the id `engine_id` in lantern_http_post with the JWT of `time_ms` / 1000, in a NODE_ACT_ENGINE.
- `engine_method` takes the method and `eth1_call` the block asked or the last.
- Returns 1 when it went, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_send`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `method`, `first`, `last`.

## Function `lantern_node_eth1_snapshot`

Puts the follower's Eth1Snapshot under a new id.

### Signature

```
lantern_node_eth1_snapshot() -> id
```

### Function does

- Returns the id of a new BYTES_PUT of the follower's [`Eth1Snapshot`](#type-eth1snapshot) (node.md, NODE_PRODUCE_ETH1).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_snapshot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_eth1_snapshot_size`

Computes the size and source ranges of the follower's [Eth1Snapshot](#type-eth1snapshot).

### Signature

```
lantern_node_eth1_snapshot_size(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | 1128 bytes starting at `Node.eth1_state` |
| `out` | output | 40 bytes for five little-endian u64 values |

### Returns

- `LANTERN_OK` after writing all five words.

### Caller must

- Pass eight-byte-aligned pointers to disjoint, independently established regions. Keep the regions live, the input stable and the output exclusively writable until return.
- Supply the state, first deposit index, block count, deposit count and leaf count at offsets 0, 40, 1088, 1104 and 1120 respectively. Use the build's preset.
- With state 1 the view and full arrays must fit together in the address space, so `1128 + 88 * blocks + 200 * deposits + 32 * leaves ≤ 2^64`.

### Function does

- With state 1, selects all blocks and leaves. Subtracts the first index from the deposit count, clamps the difference at zero and takes up to `MAX_DEPOSITS` deposits. For any other state, uses zero for each count and for the first index.
- Writes the byte size at offset 0, the selected block, deposit and leaf counts at 8, 16 and 24, and the first index at 32. The size includes a 24-byte header, 88 bytes per selected block, 200 per selected deposit and 32 per leaf.

### Function never

- Reads the arrays, calls another function, retains a pointer or returns `BUFFER_TOO_SMALL`.

### Effects

- No external effects.

### Limits

- At most 30 instructions on x86-64, 29 on ARM64 and 31 on RISC-V.
- Stack of its own is 8 bytes on x86-64 including the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_eth1_snapshot_size`, local to its object.
- Pass pointers in signature order using the section 6 core ABI. Return status in rax, x0 or a0.
- x86-64 changes rax, rcx, rdx, r8 through r10 and flags. ARM64 changes x0, x2 through x5, x9, x10 and flags. RISC-V changes a0, a2 through a5, t0 and t1.

### Reference

- [NodeEth1SnapshotSize.spec](../../lean/Reference/LanternReference/NodeEth1SnapshotSize.lean) uses the pinned ETHLIB [Preset.MAX_DEPOSITS](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean) and Lantern's [Eth1Snapshot](#type-eth1snapshot) layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_eth1_snapshot_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_eth1_snapshot_size/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_eth1_snapshot_size/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the listed entry conditions and a loader preserving the checked code and execution profile. The five input words, addresses and preset are public. The caller controls preparation, invocation timing and use of the result.
- [Linked checks](../../tests/runner/check_node_eth1_snapshot_size_linked.py) cover the adapters in `lantern_node_step` and `lantern_node_eth1_snapshot`. [Vectors](../../tests/runner/node_eth1_snapshot_size.c) cover both presets, inactive states, subtraction and cap boundaries, and large counts.

## Function `lantern_node_event`

Handles one event of a step.

### Signature

```
lantern_node_event(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | `NodeEvent` |

### Function does

- For a validated gossip envelope, find the matching block and, if it has blobs, query [lantern_node_columns_held](#function-lantern_node_columns_held). Pass the statuses, blob count and column flag to [lantern_node_envelope_gossip](#function-lantern_node_envelope_gossip). On lookup miss, error or rejection drop the message and free its bytes.
- On admission transfer the ID and length to the block, record the join time and publish the returned pair. Call [lantern_node_envelope_go](#function-lantern_node_envelope_go) with the saved index if available. Drop the message without freeing the retained bytes.

- For a received envelope event, require at least 180 bytes and message offset 100. Match the root at offset 116 against the block table. Ignore unknown roots. Query the fork at the block slot and pass the block and envelope statuses, fork and event availability to [lantern_node_envelope_event](#function-lantern_node_envelope_event).
- On success with a waiting result, retain the bytes and record the ID, length, join time and both returned words. Call [lantern_node_envelope_go](#function-lantern_node_envelope_go) with the saved index. Otherwise leave the block unchanged.

- After a successful block import, call [lantern_node_votes](#function-lantern_node_votes) on the event counts. Submit one `NODE_WORK_BLOCK_ATTESTATION` per selected index, then one `NODE_WORK_BLOCK_SLASHING` per selected slashing index. Supply the block data ID to both and the justified post-state ID, or zero if absent, to the slashings.

- On `NODE_EV_DB_ARCHIVE`, clear the busy flag even on failure. Require a nonzero record kind and a segment matching the slot divided by 8192. Call `lantern_db_add` with the record at event offset 32 and the offset word at 24. On success pass the slot, previous first slot, offset and length to [lantern_node_archive_done](#function-lantern_node_archive_done) to update the cursor.

- On `NODE_EV_PAYLOAD_ATTESTATION`, require exactly 146 bytes before reading the block root at offset 8. Look up the block and, if found, pass the byte count, state ID and status to [lantern_node_ptc_event](#function-lantern_node_ptc_event). On success with a nonzero kind, put the bytes and submit that kind with the returned state ID and new byte ID.

- On `LANTERN_NEED_JUSTIFIED_STATE`, skip checkpoint resolution if the work is pending. Otherwise resolve the store's justified checkpoint and pass the current flags and state ID to [lantern_node_justified](#function-lantern_node_justified). On success with a selected ID, queue `NODE_WORK_JUSTIFIED_STATE` for it before publishing the returned flags.

- For a network block awaiting availability, select the block by index and look up the fork at its slot. Before Gloas, check for missing sidecars. Deneb and Electra require blobs inside the blob window for counts from 1 through both the fork limit and `NODE_BLOB_MAX`. Fulu requires columns inside the column window for a nonzero blob count.
- Pass the fork and missing-sidecar flag to [lantern_node_await](#function-lantern_node_await) with the block's status and availability words as output. Call [lantern_node_try_import](#function-lantern_node_try_import) with the saved index only on success with available data.

- For a failed getPayload check the API target index before selecting its entry. Call [lantern_node_produce_fail_at](#function-lantern_node_produce_fail_at) and, on success with a nonzero HTTP code, pass the same entry and code to lantern_node_produce_fail.

- On POOL_CHECK completion, ignore an out-of-range target. Otherwise pass the event and selected entry to [lantern_node_pool_check_done](#function-lantern_node_pool_check_done). Check status and call [lantern_node_pool_drop](#function-lantern_node_pool_drop) for a nonzero removal flag. Check the removal status before queuing BYTES_FREE with the returned data ID.

- On GOSSIP completion, pass the proposer state ID and cache to [lantern_node_gossip_state_done](#function-lantern_node_gossip_state_done). Check status and queue a STATE_FREE for a nonzero result.

- Does what node.md says the step does for the event's kind.
- On envelope rejection pass the ID and status words to [lantern_node_envelope_drop](#function-lantern_node_envelope_drop). Check its status and issue `NODE_ACT_BYTES_FREE` for a nonzero returned ID on success.
- After successful block import, query [lantern_node_children](#function-lantern_node_children) with the imported block's root and `NODE_BLOCK_WAITING`. Stop on failure or a missing index. Add the suffix start to each match, call [lantern_node_try_import](#function-lantern_node_try_import) with that absolute index and resume at the next row, reloading the table and count.
- After a successful tick, compute the previous slot from the saved time, clamping pre-genesis times to slot zero. Skip the scan for a zero slot duration or when [lantern_node_store_slot](#function-lantern_node_store_slot) fails or returns a slot no later than the previous one.
- Pass the current slot and each remaining suffix of the blocks to [lantern_node_early](#function-lantern_node_early). Stop on failure or a missing index. Call [lantern_node_try_import](#function-lantern_node_try_import) with each absolute index and resume one row later, reloading the table and its count.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64: the root entry of the step's first pass for a BLOCK event in x28.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `event`.

## Function `lantern_node_f_slot`

The slot of the finalized block.

### Signature

```
lantern_node_f_slot() -> slot
```

### Function does

- Returns the slot of the block of the store's finalized root, or 2^64 - 1 when the node keeps none.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_f_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x15; rax, rcx, rdx, r11, xmm0 to xmm2; a0, a6, a7, t0 to t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_find_block`

The block of a root.

### Signature

```
lantern_node_find_block(root) -> (index, entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `root` | input | Bytes32 |

### Function does

- Returns the index of the block whose root is `root`, or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x15; rax, rcx, rdx, r11, xmm0 to xmm2; a0, a1, a6, a7, t0 to t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `root`.

## Function `lantern_node_find_checkpoint`

The checkpoint entry of an epoch and a root.

### Signature

```
lantern_node_find_checkpoint(epoch, root) -> (index, entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `epoch` | input | u64 in a register |
| `root` | input | Bytes32 |

### Function does

- Returns the index of the checkpoint (`epoch`, `root`), or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_checkpoint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x16; rax, rcx, rdx, r8, r11, xmm0 to xmm2; a0, a1, a6, a7, t0 to t3.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `epoch`, `root`.

## Function `lantern_node_find_message`

The message entry of a libp2p handle.

### Signature

```
lantern_node_find_message(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the message table |
| `query` | input | pointer to three little-endian u64 words (handle, count, byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the handle was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The handles and layout are public.

### Function does

- Reads the handle at the start of each row in order, stopping at the first match.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least eight bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi and rcx, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeFindMessage.spec`](../../lean/Reference/LanternReference/NodeFindMessage.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/NodeFindHandle.lean) on unsigned handles decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_find_message/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_find_message/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_find_message/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public handle and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, missing handles, duplicate matches and varying strides.

## Function does

- Returns the index of the message of the libp2p handle, or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x11; rax, rdx, rcx; a0, a1, a7, t0 to t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `handle`.

## Function `lantern_node_find_opening`

Find an opening stream by its request tag.

### Signature

```
lantern_node_find_opening(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the stream table |
| `query` | input | pointer to three little-endian u64 words (tag, count, byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the opening stream was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The request tag, stream fields and layout are public.

### Function does

- Checks each row in order until the word at byte 0 equals the tag and the state word at byte 32 is `NODE_STREAM_OPENING` (5). A tag in a different state does not match.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 40 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_opening`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeFindOpening.spec`](../../lean/Reference/LanternReference/NodeFindOpening.lean) searches for the first matching tag and state, both decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_find_opening/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_find_opening/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_find_opening/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public tag and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, missing tags, matching tags in the wrong state, duplicate matches and varying strides.

## Function `lantern_node_find_peer`

The peer entry of a libp2p handle.

### Signature

```
lantern_node_find_peer(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the peer table |
| `query` | input | pointer to three little-endian u64 words (handle, count, byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the handle was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The handles and layout are public.

### Function does

- Reads the handle at the start of each row in order, stopping at the first match.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least eight bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_peer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi and rcx, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeFindPeer.spec`](../../lean/Reference/LanternReference/NodeFindPeer.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/NodeFindHandle.lean) on unsigned handles decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_find_peer/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_find_peer/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_find_peer/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public handle and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, missing handles, duplicate matches and varying strides.

## Function does

- Returns the index of the peer of the libp2p handle, or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_peer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x11; rax, rdx, rcx; a0, a1, t0 to t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `handle`.

## Function `lantern_node_find_stream`

The stream entry of a libp2p handle.

### Signature

```
lantern_node_find_stream(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the stream table |
| `query` | input | pointer to three little-endian u64 words (handle, count, byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the handle was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The handles and layout are public.

### Function does

- Reads the handle at the start of each row in order, stopping at the first match.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least eight bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi and rcx, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeFindStream.spec`](../../lean/Reference/LanternReference/NodeFindStream.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/NodeFindHandle.lean) on unsigned handles decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_find_stream/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_find_stream/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_find_stream/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public handle and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, missing handles, duplicate matches and varying strides.

## Function does

- Returns the index of the stream of the libp2p handle, or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_find_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x12; rax, rdx, rcx, rsi; a0, a1, t0 to t3.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `handle`.

## Function `lantern_node_fork`

Selects the fork active at a slot.

### Signature

```
lantern_node_fork(slot, schedule, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | `Slot`, an 8-byte little-endian unsigned integer |
| `schedule` | input | [`ForkScheduleView`](app.md#type-forkscheduleview), the 120-byte portable Config prefix |
| `out` | output | `ForkNumber`, an 8-byte little-endian unsigned integer |

### Returns

- `LANTERN_OK` (unsigned status `0`): The output contains the selected fork.

### Caller must

- Provide independently accessible 8-byte, 120-byte and 8-byte extents starting at 8-byte aligned addresses.
- Keep the output extent disjoint from both input extents, executable code, constants and the callee stack. The read-only input extents may overlap.
- Keep both inputs stable and provide exclusive access to the output through return.
- Establish the selected preset, scalar ISA profile, stack and return record, and the executable mapping for the linked core bytes.

### Function does

- Computes the epoch of `slot` using 32 slots per epoch on mainnet and 8 on minimal.
- Writes the highest fork number whose configured activation epoch is at most the slot epoch. The order is Altair `1`, Bellatrix `2`, Capella `3`, Deneb `4`, Electra `5`, Fulu `6` and Gloas `7`. It writes Phase 0 `0` if none qualifies.
- Treats all unsigned epoch words as valid input, including equal, descending and unreachable activation epochs.
- Uses public slot and epoch words to determine branches, read addresses and the published fork number. The caller's preparation, invocation timing and use of the result must respect that disclosure policy.

### Function never

- Reads the previous output or writes either input.
- Reads fork version words or bytes beyond the schedule view.
- Calls another function or makes an OS call.

### Effects

- Borrows its arguments until return and publishes only the output word.

### Limits

- Stack: 8 bytes on x86-64, including the return address. ARM64 and RISC-V use 0 bytes.
- Modeled instructions: at most 51 on x86-64 and 50 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_fork`, local to the common object.
- Convention: Core ABI for each ISA.
- Argument order: `slot`, `schedule`, `out`.

### Reference

- The internal projection follows pinned ETHLIB [`computeEpochAtSlot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean) and [`Config.forkAtEpoch`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkSchedule.lean). The projection assigns Heze the far-future epoch, which exceeds the epoch of every supported 64-bit slot.
- [Node fork reference](../../lean/Reference/LanternReference/NodeFork.lean).

### Proofs

- `equal`: The linked leaf terminates, returns zero, writes exactly the pinned reference result, preserves the modeled ABI state, and respects the admitted memory and resource bounds. The two-run checks cover the public memory and retired instruction traces. Statements: [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_fork/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_fork/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_fork/Statement.lean).
- The modeled traces are architectural under the recorded instruction timing profiles. Native guards separately check x86-64 x87 control and ARM64 FPCR.
- Executable image matching assumes the runtime loader establishes the checked executable mappings and call targets. RISC-V linked addresses use a uniform rebasing into modeled Sail RAM where needed.

### Test vectors

- [Shared fork vectors](../../tests/generator/app_fork.py) use the pinned preset schedules and independently compare slots to the first slot of each activation. They cover every returned fork, ties, disabled activations, maximum slots and both presets.
- The [Lean comparator](../../tests/runner/node_fork_reference.lean) checks the shared corpus against the pinned reference. The linked-byte guards exercise both page boundaries, overlapping read-only views, exact output and the native calling convention.

## Function `lantern_node_free_block`

Retire the lookup prefix of a backfill block and return its old byte ID.

### Signature

```
lantern_node_free_block(entry, released) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | first 96 bytes of the NodeBlock, through status |
| `released` | output | u64 byte ID, zero if absent |

### Returns

- `LANTERN_OK` with the former data ID and a free block prefix.

### Caller must

- Own the entry exclusively. Supply separate 8-byte aligned, non-wrapping buffers of 96 and 8 bytes with extents established independently. Keep both apart from code and the callee's return address. The fields are public.
- Reserve action capacity for the data and envelope releases. Transfer a nonzero returned ID exactly once through [lantern_node_ids](#function-lantern_node_ids) with `NODE_ACT_BYTES_FREE` and final argument zero. Detach the envelope separately before reusing the entry.

### Function does

- Read the old data ID at offset 72 into `released`.
- Fill the root, parent root and slot with all ones. Clear the data and state IDs. Set status to `NODE_BLOCK_FREE` (9). This applies even to an absent data ID.

### Function never

- Touches the rest of the entry, dereferences an ID, calls another function or the OS, or accesses the action queue.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 16 modeled instructions on x86-64 and 19 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_free_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `entry`, `released`.

### Reference

- [ETHLIB ID decoding and block update](../../lean/Reference/LanternReference/NodeFreeBlock.lean), [guarded vectors](../../tests/generator/node_free_block.py) and [linked ID transfers](../../tests/runner/check_node_free_block_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_free_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_free_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_free_block/Statement.lean).

## Function `lantern_node_free_envelope`

Detach the envelope from a block and transfer the old byte ID to its caller.

### Signature

```
lantern_node_free_envelope(envelope, released) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `envelope` | state | 24 bytes starting at `NodeBlock_envelope_id`, followed by status and length |
| `released` | output | u64 byte ID, zero if absent |

### Returns

- `LANTERN_OK` with the former ID and a cleared descriptor.

### Caller must

- Supply exclusive, 8-byte aligned, non-wrapping buffers with independent extents of 24 and 8 bytes. Keep them separate from each other, the code and the callee’s return address. All fields are public.
- The caller owns the block and reserves room for the release action before detachment. It must account for each returned nonzero ID exactly once through [lantern_node_ids](#function-lantern_node_ids) with `NODE_ACT_BYTES_FREE` and argument zero. A live pool or stream may retain the bytes.

### Function does

- Copy the old ID to `released`. Set the ID, status and length to zero, giving `NODE_ENVELOPE_NONE`. This works for all previous field values, including an absent ID with stale metadata.
- Leave the adjacent envelope time and the rest of the block unchanged.

### Function never

- Reads the bytes behind the ID, calls another function, accesses the queue, retains a pointer or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 7 modeled instructions on x86-64 and 8 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_free_envelope`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `envelope`, `released`.

### Reference

- [ETHLIB ID decoding and descriptor update](../../lean/Reference/LanternReference/NodeFreeEnvelope.lean), [guarded vectors](../../tests/generator/node_free_envelope.py) and [linked ID transfers](../../tests/runner/check_node_free_envelope_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_free_envelope/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_free_envelope/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_free_envelope/Statement.lean).

## Function `lantern_node_free_responses`

Count the free response entries in a node.

### Signature

```
lantern_node_free_responses(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the response table |
| `query` | input | pointer to three little-endian u64 words (table offset, count, byte stride) |
| `out` | output | pointer to a little-endian u64 count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep the table and query readable and the output writable throughout the call.
  Use the PartRef and byte stride from the same node as the table.
  Synchronize access and separate the output from code and the return address.
  The layout and use words are public.

### Function does

- Reads the little-endian use word at the start of each row. Writes the number
  of zero use words, including a result of zero for an empty table.
  The caller has already applied the table offset.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 8 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_free_responses`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeFreeResponses.spec`](../../lean/Reference/LanternReference/NodeFreeResponses.lean) counts zero use words decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_free_responses/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_free_responses/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_free_responses/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public table layout and use words. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, every occupancy count up to 16 rows, high bits in use words and varying strides.

## Function `lantern_node_gossip_held`

Finds a Store block whose missing state requires the Gloas gossip check to return IGNORE.

### Signature

```
lantern_node_gossip_held(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Candidate Store nodes in insertion order |
| `query` | input | 48 bytes holding the 32-byte root, candidate count and u64 row stride |
| `out` | output | One u64 node index or `NODE_NONE` |

### Returns

- `OK` on every valid call.

### Caller must

- Pass the full Store node view when the state is absent, and an empty view when it is held. For sidecars and envelopes use the block state. For a bid both the proposer and head states must be present.
- Establish readable, stable query and table extents independently of the query words. Align all buffers and the stride to 8 bytes. Each occupied row starts with a root and spans at least 32 bytes. Separate the output word from the inputs.
- Treat availability, the root, the table, the call and the result as public.

### Function does

- Compares the root with each candidate in order. Writes the first matching index or 2^64 − 1 when no candidate matches.
- On a match `lantern_node_gossip` writes `LANTERN_GOSSIP_IGNORE` and takes its success exit. A missing block leaves the decision to the gossip validator.

### Function never

- Writes outside the output word or retains a pointer.
- Calls another function or the OS.

### Limits

- Checks at most the candidate count in keys. Uses 8 bytes of stack on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_gossip_held`, local to the Gloas object.
- Uses the section 6 core ABI in signature order.

### Reference

- [NodeGossipHeld.ignore_iff](../../lean/Reference/LanternReference/NodeGossipHeld.lean) proves that a hit requires a known block and a missing state, and that these conditions suffice. The search uses [ETHLIB root equality](../../lean/Reference/LanternReference/RootLookup.lean).
- [Vectors](../../tests/generator/node_gossip_held.py) exercise both state conditions, duplicate and missing roots, empty views and all single-bit mismatches. The [caller check](../../tests/runner/check_node_gossip_held_linked.py) binds the three query choices, the result comparison and the common IGNORE exit.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_gossip_held/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_gossip_held/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_gossip_held/Statement.lean).

## Function `lantern_node_gossip_member`

The slot, committee and member of a valid beacon_attestation, for lantern_node_gossip.

### Signature

```
lantern_node_gossip_member() -> status
```

### Returns

- `LANTERN_OK`: the root of lantern_node_gossip holds the four u64.
- `LANTERN_BUFFER_TOO_SMALL`: the scratch cannot hold the committee.

### Function does

- Writes four u64 in the root: the attestation's `data.slot`, its committee index, its member and 0 (lantern_node_gossip).
- The member, from electra: the place of `attester_index` in lantern_get_beacon_committee of the head state, + 2^16 times the committee's length; before electra, 0.
- The committee is a list at the end of the scratch.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_gossip_member`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the table of the inputs of lantern_node_gossip in x19, rbx, s1; the attestation in x20, rbp, s2; the scratch in x21, r12, s3; the root in x23, r14, s5: the registers of lantern_node_gossip.

## Function `lantern_node_gossip_shed`

Selects unused gossip proposer states for retirement after two slots.

### Signature

```
lantern_node_gossip_shed(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Seven little-endian u64 words containing the current store slot followed by the slot, use count and ID of each of the two cache entries in order |
| `out` | output | Two little-endian u64 retirement IDs in cache order |

### Returns

- Returns `OK` (0) for every query.

### Caller must

- Lend a readable 56-byte view and a disjoint exclusively writable 16-byte output, both public and 8-byte aligned, for the call.
- Supply a consistent snapshot of both proposer records, using zero for an absent ID.

### Function does

- For each record write its ID if its use count is zero and the current slot is at least two slots after its slot. Compare mathematical slot numbers without wraparound. Write zero otherwise.
- A zero result for a record means that no free is due.

### Function never

- Reads prior output, changes the input or cache, retains addresses, calls another function or frees a state.

### Effects

- Writes both words without OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 23 instructions on x86-64, 23 on ARM64 and 25 on RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeGossipShed.ref` uses ETHLIB little-endian words. The theorem `eligible` characterizes nonzero retirement IDs and `cutoff` proves the unsigned subtraction test for all slot numbers.

### Proofs

- The `equal` statements cover both retirement decisions on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_gossip_shed/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_gossip_shed/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_gossip_shed/Statement.lean). Linked checks bind the caller's capacity guards, ordered free actions and record clearing.

## Function `lantern_node_gossip_state`

Selects the proposer state and fallback cache entry of a gossip message.

### Signature

```
lantern_node_gossip_state(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Six little-endian u64 words, in order key difference and state ID for each of the two entries, then use counts for entry 0 and entry 1 |
| `out` | output | Two little-endian u64 words, the reusable state ID and the fallback index |

### Returns

- Returns `OK` (0) for every view.

### Caller must

- Lend a readable 48-byte view and disjoint exclusively writable 16-byte output, both public, 8-byte aligned and in bounds for the call.
- Use one snapshot of the two records. A zero ID denotes absence. For each record XOR the four parent root words and slot with the corresponding message words and OR all five differences.

### Function does

- Write the first nonzero ID with zero key difference in record order, or zero if neither record matches.
- Independently write the first index with no uses, or 2 if both records are busy. The caller uses this fallback only on a miss.

### Function never

- Reads the old output, modifies the view or cache, retains pointers, makes a call, or publishes an action.

### Effects

- Writes both output words. No OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 23 instructions on x86-64, 22 on ARM64 and 25 on RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeGossipState.ref` reads ETHLIB little-endian words. The theorem `keyEq` identifies a zero difference with equality of the complete parent root and slot.

### Proofs

- The `equal` statements cover reuse and replacement on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_gossip_state/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_gossip_state/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_gossip_state/Statement.lean). Linked checks bind the query and its use by the message handler.

## Function `lantern_node_gossip_state_done`

End one gossip work's use of a proposer state.

### Signature

```
lantern_node_gossip_state_done(id, rows, released) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | pointer to a u64 proposer state BufferId, or a word containing zero |
| `rows` | state | pointer to two consecutive 56-byte NodeGossipState records |
| `released` | output | pointer to a u64 BufferId or zero |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Establish the independent 8, 112 and 8 byte extents, aligned to 8 bytes and disjoint, with no address wrap. Keep the input stable and readable, the rows readable and exclusively owned for the call, and both use counters and the output writable. Keep writes separate from code and the return address. All fields are public.
- Pass the returned nonzero ID to the state release path after checking status.

### Function does

- Read the ID and both entries. For a nonzero ID, decrease the first matching use count by one unless it is already zero. Write back both counts and preserve all other record bytes.
- Return the input ID in `released` if neither entry matches. Write zero for a cached or null ID.

### Function never

- Underflows a use count, decrements two entries for a duplicate ID, dereferences a BufferId, retains a pointer, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 27 modeled instructions on x86-64, 24 on ARM64 and 28 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_gossip_state_done`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `id`, `rows`, `released`.

### Reference

- [ETHLIB decoding and first-match counter update](../../lean/Reference/LanternReference/NodeGossipStateDone.lean), [guarded vectors](../../tests/generator/node_gossip_state_done.py) and [linked caller checks](../../tests/runner/check_node_gossip_state_done_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_gossip_state_done/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_gossip_state_done/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_gossip_state_done/Statement.lean).

## Function `lantern_node_head`

Finds the head of the node's store.

### Signature

```
lantern_node_head()
```

### Function does

- On `LANTERN_NEED_JUSTIFIED_STATE`, skip checkpoint resolution if the work is pending. Otherwise resolve the store's justified checkpoint and pass the current flags and state ID to [lantern_node_justified](#function-lantern_node_justified). On success with a selected ID, queue `NODE_WORK_JUSTIFIED_STATE` for it before publishing the returned flags.

- Only when a work changed the store or the store's slot is new: the node's head root takes the root of get_head of the fork of the store's slot.
- For a changed root, look up the previous head slot. Walk the new head’s parent links until reaching a block at or below that slot. On a hit, call [lantern_node_reorg_count](#function-lantern_node_reorg_count) with the previous head root, the reached root and the reorg counter. Skip counting on any missing block. With `NODE_FLAG_ENGINE`, set `NODE_FLAG_FCU` and clear `fcu_wait` even if a block was missing.
- With no head: again at the next step; for `LANTERN_NEED_JUSTIFIED_STATE`, lantern_node_justified.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_head`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_ids`

Queues an action of one or two BufferIds.

### Signature

```
lantern_node_ids(kind, a, b)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register |
| `a` | input | u64 in a register: STATE_COPY the source, a FREE kind the id |
| `b` | input | u64 in a register: STATE_COPY the new id |

### Function does

- Appends the action of `kind` with the ids.
- A BYTES_FREE of bytes a NodeApi entry sends goes to the entry instead: `API_STREAM_OWN`.
- So does a STATE_FREE of the state a validator stream reads: `API_STREAM_OWN_STATE`.
- A STATE_FREE of the base state is no action.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 48 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_ids`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `a`, `b`.

## Function `lantern_node_import_now`

Starts the import of a block whose parent is imported.

### Signature

```
lantern_node_import_now(index, status)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the block's index |
| `status` | input | u64 in a register: its payload status |

### Function does

- A block whose slot is after the store's slot takes `NODE_BLOCK_WAITING`, with its payload status, and nothing more: it imports at a tick of its slot (lantern_node_early).
- A copy of the parent's post-state, across the forks to the block's (lantern_node_cross), and an IMPORT_BLOCK work; the block takes `NODE_BLOCK_IMPORTING`.
- A parent with no post-state above F's slot is rebuilt first (lantern_node_rebuild).
- A parent at or below F's slot makes the block `NODE_BLOCK_INVALID` and frees its bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_import_now`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1; the store in x20, rbp, s2.
- Argument order: `index`, `status`.

## Function `lantern_node_json_decode`

lantern_json_decode with the type of a NODE_JSON_* kind.

### Signature

```
lantern_node_json_decode(kind, json, scratch, out, fault) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: a NODE_JSON_* kind |
| `json` | input | ByteList |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `out` | output | the decoded value |
| `fault` | output | as lantern_json_decode |

### Returns

- As lantern_json_decode.
- `LANTERN_INVALID_JSON`: the kind has no type in the fork.

### Function does

- Calls lantern_json_decode with the type lantern_node_type_of_kind gives (node.md, NODE_WORK_API_SUBMIT).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_node_json_decode` in the object of phase0 to gloas, with `_` before it on macOS; `lantern_node_json_decode` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); each argument is a pointer: a Uint64 argument points at a u64, and a Boolean output is a u64 of 0 or 1.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `json`, `scratch`, `out`, `fault`.

## Function `lantern_node_lacks_sidecars`

Whether a block lacks the blobs or columns it needs.

### Signature

```
lantern_node_lacks_sidecars(entry) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the `NodeBlock` entry |

### Function does

- Returns 1 when the block needs blobs or columns it does not hold (node.md), else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_lacks_sidecars`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_layout`

Install the empty parts of a Node in the order used by `lantern_node_size`.

### Signature

```
lantern_node_layout(room, required, node) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | NodeRoom, 152 bytes |
| `required` | input | u64 byte count from successful sizing of this NodeRoom |
| `node` | state | Node storage under construction, with its accessible extent in the first eight bytes |

### Caller must

- Use the same unchanged room and the result of `lantern_node_size` for that room. The two internal callers size before preparing the fixed fields. The sizing proof connects the checked result to the layout. The caller is responsible for pairing them.
- Supply aligned, non-wrapping buffers, with eight-byte alignment and at least eight accessible bytes at node. Separate the node from both inputs and all buffers from the stack and code. Own the state exclusively for this call. The remaining bytes may have any initial contents.

### Returns

- `LANTERN_BUFFER_TOO_SMALL` if node capacity is less than the required byte count. No state changes.
- `LANTERN_OK` after installing all descriptors and response headers.

### Function does

- Starting at NODE_FIXED, lay out all 18 variable parts with the capacities from room. Set the two aligned stream and response strides.
- Set each PartRef count to zero except for the two embedded ByteLists and the Db, which each have one entry, and responses, which has the full requested count.
- Set both ByteList sizes, data offsets of 24 and zero lengths. Set the embedded Db size for later initialisation. Set all four words of every NodeResponse header to zero so each entry is free.
- Preserve the size, other fixed fields, unused storage and any excess capacity.

### Function never

- Calls another function or makes an OS call.

### Effects

Only the state writes above. No retained pointers or ownership transfers.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- With `n` responses, instruction bounds are `155 + 11*n` on x86-64, `133 + 9*n` on ARM64 and `155 + 9*n` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_layout`, local to its object.
- The three pointers use the core ABI in section 6, in the signature order.

### Reference

[NodeLayout](../../lean/Reference/LanternReference/NodeLayout.lean) uses the pinned ETHLIB decoding and checked size arithmetic in [NodeSize](../../lean/Reference/LanternReference/NodeSize.lean).

### Proofs

- `equal` covers the capacity check, unchanged storage on failure, all descriptor and response writes on success, memory preservation outside the specified fields, return ABI, public traces, effects and bounds. The registered statements are [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_layout/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_layout/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_layout/Statement.lean). The linked checks bind the leaf and its calls from node initialisation and copying. The proof assumes the supplied size is paired with its room and does not establish the full contracts of the two callers.

## Function `lantern_node_lookup`

Queues a discv5 lookup when the node needs peers.

### Signature

```
lantern_node_lookup(tick)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tick` | input | asm-libp2p `Tick` |

### Function does

- For the short-column query use two zero masks before Fulu. From Fulu start with the sampled columns short and no columns seen. For each peer with metadata that [serves the store slot](#function-lantern_node_peer_serves), pass both halves separately to [lantern_node_short_columns](#function-lantern_node_short_columns). Check status before consuming each result.

- Passes the node header and an aligned local result to `lantern_node_peer_room`. Reads capacity, open room and usage from that result.
- With `NODE_FLAG_DISCV5`, below the open room or with short columns (node.md, the peer room), when `lookup_ms` is 0 or `NODE_LOOKUP_MS` before `time_ms`: a NODE_ACT_DISCV5 of a LOOKUP whose target is the 32 entropy bytes of the tick.
- Then, with short columns and dialing + the peers at the capacity: a DISCONNECT of the last peer with `NODE_PEER_METADATA` whose custody holds none of the node's columns.

### Function never

- Makes an OS call.

### Limits

- Stack use is 176 bytes on x86-64 including the return address and 192 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_lookup`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `tick`.

## Function `lantern_node_lvh`

Marks the blocks a latestValidHash makes invalid.

### Signature

```
lantern_node_lvh(node, hash, other)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | input | u64 in a register: the store's node to start from |
| `hash` | input | Bytes32 or 0: the latestValidHash |
| `other` | input | u64 in a register: a store node, or 2^64 - 1 |

### Function does

- Up the chain by parent from `node`: each node whose block_hash is not `hash` gets store_payload_status `INVALIDATED`, until the node with that hash (optimistic-sync.md).
- A zero hash stops at the first zero block_hash.
- With `hash` 0 (null), or a hash the chain does not have, only `other` gets it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_lvh`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `node`, `hash`, `other`.

## Function `lantern_node_max_blobs`

Computes the maximum number of blob sidecars one response may hold.

### Signature

```
lantern_node_max_blobs(view, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to a 32-byte record of little-endian unsigned 64-bit words |
| `count` | output | pointer to an unsigned 64-bit count |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide aligned, non-wrapping, disjoint regions. The input must be readable and the output writable through return. Both addresses must be multiples of eight.
- Put the stream stride at offset 0 and the fork number at offset 8. The stride must be at least 88 and divisible by 8. The fork number must be in the range 0 through 7, from Phase 0 through Gloas. The words at offsets 16 and 24 give the configured Deneb and Electra blob counts per block.
- Keep the destination separate from code, constants and the callee stack. Synchronize conflicting accesses.
- Treat both addresses and all input fields as public.

### Function does

- Reserve the 88-byte fixed prefix of `NodeStream` and divide the remaining byte count by 8 to count whole BufferIds.
- Select the configured blob count for Deneb before Electra and the Electra count thereafter. Multiply that count by `MAX_REQUEST_BLOCKS_DENEB` (128). Compare in units of 128 before using the shifted product so a large custom configuration cannot wrap the limit.
- Write the smaller of the protocol limit and the available BufferId count in little-endian order.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_max_blobs`, local to the common object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax, rcx, rdi and rdx on x86-64, x0 and x9 through x12 on ARM64, and a0, a7 and t0 through t2 on RISC-V.

### Reference

- [`NodeMaxBlobs.spec`](../../lean/Reference/LanternReference/NodeMaxBlobs.lean) uses the [fork and capacity calculation](../../lean/Reference/LanternReference/NodeForkLimit.lean). Both presets use pinned ETHLIB’s [`computeMaxRequestBlobSidecars`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DataAvailability/Blob.lean#L103-L110).
- For a custom configuration whose product exceeds the ETHLIB unsigned word, the reference uses the exact natural-number product before applying the stream cap.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_max_blobs/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_max_blobs/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_max_blobs/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes both branches on the public fork and capacity.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_fork_limit_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_fork_limit.c) tests both page edges and the stride offset with read-only input and guarded output.

## Function `lantern_node_max_blocks`

Computes the maximum number of blocks one request may name.

### Signature

```
lantern_node_max_blocks(view, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to a 16-byte record of little-endian unsigned 64-bit words |
| `count` | output | pointer to an unsigned 64-bit count |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide aligned, non-wrapping, disjoint regions. The input must be readable and the output writable through return. Both addresses must be multiples of eight.
- Put the stream stride at offset 0 and the fork number at offset 8. The stride must be at least 88 and divisible by 8. The fork number must be in the range 0 through 7, from Phase 0 through Gloas.
- Keep the destination separate from code, constants and the callee stack. Synchronize conflicting accesses.
- Treat both addresses and all input fields as public.

### Function does

- Reserve the 88-byte fixed prefix of `NodeStream` and divide the remaining byte count by 8 to count whole BufferIds.
- Select `MAX_REQUEST_BLOCKS` (1024) before Deneb and `MAX_REQUEST_BLOCKS_DENEB` (128) thereafter.
- Write the smaller of the protocol limit and the available BufferId count in little-endian order.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_max_blocks`, local to the common object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax, rcx and rdx on x86-64, x0 and x9 through x12 on ARM64, and a0, a7 and t0 through t2 on RISC-V.

### Reference

- [`NodeMaxBlocks.spec`](../../lean/Reference/LanternReference/NodeMaxBlocks.lean) uses the [fork and capacity calculation](../../lean/Reference/LanternReference/NodeForkLimit.lean). Both presets use pinned ETHLIB’s [`Config.maxRequestBlocks`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ReqResp/Messages.lean#L288-L292).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_max_blocks/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_max_blocks/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_max_blocks/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes both branches on the public fork and capacity.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_fork_limit_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_fork_limit.c) tests both page edges and the stride offset with read-only input and guarded output.

## Function `lantern_node_max_columns`

Computes the maximum number of column sidecars one response may hold.

### Signature

```
lantern_node_max_columns(stream_bytes, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream_bytes` | input | pointer to the unsigned 64-bit stream stride |
| `count` | output | pointer to an unsigned 64-bit count |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide two 8-byte aligned, non-wrapping, disjoint words. Keep the input readable and the output writable through return.
- Pass the address of the little-endian stride at offset 168 in `Node` or an equivalent borrowed word. Its value must be at least 88 and divisible by 8.
- Keep the destination separate from code, constants and the callee stack. Synchronize conflicting accesses.
- Treat both addresses and the stride as public.

### Function does

- Reserve the 88-byte fixed prefix of `NodeStream` and divide the remaining byte count by 8 to count whole BufferIds.
- Write the smaller of that count and the product of `MAX_REQUEST_BLOCKS_DENEB` and `NUMBER_OF_COLUMNS` (16384) in little-endian order.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_max_columns`, local to the common object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0 and x9 on ARM64, and a0 and t0 on RISC-V.

### Reference

- [`NodeMaxColumns.spec`](../../lean/Reference/LanternReference/NodeMaxColumns.lean) uses the [shared checked arithmetic and stream layout](../../lean/Reference/LanternReference/NodeRequestLimit.lean). Both presets use pinned ETHLIB’s [`computeMaxRequestDataColumnSidecars`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DataAvailability/Column.lean#L265-L267).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_max_columns/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_max_columns/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_max_columns/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes the stride-dependent branch over the compressed move.
- Callers establish the memory and stride requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_request_limit_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_request_limit.c) tests both page edges and the stride offset with read-only input and guarded output.

## Function `lantern_node_max_payloads`

Computes the maximum number of payload envelopes one request may name.

### Signature

```
lantern_node_max_payloads(stream_bytes, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream_bytes` | input | pointer to the unsigned 64-bit stream stride |
| `count` | output | pointer to an unsigned 64-bit count |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide two 8-byte aligned, non-wrapping, disjoint words. Keep the input readable and the output writable through return.
- Pass the address of the little-endian stride at offset 168 in `Node` or an equivalent borrowed word. Its value must be at least 88 and divisible by 8.
- Keep the destination separate from code, constants and the callee stack. Synchronize conflicting accesses.
- Treat both addresses and the stride as public.

### Function does

- Reserve the 88-byte fixed prefix of `NodeStream` and divide the remaining byte count by 8 to count whole BufferIds.
- Write the smaller of that count and `MAX_REQUEST_PAYLOADS` (128) in little-endian order.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_max_payloads`, local to the common object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0 and x9 on ARM64, and a0 and t0 on RISC-V.

### Reference

- [`NodeMaxPayloads.spec`](../../lean/Reference/LanternReference/NodeMaxPayloads.lean) uses the [shared checked arithmetic and stream layout](../../lean/Reference/LanternReference/NodeRequestLimit.lean). Both presets use pinned ETHLIB’s [`MAX_REQUEST_PAYLOADS`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Config.lean#L221) as in the [payload request type](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ReqResp/Messages.lean#L374).

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_max_payloads/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_max_payloads/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_max_payloads/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes the stride-dependent branch over the compressed move.
- Callers establish the memory and stride requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_request_limit_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_request_limit.c) tests both page edges and the stride offset with read-only input and guarded output.

## Function `lantern_node_message`

Takes a gossip MESSAGE of libp2p.

### Signature

```
lantern_node_message(notice, p2p)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `notice` | input | the libp2p MESSAGE notice |
| `p2p` | input | the libp2p state that holds its data |

### Function does

- Queues its MESSAGE_ID, then adds a NodeMessage with its bytes, uncompressed, in a BYTES_PUT.
- A topic of no name is read as of the node's `fork_digest`.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 256 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `notice`, `p2p`.

## Function `lantern_node_message_bytes`

Reads the slot and root of a message's bytes, and keeps the bytes.

### Signature

```
lantern_node_message_bytes(entry, bytes)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | `NodeMessage` |
| `bytes` | input | ByteList: the message's bytes, uncompressed |

### Function does

- The slot and the parent root its topic reads from the bytes go in the entry (lantern_node_step, `MESSAGE`).
- A `NODE_ACT_BYTES_PUT` of the bytes, whose id is the entry's `data_id`; the entry takes their length and `NODE_MESSAGE_ID`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_message_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1; the store in x20, rbp, s2; the actions in x24, r15, s6.
- Argument order: `entry`, `bytes`.

## Function `lantern_node_message_run`

Acts on a status of a message entry.

### Signature

```
lantern_node_message_run(entry, status)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | `NodeMessage` |
| `status` | input | u64 in a register: `LIBP2P_MSG_*` |

### Function does

- For a proposer state lookup, pass the two entries to [lantern_node_gossip_state](#function-lantern_node_gossip_state) and check status. Live cache IDs are unique and each use counts one outstanding message. On a hit increment that record’s use count, bounded by the number of messages. On a miss copy the parent post-state to a fresh ID. For fallback 0 or 1 first queue a free of any previous state in that entry and install the copy with the new key and one use. For fallback 2 use the copy for this message alone. The work reservation includes space for both actions.

- `LIBP2P_MSG_NEW`: a GOSSIP work with the head state, for a block, a block header, a bid or preferences a copy of its parent's (dependent root's) post-state, and the state of the justified root (lantern_node_step, `MESSAGE_STATUS`); or a VALIDATION when the node holds no bytes for it.
- Else the message's bytes and its entry go.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_message_run`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`, `status`.

## Function `lantern_node_message_status`

Acts on a MESSAGE_STATUS of libp2p.

### Signature

```
lantern_node_message_status(notice)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `notice` | input | the libp2p MESSAGE_STATUS notice |

### Function does

- lantern_node_message_run of the entry of its handle and its status, when the node holds one.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_message_status`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `notice`.

## Function `lantern_node_new_blob`

Takes a sidecar entry.

### Signature

```
lantern_node_new_blob() -> (index, entry)
```

### Function does

- Returns the index and the zeroed entry of a `NODE_BLOB_FREE` sidecar, or of a new one at the end.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_new_blob`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9, x10; rax, rdx, rcx; a0, a1, t1, t2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_new_block`

Reserves and clears one block entry.

### Signature

```
lantern_node_new_block(node, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | state | [Node](#type-node) |
| `out` | output | u64 index |

### Returns

- `LANTERN_OK` for every admitted reservation.

### Caller must

- Provide an exclusively writable node with an independently established accessible extent. The aligned block part starts at the offset at byte 64, beyond the three header words at 64, 72 and 80. The count at byte 72 fits before the next part offset at byte 80, which is within the extent.
- Ensure at least one free entry exists or the part has 248 bytes of unused room. A free entry has status `NODE_BLOCK_FREE` (9) at byte 88.
- Provide a disjoint writable eight-byte index output. Both buffers are eight-byte aligned, fit the address space and remain allocated for the call.

### Function does

- Selects the first free [NodeBlock](#type-nodeblock), or the entry immediately after the counted rows when none is free.
- Increments the count only on append. Clears all 248 bytes of the selected entry and writes its zero-based index to `out`.

### Function never

- Changes any other bytes, moves a part or retains a pointer.
- Calls another function or makes an OS call.

### Effects

- No external effects. The caller subsequently initializes the reserved entry.

### Limits

- With `n` counted entries, at most `8*n + 45` instructions on ARM64 and `7*n + 45` on x86-64 and RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_new_block`, local to its object.
- Pass `node`, then `out` by pointer using the core ABI in ARCHITECTURE.md section 6.
- ARM64 changes x0, x9 to x12 and flags. x86-64 changes rax, r8, r9 and flags. RISC-V changes a0 and t0 to t3. Status returns in x0, rax or a0 respectively.

### Reference

- [`NodeNewBlock.spec`](../../lean/Reference/LanternReference/NodeNewBlock.lean) uses the pinned [ETHLIB byte-order codec](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean) to decode block statuses. The reservation policy and node cache layout are specific to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_new_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_new_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_new_block/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the caller establishes the above conditions and the loader preserves the linked code and target profile. Public block statuses and counts determine the scan and its trace.
- [Linked checks](../../tests/runner/check_node_new_block_linked.py) bind the two event calls and the response call, the index output slot, each caller’s reconstruction of the row address and RISC-V relocations. [Vectors](../../tests/runner/node_new_block.c) check reuse and append with varied part boundaries, multiple holes and full tables.

## Function `lantern_node_new_checkpoint`

Reserves and clears one checkpoint entry.

### Signature

```
lantern_node_new_checkpoint(node, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `node` | state | [Node](#type-node) |
| `out` | output | u64 index |

### Returns

- `LANTERN_OK` for every admitted reservation.

### Caller must

- Provide an exclusively writable node with an independently established accessible extent. The aligned checkpoint part starts at the offset at byte 80, beyond the three header words at 80, 88 and 96. The count at byte 88 fits before the next part offset at byte 96, which is within the extent.
- Ensure at least one free entry exists or the part has 48 bytes of unused room. A free entry has epoch `2^64 - 1`.
- Provide a disjoint writable eight-byte index output. Both buffers are eight-byte aligned, fit the address space and remain allocated for the call.

### Function does

- Selects the first free [NodeCheckpoint](#type-nodecheckpoint), or the entry immediately after the counted rows when none is free.
- Increments the count only on append. Clears all 48 bytes of the selected entry and writes its zero-based index to `out`.

### Function never

- Changes any other bytes, moves a part or retains a pointer.
- Calls another function or makes an OS call.

### Effects

- No external effects. The caller subsequently initializes the reserved entry.

### Limits

- With `n` counted entries, at most `8*n + 20` instructions on ARM64 and `7*n + 20` on x86-64 and RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_new_checkpoint`, local to its object.
- Pass `node`, then `out` by pointer using the core ABI in ARCHITECTURE.md section 6.
- ARM64 changes x0, x9 to x12 and flags. x86-64 changes rax, r8, r9 and flags. RISC-V changes a0 and t0 to t3. Status returns in x0, rax or a0 respectively.

### Reference

- [`NodeNewCheckpoint.spec`](../../lean/Reference/LanternReference/NodeNewCheckpoint.lean) uses the pinned [ETHLIB byte-order codec](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean) to decode epochs. The reservation policy and node cache layout are specific to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_new_checkpoint/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_new_checkpoint/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_new_checkpoint/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the caller establishes the above conditions and the loader preserves the linked code and target profile. Public epochs and counts determine the scan and its trace.
- [Linked checks](../../tests/runner/check_node_new_checkpoint_linked.py) bind the sole call, the index output slot, the caller’s reconstruction of the row address and RISC-V relocations. [Vectors](../../tests/runner/node_new_checkpoint.c) check reuse and append with varied part boundaries, multiple holes and full tables.

## Function `lantern_node_new_id`

A new BufferId.

### Signature

```
lantern_node_new_id() -> id
```

### Function does

- Returns a new BufferId of the node.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_new_id`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9; rax, rcx; a0, t0.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_next_peer`

Find the first peer that can serve a slot in circular table order.

### Signature

```
lantern_node_next_peer(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to `n` consecutive 240-byte NodePeer records |
| `query` | input | pointer to six little-endian u64 words |
| `out` | output | pointer to one little-endian u64 index |

The query words in order are the peer count `n`, starting index, required flags, padded fork digest, minimum head slot and maximum earliest slot.

### Returns

- Returns `LANTERN_OK` (0) on a match, on a miss and for an empty table.

### Caller must

- Derive the count from the actual table extent. Supply a readable table and query and a writable output word. Keep the output separate from both inputs, code and return information. Synchronize access through return.
- Use the public peer records and public query. Node callers require Status (1) or Status and MetaData (5), and zero-pad the four-byte fork digest. They pass the requested slot as the minimum head slot. For a range request they use that slot as the maximum earliest slot, otherwise they allow 2^64 - 1.

### Function does

- For a nonempty table, reduce the starting index modulo `n`. Inspect at most `n` entries, wrapping at the end.
- A row must contain all required flags at byte 16 and the requested padded digest at byte 24. Its head slot at 104 must reach the minimum and its earliest slot at 112 must be at most the maximum. Both comparisons are unsigned and inclusive.
- Write the first matching index or 2^64 - 1. The caller converts a matching index to an entry pointer.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Align each buffer to eight bytes. The table, 48-byte query and 8-byte output must fit the address space.
- The step bounds are `22*n+14` on x86-64, `25*n+11` on ARM64 and `21*n+10` on RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_next_peer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- The leaf can change x0 and x9 through x15 on ARM64, rax, rcx, rdx and r8 through r11 on x86-64, and a0 and t0 through t6 on RISC-V.
- Argument order is `table`, `query`, `out`.

### Reference

- [NodeNextPeer.spec](../../lean/Reference/LanternReference/NodeNextPeer.lean) decodes the Lantern record fields with pinned ETHLIB byte order. The `order_eq` and `ref_eq` theorems relate the modular list search to the circular scan.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_next_peer/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_next_peer/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_next_peer/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public query and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_next_peer_linked.py) bind all four direct calls from sidecar retry, envelope fetch and sync, including the query setup, result reload and entry calculation. [Vectors](../../tests/runner/node_next_peer.c) exercise 1,920 cases including empty tables, wraparound, duplicate matches and unsigned limits.

## Function `lantern_node_notice`

Acts on a libp2p application notice.

### Signature

```
lantern_node_notice(notice, p2p)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `notice` | input | the libp2p notice |
| `p2p` | input | the libp2p state |

### Function does

- Passes the node header and an aligned local result to `lantern_node_peer_room`. Reads capacity, open room and usage from that result.
- Does what node.md says the step does for the notice's kind.
- On disconnect, look up the peer and end each stream with the same handle. Restart the scan after each removal because the last stream takes its place. Once none remain, pass the selected peer's byte offset, count and array to [lantern_node_drop_peer](#function-lantern_node_drop_peer) and return.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 288 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_notice`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `notice`, `p2p`.

## Function `lantern_node_op_fork`

Selects the fork for a validated gossip operation in the event and pool paths.

### Signature

```
lantern_node_op_fork(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to two consecutive unsigned 64-bit words |
| `out` | output | pointer to one unsigned 64-bit word |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Use public addresses aligned to eight bytes and non-wrapping regions. Keep the input readable and the output writable and separate from the input, code, constants and callee stack through return. Synchronize conflicting accesses.
- Supply public little-endian words with the validation fork number (0 through 7) at offset 0 and the gossip topic at offset 8. The result is public.

### Function does

- For proposer preferences (topic 17), write the later of the validation fork and Gloas. This accounts for preferences sent in the preceding epoch. For any other topic write the validation fork. The output is little-endian.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_op_fork`, local to the Node object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax, rcx and rdx on x86-64, x0 and x9 through x12 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`NodeOpFork.spec`](../../lean/Reference/LanternReference/NodeOpFork.lean) uses the fork ordering and [proposer preferences message](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Gossip/Message.lean#L63) of pinned ETHLIB. Lantern numbers Gloas as 7.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_op_fork/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_op_fork/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_op_fork/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare calls at equal public placements with the same public inputs. The instruction sequence is independent of both words.
- The caller establishes the entry conditions. The loader preserves the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_word_helpers_linked.py) check both call sites and the leaf bytes for both presets and all linked profiles. The [vector runner](../../tests/runner/word_helpers.c) checks read-only inputs and guarded outputs at both page edges and an interior offset.

## Function `lantern_node_open`

Opens a request stream of the node.

### Signature

```
lantern_node_open(method, version, handle, bytes, length) -> entry
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `method` | input | u64 in a register |
| `version` | input | u64 in a register |
| `handle` | input | u64 in a register: the peer's libp2p handle |
| `bytes` | input | the request's SSZ bytes |
| `length` | input | u64 in a register |

### Function does

- Adds a NodeStream in `NODE_STREAM_OPENING` whose list holds the request chunk, and queues an OPEN_STREAM of its protocol ID.
- Status and GetMetaData take a free NodeResponse.
- Returns the entry, or 0 when the streams part, the NodeResponse entries, the scratch or `p2p_out` have no room.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 352 bytes on x86-64 (return address included), 352 bytes on ARM64, 336 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_open`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `method`, `version`, `handle`, `bytes`, `length`.

## Function `lantern_node_out`

Takes room for a libp2p event at the end of the node's queue.

### Signature

```
lantern_node_out(bytes) -> event
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | u64 in a register |

### Function does

- Returns room for an event of `bytes` bytes at the end of the node's queued libp2p events, its size written; or 0.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x12; rax, rcx, rdx, r8; a0, t0 to t3.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `bytes`.

## Function `lantern_node_out_consume`

Remove the prefix of outgoing events taken by libp2p.

### Signature

```
lantern_node_out_consume(list, amount) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | pointer to the `p2p_out` ByteList |
| `amount` | input | pointer to a little-endian u64 event count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep both buffers valid, separate, synchronized and 8-byte aligned. The amount is readable.
  The queue header and occupied payload are readable and writable. Both ranges must fit in
  the address space. Keep writable bytes separate from code and the return address.
- The payload consists of complete events. Each event starts at an aligned address
  and includes at least its eight-byte length word. Event lengths are public.
- The addresses, payload length and requested count are public. `lantern_node_step` passes the
  address of the count on its stack.

### Function does

- Read the inclusive little-endian length word of each event up to the requested
  count or the end of the queue, whichever comes first. A request larger than the
  event count empties the queue.
- Store the remaining byte count at offset 16. Move the retained suffix to offset 24
  in increasing address order, preserving the original suffix even when the ranges overlap.
  The first 16 bytes of the header and all bytes beyond the new logical end stay unchanged.

### Function never

- Calls another function or makes an OS call.
- Retains a pointer or writes outside the length word and retained payload.

### Effects

- No ownership transfer or external effects.

### Limits

- The instruction bound is `16 + 9*t + 6*r` for `r` retained bytes and `t` the number of events removed.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_out_consume`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `list`, `amount`. The status register is x0, rax or a0.
- Integer registers changed are x0, x2, x9 to x12 on ARM64, rax, rcx, rdx, rdi, r8 on x86-64 and a0, a2, t0 to t3 on RISC-V.

### Reference

- [`NodeOutConsume.spec`](../../lean/Reference/LanternReference/NodeOutConsume.lean) uses pinned
  [ETHLIB readBytes](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean)
  for the suffix and ETHLIB little-endian decoding for lengths. Lantern defines the queue layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_out_consume/Statement.lean),
  [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_out_consume/Statement.lean) and
  [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_out_consume/Statement.lean)
  cover status, return, memory, trace, stack, effects and termination. The loader supplies the
  linked instructions and ISA profile. The caller establishes the buffer invariants.
- [Linked checks](../../tests/runner/check_node_out_consume_linked.py) verify both calls and argument setups.
  [Vectors](../../tests/runner/node_out_consume.c) cover zero to 32 varying-size events, partial and complete drains and requests up to the maximum u64.

## Function `lantern_node_out_count`

Count the complete events in the original prefix of the outgoing libp2p queue.

### Signature

```
lantern_node_out_count(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first event, immediately after the queue header |
| `query` | input | pointer to a little-endian u64 byte length for the prefix |
| `out` | output | pointer to a little-endian u64 count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep the table and query readable and the output writable throughout the call.
  Supply the exact byte length before the new events were appended.
  Synchronize access and separate the output from code and the return address.
  The layout and event lengths are public.

### Function does

- Follow the inclusive byte size at the start of each event and write the number of events
  ending at the supplied boundary. Write zero for an empty prefix.
- `lantern_node_step` uses the count to distinguish queued events from the P2P events supplied by the caller.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The prefix must consist of complete events. Each event
  begins at an aligned address and takes at least eight bytes including its size word.
  All ranges must fit in the address space and the output must be disjoint from both inputs.
- The instruction bound for a prefix of `n` bytes is `8*n + 8` on ARM64 and `7*n + 7` on x86-64 and RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_out_count`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeOutCount.spec`](../../lean/Reference/LanternReference/NodeOutCount.lean) finds the first event boundary equal to the supplied byte length using sizes decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_out_count/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_out_count/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_out_count/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public table layout and event lengths. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_out_count_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_out_count.c) exercise prefixes of zero to 32 events with constant and varying byte sizes.

## Function `lantern_node_out_handle`

Queues a libp2p event of a handle.

### Signature

```
lantern_node_out_handle(kind, handle)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: DISCONNECT, STREAM_CLOSE or STREAM_RESET |
| `handle` | input | u64 in a register |

### Function does

- Queues the event of `kind` with the handle.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_out_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `handle`.

## Function `lantern_node_p2p_append`

Appends the inner libp2p events of a validated node event sequence to a queue.

### Signature

```
lantern_node_p2p_append(events, lengths, queue) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | input | complete node event sequence |
| `lengths` | input | two consecutive u64 words giving the outer byte extent and the sum of inner P2P event lengths |
| `queue` | state | libp2p event queue with a 24-byte header |

### Returns

- `LANTERN_OK` when all selected events fit, including an empty selection.
- `LANTERN_BUFFER_TOO_SMALL` when free space is less than the second length. All bytes remain unchanged.

### Caller must

- Establish both extents from the validated records. The outer records partition exactly the first length. Each has an inclusive length of at least 16 and a kind at offset 8. For kind 8 the inner record starts at offset 16, begins with its own inclusive length of at least 16 and fits inside the outer record. Both lengths are multiples of eight. Sum only the inner lengths of kind 8 records.
- Establish the queue allocation independently. Its first word gives the total capacity including the header. Its word at offset 16 gives the occupied payload bytes, a multiple of eight at most the capacity minus 24. The header must fit.
- Supply eight-byte-aligned addressable arguments and exclusive access to the queue, disjoint from both inputs. Keep inputs stable and all buffers alive until return.

### Function does

- Checks free space before writing. Copies each selected inner record, including its length word, in input order immediately after the occupied payload. Skips outer headers, outer padding and all other kinds.
- Publishes the used byte count at offset 16 after all copies. Preserves every byte outside that word and the appended suffix.

### Function never

- Retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- With `b` outer bytes, at most `16 + 24*b` instructions on each ISA.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_p2p_append`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `events`, `lengths`, `queue`.

## Function `lantern_node_p2p_left`

Finds the P2P events that libp2p did not take.

### Signature

```
lantern_node_p2p_left(first, bytes, taken, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `first` | input | complete node event sequence |
| `bytes` | input | u64 extent of that sequence |
| `taken` | input | u64 number of P2P events accepted |
| `out` | output | two consecutive u64 words |

### Returns

- `LANTERN_OK` for every complete sequence, including the empty sequence.

### Caller must

- Establish the readable extent independently. The outer events partition exactly `bytes` bytes. Each has an inclusive length of at least 16 and a kind at offset 8.
- For kind 8, the inner event starts at offset 16 and begins with its own inclusive length of at least 16. It must fit inside the outer event. Both lengths are multiples of eight.
- Supply eight-byte-aligned, addressable storage for all arguments and exclusive write access to the 16-byte output, disjoint from the inputs. Keep the inputs stable and all buffers alive until return.

### Function does

- Skips up to `taken` P2P events in order. Other event kinds do not consume that count.
- Writes the offset from `first` of the first remaining P2P event, or `bytes` if none remains. Writes the sum of remaining inner event lengths in the second word.

### Function never

- Writes outside `out`, retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- With `b` input bytes, at most `17*b + 12` instructions on ARM64, `16*b + 12` on x86-64 and `15*b + 12` on RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_p2p_left`, local to its object.
- Pass pointers in signature order using the core ABI in ARCHITECTURE.md section 6.
- ARM64 changes x0, x9 to x15 and flags. x86-64 changes rax, rsi, rdx, r8 to r10 and flags. RISC-V changes a0 and t0 to t6. Status returns in x0, rax or a0 respectively.

### Reference

- [`NodeP2pLeft.spec`](../../lean/Reference/LanternReference/NodeP2pLeft.lean) decodes lengths, event kinds and the accepted count with the pinned [ETHLIB byte-order codec](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). Node event framing and acceptance are specific to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_p2p_left/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_p2p_left/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_p2p_left/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The isolated proof assumes the caller establishes the input conditions and the loader preserves the checked code and execution profile. The event framing, kinds and accepted count are public.
- [Linked checks](../../tests/runner/check_node_p2p_left_linked.py) cover the sole call from `lantern_node_step`, its argument setup, result reload, pointer reconstruction and RISC-V relocations. [Vectors](../../tests/runner/node_p2p_left.c) exercise mixed events, empty sequences, oversized accepted counts and varied inner lengths.

## Function `lantern_node_p2p_notices`

Selects application notices and updates the libp2p wakeup time for one action.

### Signature

```
lantern_node_p2p_notices(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Three little-endian u64 words containing the action kind, first payload word and previous wakeup time |
| `out` | output | Two little-endian u64 words containing the dispatch bit and next wakeup time |

### Returns

- Returns `OK` (0).

### Caller must

- Lend a readable public 24-byte view and a disjoint, exclusively writable 16-byte output, both aligned to 8 bytes. Hold both regions for the duration of the call.
- Start each list with wakeup 2^64 − 1. For each subsequent call pass the preceding result. Supply the action time as the payload word for a WAKEUP.

### Function does

- Select an application notice exactly for action kinds 7 through 22 in the pinned libp2p interface. Write one for those kinds and zero for all others.
- Replace the wakeup with the supplied time for WAKEUP (6). Preserve the previous wakeup for every other kind.

### Function never

- Reads old output, modifies the input, retains a pointer, calls a function or delivers a notice.

### Effects

- Writes both output words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeP2pNotices.ref` uses ETHLIB little-endian words and the action numbers from the pinned libp2p interface. The theorem `lastWake` identifies the last WAKEUP in a list or the initial value if there was none.

### Proofs

- `Lantern.<ISA>.lantern_node_p2p_notices.equal` covers a single fold step. The linked checks bind both list walks in the step function and their conditional calls to [lantern_node_notice](#function-lantern_node_notice).

## Function `lantern_node_p2p_round`

One libp2p_step whose actions go in a P2P_LIST action.

### Signature

```
lantern_node_p2p_round(state, tick, events, scratch, keep, result) -> (status, list)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | the libp2p state |
| `tick` | input | asm-libp2p `Tick` |
| `events` | input | the event list |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `keep` | input | u64 in a register: bytes of action room to leave |
| `result` | output | the libp2p `StepResult` |

### Returns

- 0: the second value is the actions' ByteList.
- 1: the action room is short.
- Else libp2p's status, with no action added.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Calls libp2p_step; its actions go in a P2P_LIST action that takes the action room left less `keep` bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_p2p_round`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `state`, `tick`, `events`, `scratch`, `keep`, `result`.

## Function `lantern_node_justified`

Selects the justified checkpoint work and computes the pending flag for its submission.

### Signature

```
lantern_node_justified(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Two little-endian u64 words holding the node flags and checkpoint state ID |
| `out` | output | Two little-endian u64 words for the new flags and selected state ID |

### Returns

- Returns `OK` (0) for every input.

### Caller must

- Lend disjoint 16-byte ranges aligned to 8 bytes for the call. Make `view` readable and `out` writable. Both words are public.
- Use zero for an unavailable state. Keep the node exclusive through submission and reserve room for the action before publishing the new flags.

### Function does

- With `NODE_FLAG_JUSTIFIED_PENDING` (bit 1) clear and a nonzero state ID, set bit 1 and select that ID.
- Otherwise preserve all flags and select zero.

### Function never

- Reads the old output, changes the input, calls another function or retains either pointer.

### Effects

- Writes both output words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeJustified.ref` uses ETHLIB's little-endian byte conversion for the node flags and checkpoint state ID.

### Proofs

- `Lantern.<ISA>.lantern_node_justified.equal` covers the pending flag and work selection. The linked checks bind both callers to checkpoint resolution, work selection and work submission. The checkpoint lookup and queue implementation have separate contracts.

## Function does

- Queues a JUSTIFIED_STATE work for `store.justified_checkpoint`, unless one is queued.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_justified`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_payload_retry`

Sends a block whose payload call failed back to wait.

### Signature

```
lantern_node_payload_retry(slot, block) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 current store slot |
| `block` | state | One 248-byte `NodeBlock` |

### Returns

- `LANTERN_OK` on completion, including when neither status needs a retry.

### Caller must

- Supply disjoint, 8-byte aligned, nonwrapping buffers. Both are public.
- `lantern_node_engine_failed` and `lantern_node_engine_read` check the target index against the block count before selecting an entry. They pass the current slot already obtained from `lantern_node_store_slot`.

### Function does

- When `status` is `NODE_BLOCK_EXECUTING`, set it to `NODE_BLOCK_PAYLOAD`. Otherwise, when `envelope_status` is `NODE_ENVELOPE_EXECUTING`, set that field to `NODE_ENVELOPE_PAYLOAD`.
- On either transition, set `retry` to `slot + 1` in u64 arithmetic. Preserve all remaining bytes and leave the entire entry unchanged when neither transition applies.

### Function never

- Changes the input slot, schedules both transitions, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_payload_retry`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `slot`, `block`.

### Reference

- [Lantern retry state and ETHLIB slots](../../lean/Reference/LanternReference/NodePayloadRetry.lean)

### Proofs

- `equal` covers all slot and status words. Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_payload_retry/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_payload_retry/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_payload_retry/Statement.lean).

## Function `lantern_node_peer_custody`

Sets the custody columns of a peer from its MetaData.

### Signature

```
lantern_node_peer_custody(peer, groups)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | state | the `NodePeer` entry |
| `groups` | input | u64 in a register: its custody group count |

### Function does

- The peer takes `NODE_PEER_METADATA`.
- Its custody: the columns of the groups of get_custody_groups(its node ID, `groups`) when its peer ID holds a secp256k1 key that decompresses; else no custody.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 320 bytes on x86-64 (return address included), 320 bytes on ARM64, 320 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_peer_custody`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `peer`, `groups`.

## Function `lantern_node_peer_room`

Compute the peer capacity, open room and usage for a dial, lookup or connection.

### Signature

```
lantern_node_peer_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Pointer to the first 440 bytes of the node header |
| `out` | output | Pointer to three little-endian u64 words for capacity, open room and usage |

### Returns

- `LANTERN_OK` (0).

### Caller must

- Supply independently accessible, eight-byte aligned regions of 440 readable and 24 writable bytes. Keep the output exclusive and disjoint from input, code, constants and callee stack. Use public header data, timing and results.
- Supply little-endian u64 fields. The stream offset at 136 must be at least the peer offset at 120. The peer count at 128 plus the dial count at 432 must fit in a u64. No field grants permission to access further memory.

### Function does

- Divide the distance from peers to streams by the 240-byte peer stride, rounding down to capacity. Write capacity at 0 and capacity less one eighth rounded down at 8.
- Write the peer count plus the dial count at 16, including when that sum reaches or exceeds capacity.

### Function never

- Follows either offset, reads the previous output, writes outside the three words, retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most 18 instructions on x86-64, 15 on ARM64 and 15 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_peer_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0 and x2 to x5, on x86-64 rax, rcx, rdx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `view`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/NodePeerRoom.lean) uses ETHLIB little-endian decoding and the peer room rule in this section. The [vectors](../../tests/generator/node_peer_room.py) cover rounding, partial rows, high offsets and usage up to the u64 limit. [Lean](../../tests/runner/lean/NodePeerRoomVectors.lean) checks both presets. The [runner](../../tests/runner/node_peer_room.c) guards the input and output and checks preserved registers.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_peer_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_peer_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_peer_room/Statement.lean) cover the decoded results, framed stores, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_node_peer_room_linked.py) checks the header pointer, output slot, call destination and all three reloads. Callers establish the header invariants.

## Function `lantern_node_peer_serves`

Determine whether a peer can serve a requested slot.

### Signature

```
lantern_node_peer_serves(peer, slot, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | pointer to a 240-byte `NodePeer` entry |
| `slot` | input | pointer to one little-endian u64 |
| `out` | output | pointer to one little-endian u64 |

### Returns

- Always returns `LANTERN_OK` (0).

### Caller must

- Provide a readable peer entry and slot word, and eight writable output bytes
  disjoint from both inputs. All three spans are eight-byte aligned and fit in
  the address space. Keep both inputs stable and the output exclusive until
  return. Keep the output separate from this function's code and stack.

### Function does

- Writes 1 to `out` when the peer has `NODE_PEER_STATUS` and the requested slot
  lies between `earliest_slot` and `head_slot + SLOTS_PER_EPOCH`, inclusive.
  The upper limit uses mathematical addition even at the maximum slot.
  Otherwise writes 0.

### Function never

- Changes the input, calls another function or makes an OS call.

### Effects

- Retains no pointers and transfers no ownership.

### Limits

- Reads at most three public peer fields and one slot word.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_peer_serves`, local to the common object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0, x1 and x2 on ARM64, and a0, a1 and a2 on RISC-V.
- Changes rax, rcx and rsi on x86-64, x0, x1, x9 and x11 on ARM64, and a0, a1 and t0 to t2 on RISC-V.

### Reference

- [`NodePeerServes.spec`](../../lean/Reference/LanternReference/NodePeerServes.lean)
  uses ETHLIB slots and [preset constants](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Preset.lean).
  The proof relates the carry test to the inclusive upper limit for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_peer_serves/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_peer_serves/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_peer_serves/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The control trace depends on the public peer fields and slot. The caller establishes the
  memory and lifetime requirements. The loader preserves the linked code and ISA profile.
- The [linked checks](../../tests/runner/check_node_peer_serves_linked.py) cover
  all three callers and their argument setup. The [vectors](../../tests/runner/node_peer_serves.c)
  exercise status bits, inclusive endpoints and the carry boundary for both presets.

## Function `lantern_node_peer_status`

Keeps the Status of a peer and applies the Status rules.

### Signature

```
lantern_node_peer_status(handle, bytes, length)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `handle` | input | u64 in a register: the peer's libp2p handle |
| `bytes` | input | the Status's SSZ bytes |
| `length` | input | u64 in a register: 84, or 92 for v2 |

### Function does

- Keeps the Status in the peer's entry.
- Then the Status rules (phase0 p2p-interface.md): a fork_digest the node does not have, or a finalized checkpoint at or before the node's finalized epoch that is not of the node's chain, gives a DISCONNECT.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_peer_status`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `handle`, `bytes`, `length`.

## Function `lantern_node_pool_add`

Adds an operation to the node's pool.

### Signature

```
lantern_node_pool_add(topic, bytes, length, fork, slot, index, member, root) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | u64 in a register |
| `bytes` | input | the SSZ bytes |
| `length` | input | u64 in a register |
| `fork` | input | u64 in a register |
| `slot` | input | u64 in a register: a beacon_attestation's slot; a sync_committee, payload_attestation_message or execution_payload_bid's slot; a proposer_preferences' `proposal_slot` |
| `index` | input | u64 in a register: its committee index; a bid's value |
| `member` | input | u64 in a register: its member |
| `root` | input | Bytes32: a proposer_preferences' `dependent_root`; read for that topic only |

### Function does

- Returns 1 when the bytes join the pool, in its first free entry: a voluntary_exit, proposer_slashing, attester_slashing, bls_to_execution_change, beacon_attestation, sync_committee, payload_attestation_message, execution_payload_bid or proposer_preferences; else 0.
- An attestation, a sync committee message, a payload attestation message, a bid or preferences join only at an index below 3/4 of the pool's capacity.
- The entry's `root`: `root` for proposer_preferences, else zero.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_pool_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On x86-64 the slot, the committee index, the member and the address of `root` are four u64 at r8.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x14; rax, r9 to r11; a0, a7, t0 to t5.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `topic`, `bytes`, `length`, `fork`, `slot`, `index`, `member`, `root`.

## Function `lantern_node_pool_check_done`

Apply a POOL_CHECK completion to the selected pool entry.

### Signature

```
lantern_node_pool_check_done(event, rows, drop) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | pointer to an 80-byte NodeEvent with the completed work |
| `rows` | state | pointer to the selected NodePool entry's first 24 bytes |
| `drop` | output | pointer to a u64 removal flag |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Check the event target against the pool length before selecting the entry.
- Establish independent 80, 24 and 8 byte extents, aligned to 8 bytes and disjoint, with no address wrap. Keep the input stable and readable, the entry readable and exclusively owned, and its state word and the output writable. Keep writes separate from code and the return address. All fields are public.
- Check status before reading the flag and remove the selected entry if the flag is one.

### Function does

- Treat the completion as current only if the topic is nonzero, the state is `NODE_POOL_CHECKING` and the stored BufferId equals the work's data ID.
- Set a current entry to `NODE_POOL_KEPT` for a zero result. Set `drop` to one only for a current entry with a nonzero result. Otherwise write zero to `drop`.
- Write back the original state on rejection or a stale completion. Preserve all other entry bytes.

### Function never

- Dereferences the BufferId, retains a pointer, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 22 modeled instructions on x86-64, 20 on ARM64 and 20 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_pool_check_done`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`, `rows`, `drop`.

### Reference

- [ETHLIB decoding and pool completion decision](../../lean/Reference/LanternReference/NodePoolCheckDone.lean), [guarded vectors](../../tests/generator/node_pool_check_done.py) and [linked caller checks](../../tests/runner/check_node_pool_check_done_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_pool_check_done/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_pool_check_done/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_pool_check_done/Statement.lean).

## Function `lantern_node_pool_checks`

Checks the pool against a new head.

### Signature

```
lantern_node_pool_checks(state)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | u64 in a register: the head's post-state BufferId, or 0 |

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- For each expired entry, pass the scan index, pool count and rows to [lantern_node_pool_drop](#function-lantern_node_pool_drop). Check status before queuing BYTES_FREE with the returned ID.

- Drops each attestation of the pool whose slot's epoch + 1 is below the epoch of the store's slot, each sync committee message and payload attestation message whose slot + 1 is below that slot, and each bid and preferences whose slot is below it.
- Then each other entry in `NODE_POOL_KEPT` gets a POOL_CHECK work with `state` and takes `NODE_POOL_CHECKING`; with `state` 0, none. A payload attestation message, a bid or preferences get none.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_pool_checks`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `state`.

## Function `lantern_node_pool_drop`

Free a slot in the operation pool and trim empty slots from its end.

### Signature

```
lantern_node_pool_drop(index, count, rows, released) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | pointer to a u64 slot number |
| `count` | state | pointer to the pool part's u64 count |
| `rows` | state | pointer to the start of the NodePool part |
| `released` | output | pointer to a u64 data BufferId |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Borrow the count and rows from a well-formed Node. Establish the part extent independently, with room for all `n` current entries of 96 bytes each. Check the index is less than `n`. Each other argument occupies 8 bytes.
- Keep all four regions 8-byte aligned, disjoint and within address space. Keep the input stable and readable, the state readable and exclusively owned, and the count, selected topic and output writable. Keep writes separate from code and the return address. All fields are public.
- Check the status before passing the returned ID to the BYTES_FREE action path.

### Function does

- Set the selected slot's topic to zero and return its data ID in `released`.
- Scan the topics backwards after the change. Set the count to one past the last nonzero topic, or zero when none remain. Preserve every other byte in the part.

### Function never

- Moves a slot, reads past the original entry count, dereferences a BufferId, retains a pointer, invokes a callee or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- At most `10 + 8*n` modeled instructions on x86-64, `10 + 6*n` on ARM64 and `11 + 7*n` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_pool_drop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `index`, `count`, `rows`, `released`.

### Reference

- [ETHLIB decoding and pool suffix trimming](../../lean/Reference/LanternReference/NodePoolDrop.lean), [guarded vectors](../../tests/generator/node_pool_drop.py) and [linked caller checks](../../tests/runner/check_node_pool_drop_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_pool_drop/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_pool_drop/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_pool_drop/Statement.lean).

## Function `lantern_node_post_state`

The post-state of an imported block.

### Signature

```
lantern_node_post_state(root) -> id, entry
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `root` | input | Bytes32 |

### Function does

- Returns the `state_id` of the `NODE_BLOCK_IMPORTED` block of `root`, and its `NodeBlock` entry.
- A block with no post-state above F's slot: lantern_node_rebuild of it, and its id; at or below F's slot, 0.
- A root of no imported block: 0, and the entry 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_post_state`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `root`.

## Function `lantern_node_pow_block`

Find the first Bellatrix PowBlock with a given block hash.

### Signature

```
lantern_node_pow_block(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the PowBlock table |
| `query` | input | pointer to a 32-byte root followed by two little-endian u64 words (count and byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the root was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The roots and layout are public.

### Function does

- Compares the leading 32 bytes of each row in order and stops at the first match.
  The PowBlock callers use a 96-byte stride.
- Writes its zero-based index or 2^64 - 1 if no row matches, including an empty table.
- Returns OK. The caller computes the entry address only for a matching index.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 32 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_pow_block`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x12, on x86-64 rax, rdi, rcx and r8, and on RISC-V a0 and t0 to t3.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodePowBlock.spec`](../../lean/Reference/LanternReference/NodePowBlock.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/RootLookup.lean).
  The proof relates four word comparisons to equality on [ETHLIB roots](../../lean/Reference/LanternReference/ConsensusEquality.lean).
  The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_pow_block/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_pow_block/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_pow_block/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public root and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_root_lookup_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/root_lookup.c) exercise empty tables, missing and duplicate roots and differences at all 256 bit positions.

## Function `lantern_node_prepare`

Starts the payload preparation of the next slot when it is due.

### Signature

```
lantern_node_prepare(slot) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register: the store's slot |

### Function does

- When it is due (node.md, Payload preparation): a copy of the head's post-state at `slot` + 1, a PREPARE_PAYLOAD work of it with the next engine id, and the copy's STATE_FREE.
- Returns 1 when it went, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_prepare`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On ARM64 it takes the store's slot in x25.
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`.

## Function `lantern_node_prepare_go`

Starts the payload preparation of a slot on the head.

### Signature

```
lantern_node_prepare_go(slot, forced) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |
| `forced` | input | u64 in a register: 1 to force it |

### Function does

- A copy of the head's post-state at `slot`, a PREPARE_PAYLOAD work of it with the next engine id and `forced` as its target, and the copy's STATE_FREE; it is the engine call in flight (node.md, Payload preparation).
- The target adds 2 with an entry of eventstream of payload_attributes, and in gloas 4 when `head_status` is `PAYLOAD_STATUS_FULL`; then the work's data is the head's envelope.
- Forced, a proposer with no fee recipient gets one of zero bytes.
- Returns 1 when it went, 0 with no head post-state.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_prepare_go`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `slot`, `forced`.

## Function `lantern_node_produce_engine`

Starts the engine call of the first produceBlockV3 entry that waits.

### Signature

```
lantern_node_produce_engine() -> flag
```

### Function does

- With no engine call in flight, for the first produceBlockV3 entry in `NODE_PRODUCE_PAYLOAD` (node.md, Block production): a GET_PAYLOAD of payload_id when the payload of its slot on the head is `NODE_PAYLOAD_READY`; else a forced preparation of its slot, once.
- A produceBlockV4 entry takes the ready payload before its forced preparation only when `payload_full` is lantern_node_build_on_full of gloas, of the store's node of `head_root` with `head_status`, and its slot.
- A second preparation that ends with no payloadId fails the entry: 500.
- Returns 1 when a call went, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_produce_engine`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_produce_fail_at`

Determine whether a failed payload request still belongs to a live produceBlockV3 entry.

### Signature

```
lantern_node_produce_fail_at(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the 672-byte prefix of the selected `NodeApi` entry through `member` |
| `out` | output | pointer to the u64 HTTP failure code or zero |

### Returns

- `LANTERN_OK` on all inputs meeting the safety conditions.

### Caller must

- Check the target index against the current API entry count and select the entry at stride 720. Supply disjoint 8-byte aligned extents of 672 and 8 bytes with no address wrap. Keep the readable entry stable, own the writable output exclusively and keep writes separate from code and the return address.
- Check status before using the output. On success, pass a nonzero code and the selected entry to lantern_node_produce_fail.

### Function does

- Write 500 if the connection is nonzero, `op` is `API_OP_PRODUCE_BLOCK_V3` and `member` is `NODE_PRODUCE_PAYLOAD`. Otherwise write zero. The three decision words are public.

### Function never

- Reads the output, modifies the entry, retains a pointer, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 14 modeled instructions on x86-64, 13 on ARM64 and 16 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_produce_fail_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB decoding and failure decision](../../lean/Reference/LanternReference/NodeProduceFailAt.lean), [guarded vectors](../../tests/generator/node_produce_fail_at.py) and [linked caller checks](../../tests/runner/check_node_produce_fail_at_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_produce_fail_at/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_produce_fail_at/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_produce_fail_at/Statement.lean).

## Function `lantern_node_produce_payload`

Takes the engine_getPayload result of a produceBlockV3 entry.

### Signature

```
lantern_node_produce_payload(body, response)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `body` | input | ByteList in scratch: the response body |
| `response` | input | [`EngineResponse`](engine-api.md#type-engineresponse) |

### Function does

- For the produceBlockV3 entry at `engine_target` in `NODE_PRODUCE_PAYLOAD`: lantern_node_payload_result decodes the result into a BYTES_PUT action, whose id the entry keeps as `filter_index` before its fold.
- A result that does not decode: 500, and the action goes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_produce_payload`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `body`, `response`.

## Function `lantern_node_protocol`

The method and version of a protocol index.

### Signature

```
lantern_node_protocol(index, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | one little-endian u64 giving a zero-based protocol index |
| `out` | output | two little-endian u64 words giving method and version |

### Returns

- Status 0. A missing index yields method 0 and version 0.

### Caller must

- Supply an 8-byte readable index and a 16-byte writable output. Both buffers are 8-byte aligned, disjoint and fit in the address space.

### Function does

- Selects one of the 22 entries in the node protocol list, ordered first by numeric method and then by increasing version.
- Writes the selected pair, or two zero words when the index is at least 22.

### Function never

- Calls another function or makes an OS call.
- Changes the index or writes outside the output.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_protocol`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `index`, `out`.
- Registers it changes on ARM64, x86-64 and RISC-V respectively: x0, x10 to x15; rax, rcx, rdx, r8 to r10; a0, t1 to t6.

### Reference

- [NodeProtocol](../../lean/Reference/LanternReference/NodeProtocol.lean) uses ETHLIB protocol versions through Glamsterdam and the node's method numbers.

## Function `lantern_node_prune`

Prunes the node at a new finalized epoch.

### Signature

```
lantern_node_prune()
```

### Function does

- When freeing an envelope, pass its ID, status and length as a single descriptor to [lantern_node_free_envelope](#function-lantern_node_free_envelope). Check status before reading the released ID. Hand a nonzero ID directly to lantern_node_ids for BYTES_FREE.

- At a new finalized epoch of the store: lantern_store_prune.
- Then the node keeps the finalized block, the blocks of the store, and the bytes and sidecars of the finalized block's ancestors.
- Their states go, and so do the other branches, the invalid and waiting blocks at or below the finalized slot, and the checkpoints below the finalized epoch.
- Bytes a stream sends stay until a later prune.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_prune`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_ptc_event`

Selects work for a payload attestation and its block’s post-state.

### Signature

```
lantern_node_ptc_event(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Three little-endian u64 words holding the message byte count, state ID and block status |
| `out` | output | Two little-endian u64 words for the work kind and selected state ID |

### Returns

- Returns `OK` (0), including for messages that must be dropped.

### Caller must

- Lend a readable 24-byte view and a disjoint writable 16-byte output, both aligned to 8 bytes for the call. All values are public.
- Supply the post-state ID and status of the block named by the message root. A zero ID means no state is available.

### Function does

- Select `NODE_WORK_PTC_MESSAGE` (46) and the given state ID when the byte count matches the fixed SSZ size of `PayloadAttestationMessage` (146), the block is `NODE_BLOCK_IMPORTED` (3) and the state ID is nonzero.
- Otherwise write two zero words.

### Function never

- Reads the old output, accesses the wire bytes, changes the input, calls another function or retains pointers.

### Effects

- Writes exactly the two output words. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodePtcEvent.ref` uses ETHLIB’s little-endian conversion and derives the byte count from the SSZ descriptor of `EthLib.Consensus.PayloadAttestationMessage`.

### Proofs

- `Lantern.<ISA>.lantern_node_ptc_event.equal` covers work selection. The linked checks bind the event handler’s length guard, root lookup and queue calls. The lookup, message validation and queue implementation have separate contracts.

## Function `lantern_node_put`

Queues a BYTES_PUT of a ByteList under a new id.

### Signature

```
lantern_node_put(list) -> id
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | input | ByteList |

### Function does

- Returns the new id of the BYTES_PUT action.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `list`.

## Function `lantern_node_rebuild`

Rebuilds the post-state of an imported block.

### Signature

```
lantern_node_rebuild(entry) -> id
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | the `NodeBlock` entry, imported, above F's slot |

### Function does

- The path up to its nearest ancestor with a post-state, a copy of that post-state, then for each block of the path from the ancestor's child, in slot order: the copy across the fork boundaries to its slot and a REPLAY work (node.md).
- The block takes the copy as its post-state; returns its id, or 0.
- The path is a list at the end of the scratch, at most 8 bytes for each NodeBlock entry.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_rebuild`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_recon_count`

Count valid sidecars with a given block root.

### Signature

```
lantern_node_recon_count(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the NodeBlob table |
| `query` | input | pointer to a 32-byte block root followed by two little-endian u64 words (row count and byte stride) |
| `out` | output | pointer to a little-endian u64 count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep the table and query readable and the output writable throughout the call.
  Use the PartRef and byte stride from the same node as the table.
  Synchronize access and separate the output from code and the return address.
  The layout, roots and status words are public.

### Function does

- Reads the block root and status word at byte offset 56 of each row.
  Writes the number of rows whose root matches the query and whose status
  is `NODE_BLOB_VALID` (2). An empty table yields a count of zero.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Each pointer is 8-byte aligned. The table has count rows of the indicated
  stride, a multiple of eight and at least 64 bytes for a nonempty table.
  The ranges fit in the address space and the output overlaps neither input.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_recon_count`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x13, on x86-64 rax, rdi, rcx, r8 and r9, and on RISC-V a0 and t0 to t4.
- Argument order: `table`, `query`, `out`.

### Reference

- [`NodeReconCount.spec`](../../lean/Reference/LanternReference/NodeReconCount.lean) compares [ETHLIB roots](../../lean/Reference/LanternReference/ConsensusEquality.lean) and counts matches with a valid status decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_recon_count/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_recon_count/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_recon_count/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public table layout, roots and status words. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_recon_count_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_recon_count.c) exercise empty tables, every match count up to 16 rows, differences at all 256 root bits, invalid statuses and varying strides.

## Function `lantern_node_reconstruct_due`

Starts or goes on with the column reconstruction.

### Signature

```
lantern_node_reconstruct_due()
```

### Function does

- At the quiet point, with `recon_state` 0: the first root of `NODE_BLOB_VALID` column sidecars of a fulu slot, `NUMBER_OF_COLUMNS` / 2 or more and fewer than `NUMBER_OF_COLUMNS`, not `recon_failed`, a third of its slot past, gets the join of their bytes, the buffer of all sidecars, and the work (node.md, the reconstruction).
- With `recon_state` 2: a PUBLISH_SIDECAR of the next column the node lacks, or the end.
- An entry of the root of the last entry weighed is not weighed again.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_reconstruct_due`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_reorg_count`

Counts a reorg at a new head.

### Signature

```
lantern_node_reorg_count(old, ancestor, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `old` | input | Previous head root, 32 bytes |
| `ancestor` | input | Root reached at or below the previous head slot, 32 bytes |
| `count` | state | Little-endian u64 reorg counter |

### Returns

- Returns `OK` (0).

### Caller must

- Provide two readable roots and an exclusively held writable counter of 8 bytes disjoint from both. Lend all three at 8-byte alignment for the call. All bytes are public.
- Resolve the ancestor before the call. The head handler skips this call when the previous head, new head or a required parent is missing.

### Function does

- Compare all 32 bytes. Store the unchanged count for equal roots and the count plus one modulo 2^64 otherwise.

### Function never

- Modifies either root, traverses the block table, calls another function or retains pointers.

### Effects

- Writes exactly the counter. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `old`, `ancestor`, `count`.

### Reference

- `Lantern.Reference.NodeReorgCount.ref` compares ETHLIB roots. The theorem `ancestorAgreement` connects a successful ordered ancestor walk to ETHLIB’s `Store.getAncestor` under the store representation assumptions.

### Proofs

- `Lantern.<ISA>.lantern_node_reorg_count.equal` covers the root comparison and state update. The linked checks bind both lookups, the loop, the missing-block exits and the argument transfer in `lantern_node_head`. The machine proof of the counter starts after the walk.

## Function `lantern_node_request`

Answers the request of a stream.

### Signature

```
lantern_node_request(entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | the `NodeStream` |

### Function does

- When the request's bytes are all there: Status, Ping and MetaData get their answer, Goodbye a close, the served methods their serving; other methods get ResourceUnavailable (node.md).
- Builds the request-limit record in its existing stack workspace at each of the three block and two blob limit calls. It obtains the store slot and fork first, copies the stream stride and any needed blob limits, and reads the result from a separate word.
- At both envelope lookups, passes the database address and separate slot and result words in the existing stack workspace. Reads the record reference from the result word.
- Leaves the size of the scratch as it came.
- When serving blocks by root, read the store slot and select the corresponding fork. Obtain its [minimum block lookback](networking.md#function-lantern_compute_min_epochs_for_block_requests), using the maximum u64 value on overflow. Pass the slot and lookback to [lantern_node_serve_slot](#function-lantern_node_serve_slot). Use slot zero if the slot read or conversion fails.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 352 bytes on ARM64, 384 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_request`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_respond`

Writes a response of one chunk and ends the stream.

### Signature

```
lantern_node_respond(entry, result, payload, length)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the `NodeStream` |
| `result` | input | u64 in a register: the response code |
| `payload` | input | the payload's SSZ bytes |
| `length` | input | u64 in a register |

### Function does

- Queues a STREAM_WRITE of the chunk and a STREAM_CLOSE, or a STREAM_RESET when the node has no room.
- Then the stream entry goes.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_respond`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the scratch in x23, r14, s5.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`, `result`, `payload`, `length`.

## Function `lantern_node_response`

Reads the response bytes of a request stream of the node.

### Signature

```
lantern_node_response(entry) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | the `NodeStream` |

### Function does

- For a by-root envelope response, check the chunk size and message offset 100, then match the root at offset 116. Ignore unmatched roots. For a bid with commitments use [lantern_node_columns_held](#function-lantern_node_columns_held) to determine availability, otherwise supply one.
- Pass both statuses, the fork at the block slot and availability to [lantern_node_envelope_response](#function-lantern_node_envelope_response). Check for success and a nonzero admission status before retaining the bytes and recording their ID, count and join time. Reset the fetch timer, publish the returned pair and call [lantern_node_envelope_go](#function-lantern_node_envelope_go) with the saved block index only if available.

- Reads each complete chunk: a Status goes to the peer's entry; a block becomes a NodeBlock in `NODE_BLOCK_HASHING`, a BYTES_PUT of its bytes and a SYNC_BLOCK work of its root.
- A block of the sync's stream moves `sync_got` past its slot.
- The stream ends after a Status, after the last chunk and STREAM_EOF, after an error result, or on a bad chunk (with a STREAM_RESET); the end after STREAM_EOF with no bytes left makes `next` 2.
- Returns 1 when the bytes wait for room, else 0.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_response`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_node_reward_entry`

Find or initialize the reward entry of a validator.

### Signature

```
lantern_node_reward_entry(entries, query, balances, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entries` | state | Fixed array of `SYNC_COMMITTEE_SIZE + 2` triples of u64 (validator index, running balance in Gwei, member word) |
| `query` | input | Three u64 words (requested validator index, balance count, entry count) |
| `balances` | input | Borrowed balances part of the pre-state, one u64 Gwei per validator |
| `out` | output | Two u64 words (zero-based ordinal, resulting entry count) |

### Returns

- `LANTERN_OK` (0) on success.
- `LANTERN_INVALID_ENCODING` (56) if there is no matching entry and the requested index is outside the balances part.

### Caller must

- Establish the extent of the balances part independently and supply its actual count. The entry count is at most `SYNC_COMMITTEE_SIZE + 1` (the committee and proposer). The fixed array has one additional slot so even that prefix admits an append.
- Supply aligned accessible buffers with each writable buffer disjoint from every other buffer, stack and code. All words are public. Unused rows and output bytes may be arbitrary.

### Function does

- Select the first matching validator index in the counted prefix, preserving every row and the count.
- On a miss, check the index against the balance count. On success initialize just the next row with the index, pre-state balance and member word zero and increase the count by one.
- Publish the ordinal and count on success. Leave all buffers unchanged on failure.

### Function never

- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_reward_entry`, local to the object of Altair through Gloas.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `entries`, `query`, `balances`, `out`.

### Reference

- `Lantern.Reference.NodeRewardEntry` models Lantern's staging table using ETHLIB's preset, ValidatorIndex and Gwei.

## Function `lantern_node_room`

Whether the actions have room for some bytes.

### Signature

```
lantern_node_room(bytes) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | u64 in a register |

### Function does

- Returns 1 when the actions have room for `bytes` bytes and 4096 more, else 0.
- Returns 0 when the actions' bytes in use are more than their size.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x12; rax, rcx; a0, t0 to t3.
- Argument order: `bytes`.

## Function `lantern_node_run_archive`

The ARCHIVE_LOAD work of lantern_node_run.

### Signature

```
lantern_node_run_archive(state, full, record, scratch, node) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | output | `BeaconState` |
| `full` | input | the full record's bytes, or 0 |
| `record` | input | the record's bytes |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `node` | input | the node |

### Returns

- `LANTERN_VALID`: `state` holds the record's state.
- `LANTERN_INVALID_ENCODING`: the record does not decode.
- `LANTERN_BUFFER_TOO_SMALL`: nothing changed.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Does NODE_WORK_ARCHIVE_LOAD (node.md).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_run_archive`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `full`, `record`, `scratch`, `node`.

## Function `lantern_node_run_backfill`

The BACKFILL work of lantern_node_run.

### Signature

```
lantern_node_run_backfill(data, state, scratch, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | the block's bytes |
| `state` | state | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |
| `event` | output | `NodeEvent` |

### Returns

- As lantern_node_backfill, or as lantern_node_block_root.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Writes lantern_node_block_root of the fork of the block's slot at `root` of the event (node.md, BACKFILL).
- Then, for `LANTERN_VALID`, lantern_node_backfill of the fork of the state's slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_run_backfill`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `data`, `state`, `scratch`, `event`.

## Function `lantern_node_run_vote`

The BLOCK_ATTESTATION or BLOCK_SLASHING work of lantern_node_run.

### Signature

```
lantern_node_run_vote(work, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `work` | input | `NodeAction` of the work |
| `event` | output | `NodeEvent` |

### Returns

- As lantern_node_attestation or lantern_node_attester_slashing, or `LANTERN_INVALID_ENCODING` for an item that does not decode.

### Function does

- The item at index `arg` of the block's body, as a ByteList at the end of the scratch (node.md).
- Then lantern_node_attestation with is_from_block 1 of the fork of its slot, or lantern_node_attester_slashing of the fork of the store's slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_run_vote`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_run: the node in x19, rbx, s1; the store in x20, rbp, s2; `state_a` in x22, r13, s4; `data` in x23, r14, s5; the scratch in x24, r15, s6.
- On ARM64 and RISC-V the event is in x25 and s7, not an argument.
- Argument order: `work`, `event`.

## Function `lantern_node_sampled`

Whether the node samples a column.

### Signature

```
lantern_node_sampled(column) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `column` | input | u64 in a register |

### Function does

- Returns 1 when the node samples the column, else 0.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sampled`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9, x10; rax, rcx; a0, t0, t1.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `column`.

## Function `lantern_node_seg_end`

Looks up the end of a block segment.

### Signature

```
lantern_node_seg_end(query, current, backfill, end) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | pointer to an unsigned 64-bit segment number |
| `current` | input | pointer to the 16-byte pair `db_block_segment`, `db_block_end` |
| `backfill` | input | pointer to the 16-byte pair `backfill_segment`, `backfill_end` |
| `end` | output | pointer to an unsigned 64-bit byte offset |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide non-wrapping regions aligned to eight bytes. Keep the three inputs readable and the output writable and disjoint from all inputs, code, constants and the callee stack through return. Synchronize conflicting accesses.
- Use little-endian unsigned 64-bit words. Treat addresses and input words as public.

### Function does

- Write the current end when the query matches the current segment, even when it also matches the backfill segment. Otherwise write the backfill end on a backfill match or zero for a new segment.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_seg_end`, local to the common object.
- Convention: the core ABI for each ISA.
- The four pointers arrive in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rdi, r8 and r9 on x86-64, x0 and x9 through x12 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`NodeSegEnd.spec`](../../lean/Reference/LanternReference/NodeSegEnd.lean) uses the [journal lookup](../../lean/Reference/LanternReference/NodeSegmentEnd.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The local journal layout is the same for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_seg_end/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_seg_end/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_seg_end/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes both comparisons of the public segment numbers.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_segment_end_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_segment_end.c) tests both page edges and an interior offset with read-only input and guarded output.

## Function does

- Returns `db_block_end` for `db_block_segment`, else `backfill_end` for `backfill_segment`, else 0, a new segment.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_seg_end`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x10, x11; rax; a0, t1.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `segment`.

## Function `lantern_node_serve`

Find the first stream ready to serve whose next request ID fits in its row.

### Signature

```
lantern_node_serve(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first row's `state` |
| `query` | input | pointer to three u64 words for the inclusive cursor limit, count and byte stride |
| `out` | output | pointer to a u64 index relative to the suffix |

### Returns

- `LANTERN_OK` on every admitted call, including a search with no match.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep the 24-byte query and table readable and stable. Hold the 8-byte output exclusively, separate from both inputs, code and the return address. All data is public.
- Obtain the count and stride from the owner of the table before writing the query. For a nonempty table the stride is a multiple of eight of at least 16 bytes and the extent from the first state is at least `(count - 1) * stride + 16` bytes. For an empty table supply a zero extent and an aligned stride.
- For serving, use the stream owner's stride, at least 96 bytes. Supply the first state field and use `(stride - 96) / 8` rounded down as the limit. Check status before consuming the index.

### Function does

- Search in increasing index order. Select a stream if its state is `NODE_STREAM_SERVE` (3) and its `next` index at offset 8 is at most the limit. Write the first matching relative index, or 2^64 - 1 if none match.

### Function never

- Reads an empty table or prior output, retains pointers, queues work, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `13 * count + 7` instructions on x86-64, `17 * count + 8` on ARM64 and `13 * count + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_serve`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB byte decoding, stream search and cursor bound](../../lean/Reference/LanternReference/NodeServe.lean), [guarded vectors](../../tests/generator/node_serve.py) and [linked stream and enqueue loop](../../tests/runner/check_node_serve_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_serve/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_serve/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_serve/Statement.lean).

## Function `lantern_node_serve_slot`

Compute the first block slot a node must serve.

### Signature

```
lantern_node_serve_slot(slot, epochs, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | pointer to the u64 store slot |
| `epochs` | input | pointer to the u64 retention period in epochs |
| `out` | output | pointer to the first retained u64 slot |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Supply three 8-byte aligned, nonwrapping words. Keep the two public inputs stable and readable. Give the function exclusive access to the public output, separate from both inputs, code and return storage.
- Supply the lookback for the active fork and use the build preset of the store. Check status before reading the output.

### Function does

- Compute the current epoch with ETHLIB's `computeEpochAtSlot`. Subtract the lookback, clamping at zero, and write the result of `computeStartSlotAtEpoch`. The result cannot exceed the input slot.

### Function never

- Reads prior output, retains pointers, accesses a store or config, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Nine instructions on x86-64 and ARM64, eleven on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_serve_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `slot`, `epochs`, `out`.

### Reference

- [ETHLIB slot calculation and representability proof](../../lean/Reference/LanternReference/NodeServeSlot.lean), [boundary vectors](../../tests/generator/node_serve_slot.py) and [linked dispatch and callers](../../tests/runner/check_node_serve_slot_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_serve_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_serve_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_serve_slot/Statement.lean).

## Function `lantern_node_serving`

Checks whether a serving stream still has the requested buffer in its queue.

### Signature

```
lantern_node_serving(table, layout, key, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first of `n` consecutive stream records of stride `s` |
| `layout` | input | pointer to 32 bytes with the count at offset 0 and byte stride at offset 24 |
| `key` | input | pointer to a little-endian u64 BufferId |
| `out` | output | pointer to one little-endian u64 flag |

### Returns

- `LANTERN_OK` (0). The flag is 1 when the buffer is pending and 0 otherwise.

### Caller must

- Supply readable inputs and a writable output. Align pointers and stride to eight bytes. Supply non-wrapping extents. The layout words must match the table extent of `n*s` bytes. For a nonempty table the stride must be at least 88 bytes. For each serving stream the list byte count plus 88 must fit in the stride.
- Keep the output disjoint from all inputs, code and constants. Keep all arguments separate from the callee stack. Synchronize conflicting accesses and keep the inputs stable until return. All inputs and addresses are public.
- The callers `lantern_node_prune`, `lantern_node_db_sidecars` and `lantern_node_archive` resolve the table and supply a separate result word. `lantern_node_entry_serving` forwards the table, layout and output supplied by its caller.

### Function does

- Return flag 0 immediately for BufferId zero. Examine records whose state at offset 32 is SERVE (3) or SERVING (4).
- Start at the next index at offset 40. Read the byte count at offset 80 and divide by eight, rounding down, to obtain the exclusive upper bound. Scan complete little-endian u64 IDs beginning at offset 88. A cursor at or above the bound leaves no pending IDs.
- Stop on the first matching pending ID. Return flag 0 after exhausting the streams.

### Function never

- Reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- The step bounds are `(16+6*s)*n+10` on x86-64, `(20+7*s)*n+10` on ARM64 and `(16+7*s)*n+9` on RISC-V.
- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_serving`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointers arrive in the order shown in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rdi and r8 through r10 on x86-64, x0 and x9 through x14 on ARM64, and a0 and t0 through t4 on RISC-V. The first return register holds the status.

### Reference

- [NodeServing.spec](../../lean/Reference/LanternReference/NodeServing.lean) uses ETHLIB little-endian word decoding for Lantern's stream fields and BufferIds. The `ref_eq`, `more` and `innerMore` theorems relate the pending membership test to the two scans.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_serving/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_serving/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_serving/Statement.lean) cover status, output, frame, stack, return convention, accesses, effects and termination. Separate theorems establish non-vacuity and equality of traces for equal public inputs and placement.
- The loader must preserve checked code, mappings and ISA profile. [Linked-code checks](../../tests/runner/check_node_serving_linked.py) verify both presets, each available profile and all five call sites. The [vector runner](../../tests/runner/node_serving.c) checks 1,600 cases with protected inputs and guarded output, including consumed entries, inactive streams and nonzero cursors.

## Function `lantern_node_shed`

Frees the post-states the node can rebuild.

### Signature

```
lantern_node_shed()
```

### Function does

- Each imported block above F's slot with a post-state, other than the head and the justified root, whose slot is not the first of its epoch and is `NODE_STATE_KEEP_SLOTS` or more before the store's (with `NODE_FLAG_FEW_STATES`, any slot), with an imported child and every imported child of its epoch: a STATE_FREE, and state_id 0 (node.md).
- Then a head with no post-state above F's slot gets it again.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_shed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_short_columns`

Update one half of the short-column mask for one serving peer.

### Signature

```
lantern_node_short_columns(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Three little-endian u64 masks for columns seen at least once, this peer's custody and the currently short columns |
| `out` | output | Two little-endian u64 masks for the next seen and short sets |

### Returns

- Returns `LANTERN_OK` (0) on every call.

### Caller must

- Lend a public 24-byte readable view and a disjoint exclusively writable 16-byte result, both 8-byte aligned, for the duration of the call.
- Use one half consistently, starting with nothing seen and the node's sampled mask as short. Process each eligible peer once.

### Function does

- Add this peer's custody to the seen set. Remove from short every column held by this peer that was already seen. Write both masks even when nothing changes.

### Function never

- Reads prior output, modifies the view, retains pointers, calls another function or accesses the OS.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Executes 12 instructions on x86-64 and 11 on ARM64 and RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- [ETHLIB word decoding and mask recurrence](../../lean/Reference/LanternReference/NodeShortColumns.lean). The theorem `coverage` proves that after any list of eligible peers, a column is short exactly when sampled and covered by fewer than two peers.

### Proofs

- The `equal` statements cover the update on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_short_columns/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_short_columns/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_short_columns/Statement.lean). The [linked checks](../../tests/runner/check_node_short_columns_linked.py) cover both calls in each loop and their eligibility guards.

## Function `lantern_node_side_end`

Looks up the end of a sidecar segment.

### Signature

```
lantern_node_side_end(query, current, backfill, end) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | pointer to an unsigned 64-bit segment number |
| `current` | input | pointer to the 16-byte pair `db_sidecar_segment`, `db_sidecar_end` |
| `backfill` | input | pointer to the 16-byte pair `backfill_sidecar_segment`, `backfill_sidecar_end` |
| `end` | output | pointer to an unsigned 64-bit byte offset |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide non-wrapping regions aligned to eight bytes. Keep the three inputs readable and the output writable and disjoint from all inputs, code, constants and the callee stack through return. Synchronize conflicting accesses.
- Use little-endian unsigned 64-bit words. Treat addresses and input words as public.

### Function does

- Write the current end when the query matches the current segment, even when it also matches the backfill segment. Otherwise write the backfill end on a backfill match or zero for a new segment.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_side_end`, local to the common object.
- Convention: the core ABI for each ISA.
- The four pointers arrive in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rdi, r8 and r9 on x86-64, x0 and x9 through x12 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`NodeSideEnd.spec`](../../lean/Reference/LanternReference/NodeSideEnd.lean) uses the [journal lookup](../../lean/Reference/LanternReference/NodeSegmentEnd.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The local journal layout is the same for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_side_end/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_side_end/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_side_end/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes both comparisons of the public segment numbers.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_segment_end_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_segment_end.c) tests both page edges and an interior offset with read-only input and guarded output.

## Function does

- Returns `db_sidecar_end` for `db_sidecar_segment`, else `backfill_sidecar_end` for `backfill_sidecar_segment`, else 0, a new segment.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_side_end`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x10; rax; a0, t1.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `segment`.

## Function `lantern_node_sidecar_ask`

Sends the sidecar requests of a range.

### Signature

```
lantern_node_sidecar_ask(peer, first, count, fork, columns) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `peer` | input | the `NodePeer` entry |
| `first` | input | u64 in a register: the range's first slot |
| `count` | input | u64 in a register |
| `fork` | input | u64 in a register: the fork of the store's slot |
| `columns` | input | 16 bytes: the columns to ask, as bits |

### Function does

- A BlobSidecarsByRange v1 to `peer` of the range's slots in the blob window whose fork is deneb or electra (node.md).
- Then from fulu the DataColumnSidecarsByRange v1 of the slots in the column window to the peers with `NODE_PEER_METADATA` that serve its first slot, from `sidecar_peer` and around.
- Returns 1 when a request has no room or the node cannot open it, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sidecar_ask`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `peer`, `first`, `count`, `fork`, `columns`.

## Function `lantern_node_sidecar_retry`

Asks again for the sidecars blocks wait for.

### Signature

```
lantern_node_sidecar_retry()
```

### Function does

- With no BlobSidecarsByRange or DataColumnSidecarsByRange of the node open, no NodeBlob in `NODE_BLOB_VERIFYING`, a block below the store's slot in `NODE_BLOCK_BLOBS` or with its envelope in `NODE_ENVELOPE_BLOBS`, from `sidecar_ms` + `NODE_SIDECAR_RETRY_MS` on (node.md, the sidecar retry).
- Then the sidecar requests of the slots of those blocks from the lowest to the highest, at most `NODE_SYNC_BATCH`, the blob request to a peer from `sidecar_peer`.
- `sidecar_ms` takes `time_ms`, and `sidecar_peer` 1 more.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sidecar_retry`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_ssz_default`

Writes the SSZ default value of a type.

### Signature

```
lantern_node_ssz_default(descriptor, type, out) -> bytes
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `descriptor` | input | the asm-ssz `TypeDescriptor` |
| `type` | input | a type node of it |
| `out` | output | the bytes |

### Function does

- Writes zero bytes for a fixed size type, none for a list, the byte 1 for a bitlist, and for a variable container or vector its fixed part with the offsets, then each variable part.
- Returns the bytes written.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_ssz_default`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `descriptor`, `type`, `out`.

## Function `lantern_node_status_bytes`

Writes the node's Status.

### Signature

```
lantern_node_status_bytes(out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | 92 bytes: Status v2, whose first 84 are Status v1 |

### Function does

- Writes compute_fork_digest of the store's epoch, the store's finalized checkpoint (a zero root at `GENESIS_EPOCH`), head_root and its slot, and earliest_slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 224 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_status_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `out`.

## Function `lantern_node_status_refresh`

Select the first peer due for a Status refresh.

### Signature

```
lantern_node_status_refresh(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Pointer to the first peer's flags |
| `query` | input | Three little-endian u64 words containing the inclusive cutoff in milliseconds, peer count and byte stride |
| `out` | output | Little-endian u64 index or 2^64 - 1 |

### Returns

- Returns `LANTERN_OK` (0) on every admitted call, including a miss.

### Caller must

- Supply public, 8-byte aligned, nonwrapping buffers. Lend the table and 24-byte query for reading and the disjoint 8-byte output exclusively for writing.
- Obtain count and stride from the table owner. For a nonempty table lend at least `(count - 1) * stride + 224` bytes from the first flags word. Supply a multiple of eight for the stride, at least 224 for nonempty tables. For an empty table lend zero bytes.
- Use the 240-byte peer stride and subtract the refresh interval from the current time only if the interval has elapsed.

### Function does

- Scan in table order. Select the first peer with bit zero of its flags set and the u64 timestamp 216 bytes after its flags at or before the cutoff. Write its index or 2^64 - 1 if absent.

### Function never

- Reads an empty table or prior output, mutates peer state, retains pointers, invokes another function or performs I/O.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- At most `14 * count + 7` instructions on x86-64 and RISC-V and `17 * count + 8` on ARM64.

### ABI

- L0, local to the core object. The section 6 argument order is `table`, `query`, `out`.

### Reference

- [ETHLIB word decoding and first-match search](../../lean/Reference/LanternReference/NodeStatusRefresh.lean). The theorem `cutoff` relates the inclusive bound to the mathematical deadline.

### Proofs

- The `equal` statements cover selection on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_status_refresh/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_status_refresh/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_status_refresh/Statement.lean). The [linked checks](../../tests/runner/check_node_status_refresh_linked.py) bind the caller's cutoff, version selection, open and timestamp write.

## Function `lantern_node_store_find`

The store's node of a root.

### Signature

```
lantern_node_store_find(root) -> (index, entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `root` | input | Bytes32 |

### Function does

- Returns the index of the store's node whose root is `root`, or 2^64 - 1, and its entry.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_store_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2.
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x1, x9 to x15; rax, rdx, rcx, r11, xmm0 to xmm2; a0, a1, a6, a7, t0 to t2.
- Argument order: `root`.

## Function `lantern_node_store_slot`

Computes the current slot from a Store time view.

### Signature

```
lantern_node_store_slot(time_view, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `time_view` | input | [`StoreTimeView`](app.md#type-storetimeview) |
| `slot` | output | 8-byte `Slot` |

### Returns

- `LANTERN_OK` (unsigned 64-bit zero) on every admissible call.

### Caller must

- Provide a borrowed, readable, non-wrapping 416-byte view starting 8 bytes into a valid Store allocation, or an independent buffer in the same layout.
- Provide a writable, non-wrapping 8-byte output.
- Align both pointers to 8 bytes.
- Keep the output disjoint from the full input view, code, constants and the callee stack.
- Keep both buffers accessible through return and synchronize conflicting access.
- Treat addresses and the three clock words as public. Establish the same public policy for invocation and result handling.

### Function does

- Read unsigned little-endian time and genesis at offsets 0 and 8.
- When time is at or after genesis, read the unsigned little-endian duration at offset 408.
- Write the unsigned little-endian quotient of the elapsed time by the duration.
- Write slot zero before genesis or when duration is zero.

### Function never

- Reads the output's entry contents or the intervening view bytes.
- Changes the input or any other memory outside the output.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- The restoring division performs at most 64 rounds.
- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_store_slot`, local to the common object.
- Convention: the core ABI for each ISA.
- Argument order: `time_view`, `slot`.

### Reference

- [Pinned EthLib `Store.getCurrentSlot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Store.lean#L550) uses [checked slot arithmetic](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean#L56).
- [`NodeStoreSlot.spec`](../../lean/Reference/LanternReference/NodeStoreSlot.lean) uses the shared [time projection and error translation](../../lean/Reference/LanternReference/AppStoreSlot.lean). EthLib checks subtraction before division. Both reachable errors map to a successful zero slot.
- The [shared corpus generator](../../tests/generator/app_store_slot.py) derives expected slots and error priority from the pinned checked arithmetic, with both presets, every fork label, full-width cases, and different bytes outside the three input words.

### Proofs

- `equal` establishes the ABI result, memory frame, admissible accesses, termination, stack, effects, and modeled register preservation for the linked leaf. Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_store_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_store_slot/Statement.lean), and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_store_slot/Statement.lean).
- The public and control trace claims compare two actual executions with matching public clock words and placements.
- The x86-64 model omits x87 control and the ARM64 model omits FPCR. Native and matching-ISA mapped ABI tests exercise those registers. The Lean traces describe architectural operations.

## Function `lantern_node_stream_list`

Locate the byte list for a stream.

### Signature

```
lantern_node_stream_list(response, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `response` | input | pointer to the little-endian u64 response number |
| `query` | input | pointer to three little-endian u64 words (inline list offset, first response list offset, response stride) |
| `out` | output | pointer to a little-endian u64 byte offset from the start of the node |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Keep the response word and query readable and the output writable throughout the call.
  Synchronize access and separate the output from code and the return address.
- Supply public offsets relative to the same node and a stride in bytes.
  A nonzero response must identify a valid row in that node's response table.

### Function does

- Writes the inline list offset for response zero. For a nonzero response `n`,
  writes the first response list offset plus `(n - 1) * stride`.
  The caller adds the node base to the result.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- The three pointers are 8-byte aligned. Their 8, 24 and 8 byte ranges fit
  in the address space. The output overlaps neither input. The selected offset
  must fit in an unsigned 64-bit word.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_stream_list`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 and x10, on x86-64 rax and rcx, and on RISC-V a0 and t0 and t1.
- Argument order: `response`, `query`, `out`.

### Reference

- [`NodeStreamList.spec`](../../lean/Reference/LanternReference/NodeStreamList.lean) selects the offset using words decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_stream_list/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_stream_list/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_stream_list/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public response number and addresses. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_node_find_handle_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_stream_list.c) exercise both branches, boundary offsets and varying strides.

## Function `lantern_node_sub`

Queues a SUBSCRIBE or UNSUBSCRIBE of a gossip topic.

### Signature

```
lantern_node_sub(topic, subnet, digest, kind)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | u64 in a register: the topic |
| `subnet` | input | u64 in a register |
| `digest` | input | `ForkDigest` |
| `kind` | input | u64 in a register: SUBSCRIBE or UNSUBSCRIBE |

### Function does

- Queues a libp2p event of `kind` of the gossip topic with the subnet at the ForkDigest.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 272 bytes on ARM64, 272 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sub`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `topic`, `subnet`, `digest`, `kind`.

## Function `lantern_node_subnet_topics`

Selects changed subnets for the current and next fork digests.

### Signature

```
lantern_node_subnet_topics(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Inclusion mask, exclusion mask and next digest as three little-endian u64 words |
| `out` | output | Current and next digest masks as two little-endian u64 words |

### Returns

- Returns `OK` (0).

### Caller must

- Lend a readable public 24-byte view and a separate, exclusively writable 16-byte output for the call. Align both to 8 bytes.
- For unsubscriptions use the old set as inclusion and the desired set as exclusion. For subscriptions reverse those inputs. Use zero for an absent next digest.

### Function does

- Set each bit of the current mask exactly when inclusion contains that subnet and exclusion does not. For a nonzero next digest select the same subnets in the second mask. Otherwise write zero there.

### Function never

- Reads old output, changes the input, retains pointers, calls another function or publishes an event.

### Effects

- Writes the two masks. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeSubnetTopics.ref` uses ETHLIB little-endian words. The theorem `membership` states set membership for every output bit.

### Proofs

- `Lantern.<ISA>.lantern_node_subnet_topics.equal` covers both masks. Linked checks bind the four mask calls and their event loops in [lantern_node_subscribe](#function-lantern_node_subscribe).

## Function `lantern_node_subnets_want`

The beacon_attestation subnets the node keeps.

### Signature

```
lantern_node_subnets_want(expiries, slot, mask) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `expiries` | input | 64 u64 expiry values in subnet order |
| `slot` | input | u64 current slot |
| `mask` | state | u64 set of retained subnets |

### Returns

- `LANTERN_OK` on completion.

### Caller must

- Supply 8-byte aligned buffers with nonwrapping ranges. Keep the mask disjoint from both inputs.
- `lantern_node_subscribe` supplies the store’s current slot and initializes the mask to the node’s `attnets` word.

### Function does

- Set bit `i` for each subnet whose expiry exceeds the current slot. Leave all other bits unchanged.

### Function never

- Calls another function, changes either input or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_subnets_want`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `expiries`, `slot`, `mask`.

### Reference

- [ETHLIB subnet count, little-endian decoding and membership](../../lean/Reference/LanternReference/NodeSubscriptions.lean)

### Proofs

- `equal` covers every expiry, time and starting mask. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_subnets_want/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_subnets_want/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_subnets_want/Statement.lean).

## Function `lantern_node_subscribe`

Keeps the node's gossip topics in step with the forks.

### Signature

```
lantern_node_subscribe()
```

### Function does

- On a custody increase save the old columns before recomputing custody. With a nonzero subnet count, project both column sets by column index modulo that count and pass the masks to [lantern_node_column_raise_topics](#function-lantern_node_column_raise_topics). Check status and visit the selected subnets in increasing order. Queue each data column subscription at the current digest and again at the next digest if nonzero. With zero subnets skip the subscription loop. Update the metadata sequence and ENR entries after the loop.

- On a change of attestation or sync committee subnets, call [lantern_node_subnet_topics](#function-lantern_node_subnet_topics) for departures and then arrivals. Emit each set in ascending subnet order, current digest before next digest, using [lantern_node_sub](#function-lantern_node_sub).

- Compute the epoch mask with [lantern_node_attnets](#function-lantern_node_attnets). Pass that mask and the two metadata words to [lantern_node_attnets_set](#function-lantern_node_attnets_set). Exit on overflow before publishing the digest or the corresponding attestation subnet update.

- One change a step, when `p2p_out` has room (node.md; altair p2p-interface.md, Transitioning the gossip): the topics of the fork of the store's epoch at its ForkDigest, once for each digest, with the record entries.
- Else those of the epoch `NODE_SUBSCRIBE_AHEAD` later, when its digest differs.
- Else, from `NODE_SUBSCRIBE_AHEAD` epochs after the digest changed, the old digest's topics leave.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_subscribe`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_sync`

Reads the sync's responses and sends its next requests.

### Signature

```
lantern_node_sync() -> flag
```

### Function does

- Reads the bytes of each response.
- From fulu, each peer with a Status and no MetaData asked gets a GetMetaData v3.
- With no sync in flight, call [lantern_node_sync_gap](#function-lantern_node_sync_gap) on successive block suffixes, starting with the sync slot as the limit. Check status before reading the index. For a waiting block look up its parent and continue after the match. A missing parent sets a pending rewind and reduces the limit to zero. A hashing block cancels the rewind and ends the search.
- Look up the head once. Skip the range request if the head is absent or its slot has no u64 successor. For a pending rewind set the sync slot to that successor. Start at the greater of the sync slot and the successor.
- Then, with no BeaconBlocksByRange of the node open: one to a peer from `sync_peer` of the node's ForkDigest (from fulu, with its MetaData read) whose Status head_slot is at least the next slot, max(the head's slot + 1, `sync_slot`), of at most `NODE_SYNC_BATCH` slots (node.md).
- Before it, with room for two streams: a BlobSidecarsByRange of the range's slots in the blob window before fulu; from fulu, a DataColumnSidecarsByRange of the range's slots in the column window to each peer whose custody holds sampled columns no earlier peer was asked for, with room for those and the blocks' request.
- For a Status refresh check stream capacity and multiply `NODE_STATUS_REFRESH_SLOTS` by the slot duration in milliseconds. Skip on overflow or if the interval exceeds `time_ms`. Pass the remaining time as the cutoff to [lantern_node_status_refresh](#function-lantern_node_status_refresh). On success and a match, open a Status request for that peer, v2 from Fulu and v1 earlier. Set its `status_ms` to `time_ms` only after a successful open.
- Then the sidecar retry and the backfill's request.
- Returns 1 when a response waits for room, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sync`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.

## Function `lantern_node_sync_gap`

Find the first hashing veto or waiting block that needs a parent lookup in a suffix of the block table.

### Signature

```
lantern_node_sync_gap(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first row's `slot` |
| `query` | input | pointer to three u64 words for the exclusive sync slot limit, count and byte stride |
| `out` | output | pointer to a u64 index relative to the suffix |

### Returns

- `LANTERN_OK` on every admitted call, including a search with no match.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep the 24-byte query and table readable and stable. Hold the 8-byte output exclusively, separate from both inputs, code and the return address. All data is public.
- Obtain the count and stride from the owner of the table before writing the query. For a nonempty table the stride is a multiple of eight of at least 32 bytes and the extent from the first slot is at least `(count - 1) * stride + 32` bytes. For an empty table supply a zero extent and an aligned stride.
- For the gap rule use the `NodeBlock` stride of 248 bytes. Check status before consuming the index.

### Function does

- Search in increasing index order. Read each slot and the status 24 bytes after it. Select every `NODE_BLOCK_HASHING` (5) row and every `NODE_BLOCK_WAITING` (1) row strictly below the limit. A zero limit selects only hashing rows. Write the first matching relative index, or 2^64 - 1 if none match.

### Function never

- Reads an empty table or prior output, retains pointers, changes the cursor, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `14 * count + 7` instructions on x86-64, `17 * count + 8` on ARM64 and `14 * count + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sync_gap`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB slot and sync status search](../../lean/Reference/LanternReference/NodeSyncGap.lean), [guarded vectors](../../tests/generator/node_sync_gap.py) and [linked gap loop and cursor update](../../tests/runner/check_node_sync_gap_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_sync_gap/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_sync_gap/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_sync_gap/Statement.lean).

## Function `lantern_node_sync_values`

The rewards for one sync committee signature in process_sync_aggregate, from Altair through Gloas.

### Signature

```
lantern_node_sync_values(inputs, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `inputs` | input | Two u64 words holding total active balance and base reward per increment |
| `out` | output | Two u64 words holding participant and proposer rewards in Gwei |

### Returns

- `LANTERN_OK` (0).

### Caller must

- Provide disjoint, 8-byte aligned spans of 16 bytes each. The input must be readable and the output writable.
- Supply a total of at least 1,000,000,000 Gwei and a rate at most 2²¹. For a state query, take both from the same pre-state after the accessors succeed. The minimum total gives an integer square root of at least 31,622, so the rate fits this bound.

### Function does

- Multiply the rate by the total divided by 1,000,000,000, rounded down. The product is at most 18,446,744,073 × 2²¹, so weighting it by two fits a u64.
- Divide the product by 524,288 on mainnet or 8,192 on minimal, rounding down, and write the participant reward at byte 0. Divide this reward by seven, rounding down, and write the proposer reward at byte 8.

### Function never

- Writes outside `out`, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_sync_values`, local to each object from Altair through Gloas.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `inputs`, `out`.

### Reference

- `Lantern.Reference.NodeSyncValues.agrees` relates the successful accessor outputs to ETHLIB's `syncParticipantReward` and `syncProposerReward`. The helper accepts independent inputs over the full stated range.
- `tests/generator/node_sync_values.py` exercises both presets with derived rates and boundary pairs. The linked-code check covers both reward callers, including the accessor transfers, status branches and output loads.

## Function `lantern_node_syncnets_want`

The sync_committee subnets the node keeps.

### Signature

```
lantern_node_syncnets_want(expiries, epoch, mask) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `expiries` | input | 4 u64 expiry values in subnet order |
| `epoch` | input | u64 current epoch |
| `mask` | state | u64 set of retained subnets |

### Returns

- `LANTERN_OK` on completion.

### Caller must

- Supply 8-byte aligned buffers with nonwrapping ranges. Keep the mask disjoint from both inputs.
- `lantern_node_subscribe` supplies the store’s current epoch and initializes the mask to zero.

### Function does

- Set bit `i` for each subnet whose expiry exceeds the current epoch. Leave all other bits unchanged.

### Function never

- Calls another function, changes either input or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_syncnets_want`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `expiries`, `epoch`, `mask`.

### Reference

- [ETHLIB subnet count, little-endian decoding and membership](../../lean/Reference/LanternReference/NodeSubscriptions.lean)

### Proofs

- `equal` covers every expiry, time and starting mask. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_syncnets_want/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_syncnets_want/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_syncnets_want/Statement.lean).

## Function `lantern_node_topics`

Queues the gossip topics of a fork.

### Signature

```
lantern_node_topics(fork, digest, kind)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `fork` | input | u64 in a register |
| `digest` | input | `ForkDigest` |
| `kind` | input | u64 in a register: SUBSCRIBE or UNSUBSCRIBE |

### Function does

- Queues an event of `kind` for each gossip topic of the fork at the ForkDigest.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_topics`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `fork`, `digest`, `kind`.

## Function `lantern_node_try_import`

Starts the import of a block when its parent has a post-state.

### Signature

```
lantern_node_try_import(index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the block's index |

### Function does

- Calls lantern_node_import_now when the block's parent has a post-state.
- A block whose parent is invalid becomes invalid.
- With `NODE_FLAG_ENGINE` a block of bellatrix or later takes `NODE_BLOCK_PAYLOAD` instead, with `retry` its slot: its import waits for engine_newPayload, which waits for its slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_try_import`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the store in x20, rbp, s2; the scratch in x23, r14, s5; the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `index`.

## Function `lantern_node_type_of_kind`

Select the descriptor displacement for a NODE_JSON kind in a fork.

### Signature

```
lantern_node_type_of_kind(view, table, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | One little-endian u64 kind from 0 through 33 |
| `table` | input | 34 little-endian u64 backward displacements in NODE_JSON order |
| `out` | output | One little-endian u64 displacement |

### Returns

- Returns OK (0). The output is zero if the fork has no descriptor for the kind.

### Caller must

- Lend public, 8-byte aligned readable buffers of 8 and 272 bytes. Lend a separate exclusively writable 8-byte output. Check the kind is less than 34.
- For JSON operations use the matching fork's [kind directory](../../include/node_kind.inc). Each nonzero entry is the distance from the directory base back to the descriptor header identified in [node_json](#function-lantern_node_json). The directory contains no native pointers.

### Function does

- Write the selected entry. Selection is defined for arbitrary table words. For production tables the linked check verifies every displacement, descriptor name and fork restriction in both presets.

### Function never

- Reads the old output, modifies inputs, retains pointers or calls another function.

### Effects

- Writes only the result word.

### Limits

- Stack use including the return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- L0, local to the fork object. Pass pointers in the order `view`, `table`, `out` under the core ABI.

### Reference

- [NodeTypeOfKind.ref](../../lean/Reference/LanternReference/NodeTypeOfKind.lean) reads the indexed word using the ETHLIB byte-order adapter. The kind directory describes Lantern's local JSON layout.

### Proofs

- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_type_of_kind/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_type_of_kind/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_type_of_kind/Statement.lean).

## Function `lantern_node_validation`

Queues a VALIDATION of a gossip message.

### Signature

```
lantern_node_validation(handle, result)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `handle` | input | u64 in a register: the libp2p message handle |
| `result` | input | u64 in a register |

### Function does

- Queues a VALIDATION event of the message with the result.
- A handle with bit 63, of a local message: lantern_node_api_local of the handle and the result in place of the event (lantern_node_step, Local messages).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_validation`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `handle`, `result`.

## Function `lantern_node_vote_counts`

Record the vote counts of an imported block in its event.

### Signature

```
lantern_node_vote_counts(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the u64 list-reader results for attester slashings and attestations, in that order |
| `out` | state | pointer to 40 bytes of the event from `NodeEvent_root` through `NodeEvent_index` |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Supply disjoint, 8-byte aligned extents of 16 and 40 bytes without address wrap. Keep the input stable for reading. Hold the event view exclusively, with the words at offsets 0 and 32 writable and separate from code and the return address. All fields are public.
- Obtain the counts for field displacements 0 and 4 from [lantern_node_body_item](#function-lantern_node_body_item) with the item index set to the all-ones u64. Check or propagate status on return.

### Function does

- Map each all-ones result to zero and preserve every other count. Write the slashing count at `NodeEvent_root` and the attestation count at `NodeEvent_index`. Preserve every other byte, including the 24 bytes between the two words.

### Function never

- Reads the previous counts, parses a block, retains pointers, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 11 instructions on x86-64, 10 on ARM64, 12 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_vote_counts`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB decoding and count normalization](../../lean/Reference/LanternReference/NodeVoteCounts.lean), [guarded vectors](../../tests/generator/node_vote_counts.py) and [linked reader and caller checks](../../tests/runner/check_node_vote_counts_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_vote_counts/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_vote_counts/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_vote_counts/Statement.lean).

## Function `lantern_node_vote_due`

Find the first queued vote in a suffix of the message table whose slot has ended.

### Signature

```
lantern_node_vote_due(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first row's `state` |
| `query` | input | pointer to three u64 words for the last completed slot, count and byte stride |
| `out` | output | pointer to a u64 index relative to the suffix |

### Returns

- `LANTERN_OK` on every admitted call, including a search with no match.

### Caller must

- Supply 8-byte aligned, nonwrapping extents. Keep the 24-byte query and table readable and stable. Hold the 8-byte output exclusively, separate from both inputs, code and the return address. All data is public.
- Obtain the count and stride from the owner of the table before writing the query. For a nonempty table the stride is a multiple of eight of at least 16 bytes and the extent from the first state is at least `(count - 1) * stride + 16` bytes. For an empty table supply a zero extent and an aligned stride.
- For gossip scheduling use the `NodeMessage` stride of 96 bytes. Check status before consuming the index.

### Function does

- Search in increasing index order. Select a message if its state is `NODE_MESSAGE_VOTE` (6) and its slot at offset 8 is at or before the limit. Write the first matching relative index, or 2^64 - 1 if none match.

### Function never

- Reads an empty table or prior output, retains pointers, queues work, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- At most `13 * count + 7` instructions on x86-64, `17 * count + 8` on ARM64 and `13 * count + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_vote_due`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `query`, `out`.

### Reference

- [ETHLIB slot and queued vote search](../../lean/Reference/LanternReference/NodeVoteDue.lean), [guarded vectors](../../tests/generator/node_vote_due.py) and [linked vote and enqueue loop](../../tests/runner/check_node_vote_due_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_vote_due/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_vote_due/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_vote_due/Statement.lean).

## Function `lantern_node_votes`

Bounds the two vote work lists of an imported block.

### Signature

```
lantern_node_votes(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | The 40-byte event view beginning at `NodeEvent_root`. The first little-endian u64 counts attester slashings and the word at byte 32 counts attestations. |
| `out` | output | Two little-endian u64 counts in work order, attestations then slashings |

### Returns

- Returns `OK` (0).

### Caller must

- Lend a readable public input and a separate exclusively writable output of 16 bytes, each aligned to 8 bytes. Keep both valid for the call.
- Use the import result of [lantern_node_vote_counts](#function-lantern_node_vote_counts) for a block that completed import.

### Function does

- Take at most 128 attestations and at most two attester slashings, preserving smaller counts. This bounds the queue at `NODE_VOTES_MAX` across all supported forks.

### Function never

- Validates a block, reads old output, modifies its input, retains pointers, calls another function or queues work.

### Effects

- Writes both work counts. No OS effects.

### Limits

- Uses 8 stack bytes on x86-64 including the return address and none on ARM64 or RISC-V.

### ABI

- L0, local to the core object. The section 6 argument order is `view`, `out`.

### Reference

- `Lantern.Reference.NodeVotes.ref` uses ETHLIB list bounds. The theorem `budgets` checks the two presets and `totalBound` bounds the combined queue space.

### Proofs

- `Lantern.<ISA>.lantern_node_votes.equal` covers both counts. The linked checks bind the work loops and justified state lookup in the event handler.

## Function `lantern_node_window`

Computes the first epoch of a blob or data column sidecar window.

### Signature

```
lantern_node_window(slot, epochs, activation, first) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | pointer to the current store slot |
| `epochs` | input | pointer to the requested window length in epochs |
| `activation` | input | pointer to the fork activation epoch |
| `first` | output | pointer to the first epoch of the window |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide non-wrapping regions aligned to eight bytes. Keep the three inputs readable and the output writable and disjoint from all inputs, code, constants and the callee stack through return. Synchronize conflicting accesses.
- Use little-endian unsigned 64-bit words. Treat addresses and input words as public.

- The three node callers obtain the slot with [`lantern_node_store_slot`](#function-lantern_node_store_slot), using zero on failure. They supply the Deneb activation and blob window, or the Fulu activation and data column window. The function accepts every combination of the three unsigned words.

### Function does

- Convert the supplied slot to an epoch for the build preset. Subtract `epochs`, stopping at zero, then write the greater of this difference and `activation` to `first`.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_window`, local to the common object.
- Convention: the core ABI for each ISA.
- The four pointers arrive in rdi, rsi, rdx and rcx on x86-64, x0 through x3 on ARM64, and a0 through a3 on RISC-V.
- The leaf changes rax, rdx, r8 and r9 on x86-64, x0 and x9 through x11 on ARM64, and a0 and t0 through t3 on RISC-V.

### Reference

- [`NodeWindow.spec`](../../lean/Reference/LanternReference/NodeWindow.lean) applies pinned ETHLIB [`computeEpochAtSlot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean#L69) and [`saturatingSub`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L56) before applying the activation lower bound.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_node_window/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_node_window/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_node_window/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. On RISC-V this includes the branch on the public activation epoch. The caller keeps preparation, timing and disclosure of the public result independent of secrets.
- Callers establish the slot, configuration and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_node_window_linked.py) verify the call sites and leaf bytes in both applications and every corpus runner. The [vector runner](../../tests/runner/node_window.c) tests both page edges and an interior offset with read-only input and guarded output.
- The [generator](../../tests/generator/node_window.py) covers 3,136 input triples for each preset, including epoch boundaries, zero windows, ties, subtraction below zero and unsigned extremes.

## Function `lantern_node_work`

Queues a WORK action.

### Signature

```
lantern_node_work(kind, state_a, state_b, data, target, arg) -> action
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register |
| `state_a` | input | u64 in a register: a BufferId |
| `state_b` | input | u64 in a register: a BufferId |
| `data` | input | u64 in a register: a BufferId |
| `target` | input | u64 in a register |
| `arg` | input | u64 in a register |

### Function does

- Returns a WORK action with the fields, `state_c` 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 64 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_node_work`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the actions in x24, r15, s6.
- Registers it reads, on ARM64, x86-64, RISC-V: the node in x19, rbx, s1.
- Argument order: `kind`, `state_a`, `state_b`, `data`, `target`, `arg`.

## Function `lantern_produce_add_signature`

Adds a signature to an aggregate.

### Signature

```
lantern_produce_add_signature(aggregate, signature, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `aggregate` | state | BLSSignature |
| `signature` | input | BLSSignature |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`: `aggregate` holds the aggregate of the two.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` cannot hold the list of the two.
- A status of crypto_bls_aggregate.

### Function does

- Calls crypto_bls_aggregate of asm-crypto on a list of the two at the end of `scratch`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_add_signature`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `aggregate`, `signature`, `scratch`.

## Function `lantern_produce_att_bits`

Sum aggregation bit lengths for draft rows with the requested attestation data.

### Signature

```
lantern_produce_att_bits(table, query, size, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to 504-byte draft rows |
| `query` | input | pointer to 128 bytes of AttestationData |
| `size` | input | pointer to a little-endian u64 row count |
| `out` | output | pointer to a little-endian u64 bit count |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Supply a row count at most MAX_COMMITTEES_PER_SLOT times SLOTS_PER_EPOCH
  for this preset. Reserve 504 readable bytes per row. The little-endian
  length at offset 136 must be at most MAX_VALIDATORS_PER_COMMITTEE.
- Align each pointer to 8 bytes and provide nonwrapping ranges. Keep the
  inputs stable and the output exclusively writable and disjoint from the
  inputs, code and return address. The query may point into a row.
- Pass just the selected row before Electra and the whole draft from
  Electra onward. All inputs are public.

### Function does

- Compares the 128-byte AttestationData at the start of each row with
  the query, including the source and target checkpoints.
- Adds the bit length of each matching row. Writes zero for an empty
  table or when no rows match.

### Function never

- Calls another function or makes an OS call.
- Writes outside the output word or retains any pointer.

### Effects

- Transfers no ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_att_bits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x13 to x17 and flags.
- Argument order: `table`, `query`, `size`, `out`.

## Function `lantern_produce_attestations`

Writes the attestations of a produced block.

### Signature

```
lantern_produce_attestations(locals, position) -> (status, position)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `locals` | input | the locals of lantern_node_produce_block |
| `position` | input | u64 in a register: the write position in `out` |

### Returns

- 0: the second value is the write position after the list.
- 1: `out` or the scratch is short.
- A status of crypto_bls_aggregate.

### Function does

- Chooses the draft's aggregates by data.slot descending, then order, at most the fork's limit (node.md, lantern_node_produce_block).
- Before electra an Attestation of each; from electra one Attestation for each data of the aggregates of every committee (compute_on_chain_aggregate).
- Writes the list: offsets, then the attestations.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 160 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_attestations`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: the draft in x20, rbp, s2; the scratch in x22, r13, s4; `out` in x23, r14, s5.
- Argument order: `locals`, `position`.

## Function `lantern_produce_attester_slashings`

Writes the attester slashings of a produced block.

### Signature

```
lantern_produce_attester_slashings(position) -> (status, position)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `position` | input | u64 in a register: the write position in `out` |

### Returns

- 0: the second value is the write position after the list.
- 1: `out` is short.

### Function does

- Writes the draft's attester slashing records as an SSZ list: their offsets, then their bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_attester_slashings`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: the draft in x20, rbp, s2; `out` in x23, r14, s5.
- Argument order: `position`.

## Function `lantern_produce_bid_parts`

The parts of the winning bid.

### Signature

```
lantern_produce_bid_parts(query, parts) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `query` | input | Five little-endian u64 words |
| `parts` | output | Seven little-endian u64 words |

### Returns

- `LANTERN_OK` on all valid calls.

### Caller must

- Supply disjoint 8-byte aligned regions of 40 readable and 56 writable bytes, respectively. The offsets, lengths and status are public.
- Use the checked offsets of the winning signed bid. Supply the message offset in the bid, then the header, commitments and requests offsets within the message, then the signed bid length.
- From Bellatrix through Capella the commitments and requests start at the end of the message. In Deneb only the requests are absent. Set each absent field offset to the message length.
- The message starts within the bid. Within the message the header, commitments, requests and end offsets are nondecreasing.

### Function does

- Writes the message offset followed by three (offset, length) pairs for the header, commitments and requests. All output offsets count bytes from the start of the signed bid.
- Gives absent fields zero length. The caller adds its own byte base to each returned offset.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_bid_parts`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `query`, `parts`.

### Reference

- [ProduceBidParts](../../lean/Reference/LanternReference/ProduceBidParts.lean) uses ETHLIB SSZ `offsetSpans` for the signed bid and its message.

## Function `lantern_produce_blind`

Makes the produced block a BlindedBeaconBlock.

### Signature

```
lantern_produce_blind() -> status
```

### Returns

- `LANTERN_OK`: `out` holds the BlindedBeaconBlock.
- `LANTERN_BUFFER_TOO_SMALL`: the scratch is short.

### Function does

- Puts the header of the winning bid in the payload's place.
- Moves the tail after it through the end of the scratch.
- Grows the body's offsets after the payload's by the difference.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 48 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_blind`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: `out` in x23, r14, s5; the scratch in x22, r13, s4.
- On ARM64 and RISC-V it takes the block's bytes and its body in x25, x26 and s7, s8; on x86-64 at S7 and S8 of the locals at rdi.

## Function `lantern_produce_blind_root`

The state root of the produced blinded block.

### Signature

```
lantern_produce_blind_root() -> status
```

### Returns

- `LANTERN_OK`: the block's state_root is set.
- A status of lantern_state_root or of the decoding.

### Function does

- Writes the state root that process_block of the builder's full block gives.
- The state's latest_block_header.body_root becomes the hash_tree_root of the blinded body (the full body's), and its latest_execution_payload_header's transactions_root the bid's header's.
- Then lantern_state_root into the block's state_root.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_blind_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: the state in x19, rbx, s1; the scratch in x22, r13, s4; `out` in x23, r14, s5.
- On ARM64 and RISC-V it takes the block's bytes in x25 and s7; on x86-64 at S7 of the locals at rdi.

## Function `lantern_produce_choice`

Compare a builder bid with the local block value from Bellatrix through Fulu.

### Signature

```
lantern_produce_choice(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | 72 bytes containing the little-endian uint256 builder value at 0, the little-endian uint256 local value at 32 and the u64 boost percentage at 64 |
| `out` | output | One little-endian u64 choice flag |

### Returns

- Returns `OK` (0) on every input.

### Caller must

- Supply a readable view and an exclusive writable output, both public, 8-byte aligned, disjoint and valid until return.
- Use the signed bid message’s value in Wei. Use the engine block value in Wei, or zero at Bellatrix and when the engine result is absent. Take the boost from the same production request.

### Function does

- Divide the bid by 100, rounding down, then multiply by the boost and saturate at 2^256 − 1.
- Write 1 if the local value is strictly lower than this threshold. Write 0 otherwise, including ties.

### Function never

- Reads the old flag, changes the view, calls another function or makes an OS call.

### Effects

- Publishes only the flag on return. No state, actions, resources or external effects.

### Limits

- Reads nine u64 words and writes one. Stack use is 8 bytes on x86-64 including the return address, zero on ARM64 and RISC-V.

### ABI

- L0, local to the fork object. Section 6 pointers in order `view`, `out`. The caller unpacks potentially unaligned SSZ fields into its aligned frame.

### Reference

- `Lantern.Reference.ProduceChoice.ref` uses ETHLIB’s `BeaconApi.preferLocalV3`. Lantern’s saturated threshold also gives the local block a tie at the maximum uint256 when the mathematical product exceeds that maximum. The theorem `saturated` characterizes this boundary.

### Proofs

- The `equal` claims cover the comparison on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_choice/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_choice/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_choice/Statement.lean). The linked checks bind the five fork-specific input adapters and status guards.

## Function `lantern_produce_contents`

Makes the produced block a BlockContents.

### Signature

```
lantern_produce_contents(locals) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `locals` | input | the locals of lantern_node_produce_block |

### Function does

- `out` holds the block from offset 24; it becomes the BlockContents: the block moved 12 bytes on, the three offsets, the bundle's proofs and blobs.
- The bundle is at 40 of the locals, its bytes at 48.
- Returns 0, or 1 for a short `out`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_contents`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: `out` in x23, r14, s5.
- Argument order: `locals`.

## Function `lantern_produce_copy_bits`

Merge one draft aggregate into the aggregation bits of an attestation.

### Signature

```
lantern_produce_copy_bits(aggregate, bits, cursor) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `aggregate` | input | A 504-byte DraftAggregate |
| `bits` | state | Packed bits, low bit first |
| `cursor` | state | Pointer to a u64 bit index in `bits` |

### Returns

- `LANTERN_OK` after advancing the cursor by the aggregate length.

### Caller must

- Pass aligned, nonwrapping, pairwise disjoint ranges. Each pointer has 8-byte alignment. Keep the aggregate stable and both state buffers exclusively writable, apart from code and stack.
- Supply a length at offset 136 of at most MAX_VALIDATORS_PER_COMMITTEE. The packed source begins at offset 152. Reserve at least ceil((cursor + length) / 8) bytes in `bits`.
- The caller rounds the bitlist address down to an 8-byte boundary and includes the skipped bytes in the cursor. Bound cursor plus length by 56 plus MAX_COMMITTEES_PER_SLOT times MAX_VALIDATORS_PER_COMMITTEE. All inputs are public.

### Function does

- OR each source bit into its position starting at the given bit index. Preserve every bit outside that interval, including padding and any preceding bytes. An empty aggregate leaves both values unchanged.

### Function never

- Calls another function, makes an OS call or retains a pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_copy_bits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `aggregate`, `bits`, `cursor`.

### Reference

- [ETHLIB SSZ bit unpacking](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Ssz/Codec/Deserialize.lean#L58) and the [draft layout and merge rule](../../lean/Reference/LanternReference/ProduceCopyBits.lean).

### Proofs

- The [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_copy_bits/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_copy_bits/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_copy_bits/Statement.lean) statements cover the status, cursor, packed bytes, memory frame, access permissions, ABI, termination and traces.
- [Linked checks](../../tests/runner/check_produce_copy_bits_linked.py) cover all fork copies and the call from `lantern_produce_attestations`. The [vectors](../../tests/generator/produce_copy_bits.py) exercise partial bytes, overlapping set bits and cursor boundaries.

## Function `lantern_produce_differ`

Compare two roots or two execution addresses in the builder bid checks.

### Signature

```
lantern_produce_differ(left, right, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `left` | input | pointer to a 32-byte comparison key |
| `right` | input | pointer to a 32-byte comparison key |
| `out` | output | pointer to a little-endian u64 flag |

### Returns

- Returns `LANTERN_OK` (0) for both outcomes.

### Caller must

- Align each buffer to 8 bytes. Provide stable readable inputs and an
  exclusively writable output word disjoint from the inputs, code and
  return address. The inputs may overlap. All bytes are public.
- Use all 32 bytes of each root. For a fee recipient, copy its 20 bytes
  in order and append twelve zero bytes. Stage unaligned SSZ fields in
  aligned storage before calling.

### Function does

- Writes 0 when the keys are equal and 1 when they differ. The first
  unequal eight-byte word determines the result.

### Function never

- Calls another function or makes an OS call.
- Writes outside the output word or retains a pointer.

### Effects

- Transfers no ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_differ`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x9 to x11 and flags.
- Argument order: `left`, `right`, `out`.

## Function `lantern_produce_health`

Test builder health against the three fallback thresholds.

### Signature

```
lantern_produce_health(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Five little-endian u64 words in order, the state slot, latest header slot, current epoch, finalized epoch and number of skipped slots over the last epoch |
| `out` | output | One little-endian u64 flag |

### Returns

- Returns `OK` (0) for every view.

### Caller must

- Lend a readable 40-byte view and a disjoint exclusively writable 8-byte output. Both buffers are public, in bounds and 8-byte aligned for this call.
- For a chain decision, take all fields from one state. Use the current epoch at its slot and count skipped slots as defined in [lantern_node_produce_check](#function-lantern_node_produce_check).

### Function does

- Write 1 if at most three slots between header and state are skipped, at most three epochs have elapsed since finality, and at most eight slots in the last epoch are skipped. Otherwise write 0.
- Saturate negative differences to zero. Compare without wraparound over the full u64 range.

### Function never

- Reads old output, modifies the view, retains pointers, makes a call or commits external effects.

### Effects

- Writes only the flag. No OS or resource effects.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- Takes 20 instructions on x86-64, 19 on ARM64 and 19 on RISC-V.

### ABI

- L0, local to each fork object. The section 6 pointer order is `view`, `out`.

### Reference

- `Lantern.Reference.ProduceHealth.ref` uses ETHLIB little-endian words. The theorem `projected` relates a state snapshot to ETHLIB epoch arithmetic and historical roots for each preset.

### Proofs

- The `equal` statements cover all three thresholds on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_health/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_health/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_health/Statement.lean). Linked checks bind the producer’s historical scan and call for every fork and preset.

## Function `lantern_produce_in_slashing`

Whether an index is in both attestations of a drafted attester slashing.

### Signature

```
lantern_produce_in_slashing(index, record, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | pointer to a u64 validator index |
| `record` | input | pointer to the 16-byte draft header and its SSZ attester slashing |
| `out` | output | pointer to a u64 flag, disjoint from both inputs |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- All three pointers are 8-byte aligned. The public record carries the SSZ byte count at offset 8. With `i` and `j` indices, the two attestation offsets are 8 and `236 + 8*i`. Each index list starts at offset 228 within its attestation. The SSZ length is `464 + 8*(i+j)` and fits in 32 bits.

### Function does

- Writes 1 if both attestations include the index and 0 otherwise. The scan stops at the first match in each list and skips the second list if the first has no match.

### Function never

- Writes outside the output word or retains a pointer.
- Calls a function or the OS.

### Limits

- For `n = i+j`, the step bounds are `7*n+36` on x86-64, `8*n+38` on ARM64 and `10*n+36` on RISC-V.
- The stack uses 8 bytes on x86-64 for the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_in_slashing`, local to its object.
- The section 6 core ABI passes the three pointers in the order `index`, `record`, `out`.
- The status returns in rax, x0 or a0.

### Reference

- [ProduceInSlashing.spec](../../lean/Reference/LanternReference/ProduceInSlashing.lean) models both lists. Its `corresponds` theorem proves agreement with pinned ETHLIB `slashableIndices` for the decoded attesting indices.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_in_slashing/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_in_slashing/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_in_slashing/Statement.lean) cover the result, ABI, frame, accesses, stack, effects and termination. Each registration also checks both traces and non-vacuity.
- [Linked checks](../../tests/runner/check_produce_in_slashing_linked.py) bind the leaf and the call through `lantern_produce_slashed`. [Vectors](../../tests/runner/produce_in_slashing.c) exercise the linked code.

## Function `lantern_produce_records`

Writes the drafted records of a topic.

### Signature

```
lantern_produce_records(topic, position) -> (status, position)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `topic` | input | u64 in a register |
| `position` | input | u64 in a register: the write position in `out` |

### Returns

- 0: the second value is the write position after them.
- 1: `out` is short.

### Function does

- Writes the SSZ bytes of the draft's records of the topic in their order, back to back.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_records`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: the draft in x20, rbp, s2; `out` in x23, r14, s5.
- Argument order: `topic`, `position`.

## Function `lantern_produce_room`

Check that a write fits inside the output ByteList.

### Signature

```
lantern_produce_room(capacity, span) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `capacity` | input | pointer to the ByteList capacity word |
| `span` | input | pointer to the write offset and byte count, two little-endian u64 words |

### Returns

- Returns `LANTERN_OK` (0) if the requested end offset is at most the capacity.
- Returns `LANTERN_BUFFER_TOO_SMALL` (1) otherwise, including when the sum exceeds 64 bits.

### Caller must

- Supply the write position as a byte offset relative to the start of the
  ByteList, and the length in bytes. Keep the input words readable and stable
  throughout the call. Offsets, lengths and capacity are public.

### Function does

- Compares the mathematical sum of the offset and length with the unsigned
  capacity, including for an empty span and an exact fit.

### Function never

- Writes memory, calls another function or makes an OS call.

### Effects

- Retains no pointers. Both inputs are unchanged on either return.

### Limits

- Each pointer is 8-byte aligned. Both spans fit in the address space.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_room`, local to its fork object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Changes rax, rcx, rdi and rsi on x86-64, x0, x1, x16 and x17 on ARM64,
  and a0, a1, t5 and t6 on RISC-V.
- Argument order: `capacity`, `span`.

### Reference

- [`ProduceRoom.spec`](../../lean/Reference/LanternReference/ProduceRoom.lean)
  uses [ETHLIB checked addition](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean)
  after decoding the three words in little-endian order.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_room/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on public addresses, offset, length and capacity.
  The caller supplies stable readable memory. The loader preserves the code and ISA profile.
- [Linked checks](../../tests/runner/check_produce_room_linked.py) bind the
  argument setup and direct calls in all four producers across the forks.
  [Vectors](../../tests/runner/produce_room.c) cover zero lengths, exact fits,
  insufficient capacity and 64-bit overflow.

## Function `lantern_produce_same_data`

Whether two AttestationData values are equal.

### Signature

```
lantern_produce_same_data(a, b, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | pointer to 128 bytes of `AttestationData` |
| `b` | input | pointer to 128 bytes of `AttestationData` |
| `out` | output | pointer to an eight-byte equality flag |

### Returns

- Returns `LANTERN_OK` (0) on both equality and inequality.

### Caller must

- Provide eight-byte-aligned, non-wrapping spans of 128 readable bytes at each input and eight writable bytes at `out`. The two inputs may overlap. Keep the output separate from both inputs, the code and the return address.
- Keep all three spans live and synchronize access through return. All addresses and input bytes are public.

### Function does

- Compare consecutive little-endian words in order. Stop on the first difference or after all 16 words. Write a little-endian 64-bit 1 for equality or 0 for inequality.

### Function never

- Writes outside the output, calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is eight bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_same_data`, local to the fork object.
- Convention: the core ABI for each ISA.
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64 and a0 through a2 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0 and x9 through x11 on ARM64 and a0 and t0 through t2 on RISC-V.

### Reference

- [`ProduceSameData.spec`](../../lean/Reference/LanternReference/ProduceSameData.lean) compares two pinned ETHLIB [`AttestationData`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Containers/Misc.lean) values. [The shared proof](../../lean/Reference/LanternReference/ConsensusEquality.lean) relates roots and unsigned scalars to their little-endian memory representation.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_same_data/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_same_data/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_same_data/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The control trace depends on public input data. The caller establishes the memory, lifetime and synchronization requirements. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_consensus_equality_linked.py) bind both presets and all fork bodies, including each direct call, the output address and the flag reload. The [vectors](../../tests/runner/consensus_equality.c) cover equal copies, identical pointers and differences at every byte position.

## Function `lantern_produce_slashed`

Tests whether any previously drafted slashing covers a validator index.

### Signature

```
lantern_produce_slashed(index, records, length, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 validator index |
| `records` | input | sequence of draft records |
| `length` | input | u64 byte count of the records including padding |
| `out` | output | u64 flag |

### Returns

- Returns `LANTERN_OK`. The output is 1 if a matching record exists and 0 otherwise.

### Caller must

- Supply four 8-byte-aligned pointers with independently known readable input extents. The output word is writable and disjoint from the inputs. All data is public.
- The draft occupies fewer than 2³² bytes. Each record contains a u64 kind, a u64 payload length, the payload and enough padding to align the next record to 8 bytes.
- A proposer slashing has its proposer index at byte 8 of its payload. An attester slashing satisfies the [two-list framing requirements](#function-lantern_produce_in_slashing). Other payloads and padding are arbitrary.

### Function does

- Check the proposer index of each proposer slashing. For an attester slashing, call `lantern_produce_in_slashing` to test membership in both lists. Stop on the first match.

### Function never

- Changes input bytes, retains pointers or makes OS calls.

### Limits

- The function uses 96 bytes of stack on all three ISAs. The nested call increases the x86-64 peak to 104 bytes including both return addresses.

### ABI

- Role: L0.
- Symbol: `lantern_produce_slashed`, local to its object.
- The section 6 core ABI passes pointers to `index`, `records`, `length`, and `out` in that order. The integer return register holds the status.

### Reference

The [reference](../../lean/Reference/LanternReference/ProduceSlashed.lean) searches the draft. For a proposer slashing it compares the validator with the proposer of ETHLIB's first signed header. For an attester slashing it proves that membership in both lists agrees with ETHLIB's `slashableIndices`. The caller is responsible for record framing and slashing validity.

### Proofs

- The [record traversal proof](../../lean/Proofs/LanternProofs/ProduceSlashed.lean) establishes each field's extent and the entry conditions for [the nested membership check](#function-lantern_produce_in_slashing).
- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_slashed/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_slashed/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_slashed/Statement.lean) cover status, the flag, memory, ABI preservation, events and bounds. The proofs assume valid mappings and public inputs. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively. RISC-V uses scalar Sail RAM.
- The [linked checker](../../tests/runner/check_produce_slashed_linked.py) checks the call from the fold, the resolved nested call and both bodies. [Vectors](../../tests/runner/produce_slashed.c) run the linked pair with guarded inputs.

## Function `lantern_produce_standin`

Writes the stand-in payload of the winning bid.

### Signature

```
lantern_produce_standin(locals) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `locals` | state | the locals of lantern_node_produce_block |

### Returns

- `LANTERN_OK`: the stand-in's bytes and their count are at 24 of the locals.
- `LANTERN_BUFFER_TOO_SMALL`: the scratch is short.
- Another code of lantern_get_expected_withdrawals.

### Function does

- Writes the stand-in payload (node.md, lantern_node_produce_block, with a bid) at the end of the scratch below its expected withdrawals; the scratch size then drops below both.
- The stand-in: the header's fields, its extra_data, no transactions, from capella the expected withdrawals in SSZ.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_produce_standin`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the registers of lantern_node_produce_block: the state in x19, rbx, s1; the scratch in x22, r13, s4.
- Argument order: `locals`.

## Function `lantern_produce_takes_slashing`

Check whether the attester slashing names a validator in both attestations that no proposer slashing in the draft already covers.

### Signature

```
lantern_produce_takes_slashing(bytes, lengths, records, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | SSZ attester slashing bytes |
| `lengths` | input | Two u64 words giving the accessible lengths of the SSZ and draft bytes |
| `records` | input | The used prefix of the draft's operations area |
| `out` | output | One u64 flag |

### Returns

- Returns `LANTERN_OK` and writes the decision, including zero when the SSZ framing is invalid.

### Caller must

- Supply aligned, non-wrapping buffers. Both input byte lengths are established independently of their contents and fit in 32 bits. Keep the output disjoint from all inputs and the stack and code separate from the buffers.
- Provide a well-formed draft. Each record has a topic and a payload length in two u64 words, followed by that many bytes padded to an eight-byte boundary. A proposer slashing has its proposer index at payload offset 8.
- For the set-intersection interpretation, the attesting indices are sorted as required by indexed attestation validation. The scan and its memory bounds are defined even for unsorted indices. The inputs are public.

### Function does

- Check the SSZ length and offsets before accessing either list. The first attestation starts at 8, the second at `236 + 8*i`, and the total is `464 + 8*(i+j)`. Each list starts at byte 228 within its attestation.
- Scan both lists in order, advancing the smaller index. For equal indices, walk draft records until finding a proposer slashing with that proposer or exhausting the records. Advance both lists on a clash. Write one on the first common index with no clash and zero if there is none.

### Function never

- Changes an input, writes outside the flag, calls another function or the OS, or retains a pointer.

### Effects

Only the flag write.

### Limits

- Stack use is eight bytes on x86-64 for the return address and zero on ARM64 and RISC-V.
- For `n` indices in total and `r` draft records, a common upper bound is `80 + n*(40 + 20*r)` instructions.

### ABI

- Role L0. The local symbol `lantern_produce_takes_slashing` takes four pointers in signature order under the section 6 core ABI.

### Reference

[ProduceTakesSlashing](../../lean/Reference/LanternReference/ProduceTakesSlashing.lean) connects the merge to ETHLIB's `slashableIndices` and the first signed header of each `ProposerSlashing`.

### Proofs

- `equal` covers the framing checks, eligibility scan, status and flag, permitted memory accesses, ABI, public traces, effects and bounds. The expected statements are [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_produce_takes_slashing/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_produce_takes_slashing/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_produce_takes_slashing/Statement.lean).

## Function `lantern_publish_blinded_transition`

The state transition of a published blinded block.

### Signature

```
lantern_publish_blinded_transition(state, config, block, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | `BeaconState`: the proposer state of lantern_node_publish_check |
| `config` | input | `Config` |
| `block` | input | ByteList: the SignedBlindedBeaconBlock |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`: the transition holds.
- `LANTERN_INVALID_STATE_ROOT`: the state root differs from the block's.
- A status of process_block or of the decoding.

### Function does

- On `state` (lantern_node_publish_check): the body's root and the header's transactions_root.
- Then process_block of the block with the stand-in payload, those roots in the state, and its state root against the block's.
- Leaves the size of the scratch as it came.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_publish_blinded_transition`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `config`, `block`, `scratch`.

## Function `lantern_publish_gossip`

lantern_node_gossip with its outputs on the stack.

### Signature

```
lantern_publish_gossip(data, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | ByteList: the uncompressed message |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- The status of lantern_node_gossip when it is not `LANTERN_OK`, else its `Result`.

### Function does

- Calls lantern_node_gossip with the inputs of the table of lantern_node_publish_check, its result, root and index on its own stack.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_publish_gossip`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the table of the inputs of lantern_node_publish_check, a `NodeGossip` with them at its offsets, in x19, rbx, s1.
- Argument order: `data`, `scratch`.

## Function `lantern_publish_unblind`

The SignedBeaconBlock of a blinded block with its stand-in payload.

### Signature

```
lantern_publish_unblind(blinded, state, scratch) -> (status, list)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `blinded` | input | ByteList: the SignedBlindedBeaconBlock |
| `state` | input | `BeaconState` |
| `scratch` | scratch | [`Scratch`](helpers.md#type-scratch) |

### Returns

- `LANTERN_OK`: the second value is the ByteList of the block.
- `LANTERN_BUFFER_TOO_SMALL` or `LANTERN_INVALID_ENCODING`, or a code of lantern_get_expected_withdrawals.

### Caller must

- `state` is a valid `BeaconState` value (include/types.inc) with every PartRef in range.

### Function does

- Writes the block with the stand-in payload of its header (node.md, lantern_node_publish_check) as a ByteList at the end of `scratch`.
- The scratch size drops below it and its expected withdrawals; the caller restores it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_publish_unblind`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `blinded`, `state`, `scratch`.

## Type `Node`

The state of the node: a value with parts.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `next_id` | u64 | The next `BufferId` |
| 16 | `time_ms` | u64 | The time of the last `NODE_EV_TICK` |
| 24 | `head_root` | Root | The root of the last get_head |
| 56 | `anchor_state_id` | u64 | 1 |
| 64 | `blocks` | PartRef | `NodeBlock` entries |
| 80 | `checkpoints` | PartRef | `NodeCheckpoint` entries |
| 96 | `pow_blocks` | PartRef | `PowBlock` values of `POW_BLOCK_BYTES` |
| 112 | `flags` | u64 | `NODE_FLAG_*` |
| 120 | `peers` | PartRef | `NodePeer` entries |
| 136 | `streams` | PartRef | `NodeStream` entries of `stream_bytes` each |
| 152 | `p2p_out` | PartRef | One ByteList, offset 24: the libp2p events the node made for its next libp2p step |
| 168 | `stream_bytes` | u64 | `NodeStream__fixed` + the request room, a multiple of 8 |
| 176 | `metadata_seq` | u64 | MetaData `seq_number` |
| 184 | `genesis_validators_root` | Root | Of the anchor |
| 216 | `earliest_slot` | u64 | The anchor's slot: the first block the node serves |
| 224 | `messages` | PartRef | `NodeMessage` entries |
| 240 | `fork_digest` | u64 | The ForkDigest of the subscribed topics: 4 bytes |
| 248 | `sync_slot` | u64 | The least start slot of the next BeaconBlocksByRange of the node |
| 256 | `blobs` | PartRef | `NodeBlob` entries |
| 272 | `jwt_secret` | Bytes32 | The key of the Engine API's JWTs |
| 304 | `engine_host_len` | u64 | |
| 312 | `engine_host` | 64 bytes | The `Host` of the Engine API requests |
| 376 | `engine_id` | u64 | The JSON-RPC id of the next call |
| 384 | `engine_method` | u64 | `ENGINE_METHOD_*` of the call in flight, or 0 |
| 392 | `engine_target` | u64 | The `NodeBlock` index of the engine_newPayload in flight |
| 400 | `engine_wait` | u64 | After a failed call but engine_forkchoiceUpdated, the slot from which calls go again |
| 408 | `engine_in` | PartRef | One ByteList, offset 24: the bytes the execution engine sent and the node has not read |
| 424 | `lookup_ms` | u64 | The time of the last discv5 lookup the node asked for |
| 432 | `dialing` | u64 | The node's dials not yet connected or failed |
| 440 | `columns` | 16 bytes | The columns the node samples: bit i % 8 of byte i / 8 for column i |
| 456 | `pruned_epoch` | u64 | The store's finalized epoch at the node's last prune |
| 464 | `db` | PartRef | One `Db` of [db.md](db.md): the history the node archived |
| 480 | `db_next_slot` | u64 | With `NODE_FLAG_DB`: the canonical blocks below this slot are in the `Db`; the anchor's slot + 1 at the start |
| 488 | `db_block_segment` | u64 | The block segment of the last block record, or 2^64 - 1 |
| 496 | `db_block_end` | u64 | The bytes of that segment |
| 504 | `db_sidecar_segment` | u64 | The sidecar segment of the last sidecar record, or 2^64 - 1 |
| 512 | `db_sidecar_end` | u64 | The bytes of that segment |
| 520 | `status_ms` | u64 | The time of the node's last Status request when no peer was ahead, or 0 |
| 528 | `next_digest` | u64 | The ForkDigest whose topics the node joined ahead of its epoch, 4 bytes, or 0 |
| 536 | `old_digest` | u64 | The ForkDigest whose topics leave from `old_epoch` on, 4 bytes, or 0 |
| 544 | `old_fork` | u64 | `FORK_*` of those topics |
| 552 | `old_epoch` | u64 | |
| 560 | `backfill_handle` | u64 | The stream of the node's backfill request: its tag, then its handle; 0 for none |
| 568 | `backfill_slot` | u64 | The backfill looks for blocks below this slot: the lowest block of the `Db`'s, or the anchor's slot + 1 |
| 576 | `backfill_root` | Root | The root of the next block of the backfill: the `parent_root` of the block at `backfill_slot`; zero after the genesis block |
| 608 | `backfill_segment` | u64 | The block segment of the last backfill record, or 2^64 - 1 |
| 616 | `backfill_end` | u64 | The bytes of that segment |
| 624 | `backfill_next` | u64 | The end slot of the next backfill request |
| 632 | `backfill_ms` | u64 | The time from which the next backfill request may go |
| 640 | `backfill_peer` | u64 | The index in the peers part of the peer of the next backfill request |
| 648 | `backfill_start` | u64 | The start slot of the last backfill request, 2^64 - 1 once it is weighed |
| 656 | `backfill_got` | u64 | The blocks of the last backfill request |
| 664 | `backfill_sidecar_segment` | u64 | The sidecar segment of the last backfill sidecar record, or 2^64 - 1 |
| 672 | `backfill_sidecar_end` | u64 | The bytes of that segment |
| 680 | `node_id` | `NodeID` | The anchor's: the node ID of the node's key |
| 712 | `attnets` | u64 | The node's long-lived attestation subnets (its record's and MetaData's): bit i for subnet i |
| 720 | `sidecar_floor` | u64 | With `NODE_FLAG_DB`: the `Db` holds no sidecar below this slot; the `Db`'s first slot at the start |
| 728 | `config` | `Config` | |
| 728 + `CONFIG_SIZE` | `api_identity` | `ApiIdentity` of [beacon-api.md](beacon-api.md#type-apiidentity) | Of the last `NODE_EV_API_IDENTITY`; its texts empty at the start |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` | `api` | PartRef | `NodeApi` entries |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 16 | `event_head` | Root | The head of the last head event; the anchor's root at the start |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 48 | `event_slot` | u64 | The slot of `event_head`'s block |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 56 | `event_epoch` | u64 | The store's finalized epoch at the last finalized_checkpoint event; the anchor's finalized epoch at the start |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 64 | `event_votes` | u64 | The `NODE_WORK_BLOCK_ATTESTATION` and `NODE_WORK_BLOCK_SLASHING` works queued and not done |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 72 | `pool` | PartRef | `NodePool` entries: the pool |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 88 | `subnets` | u64 | The beacon_attestation subnets the node is subscribed to: `attnets` and an aggregator's |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 96 | `syncnets` | u64 | The sync_committee subnets the node is subscribed to: bit i for subnet i |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 104 | `sync_until` | `SYNC_COMMITTEE_SUBNET_COUNT` u64 | Each sync subnet's subscription lasts while the store's epoch is below it; 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 104 + 8 * `SYNC_COMMITTEE_SUBNET_COUNT` | `subnet_until` | `ATTESTATION_SUBNET_COUNT` u64 | Each subnet's aggregator subscription lasts while the store's slot is below it: its slot + 1; 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 104 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `proposers` | PartRef | `NodeProposer` entries: the fee recipients of prepareBeaconProposer |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 120 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `payload_slot` | u64 | The slot of the last payload preparation; 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 128 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `payload_root` | Root | The `head_root` it built on |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 160 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `payload_id` | 8 bytes | The `payloadId` of the execution engine, with `NODE_PAYLOAD_READY` |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 168 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `payload_status` | u64 | `NODE_PAYLOAD_NONE` (0), `NODE_PAYLOAD_PREPARING` (1) while its work is queued, `NODE_PAYLOAD_SENT` (2) while its engine_forkchoiceUpdated is in flight, `NODE_PAYLOAD_READY` (3) with a `payload_id` |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 176 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `payload_proposer` | u64 | The validator index of the proposer of `payload_slot`, from `NODE_PAYLOAD_SENT` on |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 184 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `lc_finality_slot` | u64 | The finalized slot of the last light client finality update the node published or forwarded; 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 192 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `lc_finality_super` | u64 | 1 when that update had a supermajority |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 200 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `lc_optimistic_slot` | u64 | The attested slot of the last light client optimistic update the node published or forwarded; 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 208 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `lc_pending` | u64 | The light client topics whose update waits for its due time: 1 finality, 2 optimistic |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 216 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `lc_due` | u64 | The Unix time in ms from which they may go |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 224 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `builder_host_len` | u64 | With `NODE_FLAG_BUILDER` |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 232 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `builder_host` | 64 bytes | The `Host` of the Builder API requests |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 296 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `builder_calls` | `NODE_BUILDER_CALLS` (4) entries of 24 bytes | Each: its kind (0 free), the `NodeApi` entry it answers, the `time_ms` it went out |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 392 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `base_slot` | u64 | The slot of the base state, `anchor_state_id`: the anchor's |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 400 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_root` | Root | The block of the last replay |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 432 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_slot` | u64 | Its slot |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 440 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_state` | u64 | Its post-state once the replay is queued whole, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 448 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_copy` | u64 | The copy the replay in flight brings forward, or 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 456 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_copy_slot` | u64 | Its slot |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 464 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_next` | u64 | The slot from which the replay in flight queues its next block |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 472 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_state` | u64 | The eth1 follower: 0 before the first check, 1 it runs (the deposit bridge is open), 2 it waits (closed) |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 480 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_head` | u64 | The number of the eth1 chain's latest block |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 488 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_head_ms` | u64 | The time `eth1_head` was read, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 496 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_logs_to` | u64 | The deposit logs of the blocks below this number are in |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 504 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_call` | u64 | The eth1 call in flight: the block number asked, 2^64 - 1 for the latest, or the last block of the logs asked |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 512 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_deposit_index` | u64 | `eth1_deposit_index` of the head's post-state at the last check |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 520 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_tree` | `DepositTree` of [eth1.md](eth1.md#type-deposittree) | The deposit contract's tree of the deposits in `eth1_deposits` |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1552 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_blocks` | PartRef | `Eth1Block` entries of eth1.md: the window of the voting period, by number, one after another |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1568 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_deposits` | PartRef | `Eth1Deposit` entries of eth1.md, by index from 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1584 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_leaves` | PartRef | Roots: the leaf of each deposit of `eth1_deposits` |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1600 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_counts` | PartRef | `Eth1Count` entries: the deposit count and root after each block with deposits, by number |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1616 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `eth1_check_epoch` | u64 | The store's epoch + 1 at the last `NODE_WORK_ETH1_CHECK`, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1624 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_slots` | u64 | With `NODE_FLAG_DB`: a state record each time F enters a new run of this many slots (the archive); 0 for none |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1632 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_slot` | u64 | The slot of the last state record, or 2^64 - 1 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1640 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_first` | u64 | The lowest slot of a state record, or 2^64 - 1 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1648 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_segment` | u64 | The state segment of the last state record, or 2^64 - 1 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1656 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_end` | u64 | The bytes of that segment |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1664 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `archive_busy` | u64 | 1 while a `NODE_ACT_DB_ARCHIVE` waits for its `NODE_EV_DB_ARCHIVE`, else 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1672 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `replay_loading` | u64 | 1 while the replay's `NODE_WORK_ARCHIVE_LOAD` is out, else 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1680 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `custody_count` | u64 | The node's custody group count (fulu): its MetaData's and record's; it never falls |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1688 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `custody_slot` | u64 | The store's slot at its last raise, or the anchor's |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1696 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `custody_need` | u64 | The custody group count of the node's validators at the last `NODE_WORK_CUSTODY`, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1704 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `custody_epoch` | u64 | The store's epoch + 1 at the last `NODE_WORK_CUSTODY`, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1712 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_root` | Root | The block root of the reconstruction |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1744 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_slot` | u64 | Its slot |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1752 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_state` | u64 | 0 none, 1 its `NODE_WORK_RECONSTRUCT` queued, 2 its sidecars due, 3 a `NODE_WORK_PUBLISH_SIDECAR` of them queued |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1760 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_buffer` | u64 | The `BufferId` of the rebuilt sidecars |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1768 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_next` | u64 | The column from which the next missing one is looked for |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1776 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `recon_failed` | Root | The root of the last reconstruction that failed, or zero |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1808 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `responses` | PartRef | `NodeResponse` entries of `response_bytes` each, all made at the start |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1824 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `response_bytes` | u64 | `NodeResponse__fixed` + the response room, a multiple of 8 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1832 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `sync_start` | u64 | The start slot of the open BeaconBlocksByRange of the sync |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1840 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `sync_got` | u64 | The slot after its highest block so far, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1848 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `sync_peer` | u64 | The index in the peers part from which the next BeaconBlocksByRange of the sync looks for a peer |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1856 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `status_peer` | u64 | The same for the next Status request of the sync |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1864 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `sidecar_ms` | u64 | The `time_ms` of the last sidecar retry, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1872 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `sidecar_peer` | u64 | The index in the peers part from which the sidecar requests look for peers |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1880 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `gossip_states` | `NodeGossipState` x `NODE_GOSSIP_STATES` (2) | The proposer states of gossip, each shared by the messages of one parent root and slot |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 1992 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `head_due` | u64 | 1 when the store may have changed since the last get_head, else 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2000 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `head_slot` | u64 | The store's slot at the last get_head |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2008 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `fcu_wait` | u64 | After a failed engine_forkchoiceUpdated, the slot from which the next forkchoiceUpdated and preparation go; a new head makes it 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2016 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `head_status` | u64 | Gloas: the payload status of the head's node of the last get_head, `PAYLOAD_STATUS_EMPTY` (0) or `PAYLOAD_STATUS_FULL` (1); 0 before gloas |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2024 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `event_status` | u64 | Gloas: `head_status` at the last head_v2 event (beacon-api.md, eventstream) |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) | `metrics` | [`NodeMetrics`](metrics.md#type-nodemetrics) | The counters of the metrics; zero at the start: `reorgs` at each head change off the old head's chain, `attestations_published` at each attestation of submitPoolAttestationsV2 that goes out |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` | `envelope_slot` | u64 | Gloas: ExecutionPayloadEnvelopesByRange serves from this slot (the serving of requests) |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 8 | `envelope_ms` | u64 | The `time_ms` of the last envelope fetch, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 16 | `envelope_peer` | u64 | The index in the peers part from which the envelope fetch looks for peers |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 24 | `payload_full` | u64 | Gloas: 1 when the last preparation built on the payload of the head's block (lantern_node_build_on_full), else 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 32 | `produced_id` | u64 | Gloas: the id of the `BlockContents` bytes of the last produceBlockV4, or 0 |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 40 | `produced_slot` | u64 | The slot of its block |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 48 | `produced_root` | 32 bytes | The `beacon_block_root` of its envelope |
| 728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 80 | `produced_blobs` | u64 | The count of its `blobs` |

### Rules

- `NODE_FIXED` (728 + `CONFIG_SIZE` + `API_IDENTITY_SIZE` + 2032 + 8 * (`SYNC_COMMITTEE_SUBNET_COUNT` + `ATTESTATION_SUBNET_COUNT`) + `NodeMetrics__mem` + 88) bytes of fixed fields; the parts follow in the order blocks, checkpoints, pow_blocks, peers, streams, messages, blobs, api, pool, proposers, p2p_out, engine_in, db, eth1_blocks, eth1_deposits, eth1_leaves, eth1_counts, responses.
- The `Db` has the capacities of the `NodeRoom` fields `db_slots` and `db_roots`, and its `first_slot` is the lowest of the anchor's `history_slot`, its slot and the first slot of the epoch max(0, the epoch of its slot - compute_min_epochs_for_block_requests), rounded down to a multiple of `DB_SEGMENT_SLOTS`: the backfill's blocks fit in it.
- The backfill at the start: `backfill_root` the anchor's root, `backfill_slot` and `backfill_next` its slot + 1 (the anchor block's bytes come from a peer too), `backfill_segment`, `backfill_sidecar_segment` and `backfill_start` 2^64 - 1, and `backfill_handle`, `backfill_end`, `backfill_ms`, `backfill_peer` and `backfill_got` 0.
- The capacity of a part is its bytes up to the next part over its entry's bytes; the capacity of `responses`, the last part, is its count.
- `NODE_FLAG_OPTIMISTIC`: blocks are imported as `PAYLOAD_STATUS_NOT_VALIDATED`.
- `NODE_FLAG_JUSTIFIED_PENDING`: a `NODE_WORK_JUSTIFIED_STATE` is queued.
- `NODE_FLAG_SUBSCRIBED`: the topics of `fork_digest` are subscribed.
- `NODE_FLAG_SYNCING`: a BeaconBlocksByRange request of the node is open.
- `NODE_FLAG_ENGINE`: the node drives an execution engine; `NODE_FLAG_FCU`: an engine_forkchoiceUpdated is due.
- `NODE_FLAG_DISCV5`: the shell runs asm-discv5 for the node.
- `NODE_FLAG_DB`: the node archives the finalized history in its `Db`, and the shell keeps the segment files: it does each `NODE_ACT_DB_APPEND` and gives the bytes of a `NODE_DB_REF`.
- `NODE_FLAG_ETH1` (4096): with `NODE_FLAG_ENGINE`, the node follows the deposit contract's chain through the execution engine's connection (the eth1 follower).
- `NODE_FLAG_EL_OFFLINE`: the last connection to the execution engine failed or closed before an answer, and no answer came since.
- `NODE_FLAG_FEW_STATES`: the node keeps the post-states of the head, the justified root, F, the blocks a checkpoint names and the blocks with no child, and rebuilds the others when it needs them.
- `NODE_FLAG_SUPERNODE`: the node custodies every custody group: `columns` holds every column, and `custody_count` is `NUMBER_OF_CUSTODY_GROUPS` (lantern_node_init).
- `NODE_FLAG_BUILDER` (2048): the node has a builder (app.md `--builder`): it keeps the anchor's `builder_host`, and makes the builder calls (below).
- `columns` has room for `NUMBER_OF_COLUMNS` of the preset, at most 128.
- The node's queue (`p2p_out`) is one ByteList of libp2p events inside the node. libp2p_step reads it in place.

## Type `NodeRoom`

The 19 little-endian u64 capacities of a Node. `NodeRoom` occupies 152 bytes and has 8-byte alignment.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `blocks` | u64 | Capacity of `blocks` |
| 8 | `checkpoints` | u64 | Capacity of `checkpoints` |
| 16 | `pow_blocks` | u64 | Capacity of `pow_blocks` |
| 24 | `peers` | u64 | Capacity of `peers` |
| 32 | `streams` | u64 | Capacity of `streams` |
| 40 | `request_bytes` | u64 | Request bytes each stream holds, below 2^32 |
| 48 | `p2p_out` | u64 | Bytes of the events in `p2p_out` |
| 56 | `messages` | u64 | Capacity of `messages` |
| 64 | `blobs` | u64 | Capacity of `blobs` |
| 72 | `engine_bytes` | u64 | Bytes of `engine_in` |
| 80 | `db_slots` | u64 | Slots of the `Db`: a `DbRoom` with `db_roots` |
| 88 | `db_roots` | u64 | Roots of the `Db`, a nonzero power of two |
| 96 | `api_streams` | u64 | Capacity of `api` |
| 104 | `pool` | u64 | Capacity of `pool` |
| 112 | `proposers` | u64 | Capacity of `proposers` |
| 120 | `eth1_blocks` | u64 | Capacity of `eth1_blocks` |
| 128 | `eth1_deposits` | u64 | Capacity of `eth1_deposits`, `eth1_leaves` and `eth1_counts` |
| 136 | `responses` | u64 | Capacity of `responses`: the requests of the node but Status and GetMetaData open at once |
| 144 | `response_bytes` | u64 | Response bytes each `NodeResponse` holds, below 2^32 |
| 152 | | | Size |

## Type `Eth1Count`

The deposits of the contract after an eth1 block with deposits (the eth1 follower).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `number` | u64 | The block's number |
| 8 | `count` | u64 | The deposits after it |
| 16 | `root` | Root | get_deposit_root after it |
| 48 | | | Size |

## Type `NodeProposer`

A validator's fee recipient (beacon-api.md, prepareBeaconProposer).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `validator_index` | u64 | The validator |
| 8 | `until_epoch` | u64 | The entry holds while the store's epoch is below it; 0 for a free entry |
| 16 | `fee_recipient` | ExecutionAddress | 20 bytes |
| 40 | `registered` | u64 | 1 when the entry holds the validator's latest registration (beacon-api.md, registerValidator) |
| 48 | `registration_fee_recipient` | ExecutionAddress | 20 bytes: of the registration |
| 72 | `gas_limit` | u64 | Of the registration |
| 80 | `timestamp` | u64 | Of the registration |
| 88 | `pubkey` | BLSPubkey | 48 bytes: of the registration |

### Rules

- `NodeProposer__mem` (136) bytes.
- A free entry: `until_epoch` at most the store's epoch and `registered` 0.

## Type `NodePrepare`

The inputs and outputs of lantern_node_payload_attributes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `head` | `ForkChoiceNode` | In: the head's node index, then its payload status |
| 16 | `fee_recipient` | ExecutionAddress | In: the proposer's, 20 bytes then 4 zero bytes; out: the preferences' when there are some |
| 40 | `target_gas_limit` | u64 | Out: of the preferences, else the parent bid's `gas_limit` |
| 48 | `seen` | pointer | In: the node's `Seen` |
| 56 | `full` | u64 | Out: 1 when the block builds on the head's payload |

### Rules

- `NodePrepare__mem` (64) bytes.
- `fee_recipient` and `target_gas_limit` are the preferences lantern_get_payload_attributes reads, at 0 and 24 of `fee_recipient`.

## Type `ProduceDraft`

The body draft of a produceBlockV3 (beacon-api.md), which the fold works fill in place.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `aggregates` | u64 | The `DraftAggregate` entries in use |
| 8 | `ops` | u64 | The bytes in use of the operations area |
| 16 | `sync_set` | u64 | 1 once a sync committee message joined |
| 24 | `sync_bits` | `SYNC_COMMITTEE_SIZE` / 8 bytes | The sync aggregate's bits |
| 24 + `SYNC_COMMITTEE_SIZE` / 8 | `sync_signature` | 96 bytes | Their signature |
| `PRODUCE_DRAFT_AGGREGATES` | | `DraftAggregate` entries | `MAX_COMMITTEES_PER_SLOT` * `SLOTS_PER_EPOCH` of them |
| `PRODUCE_DRAFT_OPS` | | `PRODUCE_DRAFT_OPS_ROOM` bytes | The operations, each a record: its topic (u64), its length (u64), its SSZ bytes, then zero bytes to a multiple of 8 |
| `PRODUCE_DRAFT_ETH1` | `eth1_set` | u64 | 1 once lantern_node_produce_eth1 wrote the vote and the deposits |
| `PRODUCE_DRAFT_ETH1` + 8 | `eth1_data` | `Eth1Data` | 72 bytes: the vote |
| `PRODUCE_DRAFT_ETH1` + 80 | `deposit_count` | u64 | The deposits after it |
| `PRODUCE_DRAFT_ETH1` + 88 | `deposits` | `MAX_DEPOSITS` `Deposit` values | Each in SSZ: its proof (33 roots), then its `DepositData` (184 bytes) |
| `PRODUCE_DRAFT_PTC` | `ptc` | `MAX_PAYLOAD_ATTESTATIONS` entries of `PRODUCE_DRAFT_PTC_ENTRY` bytes | Gloas: entry 2 * `payload_present` + `blob_data_available` the `PayloadAttestation` of that data: a u64 1 once a message joined, then its SSZ bytes (`aggregation_bits`, `data`, `signature`) |

### Rules

- `PRODUCE_DRAFT_AGGREGATES`: 24 + `SYNC_COMMITTEE_SIZE` / 8 + 96, to a multiple of 8. `PRODUCE_DRAFT_OPS`: that + the entries' bytes. `PRODUCE_DRAFT_OPS_ROOM`: the SSZ bytes of `MAX_PROPOSER_SLASHINGS` proposer slashings, `MAX_ATTESTER_SLASHINGS` (electra: `MAX_ATTESTER_SLASHINGS_ELECTRA`) attester slashings at their largest, `MAX_VOLUNTARY_EXITS` exits and `MAX_BLS_TO_EXECUTION_CHANGES` changes, and 24 bytes for each. `ProduceDraft__size`: the operations area's end.
- `PRODUCE_DRAFT_ETH1`: `PRODUCE_DRAFT_OPS` + `PRODUCE_DRAFT_OPS_ROOM`. `PRODUCE_DRAFT_PTC`: that + 88 + `MAX_DEPOSITS` * 1240.
- `PRODUCE_DRAFT_PTC_ENTRY`: 8 + `PTC_SIZE` / 8 + 42 + 96, to a multiple of 8. `ProduceDraft__size`: `PRODUCE_DRAFT_PTC` + `MAX_PAYLOAD_ATTESTATIONS` * `PRODUCE_DRAFT_PTC_ENTRY`.
- `MAX_PAYLOAD_ATTESTATIONS` is 4 in both presets: an entry for each of the four `data` of one slot and root.

## Type `Eth1Snapshot`

What the eth1 follower holds for a block to produce (lantern_node_produce_eth1).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `blocks` | u64 | The `Eth1Block` entries (eth1.md) |
| 8 | `deposits` | u64 | The `Eth1Deposit` entries (eth1.md), of consecutive indices |
| 16 | `leaves` | u64 | The leaves, from deposit 0 |
| 24 | | | The blocks, then the deposits, then the leaves (32 bytes each) |

## Type `DraftAggregate`

The aggregate of the pool's attestations of one `AttestationData` and committee.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `data` | 128 bytes | The `AttestationData`'s SSZ bytes |
| 128 | `committee_index` | u64 | |
| 136 | `length` | u64 | The committee's length |
| 144 | `order` | u64 | The pool index of its first attestation |
| 152 | `bits` | `MAX_VALIDATORS_PER_COMMITTEE` / 8 bytes | Bit p for the attester at place p in the committee |
| 152 + `MAX_VALIDATORS_PER_COMMITTEE` / 8 | `signature` | 96 bytes | |

### Rules

- `DraftAggregate__mem` (248 + `MAX_VALIDATORS_PER_COMMITTEE` / 8) bytes.

## Type `NodePool`

An operation of the pool (beacon-api.md, the pools).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `topic` | u64 | `GOSSIP_VOLUNTARY_EXIT`, `GOSSIP_PROPOSER_SLASHING`, `GOSSIP_ATTESTER_SLASHING`, `GOSSIP_BLS_TO_EXECUTION_CHANGE`, `GOSSIP_BEACON_ATTESTATION`, `GOSSIP_SYNC_COMMITTEE`, `GOSSIP_PAYLOAD_ATTESTATION_MESSAGE`, `GOSSIP_EXECUTION_PAYLOAD_BID` or `GOSSIP_PROPOSER_PREFERENCES`; 0 for a free entry |
| 8 | `state` | u64 | `NODE_POOL_KEPT` (1), or `NODE_POOL_CHECKING` (2) while its `NODE_WORK_POOL_CHECK` is queued |
| 16 | `data_id` | u64 | `BufferId` of its SSZ bytes |
| 24 | `length` | u64 | The bytes of its SSZ bytes |
| 32 | `fork` | u64 | `FORK_*` of the type it was decoded with |
| 40 | `slot` | u64 | An attestation: its `data.slot`; a sync committee message: its `slot`; a payload attestation message: its `data.slot`; a bid: its `slot`; preferences: their `proposal_slot`; else 0 |
| 48 | `index` | u64 | An attestation: its committee index; a sync committee message: bit i for each subnet i it is valid on; a bid: its `value`; else 0 |
| 56 | `member` | u64 | A `SingleAttestation`: the attester's place in its committee + 2^16 times the committee's length; else 0 |
| 64 | `root` | Root | Preferences: their `dependent_root`; else zero |

### Rules

- `NodePool__mem` (96) bytes.
- A new entry takes the first free entry, else the next; the part's count drops past the free entries at its end.

## Type `NodeBlock`

A block the node knows: its root, slot, parent, post-state and status.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `root` | Root | hash_tree_root of the block |
| 32 | `parent_root` | Root | |
| 64 | `slot` | u64 | |
| 72 | `data_id` | u64 | `BufferId` of the `SignedBeaconBlock`'s SSZ bytes |
| 80 | `state_id` | u64 | `BufferId` of its post-state, 0 until its import is queued; 0 too for an ancestor of F, or for a block above F's slot whose post-state the node let go (it rebuilds it) |
| 88 | `status` | u64 | `NODE_BLOCK_WAITING`, `NODE_BLOCK_IMPORTING`, `NODE_BLOCK_IMPORTED`, `NODE_BLOCK_INVALID`, `NODE_BLOCK_HASHING` while a `NODE_WORK_SYNC_BLOCK` of its root is queued (root 0), or `NODE_BLOCK_BLOBS` while it needs blob sidecars the node does not hold |
| 96 | `data_available` | u64 | 1 or 0: from its `NODE_EV_BLOCK`, or 1 for a block from the network once its blobs are held |
| 104 | `result` | u64 | The result of its last import |
| 112 | `blobs` | u64 | For a block from the network or published: the length of its body's `blob_kzg_commitments`, 0 before deneb; gloas: its bid's, from its `NODE_EV_BLOCK` too |
| 120 | `payload_status` | u64 | With `NODE_FLAG_ENGINE`: `PAYLOAD_STATUS_*` of the execution engine's answer, for its import |
| 128 | `retry` | u64 | The slot from which its engine_newPayload may go: its slot at first, a later one after a failed call |
| 136 | `length` | u64 | The bytes of its SSZ bytes |
| 144 | `parent_block_hash` | Hash32 | Gloas: its bid's `parent_block_hash`; zero before gloas |
| 176 | `block_hash` | Hash32 | Gloas: its bid's `block_hash` |
| 208 | `builder_index` | u64 | Gloas: its bid's `builder_index` |
| 216 | `envelope_id` | u64 | Gloas: `BufferId` of its `SignedExecutionPayloadEnvelope`'s SSZ bytes, 0 for none |
| 224 | `envelope_status` | u64 | Gloas: `NODE_ENVELOPE_*` of its envelope |
| 232 | `envelope_length` | u64 | Gloas: the bytes of the envelope's SSZ bytes |
| 240 | `envelope_ms` | u64 | Gloas: the node's `time_ms` when the envelope joined the entry |

### Rules

- `NodeBlock__mem` (248) bytes. The bid's three fields are `NODE_BID_BYTES` (72) bytes.
- Gloas: `data_available`, `payload_status` and `retry` are those of its envelope. `envelope_status`: `NODE_ENVELOPE_NONE` (0), `NODE_ENVELOPE_WAITING` (1) until its block is imported, `NODE_ENVELOPE_BLOBS` (2) while it needs column sidecars the node does not hold, `NODE_ENVELOPE_PAYLOAD` (3) while its engine_newPayload is due, `NODE_ENVELOPE_EXECUTING` (4) while it is queued or sent, `NODE_ENVELOPE_IMPORTING` (5) while its `NODE_WORK_IMPORT_ENVELOPE` is queued, `NODE_ENVELOPE_IMPORTED` (6) in `store.payloads`, `NODE_ENVELOPE_INVALID` (7).
- With `NODE_FLAG_ENGINE`, the status `NODE_BLOCK_PAYLOAD` while its engine_newPayload is due, and `NODE_BLOCK_EXECUTING` while it is queued or sent.
- A block of the backfill: `NODE_BLOCK_BF_CHECKING` while its `NODE_WORK_BACKFILL` is queued, then `NODE_BLOCK_BACKFILL` with its root until it joins the `Db` or goes. Neither is a block of the store.
- `NODE_BLOCK_FREE`: an entry the prune freed, with `root` and `parent_root` all 0xff bytes, `slot` 2^64 - 1, and `data_id` and `state_id` 0. A new block takes the first free entry, else the next.
- The node keeps `store.block_states` as the post-state id of each imported `NodeBlock`.

## Type `NodeCheckpoint`

A checkpoint state the node keeps.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `epoch` | u64 | |
| 8 | `root` | Root | |
| 40 | `state_id` | u64 | `BufferId` of the checkpoint state |

### Rules

- `NodeCheckpoint__mem` (48) bytes. The first 40 bytes are a `Checkpoint`.
- An entry the prune freed has `epoch` 2^64 - 1, a `root` of all 0xff bytes and `state_id` 0. A new checkpoint takes the first free entry, else the next.
- The node keeps `store.checkpoint_states` as its `NodeCheckpoint` entries.

## Type `NodePeer`

A connected peer of the node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `handle` | u64 | The libp2p peer Handle |
| 8 | `direction` | u64 | `LIBP2P_INBOUND` or `LIBP2P_OUTBOUND` |
| 16 | `flags` | u64 | `NODE_PEER_STATUS`: a Status of the peer was read; `NODE_PEER_METADATA_ASKED`: the node sent it a GetMetaData v3; `NODE_PEER_METADATA`: its MetaData v3 was read |
| 24 | `fork_digest` | u64 | Its Status: 4 bytes |
| 32 | `finalized_root` | Root | |
| 64 | `finalized_epoch` | u64 | |
| 72 | `head_root` | Root | |
| 104 | `head_slot` | u64 | |
| 112 | `earliest_slot` | u64 | Status v2 `earliest_available_slot`, else 0 |
| 120 | `id_len` | u64 | |
| 128 | `id` | 48 bytes | The peer ID |
| 176 | `custody` | 16 bytes | With `NODE_PEER_METADATA`, the columns the peer custodies, as `columns` of `Node` |
| 192 | `address` | asm-libp2p `Address` | The address of its connection, of `PEER_CONNECTED` |
| 224 | `transport` | u64 | `LIBP2P_TCP` or `LIBP2P_QUIC`, of `PEER_CONNECTED` |
| 232 | `status_ms` | u64 | The `time_ms` of its last Status the node read, or of the Status refresh's request to it; 0 before |

### Rules

- `NodePeer__mem` (240) bytes.

## Type `NodeStream`

A req/resp stream of the node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `handle` | u64 | The libp2p stream Handle |
| 8 | `peer` | u64 | The libp2p peer Handle |
| 16 | `method` | u64 | `REQRESP_*` |
| 24 | `version` | u64 | |
| 32 | `state` | u64 | `NODE_STREAM_REQUEST` or `NODE_STREAM_EOF` while the request is read; `NODE_STREAM_SERVE` or `NODE_STREAM_SERVING` while its blocks go out; `NODE_STREAM_OPENING` or `NODE_STREAM_RESPONSE` for a request of the node |
| 40 | `next` | u64 | The index of the next BufferId to send; for a request of the node, 1 after `STREAM_EOF`, 2 once its bytes are read to the end |
| 48 | `response` | u64 | For a request of the node, the index + 1 of its `NodeResponse`, or 0 |
| 56 | `opened_ms` | u64 | For a request of the node, the `time_ms` of its open |
| 64 | `list` | ByteList | The request bytes, then the BufferIds of the blocks to send: `size`, `offset` 24, `count`, the bytes at 88 |

### Rules

- `stream_bytes` of the node: `NodeStream__fixed` (88) + the request room.
- A stream carries one request and one answer, as the req/resp functions of [req-resp.md](req-resp.md) encode them.

## Type `NodeResponse`

The response bytes of a request of the node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `used` | u64 | 0 while free; while a stream holds it, max(`time_ms`, 1) at the stream's opening and at each `STREAM_DATA` of it |
| 8 | `list` | ByteList | The response bytes not read yet: `size`, `offset` 24, `count`, the bytes at 32 |

### Rules

- `response_bytes` of the node: `NodeResponse__fixed` (32) + the response room.

## Type `NodeGossipState`

A proposer state of gossip messages: a copy of a parent's post-state that the messages of that parent root and slot share.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `state` | u64 | `BufferId` of the state, or 0 for none |
| 8 | `root` | Root | The parent root of its messages |
| 40 | `slot` | u64 | The slot of its messages |
| 48 | `uses` | u64 | The `NODE_WORK_GOSSIP` works of it not done yet |

### Rules

- `NodeGossipState__mem` (56) bytes.
- lantern_node_gossip runs the slots of the state to the message's slot only when the state is before it, so each later work of the same slot reads the state the first one made.

## Type `NodeMessage`

A gossip message that waits for its validation.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `handle` | u64 | The libp2p message Handle; a local message: 2^63 + 2^32 times its `NodeApi` entry's index + its record's place |
| 8 | `peer` | u64 | The libp2p peer Handle |
| 16 | `topic` | u64 | `GOSSIP_*`, or 0 for a topic of no name |
| 24 | `subnet` | u64 | The subnet of a subnet topic |
| 32 | `data_id` | u64 | `BufferId` of the uncompressed bytes, or 0 |
| 40 | `state` | u64 | `NODE_MESSAGE_ID`, `NODE_MESSAGE_VALIDATING`, `NODE_MESSAGE_NO_ROOM`, `NODE_MESSAGE_CORRUPT`, `NODE_MESSAGE_OTHER_DIGEST`, or for a valid aggregate `NODE_MESSAGE_VOTE` and `NODE_MESSAGE_VOTING` |
| 48 | `slot` | u64 | The slot of its block header, or of an aggregate's data |
| 56 | `parent_root` | Root | The parent root of its block header |
| 88 | `length` | u64 | The bytes of its uncompressed data |

### Rules

- `NodeMessage__mem` (96) bytes.

## Type `NodeBlob`

A blob or column sidecar the node holds.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `block_root` | Root | hash_tree_root of its `signed_block_header.message`, 0 while `NODE_BLOB_VERIFYING` |
| 32 | `index` | u64 | The blob's index, or the column's |
| 40 | `slot` | u64 | The slot of its block header |
| 48 | `data_id` | u64 | `BufferId` of the `BlobSidecar`'s SSZ bytes, or for a slot of fulu or later the `DataColumnSidecar`'s |
| 56 | `status` | u64 | `NODE_BLOB_VERIFYING` while a `NODE_WORK_BLOB` of it is queued, `NODE_BLOB_VALID`, or `NODE_BLOB_FREE` after the prune or a failed check, with `block_root` all 0xff bytes and `slot` 2^64 - 1 |
| 64 | `length` | u64 | The bytes of its SSZ bytes |

### Rules

- `NodeBlob__mem` (72) bytes.
- An entry of a slot whose fork is fulu or later holds a column sidecar, and `index` is its column.
- The node holds at most one `NODE_BLOB_VALID` entry of each block root and index.

## Type `NodeApi`

A Beacon API answer the node sends in chunks.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `connection` | u64 | The connection; 0 for a free entry |
| 8 | `op` | u64 | `API_OP_GET_BLOCK_V2`, `API_OP_GET_STATE_V2`, one of the five validator streams, `API_OP_GET_EPOCH_COMMITTEES`, `API_OP_EVENTSTREAM`, or one of the pool streams |
| 16 | `flags` | u64 | `API_STREAM_*` |
| 24 | `data` | u64 | The `BufferId` of the SSZ bytes, or a `NODE_DB_REF`; the validator streams: of the `ValidatorRef` items, or 0 |
| 32 | `fork` | u64 | `FORK_*` of the block's or the state's slot |
| 40 | `sent` | u64 | SSZ: the bytes of `data` sent; eventstream: the bytes sent since the last `NODE_EV_API_SENT`; a pool stream: the fork of the entry at `slot` |
| 48 | `cursor` | `JsonCursor` | JSON: where lantern_json_encode_ssz goes on; the validator streams: the next index at 0, the status bits at 8; eventstream: the topic bits at 0; a local entry: `failures`, a bit for each place of `LIBP2P_REJECT` |
| 648 | `slot` | u64 | The slot of the block or the state; a pool stream: the index of the pool entry it writes; a local entry: `left`, the records whose result is still to come |
| 656 | `state` | u64 | The validator streams: the id of the state they read; the blob stream: the id of its versioned hashes, or 0 |
| 664 | `member` | u64 | A pool stream: the `member` of the pool entry at `slot`; a sidecar stream and the blob stream: the index of the sidecar it writes; a local entry: `records`, its count of records |
| 672 | `filter_slot` | u64 | A pool stream: the slot its entries have, or 2^64 - 1 for any; a sidecar stream: the bits of its indices below 64; the blob stream from fulu: the blob it writes |
| 680 | `filter_index` | u64 | A pool stream: the committee index its entries have, or 2^64 - 1 for any; getProposerPreferences: 0 with a `dependent_root` filter; a sidecar stream: the bits of its indices from 64 |
| 688 | `root` | Root | A sidecar stream and the blob stream: the block's root; getProposerPreferences: the `dependent_root` its entries have, with `filter_index` 0 |

### Rules

- `NodeApi__mem` (720) bytes.
- `flags`: `API_STREAM_CLOSE` (1) the connection closes after the answer; `API_STREAM_HTTP10` (2) an HTTP/1.0 request; `API_STREAM_SSZ` (4) the answer is SSZ, else JSON; `API_STREAM_OWN` (8) the stream frees `data` at its end; `API_STREAM_BUSY` (16) a `NODE_WORK_API_CHUNK` is queued; `API_STREAM_GONE` (32) the connection closed; `API_STREAM_STARTED` (64) the head went; `API_STREAM_CHUNKED` (128) the body goes with `Transfer-Encoding: chunked`; `API_STREAM_OPTIMISTIC` (256) and `API_STREAM_FINALIZED` (512) the JSON's `execution_optimistic` and `finalized`; `API_STREAM_DONE` (1024), in a `NODE_EV_WORK_DONE` only, the chunk ends the answer; `API_STREAM_LOOKUP` (2048) the entry waits for a `NODE_WORK_API_LOOKUP`, and sends no chunk; `API_STREAM_OWN_STATE` (4096) the stream frees `state` at its end; `API_STREAM_ITEMS` (8192) a pool stream wrote an entry; `API_STREAM_ITEM_DONE` (16384), in a `NODE_EV_WORK_DONE` only, the chunk ends an entry; `API_STREAM_FOLD` (32768) getAggregatedAttestationV2 folds its entries; `API_STREAM_PRODUCE_OWN` (65536) a produceBlockV3 frees the pool bytes of its fold in flight; `API_STREAM_PRODUCE_FORCED` (131072) a produceBlockV3 made its own payload preparation; `API_STREAM_BLOB_SKIP` (262144), in a `NODE_EV_WORK_DONE` only, the blob stream skips the rest of a blob; `API_STREAM_PRODUCE_BLINDED` (524288) a produceBlockV3 answers a blinded block; `API_STREAM_REPLAY` (1048576) a lookup entry waits for the replay; `API_STREAM_PRODUCE_V4` (2097152) a produceBlockV4; `API_STREAM_PRODUCE_INCLUDED` (4194304) a produceBlockV4 with `include_payload` true.
- A `NODE_ACT_API_SEND` with `last` 0 is never more than `NODE_API_CHUNK` bytes, so a shell with room for two chunks in flight can take the next chunk at each `NODE_EV_API_SENT`.
- The node keeps a `NodeApi` entry for each answer it sends in more than one chunk, and for each answer that waits for local messages (lantern_node_step, Local messages), and no other state of a connection.
- A streamed answer goes one chunk at a time: the shell passes a `NODE_EV_API_SENT` of the connection once it has room for the next chunk, and a `NODE_EV_API_CLOSED` when the connection closes.

## Type `NodeGossip`

The inputs of a gossip validation work, in the table lantern_node_gossip and lantern_node_publish_check keep on their stack.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `seen` | pointer | `Seen` |
| 8 | `store` | pointer | `Store` |
| 16 | `head` | pointer | The head state |
| 24 | `proposer` | pointer | The proposer state, or 0 |
| 32 | `justified` | pointer | The justified state, or 0 |
| 40 | `settings` | pointer | asm-crypto `KzgSettings`, or 0 |
| 48 | `config` | pointer | `Config` |
| 56 | `time_ms` | u64 | `current_time_ms` |
| 64 | `topic` | u64 | `GOSSIP_*` |
| 72 | `subnet` | u64 | |
| 80 | `fc_head` | `ForkChoiceNode` | Gloas: the store's node index of the head, then `head_status` |
| 96 | `envelope` | pointer | Gloas: a ByteList of the `SignedExecutionPayloadEnvelope` of a bid's parent, or 0 |

### Rules

- `NodeGossip__mem` (104) bytes.
- The `gossip` argument of lantern_node_gossip and lantern_node_publish_check points at `time_ms`: the 48 bytes from it.
- A caller of a topic other than execution_payload_bid and proposer_preferences fills the bytes up to `subnet` only.
## Type `NodeAnchor`

The anchor the node starts from.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `root` | Root | hash_tree_root of the anchor block |
| 32 | `slot` | u64 | The anchor block's slot |
| 40 | `genesis_validators_root` | Root | Of the anchor state |
| 72 | `jwt_secret` | Bytes32 | With `NODE_FLAG_ENGINE` |
| 104 | `engine_host_len` | u64 | With `NODE_FLAG_ENGINE`, at most `NODE_ENGINE_HOST_MAX` (64) |
| 112 | `engine_host` | 64 bytes | |
| 176 | `node_id` | `NodeID` | The node ID of the node's secp256k1 key, as a number in 32 little-endian bytes |
| 208 | `history_slot` | u64 | The first slot of the `Db`, as of the segments the shell kept: the `Db` starts at the segment of the lower of it and `slot` |
| 216 | `builder_host_len` | u64 | With `NODE_FLAG_BUILDER`, at most `NODE_ENGINE_HOST_MAX` (64) |
| 224 | `builder_host` | 64 bytes | The `Host` of the Builder API requests |
| 288 | `archive_slots` | u64 | With `NODE_FLAG_DB`: the node's `archive_slots`, 0 for no state records |
| 296 | `custody_count` | u64 | The custody group count the node advertised last, 0 for none (validator custody) |
| 304 | `custody_slot` | u64 | The slot of its last raise |
| 312 | | | Size |

## Type `NodeStepResult`

What lantern_node_step reports besides its status.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `accepted` | u64 | Events handled, from the first |
| 8 | `wakeup` | u64 | Monotonic ms by which the next step is due: libp2p's WAKEUP, the tick's time while the node holds events for libp2p, 2^64 - 1 with no `p2p` |
| 16 | `short` | u64 | With `LANTERN_BUFFER_TOO_SMALL`: the buffer with too little room, `NODE_SHORT_ACTIONS` (1), `NODE_SHORT_NODE` (2) or `NODE_SHORT_SCRATCH` (3) |
| 24 | `room` | u64 | With `NODE_SHORT_NODE`: the byte offset in `NodeRoom` of the capacity with too little room |
| 32 | | | Size |

## Type `NodeEvents`

The events of one step: a ByteList whose bytes are `NodeEvent` entries one after another.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `offset` | u64 | Where the bytes start |
| 16 | `count` | u64 | The bytes in use |

## Type `NodeEvent`

One event of a step.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the event, a multiple of 8 |
| 8 | `kind` | u64 | `NODE_EV_*` |
| 16 | `arg` | u64 | `NODE_EV_TICK`: time_ms; `NODE_EV_BLOCK`, `NODE_EV_ENVELOPE`: data_available; `NODE_EV_ATTESTATION`: is_from_block; `NODE_EV_P2P`: the libp2p event starts here; `NODE_EV_ENGINE`: 0 bytes, 1 the connection failed; `NODE_EV_API`: the connection |
| 24 | `bytes` | ByteList | `NODE_EV_BLOCK`, `NODE_EV_ATTESTATION`, `NODE_EV_ATTESTER_SLASHING`, `NODE_EV_POW_BLOCK`: the SSZ bytes; `NODE_EV_ENGINE` with arg 0: the bytes of the execution engine's connection; `NODE_EV_ENR`: a node record; `NODE_EV_API`: an `HttpRequest`; `NODE_EV_API_IDENTITY`: an `ApiIdentity`; `NODE_EV_ENVELOPE`: a `SignedExecutionPayloadEnvelope`'s SSZ bytes; `NODE_EV_PAYLOAD_ATTESTATION`: a `PayloadAttestationMessage`'s SSZ bytes; offset 24 |

### Rules

- `NODE_EV_TICK`: 24 bytes or more.
- An event with `bytes`: its ByteList's offset is 24 and its bytes end inside the event.
- `NODE_EV_WORK_DONE`: `NODE_EV_WORK_DONE_SIZE` bytes; offsets 16 to 71 are those of the work's `NodeAction`, `result` at `NodeEvent_result`, and a Checkpoint at `NodeEvent_checkpoint` for `LANTERN_NEED_TARGET_STATE`. For `NODE_WORK_SERVE`, and `NODE_WORK_NEW_PAYLOAD` and `NODE_WORK_FORKCHOICE` of `LANTERN_VALID`, a ByteList of the chunk or request at `NodeEvent_chunk`, offset 24, inside the event. For `NODE_WORK_BACKFILL`, the block's root at `NodeEvent_root`. For `NODE_WORK_GOSSIP` of a valid beacon_block and `NODE_WORK_SYNC_BLOCK`, its root at `NodeEvent_root` and its blob count at `NodeEvent_index`; of a valid blob_sidecar, its block root at `NodeEvent_root` and its index at `NodeEvent_index`; for `NODE_WORK_BLOB`, its block root at `NodeEvent_root`. For `NODE_WORK_API_SUBMIT` of `LANTERN_VALID`, its records (lantern_node_run) in a ByteList at `NodeEvent_chunk`, offset 24, inside the event, and their count at `NodeEvent_index`. For `NODE_WORK_GOSSIP` of a local message of `LANTERN_VALID`, its bytes in a ByteList at `NodeEvent_chunk`, offset 24, inside the event.
- `NODE_EV_P2P`: a libp2p shell result `Event` from 16, its size a multiple of 8 inside the event; only with `p2p`.
- `NODE_EV_ENGINE`: arg 0 or 1; with 0, the event has `bytes`; only with `NODE_FLAG_ENGINE`.
- `NODE_EV_BUILDER` (15): arg a builder call, + 256 for the failure bit; without it, the event has `bytes`, the builder's whole answer; only with `NODE_FLAG_BUILDER`.
- `NODE_EV_ENR`: has `bytes`; only with `p2p`.
- `NODE_EV_DB_ARCHIVE` (16): `NODE_EV_DB_ARCHIVE_SIZE` (112) bytes; 16 a state segment, 24 an offset, 32 the `DbRecord` the shell wrote at that offset, of kind 0 when it wrote none; only with `NODE_FLAG_DB`.
- `NODE_EV_PAYLOAD_STATUS` is `LANTERN_INVALID_EVENT` in this version: the answers come in `NODE_EV_ENGINE`.
- `NODE_EV_API`: `arg` the connection, not 0; `bytes` an `HttpRequest` of lantern_http_request, of `LANTERN_OK` or `LANTERN_INVALID_HTTP`: its `size` the ByteList's count, at least `HTTP_REQUEST_FIXED` and a multiple of 8; with `status` 0, each of its parts inside it.
- `NODE_EV_API_IDENTITY`: `bytes` an `ApiIdentity` of `API_IDENTITY_SIZE` bytes, each text's length at most its room and its bytes as the type says.
- `NODE_EV_API_SENT`, `NODE_EV_API_CLOSED`: 24 bytes or more; `arg` the connection.
- `NODE_EV_ENVELOPE` (17) and `NODE_EV_PAYLOAD_ATTESTATION` (18), gloas: the event has `bytes`.
- `NODE_EV_WORK_DONE` of `NODE_WORK_API_CHUNK` with `LANTERN_VALID`: at `NodeEvent_api` (`NodeEvent_chunk`) the entry's `sent`, at + 8 its `flags`, at + 16 its `JsonCursor`, after the chunk; at `NodeEvent_api_bytes` (`NodeEvent_api` + 616) a ByteList of the chunk's bytes, offset 24, inside the event.

## Type `NodeActions`

The actions of one step: a ByteList whose bytes are `NodeAction` entries one after another.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `offset` | u64 | Where the bytes start |
| 16 | `count` | u64 | The bytes in use |

### Rules

- The step adds its actions after the `count` bytes.

## Type `NodeAction`

One action of a step.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the action, a multiple of 8 |
| 8 | `kind` | u64 | `NODE_ACT_*` |
| 16 | `work_kind` or `id` | u64 | `NODE_ACT_WORK`: `NODE_WORK_*`; else the id |
| 24 | `state_a` or `bytes` | u64 or ByteList | `NODE_ACT_WORK`: a `BufferId`; `NODE_ACT_STATE_COPY`: the new id; `NODE_ACT_BYTES_PUT`: the bytes, offset 24 |
| 32 | `state_b` | u64 | `NODE_ACT_WORK`: a `BufferId` |
| 40 | `state_c` | u64 | `NODE_ACT_WORK`: a `BufferId` |
| 48 | `data` | u64 | `NODE_ACT_WORK`: a `BufferId` of bytes, or for a SERVE, API_ENCODE or API_CHUNK a `NODE_DB_REF` |
| 56 | `target` | u64 | `NODE_ACT_WORK`: a `NodeBlock` index (also of a SYNC_BLOCK and an IMPORT_ENVELOPE), a `NodeCheckpoint` index, a `NodeBlob` index, a stream Handle, a message Handle, or the connection of an API_ENCODE or API_CHUNK |
| 64 | `arg` | u64 | `NODE_ACT_WORK`: `is_from_block` of an attestation, the epoch of a checkpoint, the protocol version + 256 * the method of a SERVE, topic + 256 * subnet of a GOSSIP, the JSON-RPC id of a NEW_PAYLOAD or FORKCHOICE, the payload status of an IMPORT_ENVELOPE, the slot of a SLOTS, the fork of an UPGRADE, or the `NodeApi` index of an API_CHUNK |

### Rules

- `NODE_ACT_BYTES_PUT`: keep the ByteList at 24 as the bytes of the id at 16.
- `NODE_ACT_BYTES_NEW`: keep a new ByteList of the size at 24 (offset 24, length the size less 24, every byte after the header zero) as the bytes of the id at 16. Works may write those bytes.
- `NODE_ACT_STATE_COPY`: copy the state of the id at 16 as the id at 24.
- `NODE_ACT_STATE_FREE`, `NODE_ACT_BYTES_FREE`: free the id at 16.
- `NODE_ACT_WORK`: `NODE_ACT_WORK_SIZE` bytes; call lantern_node_run.
- `NODE_ACT_P2P_LIST`: a ByteList of libp2p `Action` values from 16, offset 24; do its DIAL, ADOPT, REFUSE, SEND, CLOSE and SEND_DATAGRAM in order, and skip the others.
- `NODE_ACT_DISCV5`: a ByteList at 24, offset 24, of asm-discv5 events: pass them to discv5_step.
- `NODE_ACT_DB_APPEND` (`NODE_ACT_DB_APPEND_SIZE`, 128 bytes): 16 a `BufferId` of bytes, 24 a segment's number, 32 1 for a sidecar segment and 0 for a block segment, 40 an offset, 48 a `DbRecord`. Write the record at the offset of the segment file, its end: the `DbRecord`, the bytes, and zero bytes to a multiple of 8. The first record of a segment that a run writes truncates the file to its offset first, so a torn end or an older run's records go.
- `NODE_ACT_DB_STATE` (`NODE_ACT_DB_STATE_SIZE`, 56 bytes): 16 the `BufferId` of a finalized block's post-state, 24 the `BufferId` of the block's SSZ bytes, 32 its slot, 40 `custody_count`, 48 `custody_slot`. The shell may keep them, so that a later start has an anchor whose blocks the `Db` holds.
- `NODE_ACT_DB_ARCHIVE` (17, `NODE_ACT_DB_ARCHIVE_SIZE`, 120 bytes): 16 the `BufferId` of a state, 24 a state segment's number, 32 an offset, 40 a `DbRecord` with `bytes` and `length` 0. Write the state's record at the offset of the state segment's file, its end: its bytes are lantern_node_state_bytes of the fork of the state's slot, at offset 0, else the diff of them against the segment's full state (lantern_db_state_diff with the record at offset 0, db.md); the `DbRecord` with the ByteList header and `length` of those bytes, the bytes, and zero bytes to a multiple of 8. The first record of a segment that a run writes truncates the file to its offset first. Then a `NODE_EV_DB_ARCHIVE` of the segment, the offset and the record, or of kind 0 when it could not.
- `NODE_ACT_DB_DROP` (`NODE_ACT_DB_DROP_SIZE`, 32 bytes): 16 a segment, 24 1 for a sidecar segment, else 0. The shell deletes the segment's file; a later record of that segment starts a new file.
- `NODE_ACT_BYTES_JOIN` (18): 16 a new id, 24 a count, then that many ids, 8 bytes each: keep a ByteList whose bytes are the ByteLists of those ids one after another, each at a multiple of 8, as `NODE_ACT_BYTES_PUT` keeps bytes; with no room for them, a ByteList of no bytes.
- `NODE_ACT_BUILDER` (16): 16 a builder call, 24 a ByteList of an HTTP request (offset 24). The shell opens a new connection to the builder, writes the bytes, and reads to the connection's end (the request has `Connection: close`), then passes the bytes it read in a `NODE_EV_BUILDER` of the call; a connection that fails before it reads any byte gives a `NODE_EV_BUILDER` with the failure bit.
- A `NODE_DB_REF` is a `BufferId` with bit 63 set: bit 62 set for a sidecar segment, bit 61 for a state segment, the segment's number in bits 44 to 60, and the offset of a record in bits 0 to 43. As the `data` of a SERVE, API_ENCODE, API_CHUNK, REPLAY or ARCHIVE_LOAD work, or the `state_b` of an ARCHIVE_LOAD work, it names the SSZ bytes of that record: the shell gives lantern_node_run the record's ByteList at its byte 56, in place in the segment's memory.
- `NODE_ACT_API_SEND`: 16 the connection, 24 `last`, 1 when the bytes end the answer, else 0; a ByteList at 32, offset 24: write its bytes to the connection, after those before. The shell reads the next request of the connection after the bytes of `last` 1.
- `NODE_ACT_API_CLOSE` (`NODE_ACT_API_CLOSE_SIZE`, 24 bytes): 16 the connection: close it once its bytes are written.
- `NODE_ACT_STATE_BYTES` (`NODE_ACT_STATE_BYTES_SIZE`, 32 bytes): 16 the id of a state, 24 a new id: keep lantern_node_state_bytes of the fork of the state's slot as the bytes of the new id, a ByteList as `NODE_ACT_BYTES_PUT` keeps one. With no room for them, keep a ByteList of no bytes.
- An API action of a connection that closed is dropped.
- `NODE_ACT_ENGINE`: a ByteList at 24, offset 24: write its bytes to the connection to the execution engine, opening one when there is none, and pass what the engine sends in `NODE_EV_ENGINE` events; a connection that fails or closes before an answer is a `NODE_EV_ENGINE` with arg 1.

## Type `BufferId`

The name of a beacon state or a stored byte string that the shell holds: a u64 the node gives.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `id` | u64 | From 1; 0 names none |

### Rules

- The shell owns every buffer, and maps each id to its buffer.
- A state's slot is the u64 at `NODE_STATE_SLOT` of its value in every fork.

## Test vectors

- The fork_choice files of [fork-choice.md](fork-choice.md#test-vectors), a second time, through the node: each case reports a second time with ` (node)` after its name.
  - The runner plays the shell: a table of `BufferId` to buffer, the actions of each step in order, each `NODE_ACT_WORK` run when it comes, its event to the next step, until a step gives no work.
  - Its config sets the epoch of each fork up to the runner's fork to 0 and of each later fork to 2^64 - 1.
  - Each step of the case is events: `tick` a `NODE_EV_TICK`, `block` a `NODE_EV_BLOCK` with the block's data availability, `attestation` a `NODE_EV_ATTESTATION`, `attester_slashing` a `NODE_EV_ATTESTER_SLASHING`, `pow_block` a `NODE_EV_POW_BLOCK`.
  - A valid block's attestations and attester slashings go to fork choice through the node's own works; the runner sends none.
  - A valid block must be `NODE_BLOCK_IMPORTED`, an invalid block must not. An attestation or slashing is valid when the result of its last work is `LANTERN_VALID`.
  - The checks read the store, the node's `head_root`, and the post-state the node keeps for the head.
  - After the steps of each event, the store's first node must be the root of its finalized checkpoint: the node pruned it.
  - The sidecar drop (drop_check): a node with `NODE_FLAG_DB` and a `Db` of three segments of slots, with a block and a sidecar in the first segment and a block in the last, at a store's slot past them and windows of 0 epochs, must give a `NODE_ACT_DB_DROP` of sidecar segments 0 and 1 and no other, `sidecar_floor` the first slot of segment 2, and an index with no sidecar below it and the same blocks.
  - Every second node the runner starts has `NODE_FLAG_DB`. Each `NODE_ACT_DB_STATE` must name a state of its slot and a buffer of bytes; lantern_node_state_bytes of the state and the block's message, as the two ByteLists of lantern_node_anchor_block, must give a state and a block of their roots, and with another `state_root` `LANTERN_INVALID_ANCHOR`. After the case, a new node of the same start given the segments with lantern_node_db_scan must take every record and hold the same index, the same segments to append to, and `db_next_slot` past the index's last block.
  - The runner's nodes with `NODE_FLAG_DB` have `archive_slots` `SLOTS_PER_EPOCH`. Each `NODE_ACT_DB_ARCHIVE` must be at its state segment's end, of a state of the record's slot, of offset 0 with kind `DB_STATE` or above with `DB_STATE_DIFF`; the runner writes its record as the shell does, and answers each with a `NODE_EV_DB_ARCHIVE`. So the checks of getStateRoot below F's slot replay from state records, full and diffs.
  - The runner's nodes with `NODE_FLAG_DB`: The runner keeps its segments in memory: each `NODE_ACT_DB_APPEND` must be at its segment's end, of the length of the bytes of its id, with the ByteList header of those bytes, and of a slot of its segment; a SERVE of a `NODE_DB_REF` gets the record's ByteList in place in the segment. A block or sidecar in the node's `Db` counts as imported or held in the checks below.
  - From bellatrix on, the node has `NODE_FLAG_ENGINE`, and the runner is its execution engine too. It answers each `NODE_ACT_ENGINE` request with an HTTP/1.1 response in two `NODE_EV_ENGINE` events: engine_newPayload of a `blockHash`, and engine_forkchoiceUpdated of a `headBlockHash`, with the `payloadStatus` of the case's last `payload_status` step of that hash, else `VALID` with that hash as `latestValidHash`. The request must carry a JWT of the node's secret.
  - Cases with `payload_status` steps run in node mode from bellatrix on, through the node's execution engine calls; before bellatrix only directly.
  - A non-zero status of lantern_node_step or lantern_node_run must leave the node, the store and the work's state byte for byte unchanged.
  - Before each `attester_slashing` step in node mode, a `NODE_WORK_ATTESTER_SLASHING` of its bytes with no `state_a` must give `LANTERN_OK`, the result `LANTERN_NEED_JUSTIFIED_STATE`, and leave the node and the store unchanged.
  - After each lantern_node_step in node mode, with `head_due` 0 and the store's slot at `head_slot`: `head_root` must be lantern_get_head of the store, as no store write was missed.
  - After each lantern_node_step in node mode, at each change of `head_root`: `metrics.reorgs` must take 1 when get_ancestor of the store (fork-choice.md) of the new head at the old head's slot is not the old head, else stay; the runner walks the store's `BlockNode` entries by `parent_root`, and takes the node's count when either head is out of the store or the walk has a gap. Between changes it must stay.
  - After each lantern_node_step, each part of the node must hold at most the entries of its `NodeRoom` capacity, as lantern_node_copy needs.
- After the sync of a fork_choice case's chain (fc_sync_check), a new node dials a peer whose Status has another `fork_digest`: the node must drop the peer.
- Backfill (fc_backfill_check, after fc_sync_check, for a case whose chain has two blocks or more), and in fulu a second time with the peer's Status `earliest_available_slot` the slot of the chain's last block: a new node with `NODE_FLAG_DB` starts from the post-state and the block of the chain's last block, as a checkpoint start does, at the case's last tick, and gets a peer whose Status head is that block. The peer answers each BeaconBlocksByRange with the chain's blocks of the range, the anchor block of the case included. Each block of the chain from the last down to the case anchor's child must reach the `Db` with its root, each with the sidecars of the case (the peer answers BlobSidecarsByRange and DataColumnSidecarsByRange too), and `backfill_slot` and `earliest_slot` must be the lowest of them; then getBlockHeaders of the slot of each block below the anchor, and of the root of each block below the anchor's parent as `parent_root`, must answer the `Db`'s block alone, as beacon-api.md gives it. Run again with the signature of one block changed: that block and those below it must not reach the `Db`. In the fulu run of the later `earliest_available_slot`: the backfill's block request goes to that peer, no DataColumnSidecarsByRange of it may start below that slot, and no block with column sidecars may reach the `Db` once the request is weighed; then the peer's Status gives 0, and a tick half an epoch later (the Status refresh), then, once the backfill's request of that tick is weighed, one `NODE_STATUS_MS` later must bring the chain into the `Db` with its sidecars.
- Every second pair of nodes the runner starts has `NODE_FLAG_FEW_STATES`; each `NODE_WORK_REPLAY` must give `LANTERN_VALID`; the runner counts them in a NOTE.
- The first case of each fork_choice get_head file before fulu, a third time, as ` (subscribe)`: a node whose config has the fork after the runner's at epoch 3, beside the runner's peer. At epoch 0 the peer must see the node join the topics of the runner's fork and no more; at epoch 1 those of the next fork too (from electra, the column subnets of the node's `columns`); at the fork, no change; at epoch 5 the node must leave the first ones, and no more.
- The transition/core files of [fork-upgrades.md](fork-upgrades.md#test-vectors), a second time, through the node, as the fork_choice files are: each case reports a second time with ` (node)` after its name.
  - The node's anchor is lantern_node_anchor of the fork before, of the case's `pre`; its config sets each fork before the runner's to 0 and the runner's fork to the case's `fork_epoch`. A `pre` that lantern_node_anchor refuses runs only directly.
  - Each block of the case goes in a `NODE_EV_BLOCK` after a `NODE_EV_TICK` of its slot. Each must be `NODE_BLOCK_IMPORTED`, the head must be the last block, and the post-state the node keeps for it must be the case's `post`.
  - Every second block (the second, the fourth, ...) goes in after a `NODE_EV_TICK` 300 ms before its slot instead, within `MAXIMUM_GOSSIP_CLOCK_DISPARITY`: it must be `NODE_BLOCK_WAITING`, then after a `NODE_EV_TICK` of its slot `NODE_BLOCK_IMPORTED`.
  - The node has no `NODE_FLAG_ENGINE`; the runner's shell grows a state with the copy of the fork of its slot: `state_a` of a `NODE_WORK_SLOTS`, `state_b` of a `NODE_WORK_UPGRADE`.
  - A `pre` past the slot of its latest block header is no anchor (get_forkchoice_store needs that block's post-state): such a case runs only directly.
  - Bellatrix: before a block of the new fork whose payload's `parent_hash` differs from the last one given, the runner gives the node, in two `NODE_EV_POW_BLOCK` events, a PowBlock of the payload's `parent_hash` with total difficulty `TERMINAL_TOTAL_DIFFICULTY` and its parent with one less, as the fork_choice files' `pow_block` steps do, so that validate_merge_block holds for the merge transition block; the case gives none.
- Each block of each fork_choice case: lantern_node_block_header of its SSZ bytes must give the slot, proposer_index, parent_root, state_root and signature of those bytes, and a header whose hash_tree_root is the block's.
- The anchor state of each fork_choice case: lantern_node_state_checkpoints must give its previous_justified_checkpoint, current_justified_checkpoint and finalized_checkpoint.
- The anchor of each fork_choice case: lantern_node_anchor of the case's `anchor_state` must give a state whose SSZ bytes are the case's `anchor_state` and a block whose SSZ bytes are the case's `anchor_block`, when that block has the default body; else `LANTERN_INVALID_ANCHOR`.
- Lantern's cases `<preset>-<fork>-node-p2p.bin` of altair to gloas, made by tests/generator/node.py with the pinned spec: an anchor state and block at the first slot of epoch 2, and the Status and MetaData the node answers.
  - The answers come from get_forkchoice_store, get_head and compute_fork_digest of the spec module, with each fork up to the case's at epoch 0 and each later fork at 2^64 - 1.
  - The runner plays the network between the node's libp2p state and a bare asm-libp2p peer, as tests/runner of asm-libp2p does. The peer dials the node and opens one stream for each request.
  - Status (v2 in fulu, v1 before) and MetaData (v3 in fulu, v2 before) must be the case's, the MetaData with the bits of the node's subnets as `attnets` and a `seq_number` above 0 with them; Ping must give 0; Goodbye must close with no answer.
  - The node's peer entry must hold the peer's ID and the Status it sent.
  - After each connection of the runner's network: getPeers, with no query, with `state` `connected`, with `state` `disconnected,connecting`, with each `direction`, and with both sets, must answer the peer as beacon-api.md gives it, with its connection's address (the peer's 10.0.0.1 and TCP port 40001 when the peer dials the node, the record's 10.0.0.2 and 9000 when the node dials it), or no peer; getPeer of its peer ID text must answer it, and of another, 404.
  - The node has `NODE_FLAG_DISCV5`: its `NODE_ACT_DISCV5` actions must set `eth2` to lantern_compute_enr_fork_id at the anchor's epoch, `attnets` to the bits of the node's subnets at that epoch (lantern_compute_subscribed_subnets of its node ID), from altair `syncnets` to 1 zero byte (no sync subscription yet), in fulu `cgc` to the node's custody group count and `nfd` to lantern_compute_next_fork_digest, and ask for a lookup.
  - The operation events: an eventstream of `proposer_slashing,attester_slashing` over HTTP/1.1, then from the peer a valid proposer slashing and a valid attester slashing of the anchor's validators (signed with the keys of the spec's test helpers), each Snappy compressed on its topic of the anchor's epoch. The stream's bytes must be its head, then the case's event text of each, each in one chunk.
  - The subscriptions (beacon-api.md): prepareBeaconCommitteeSubnet of an aggregator for the next slot on a subnet outside `attnets` must answer 200, and the peer must see the node join one topic; at the slot after that slot, leave one topic. From altair, prepareSyncCommitteeSubnets of index 0 to the next epoch must answer 200, and the peer must see the node join one topic, its `seq_number` one more, MetaData v2 with bit 0 of `syncnets`, and the record's `syncnets` 1; at that epoch, leave one topic, `seq_number` one more, the record's `syncnets` 0. In fulu, with the node's `proposers` room at least 10 entries (the app's `APP_PROPOSERS` is 4096), prepareBeaconProposer of the validators 0 to 9 of the anchor state, then the next epoch: `custody_count` must be get_validators_custody_requirement of their balances, `columns` those of max(`SAMPLES_PER_SLOT`, it) groups of get_custody_groups, with one SUBSCRIBE of each new subnet, `seq_number` one more, MetaData v3 and the record's `cgc` of it, and Status v2 `earliest_available_slot` the store's slot of the preparation, at which the node checks; three epochs on, with the preparations ended, `custody_count` must stay.
  - The open room: a new node with 8 entries in its peers part (spare room 1), 7 of them taken by peers with no connection: the peer dials it, and must get a `DISCONNECT` and no entry. With 6 of them taken, the peer must get an entry.
  - In fulu, the column dials: 8 entries, the open room full, and a column of `columns` held by one peer only (a short column). A `NODE_EV_ENR` of a record with `cgc` 0 must give no `DIAL`, and one with `cgc` `NUMBER_OF_CUSTODY_GROUPS` must give a `DIAL`, with `dialing` 1 more.
  - In fulu, a second holder of that column that does not serve the store's slot: with its `head_slot` + `SLOTS_PER_EPOCH` below the slot, then with its `earliest_slot` above it, the column stays short, and the record with `cgc` `NUMBER_OF_CUSTODY_GROUPS` must give a `DIAL` each time; with it serving the slot, the column is not short, and that record must give no `DIAL`.
  - After each step, no request of the node with no `NodeResponse` may have an `opened_ms` `NODE_REQUEST_MS` or more before `time_ms`.
  - The Status refresh: a peer with no connection, `NODE_PEER_STATUS` and a `status_ms`, the runner's peer's `status_ms` `NODE_STATUS_REFRESH` later: a tick `NODE_STATUS_REFRESH` - 1 ms after it must leave its `status_ms`; a tick at `NODE_STATUS_REFRESH` must make its `status_ms` the tick's time, by a Status request to it.
  - Then the runner's peer answers no Status: a tick `NODE_REQUEST_MS` on, so the node's requests open then go; with the peer's `status_ms` `NODE_STATUS_REFRESH` before that time, the node must hold the refresh's Status request to it (its `status_ms` and the request's `opened_ms` that time), and a tick `NODE_REQUEST_MS` later must give a `STREAM_RESET` of it.
  - In fulu, the spare peer: the 8 entries full, the runner's peer among them with `NODE_PEER_METADATA` and no custody, a short column, and a tick past `lookup_ms` + `NODE_LOOKUP_MS`: a lookup, and a `DISCONNECT` of the runner's peer. With every peer holding a column of `columns`: a lookup, and no `DISCONNECT`.
  - In fulu, the preferences of the epoch before the gloas fork (gloas p2p-interface.md, proposer_preferences), a case of its own (`next_epoch_ahead`) of the anchor and clock of the node-api case of them: a node whose config has the gloas fork at the case's `next_fork_epoch`, its store's too, its clock at the case's `time_ms`, opens an eventstream of `proposer_preferences`; then the peer sends the case's three preferences, each Snappy compressed on the topic proposer_preferences of compute_fork_digest of gloas at that epoch. The stream must have the events of the two valid ones, of version gloas, as the case's `prefs_events`.
- The `fork_choice-get_head` and `fork_choice-on_block` cases in node mode, after their steps: the runner opens the same network, and the node serves the chain of the case's last checked head, which the runner builds from the case's valid blocks by `parent_root`.
  - BeaconBlocksByRange v2 from the anchor's slot to the head's must give each block of the chain, in slot order.
  - BeaconBlocksByRoot v2 of the head, a root of no block, and the chain's first block must give the head and the first block.
  - Each chunk must have result 0, the block's SSZ bytes, and compute_fork_digest of the block's epoch as context bytes.
  - From altair, the light client methods: GetLightClientFinalityUpdate, GetLightClientOptimisticUpdate, GetLightClientBootstrap of the anchor's root, the chain's first block, its head and an unknown root, and LightClientUpdatesByRange from period 0 with a count of 200 and of 0. Each answer must be the chunks of the node's light client store (BufferId 2) as lantern_lc_read gives its objects: result 0, the context compute_fork_digest of the object's fork for the epoch of its first header's slot, and its bytes; the updates from the first period held to the first period of none, at most `MAX_REQUEST_LIGHT_CLIENT_UPDATES`; one chunk of result 3 with no payload where a single object is missing; no chunk for a range of none.
- The light client gossip, on nodes whose light client store is a copy of a light_client data_collection case's store at its end (light-client.md, Test vectors). For each topic, the update the runner expects: lantern_lc_read of the store, which goes when its `ForkDigest` (compute_fork_digest of its fork at the epoch of its attested slot) is the node's `fork_digest` and it is new for fields at 0.
  - Publish: the peer joins both topics; with the fields at 0, `lc_pending` 3 and `lc_due` 0, the peer must get each update that goes, on its topic, Snappy compressed, the node's fields must take its slots, and `lc_pending` must be 0.
  - Validation, on a second node with the finality topic early and on a third with the optimistic topic early, the fields at 0: on the early topic, the update with its last byte changed, then the update itself at its due time less `MAXIMUM_GOSSIP_CLOCK_DISPARITY` less 1 ms, must leave the fields at 0; on the other topic the update at its due time must set the topic's fields to its slots.
- The `fork_choice-get_head` and `fork_choice-on_block` cases a third time, over gossip: each case reports with ` (gossip)` after its name.
  - Only cases with no `payload_status` step whose valid blocks each have their own slot and come at or after the start of that slot.
  - The runner opens the same network. The node's topics must reach the peer.
  - Each valid block goes from the peer as a beacon_block message, Snappy compressed, on the topic of the block's epoch. The node must import it.
  - Each `NODE_WORK_GOSSIP` of a block or sidecar with a proposer state must name the state of the earlier such work of the same parent root and slot while that state is kept: one copy for each parent and slot.
  - An eventstream of `block_gossip,blob_sidecar,data_column_sidecar` over HTTP/1.1 is open before the steps. After each valid block and its sidecars go over gossip, the stream must have the events of them in order, each in one chunk: the block's, then each sidecar's, the runner's texts from the case's bytes (beacon-api.md).
  - Each valid attester slashing goes from the peer on the attester_slashing topic of the last tick's epoch. One the node does not apply goes again as a `NODE_EV_ATTESTER_SLASHING`. A case with valid attester slashings must apply one over gossip.
  - Each valid attestation goes from the peer first as a `SignedAggregateAndProof` on the beacon_aggregate_and_proof topic of the last tick's epoch: its first attester aggregates it, signed with the pyspec test keys (validator i has the secret key i + 1); from electra, only an attestation of one committee. The vote the node applies from it must be valid. One the node does not apply goes again as a `NODE_EV_ATTESTATION`. The runner counts both in a NOTE.
  - The other steps go as in node mode; the checks must hold.
- The same cases in node mode, after the serving check: a new node at the case's anchor, at the case's last tick, syncs the chain of the last checked head.
  - The runner's peer has a secp256k1 key. The node gets a `NODE_EV_ENR` of the peer's record, made with asm-discv5 from that key, with an `ip`, a `tcp` port and the `eth2` of lantern_compute_enr_fork_id at the case's epoch. The node must dial the peer and send its Status; the peer answers with a Status whose head is the chain's last block, and answers each BeaconBlocksByRange request of the node with the chain's blocks in the range.
  - The node's room: 8192 request bytes a stream, and 8 `NodeResponse` entries of 2^18 bytes. Each request of the node but Status and GetMetaData must hold a `NodeResponse` while its response is read.
  - On the first sync, before the peer in the node's peers part, a peer with the same Status whose handle works no more (the peer's slot, a later generation), with `NODE_PEER_METADATA` and no custody: each request to it ends in `STREAM_FAILED`. Before both, with `sync_peer` at it, a peer with the same Status but an `earliest_slot` past the chain, `NODE_PEER_METADATA` and every column: it serves no slot of the chain, so after each step `sync_peer` may not be 1 (a BeaconBlocksByRange to it; a request to an entry with no connection fails within its step). The node must ask the next peer, and ask again the slots of a request that failed (`sync_peer`, `sync_slot`). On that sync, the peer's first BeaconBlocksByRange answer of three blocks or more leaves out its second block, and its next answer of two blocks or more holds its first block only: the node must start its next request after the last block it got, and ask again from its head for a block whose parent it lacks (the gap rule). Before those, the peer gives no answer to its first BeaconBlocksByRange: after a tick `NODE_REQUEST_MS` later, the node must reset that stream and ask again. From bellatrix on, on that sync the runner's execution engine answers each engine_forkchoiceUpdated with no payload attributes with the error `-38006`, Too deep reorg, as Geth does past its reorg limit: the node must still import the chain with no later slot.
  - It answers each BlobSidecarsByRange request with the sidecars of the case's `node-blobs` case of the chain's blocks in the range, in (slot, index) order, with compute_fork_digest of the slot's epoch as context bytes.
  - Each block of the chain must be `NODE_BLOCK_IMPORTED`, and the node's `head_root` must be the chain's last block.
  - Each sidecar it sent must be a `NODE_BLOB_VALID` entry of the node.
  - Then the node serves them: BlobSidecarsByRange v1 from the anchor's slot to the head's must give each sidecar of the chain in (slot, index) order; BlobSidecarsByRoot v1 of the chain's sidecars from the last block to the first, with an identifier of no sidecar among them, must give those sidecars in that order. Each chunk must have result 0, the sidecar's SSZ bytes, and compute_fork_digest of its slot's epoch as context bytes.
  - Then, through the Beacon API, getBlobSidecars of the root of each block of the chain with sidecars must answer, as SSZ, its sidecars one after another; as JSON, items that lantern_json_decode of `BlobSidecar` gives as those sidecars; with `indices` of its first and last sidecar, as SSZ, those two.
  - And getBlobs of the root of each such block must answer, as SSZ, the `blob` of each of its sidecars one after another; as JSON, `data` items whose hex gives those blobs; with `versioned_hashes` of the commitments of its first and last sidecar, as SSZ, those two blobs.
  - A case with sidecars syncs again with a new node and no sidecars in the answers: no block of the chain with blob commitments, and no later one, may be `NODE_BLOCK_IMPORTED`.
  - In fulu, the node's `node_id` is the node ID of the peer's key, so its columns hold the peer's custody columns of any custody group count. The peer answers each GetMetaData v3 request with `custody_group_count` `NUMBER_OF_CUSTODY_GROUPS`, and each DataColumnSidecarsByRange request with the column sidecars of the case's `columns` steps of the chain's blocks in the range and of the request's columns, in (slot, index) order, with compute_fork_digest of the slot's epoch as context bytes. Each such request must ask for the node's columns, in ascending order.
  - Each column sidecar it sent must be a `NODE_BLOB_VALID` entry of the node.
  - Then the node serves them: DataColumnSidecarsByRange v1 of every column from the anchor's slot to the head's must give each of those sidecars in (slot, index) order; DataColumnSidecarsByRoot v1 of the chain's blocks from the last to the first, each with the node's columns and one column it does not sample, then an identifier of a root of no block, must give those sidecars in that order. Each chunk must have result 0, the sidecar's SSZ bytes, and compute_fork_digest of its slot's epoch as context bytes.
  - Then, through the Beacon API, getDebugDataColumnSidecars of the root of each block of the chain with columns must answer, as SSZ, its sidecars of the node's columns one after another; as JSON, items that lantern_json_decode of `DataColumnSidecar` gives as those sidecars; with `indices` of the first and last of them, as SSZ, those two.
  - getBlobs of the root of each block of the chain with columns must answer 404: the node holds fewer than half of the columns.
  - A fulu case with column sidecars syncs again with a new node with `NODE_FLAG_SUPERNODE`. Each DataColumnSidecarsByRange of the node must ask for every column, in ascending order, and each block of the chain must be `NODE_BLOCK_IMPORTED`. getNetworkIdentity must give `custody_group_count` `NUMBER_OF_CUSTODY_GROUPS`. getBlobs of the root of each block of the chain with columns must answer, as SSZ, a blob for each of the sidecars' `kzg_commitments`, whose crypto_kzg_blob_to_kzg_commitment of asm-crypto gives that commitment; as JSON, `data` items whose hex gives those blobs; with `versioned_hashes` of its first and last commitments, as SSZ, those two blobs.
  - Then a supernode once more, at a time one slot later, with the peer's DataColumnSidecarsByRange answers holding the even columns only (each of the node's requests asks for every column, or the odd ones only: a retry): the node must rebuild the others (the reconstruction, above), each block of the chain must be `NODE_BLOCK_IMPORTED`, and the node's odd column sidecars must be the case's byte for byte.
  - A fulu case with column sidecars syncs again with a new node and a peer whose MetaData gives `CUSTODY_REQUIREMENT` custody groups and whose answers hold no sidecars: each DataColumnSidecarsByRange of the node must ask for the columns of get_custody_groups(the peer's node ID, `CUSTODY_REQUIREMENT`), in ascending order, and no block of the chain with blob commitments, and no later one, may be `NODE_BLOCK_IMPORTED`.
  - A case with sidecars syncs again with a new node and a peer whose answers hold no sidecars until the first block with them waits for them (in fulu, a peer of every custody group). Then its answers hold them, and the node gets a tick of a slot later, at least `NODE_SIDECAR_RETRY_MS`: the node must ask for them again (the sidecar retry), import each block of the chain, and pass the checks of the first sync.
  - A fulu case with column sidecars syncs again the same way, with a peer of every custody group whose answers leave out the lowest column of `columns` until the first block with sidecars waits. Until then each DataColumnSidecarsByRange must ask for every column of `columns`, or that column only (a retry). Then a tick `NODE_SIDECAR_RETRY_MS` later: each DataColumnSidecarsByRange must ask for that column only, and the peer's answers hold the other columns of `columns` too, copies of those the node holds. The node must import each block of the chain, and each `NodeBlob` entry must be `NODE_BLOB_VALID`, at most one of a root and index, or `NODE_BLOB_FREE`.
- Lantern's cases `<preset>-<fork>-node-api.bin` of altair to gloas, made by tests/generator/node.py with the pinned spec: the anchor of the `p2p` cases, an `ApiIdentity`, a time, and requests with the response of each, written by the rules of [lantern_node_api_event](beacon-api.md#function-lantern_node_api_event) from the spec's values.
  - The runner gives the node a `NODE_EV_TICK` of the time and a `NODE_EV_API_IDENTITY`, then each request on its own connection: lantern_http_request with `head_max` 16384 and `body_max` 1048576, then a `NODE_EV_API` of its `HttpRequest`, of `LANTERN_OK` or `LANTERN_INVALID_HTTP`; it plays the shell until the node settles.
  - The bytes of the connection's `NODE_ACT_API_SEND` actions must be the case's response, the last with `last` 1 and no other; the connection must get one `NODE_ACT_API_CLOSE` after them when the case says it closes, else none.
  - Requests: each operation the node answers; the head by `head` and by its root, and another root (404); produceBlockV3 of the head's slot, and publishBlockV2 and publishBlindedBlockV2 with no body (400, or 503 while syncing); each other operation (501); route faults (400, 404, 405 with `Allow`, 406, 414, 415); faulty requests (400, 413, 431, 501, 505); `Connection: close`; HTTP/1.0 with and without `keep-alive`; getHealth with `syncing_status`; getStateV2 of `head` as JSON and as SSZ, over HTTP/1.1 and HTTP/1.0; getBlockV2 of `head`, whose anchor block has no bytes (404).
  - The runner keeps each id of a `NODE_ACT_STATE_BYTES`, with lantern_node_state_bytes of the fork of the state's slot, and gives a `NODE_EV_API_SENT` of the connection after each `NODE_ACT_API_SEND` with `last` 0.
  - Each request runs twice: with an event of `NodeEvent_api_bytes` + 24 + `NODE_API_CHUNK` bytes for each `NODE_WORK_API_CHUNK`, then with 2048 bytes after the chunk's ByteList header, or a 512th of the case's response when that is more, so that a large answer goes in some hundreds of chunks.
  - A response with `Transfer-Encoding: chunked` counts as the response with `Content-Length` of its chunks' bytes in place of that field and those bytes as its body; its chunks must keep RFC 9112 section 7.1. A JSON response over HTTP/1.0 with neither field counts as the response with `Content-Length` of its bytes after `Eth-Consensus-Version`, or after `Content-Type` with no `Eth-Consensus-Version`, and the connection must get a `NODE_ACT_API_CLOSE`.
  - After each answer the node must hold no `NodeApi` entry, each id of a `NODE_ACT_STATE_BYTES` must have had its `NODE_ACT_BYTES_FREE`, and the runner must hold the buffers it held before the request, and those the pool and `gossip_states` took.
  - eventstream of `head,block,finalized_checkpoint` over HTTP/1.1, with and without `Connection: close`, and of `block` over HTTP/1.0, with and without `keep-alive`, and a topic of no name (400). For the two streams, the case's `streams` byte of the request is 1: the sends must be the head with `last` 0 and no close; then the runner gives a `NODE_EV_API_CLOSED` of the connection, and the node must hold no `NodeApi` entry.
  - The pools, in the case of the anchor at epoch EPOCHS_PER_HISTORICAL_VECTOR + 6 (past `SHARD_COMMITTEE_PERIOD`), with 4 x SLOTS_PER_EPOCH - 8 active validators more (committees of two members or more), whose validators have the keys of the spec's test helpers and some the BLS withdrawal credentials of other keys of them: submitPoolVoluntaryExit of a valid exit, of it again (seen: 200), of one with another key's signature (400) and of a body of no exit (400); submitPoolProposerSlashings of a valid slashing and of one of two equal headers (400); submitPoolAttesterSlashingsV2 of a valid slashing, and with a fork of another `AttesterSlashing` type (400); submitPoolBLSToExecutionChange of three changes whose second has another key's signature (400, its failure), and of a list with an item of no change (400); submitPoolAttestationsV2 of two valid attestations of the committees of the slots after the anchor's, of one of them again (seen: 200), of two whose first has another key's signature (400, its failure), with a fork of the other attestation type (400), of a list of no attestation (400), and as SSZ of one of another slot and committee; then the five pool GETs, each over HTTP/1.1 and HTTP/1.0, and getPoolAttestationsV2 with `slot`, with `committee_index`, with both, and with a slot of none; getAggregatedAttestationV2 of the first attestation's data (two attestations or more, so crypto_bls_aggregate adds signatures) over HTTP/1.1, HTTP/1.0 and as SSZ, of another root (404), of a slot of none (404), and while the runner holds every node of the store `NOT_VALIDATED` (503; the case's `syncing` byte of the request, bit 1); publishAggregateAndProofsV2 of that aggregate by an aggregator of its committee, of it again (seen: 200), of one signed with another key (400, its failure), with a fork of the other type (400), of a list of no aggregate (400), and as SSZ of the aggregate of an attestation of another slot; from altair, submitPoolSyncCommitteeSignatures of messages of the store's slot for the head by members of the head state's sync committee: two valid, one again (seen: 200), one with another key's signature and a valid one (400, its failure), one of a validator outside the committee (400), of no message (400); produceSyncCommitteeContribution of the subcommittee of the first message's first subnet over HTTP/1.1 and HTTP/1.0, of another root (404), of a slot of none (404), with `NOT_VALIDATED` nodes (503), of a subcommittee index of `SYNC_COMMITTEE_SUBNET_COUNT` (400); publishContributionAndProofs of that contribution by an aggregator of its subcommittee, signed with another key (400, its failure), valid, again (seen: 200), of no contribution (400); prepareBeaconCommitteeSubnet of an aggregator and another, of none (200), of a committee index not below `committees_at_slot`, of `committees_at_slot` 0 and above `MAX_COMMITTEES_PER_SLOT`, of an item of no subscription (400); from altair prepareSyncCommitteeSubnets of indices 0 and SYNC_COMMITTEE_SIZE - 1 (200), of an index of SYNC_COMMITTEE_SIZE (400), of an item of no subscription (400); in the other cases, with an empty pool, 404. The answers come from the gossip validation of the spec module, with a `Seen` the case's requests fill in order, as each request runs twice (the two rooms of the runner). The runner gives the store the node's fork epochs, as the spec module has them, and after each answer holds no other buffers than those of the operations the pool took.
  - From gloas, getPoolPayloadAttestations, in a case of the anchor at epoch 2 with 8 x SLOTS_PER_EPOCH - 8 active validators more (a PTC of four members or more), its time 200 ms after the start of the anchor's slot: of an empty pool; submitPayloadAttestationMessages of four messages of the anchor's block by members of get_ptc(the head's post-state, its slot), of three data (`payload_present` and `blob_data_available` true and true for two, false and false for one, true and false for one), each valid by the spec module's gossip validation, and of them again (seen: 200); then over HTTP/1.1 and HTTP/1.0, with the anchor's slot, with a slot of none, as SSZ, as SSZ with a slot of none, and with an `Accept` of neither type (JSON). Its items: the spec's `PayloadAttestation` of each data, with the bit of each position of its members and the aggregate of a signature for each bit, which is_valid_indexed_payload_attestation of the spec module verifies, in beacon-api.md's order.
  - From gloas, in that case: getPtcDuties of each epoch from the anchor's epoch - 1 to the store's epoch + 2 with each validator index, two past the validator count and two indices twice; no body, an empty array, a public key, over HTTP/1.0, and one while the runner holds `NODE_FLAG_SYNCING`. Its items: get_ptc_assignment of the spec module in the state of the epoch's first slot, as getAttesterDuties' get_committee_assignment.
  - From gloas, in that case: producePayloadAttestationData of the anchor's slot - 1, slot and slot + 1, of the slot in SSZ, over HTTP/1.0, and one while the runner holds `NODE_FLAG_SYNCING`. The anchor's block is the head: `payload_present` false and `blob_data_available` true.
  - Before gloas, in the other api cases: getPtcDuties and producePayloadAttestationData of `api_route.base` answer 400.
  - From gloas, the local messages (lantern_node_step, Local messages), in a case of the anchor at epoch 2, its time 200 ms after the start of the first slot of the next epoch: submitProposerPreferences of preferences of three proposal slots of the epoch after, with the anchor as dependent root, the second by another validator than the slot's proposer (400, its failure), as SSZ of one (200), of none (200), of a body of no JSON (400), and with a fork of fulu (400); publishExecutionPayloadBid of a bid on the anchor of the clock's slot with an `execution_payment` (rejected: 400) as JSON and as SSZ, and of one two slots past the next (ignored: 200). Then getProposerPreferences of the valid preferences the pool keeps, in the order it took them: over HTTP/1.1 and HTTP/1.0, of a slot, of the rejected one's slot (none), of the anchor as `dependent_root`, of another root (none), of both a slot and the root, as SSZ, and as SSZ of none. The answers come from the spec module's gossip validation, with a `Seen` the requests fill.
  - In fulu, the preferences of the epoch before the gloas fork (gloas p2p-interface.md, proposer_preferences), in a case as the one above whose config has the gloas fork two epochs past the anchor's: submitProposerPreferences of a `consensus_version` of gloas of preferences of the gloas type of three proposal slots of the fork's first epoch, the second by another validator than the slot's proposer (400, its failure), and with a fork of fulu (400); then getProposerPreferences of the two valid ones, of version gloas, and their proposer_preferences events, of version gloas. The answers come from gloas validate_proposer_preferences_gossip with the fulu store, its get_head and process_slots those of fulu.
  - getProposerDuties: the epochs from the anchor's epoch - 1 to the epoch of the store's slot + 2, and one while the runner holds `NODE_FLAG_SYNCING` (the case's `syncing` byte of the request, bit 0); in a third case, an anchor at slot 0, the epochs 0 to 2.
  - produceAttestationData: each slot from the anchor's - 1 to the store's + 1 with `committee_index` 1, one with `committee_index` 2^64 - 1, as SSZ, over HTTP/1.0, and one while the runner holds `NODE_FLAG_SYNCING`.
  - getAttesterDuties: the epochs from the anchor's epoch - 1 to the epoch of the store's slot + 2 with indices of active and inactive validators, one past the validator count and one twice; no body, an empty array, a public key, over HTTP/1.0, and one while the runner holds `NODE_FLAG_SYNCING`.
  - getSyncCommitteeDuties: epoch 0, the anchor's epoch - 1 and epoch, the epoch of the store's slot and the next, those epochs + `EPOCHS_PER_SYNC_COMMITTEE_PERIOD`, and the store's + 2 periods (400), each with every validator index and two past the count; some indices, no body, an empty array, a public key, over HTTP/1.0, and one while the runner holds `NODE_FLAG_SYNCING`.
  - getEpochCommittees: of `head` with no query, each `epoch` from the state's epoch - 1 to its epoch + 2, a `slot` of the epoch and one of another, `index` 0 and 1, a `slot` with an `index`, over HTTP/1.0, and with a `state_id` of `finalized`, of a slot and of a root; and in a second case, an anchor at epoch EPOCHS_PER_HISTORICAL_VECTOR + 6, the lowest epoch beacon-api.md takes and the one below it.
  - The six validator operations, of an anchor state with 8 more validators, one of each status but `active_ongoing`: each status and group of `status`; `id` items of indices and public keys, known, unknown and given twice; the bodies of the three POSTs; getStateValidator of an index and of a key, and of ones no validator has (404); the identities as SSZ; over HTTP/1.0 and with `Connection: close`; and with a `state_id` of a state root.
  - getStateBuilders, of that anchor state, with from gloas the four builders of the lookup requests below: no body; `{}`; `ids` of builder indices, of one past the count and 2^64 - 1, of a builder's public key, of an index given twice and of a validator's public key; `statuses` of one status and of two; `ids` with `statuses`; `ids` `[]` with `statuses` `null`; a `statuses` item of no builder status (400); bytes after the body (400); with `statuses` `pending`, of `finalized`, `genesis`, the anchor's slot + 1, the root of the state of that slot and another root; over HTTP/1.0; and with an SSZ `Accept`, a JSON answer. Before gloas each answers 400, or 404 for a state the node does not hold.
  - getSpec, getForkSchedule and getDepositContract, from the pinned config, presets and the spec module's constants, with the node's fork epochs; getSpec also over HTTP/1.0 and with `Connection: close`, and getForkSchedule over HTTP/1.0.
  - Lookup requests, the states from process_slots of the anchor state: getBlockRoot, getBlockHeader, getBlockV2, getBlockAttestationsV2, getBlindedBlock and getSignedExecutionPayloadEnvelope of `head`, `finalized`, `genesis`, the anchor's slot and the slots before and after it, the anchor's root and another root; getStateRoot, getStateFork and getStateFinalityCheckpoints of `head`, `finalized`, `justified`, `genesis`, the anchor's slot, each slot after it to the store's slot and the slot after that, the anchor state's root, the root of the state of the anchor's slot + 1, and another root; getStateV2 as JSON of `finalized` and of the anchor's slot + 2; getStateRandao, getEpochSyncCommittees and getProposerLookahead of `head`, `finalized`, `genesis`, another root, the root of the state of the anchor's slot + 1 and that slot, getProposerLookahead of `head` as SSZ, getStatePtc of those state ids, of `head` at the slots of the first epoch before get_ptc's window of its epoch, the second slot of that window, a slot of its epoch, the last and first slots in and past that window and 2^64 - 1, and of `head` as SSZ with and without a slot, getStateRandao of `head` at the epochs 0, the anchor's epoch - 1, it, + 1 and + EPOCHS_PER_HISTORICAL_VECTOR, and getEpochSyncCommittees of `head` at the epochs 0, the anchor's, and the first of the next two sync committee periods. The anchor state has the sync committees of genesis (both get_next_sync_committee) from altair; from electra three pending deposits of slots past the finalized one, two pending partial withdrawals and two pending consolidations of a source that is not withdrawable, which the epochs keep; from gloas the four builders of BUILDER_STATUSES (active, pending, exited, and pending at the finalized epoch), two builder pending withdrawals and two builder pending payments, with its finalized checkpoint at the epoch before. getPendingDeposits, getPendingPartialWithdrawals, getPendingConsolidations, getBuilderPendingPayments and getBuilderPendingWithdrawals of the state ids of the reads above, of `head` as SSZ, and over HTTP/1.0.
  - getLiveness, with an anchor state whose `current_epoch_participation` flags are 1 for validator 2 and 4 for validator 6, and whose `previous_epoch_participation` flags are 7 for validator 5: the epoch of the store's slot, the one before and the one after, with indices of those validators and others, one past the validator count and one twice; the epochs past those (400); no body, an empty array, a public key (400); over HTTP/1.0; one while the runner holds `NODE_FLAG_SYNCING`. In the pools case, after its POSTs: the same epochs with the indices of the attesters, aggregators, sync committee members and contribution aggregators the POSTs named. The answers: beacon-api.md's rules with the spec module's `Seen` of the requests before.
  - The operation events, in the pools case: an eventstream of the operation topics (beacon-api.md) over HTTP/1.1 before the POSTs, its request once, its connection open to the case's end (the case's `streams` byte of the request is 2). After the last request its bytes must be its head, then the event of each valid operation of the POSTs in order, each in one chunk; then the runner gives a `NODE_EV_API_CLOSED` of it. While it is open, the node may hold its `NodeApi` entry after each answer.
  - From gloas, the same in the cases of getPoolPayloadAttestations and of the local messages, with an eventstream of `payload_attestation_message,execution_payload_bid,proposer_preferences`: the event of each valid message, `{"version":"gloas","data":<its JSON>}`.
  - getStateV2 of `head` as SSZ with the small event, and a `NODE_EV_API_CLOSED` of the connection after its first chunk: the connection must get no more actions, and the node must hold no `NodeApi` entry and must free the state's bytes.
- The `fork_choice-get_head` and `fork_choice-on_block` cases in node mode, after their steps: getBlockHeader of `head` must answer 200 with the node's `head_root` as `root` and the slot of its block, and getStateFinalityCheckpoints of `head` with the checkpoints of the post-state the node keeps for the head, getDebugChainHeadsV2 with the leaves of the node's store, getDebugForkChoice with the store's checkpoints and nodes, each weight lantern_get_weight of its node, and getDebugForkChoiceV2 with the store's checkpoints and a `NodeV2` for each payload status of each block, each weight lantern_get_weight of its node, as beacon-api.md gives them.
  - The chain: the case's valid blocks from the node's `head_root` by `parent_root`. For each slot after the anchor's to the head's, getBlockRoot of the slot must answer the root of the chain's block of that slot, or 404 for a slot with none.
  - For each slot from the head's to the store's, at most an epoch and a slot past the head's: getStateRoot of the slot must answer the hash_tree_root of the head's post-state, processed to that slot with lantern_process_slots of the fork of the head's slot (from a slot it does not reach, the rest is skipped).
  - For each valid block of the case the node holds: getBlockHeader of its root must answer 200, with `canonical` true when it is on the chain, else false.
  - getBlockHeaders of each slot of a valid block of the case and of the slot after the head's, of the root of the anchor and of each such block as `parent_root`, of such a block's slot with its parent root and with another root, and with no query: the answer of beacon-api.md from the case's blocks, each header from the block's bytes; a block of the chain the node no longer holds is the `Db`'s.
  - For each slot from the anchor's to the head's, at most `SLOTS_PER_HISTORICAL_ROOT` below the head's: getStateRoot of the slot, then getStateRoot of the state root of that slot (the head's post-state's hash_tree_root, or its `state_roots` entry), must each answer that root; below the slot of the block of the store's finalized root the state comes from the replay.
  - For each epoch from the anchor's to the head's: getProposerDuties must answer 200 with an item for each slot of the epoch above 0, and getAttesterDuties of validator 0 200 with one item, or each 503 while the node syncs; below the slot of the block of the store's finalized root their state comes from the replay.
  - getBlockV2 of `head` as SSZ must answer 200 with the SSZ bytes of the case's head block, and as JSON with `version` the name of the fork of its slot and a `data` that lantern_json_decode of the fork's `SignedBeaconBlock` gives as those bytes. A head that is the case's anchor must answer 404.
  - getBlindedBlock of `head` as SSZ must answer 200 with `Eth-Consensus-Version` and the SSZ bytes of a `SignedBlindedBeaconBlock` of the fork (from bellatrix; before, a `SignedBeaconBlock`) whose message has the head's root and whose signature is the head block's; as JSON, a `data` that lantern_json_decode of that type gives as those bytes; 404 for the anchor.
  - getBlockAttestationsV2 of `head` must answer 200 with `Eth-Consensus-Version` and `version` the name of the fork of its slot and a `data` that lantern_json_decode of the fork's `Attestations` gives as the bytes of the body's `attestations` of the head block; 404 for the anchor. As getBlockV2, in chunks of `NODE_API_CHUNK` and of 2048 bytes.
  - From gloas, getSignedExecutionPayloadEnvelope as JSON of the anchor's root, of each block of the case above the block of the store's finalized root that descends from it, and of another root: 200 with `version` the fork and the spec's envelope of the block's valid execution_payload step, `finalized` false; else 404. Then as SSZ of the first such block with an envelope: its SSZ bytes. A block at or below the finalized one is left out: the `Db` keeps its envelope only once the next block of the chain builds on its payload.
  - getStateV2 of `head` as SSZ must answer 200 with lantern_node_state_bytes of the post-state the node keeps for the head, and as JSON with a `data` that lantern_json_decode of the fork's `BeaconState` gives as those bytes.
  - Each a second time with 2048 bytes of room for each chunk, or a 128th of the state's SSZ bytes when that is more.
- Lantern's cases `<preset>-<fork>-node-liveness.bin` of phase0 to gloas, made by tests/generator/node.py with the pinned spec, for lantern_node_liveness: a state, the `SeenKey` entries of a `Seen`, the indices of `ids`, an epoch, and the bytes of `out`, by the rules of [lantern_node_api_event](beacon-api.md#function-lantern_node_api_event) (getLiveness) with the spec's `Seen` of those keys.
  - The states: the anchor of the `api` cases at epochs 0 and 2; in phase0 with `previous_epoch_attestations` and `current_epoch_attestations` of committees of the epochs, some bits set; from altair with participation flags of some validators.
  - The keys: each of the five kinds the rules read, of the epoch, the epochs before and after, and slots of each; keys of the other kinds; a key of an index past the validators.
  - The epochs: that of the state, the one before, the one after, and the fifth after.
  - The runner fills a `Seen` of lantern_seen_init with the keys, in order, and passes `scratch` of S(6). The case's `out` must match, and `seen` and the state must keep their bytes.
- Lantern's cases `<preset>-<fork>-node-rewards.bin` of phase0 to gloas, made by tests/generator/node.py with the pinned spec, for lantern_node_block_rewards and, from altair, lantern_node_sync_rewards: a pre-state P, a block, in phase0 the states `early` and `late`, the status, the 48 bytes of `out` of lantern_node_block_rewards, and from altair the items of lantern_node_sync_rewards, by the rules of [lantern_node_api_event](beacon-api.md#function-lantern_node_api_event) (getBlockRewards, getSyncCommitteeRewards).
  - P: the anchor of the `api` cases at epoch 2 with 56 more active validators, processed to a slot of epoch 3 whose proposer is not slashed (in one case a sync committee member); from altair, flags set for every fifth validator, and a member with a balance below `participant_reward`.
  - The block: attestations of three slots of the previous epoch (two committees each), of a wrong head, of a wrong target, one again of the same members, and of the last two slots of the current epoch; two proposer slashings; attester slashings whose intersections hold a validator a proposer slashing slashes, one slashed in P, one not slashable, and validators the other slashing slashes too; from altair a sync aggregate with some bits set.
  - Phase0: `early` and `late`, the block on P and the slots to the end of its epoch and of the next; in two of the cases each with an earlier copy of one of the block's attestations, by another proposer, and an attester slashed.
  - The generator checks each part against the spec's own functions: the proposer's balance changes of process_proposer_slashing, process_attester_slashing, process_attestation and process_sync_aggregate on P, and in phase0 the proposer's part of get_inclusion_delay_deltas of `early` and `late`.
  - A case with P one slot past the block's: `LANTERN_INVALID_SLOT`.
  - The runner passes `scratch` of S(6), and an `out` of lantern_node_sync_rewards a byte short of its room, which must give `LANTERN_BUFFER_TOO_SMALL`. Each input must keep its bytes.
- The `rewards` cases of the spec (basic, leak, random, inactivity_scores) also check, in mode 0, lantern_node_reward_totals and lantern_node_attestation_rewards of every validator of their pre-state against their deltas: `source`, `target` and `head` each the validator's reward less its penalty of the delta of that flag or vote, `inactivity` minus its inactivity penalty. In windows of 7 validators and one of all of them.
- Lantern's cases `<preset>-<fork>-node-attrewards.bin` of phase0 to gloas, made by tests/generator/node.py with the pinned spec: one for each case of the spec's `rewards` cases, its `pre` and, for modes 0 and 1, the items of lantern_node_attestation_rewards of every validator and of lantern_node_ideal_reward of every effective balance step (beacon-api.md), from the spec's get_flag_index_deltas, get_inactivity_penalty_deltas and the phase0 delta functions on the state, after process_justification_and_finalization and from altair process_inactivity_updates in mode 1. The phase0 inclusion_delay is the attester's part of get_inclusion_delay_deltas: (get_base_reward - get_proposer_reward) // the delay of its earliest attestation.
- Lantern's cases `<preset>-<fork>-node-reads.bin` of phase0 to gloas, made by tests/generator/node.py with the pinned spec: one for each `fork_choice-get_head` and `fork_choice-on_block` case, named as its node-events case. Its parts `requests` and `responses`: after the case's steps in node mode, each request on its own connection must give its answer, in the form with Content-Length.
  - The requests: getBlockRewards and getSyncCommitteeRewards of each block of the store, by root, in slot order; and getSyncCommitteeRewards of the head with id items: the index of the first member, the pubkey of the last, the index of a validator that is not a member, and an index past the validators.
  - The answers: beacon-api.md's rules, from a replay of the steps with the spec module, as the node-events cases have it. A block that descends from the store's finalized block has its rewards; the anchor, the finalized block and its ancestors, and a block of another branch after the finalized epoch rose: 404. getSyncCommitteeRewards in phase0 of a block the node holds: 400.
  - Also one for each `transition-core` case whose pre-state is an anchor, named `transition/` and the case's name, checked after the node of the transition case (above) imports its blocks: getBlockRewards and getSyncCommitteeRewards of the anchor (404), and of each block whose parent's slot is at least the first slot of the highest finalized epoch, realized or not, of any of the case's states, so that the store's finalized block is at or below the parent. The answers come from the blocks applied with the spec modules of both forks, the upgrade at the fork's first slot; the blocks of the fork before give the phase0 rules their E states.
- Lantern's cases `<preset>-<fork>-node-payload.bin` of bellatrix to gloas, made by tests/generator/node.py with the pinned spec: the anchor of the `api` cases, a validator index, a fee recipient, a time in the store's slot S at or after its attestation due time, and the answer of the execution engine.
  - The runner runs the node with `NODE_FLAG_ENGINE` and answers its engine calls as in the fork_choice cases. After the anchor's engine_forkchoiceUpdated, it gives a prepareBeaconProposer of the validator and fee recipient (200), then a `NODE_EV_TICK` of the time.
  - When the validator is get_beacon_proposer_index of the anchor state processed to slot S + 1: the node's next engine call must be engine_forkchoiceUpdated whose `params` are the case's, with the attributes of the spec's prepare_execution_payload of that state, the fee recipient, the justified root's block hash as safe and the finalized root's as finalized. The runner answers with the case's `payloadId`, a value or null; then `payload_slot`, `payload_root`, `payload_status` and `payload_id` must be the case's.
  - When it is another validator: the node must make no engine call after the tick, and `payload_status` must be `NODE_PAYLOAD_NONE`.
  - An eventstream of payload_attributes over HTTP/1.1 is open before the tick. After the case its bytes must be its head, then, when the node prepares, the case's text of the event in one chunk: the attributes of the spec's prepare_execution_payload in the beacon API encoding (beacon-api.md).
  - Gloas: the anchor's block holds a self-build bid of an empty parent whose `parent_block_hash` is the state's `latest_block_hash` and the hash of the other forks' payload; the state's `payload_expected_withdrawals` are those of get_expected_withdrawals. The spec's prepare_execution_payload runs on the anchor's store with the anchor's empty variant as head and the bid's `gas_limit` as `target_gas_limit` (no preferences); the time is at or after the gloas attestation due time.
- Lantern's cases `<preset>-<fork>-node-produce.bin` of altair to gloas, made by tests/generator/node.py with the pinned spec: the anchor of the `api` cases (from bellatrix that of the node-payload cases), the first slot after the anchor's whose proposer is not slashed, the requests with a time for each (0 for none), from bellatrix a `payloadId` and the engine's result, and the answers.
  - `empty_pool`: two produceBlockV3 requests of the slot at its start.
  - `full_pool`: the anchor `SHARD_COMMITTEE_PERIOD` epochs later with 2 `SLOTS_PER_EPOCH` more active validators, and the block a slot later: of the second slot after the anchor's at the least. At 100 ms into the slot before: POSTs (200) of two voluntary exits, a proposer slashing, two attester slashings, from capella a BLS change, for each slot from the anchor's to the one before the block's two attestations of committee 0 (from electra `SingleAttestation`s), so that the block has two attestations of two `AttestationData`, and two sync committee messages of the slot before on the anchor's root, each valid by the spec's gossip validation; the first attester slashing slashes only the proposer slashing's validator, and the second exit is of a validator the second attester slashing slashes, so the block leaves both out. Then the two produceBlockV3 requests at the slot's start.
  - `skip_randao`: as `empty_pool`, with `skip_randao_verification` and `randao_reveal` the point at infinity; the state root is of process_block with no check of signatures.
  - `early`: as `empty_pool`, with the node's time `PRODUCE_EARLY_MS` (5) before the slot's start, so the slot is the store's slot + 1, as a validator client's request comes in before the node's tick of its slot.
  - `genesis_anchor`, from bellatrix: as `empty_pool`, with the anchor at slot 0 as genesis gives it: the block's body has the empty payload, the state the anchor payload's header; the block's payload goes on that header's `block_hash`.
  - `bad_reveal`: as `empty_pool`, two requests that must answer 400 before any engine call: a `randao_reveal` of another validator's key, and `skip_randao_verification` with the proposer's reveal.
  - `closed`: as `empty_pool`, its JSON request; `closes` is 24. For each count c from 0 to 23, the runner gives the request on a new connection, runs c steps of the node, then a `NODE_EV_API_CLOSED` of the connection: after the step that takes it, the node must send nothing more to the connection, and once it settles hold no `NodeApi` entry and no buffer the request made. Then the request must be answered as in `empty_pool`.
  - The produceBlockV3 requests: `randao_reveal` the proposer's signature of the epoch with the test keys, `graffiti` the bytes 0 to 31; the first with JSON, the second with `Accept: application/octet-stream`.
  - The engine's result: from the attributes of the spec's prepare_execution_payload of the anchor state processed to the slot, with the fee recipient zero, an empty payload on the anchor's, with `block_value` 123456789012345678901234567890 from capella and an empty bundle from deneb.
  - The answers: the spec's block with `eth1_data` the state's, the operations the rules of beacon-api.md take (the two attestations as one aggregate, the messages as the sync aggregate; with none, no bit and the point at infinity), the engine's payload, and `state_root` from process_block, which must accept it; consensus_block_value its rule of beacon-api.md.
  - The runner runs the node with `NODE_FLAG_ENGINE`, answers engine_forkchoiceUpdated with attributes with the case's `payloadId` and engine_getPayload with the case's result, gives a `NODE_EV_TICK` of `time_ms`, then each request after a `NODE_EV_TICK` of its time when that is not 0; each answer must be the case's, and after each request the runner's buffers must differ from those before it only by the ids the node holds (each `NodeBlock`'s bytes and post-state, each `NodeBlob`'s bytes, each pool entry's, the `BlockContents` of the produce cache).
  - `closed`: the last close must come after the node has no event left, so the closes cover each step of the request. The closes run on the case's last request, after its tick and the requests before it.
  - The builder cases, from bellatrix, with `builder` 1: the runner runs the node with `NODE_FLAG_BUILDER` and is its builder.
  - The builder cases' anchor: its `block_roots` of the `SLOTS_PER_EPOCH` slots before its slot all differ, so no slot of the epoch before is skipped (the health of lantern_node_produce_check). It answers each builder call: registerValidator with 200 and no body; the k-th getHeader with the case's `bids` entry k, or its last entry past them; an empty entry is no answer. After the case, the requests of the node's builder calls, joined in their order, must be the case's `builders`. After each request, when the case's `after` entry is not 0, the node must have sent nothing to the connection; then a `NODE_EV_TICK` of that time, and the answer must be the case's.
  - The bid: on a payload of the engine's attributes with `fee_recipient` the registration's, two transactions, `extra_data` `builder`, `block_hash` 0x88 bytes, from capella the expected withdrawals, from deneb one commitment (the G1 point at infinity); from electra no requests; `value` 10^18 in bellatrix, the engine's `block_value` + 10^6 from capella; signed with test key 9 and compute_domain(`DOMAIN_APPLICATION_BUILDER`). The answer: `HTTP/1.1 200 OK`, `Content-Type: application/json`, `Content-Length`, the body `{"version":"<fork>","data":…}`.
  - `builder_bid`: at 100 ms into the slot before, a registerValidator (200) of the proposer, fee recipient 0x77 bytes, gas limit 30000000; then the two produceBlockV3 requests at the slot's start, each answered with the blinded block: the spec's block with the bid's payload, its state root from process_block, then blinded as builder-specs gives it.
  - `builder_boost`: as `builder_bid`, two JSON requests: `builder_boost_factor=0` (no getHeader, the local block) and `builder_boost_factor=50` (a getHeader; the local block from capella, the blinded block in bellatrix, whose local value is 0).
  - `builder_invalid`: as `builder_bid`, JSON requests each answered with the local block, the bids in turn: an answer of 204 with no body; a `version` of another fork; a fee recipient other than the registration's; a signature of another key; a parent hash other than the state's; another `prev_randao`; the timestamp of the slot after; from capella the withdrawals root of no withdrawals; from deneb one commitment more than the fork's limit.
  - `builder_late`: as `builder_bid`, its JSON request with no answer from the builder; `after` its time + 1000: then the local block.
  - `builder_unhealthy`: as `builder_bid`, on an anchor at epoch `ANCHOR_EPOCH` + 4 whose finalized epoch is 0: its JSON request with no getHeader, the local block.
  - `builder_closed`: as `builder_bid`, its JSON request, with `closes` 40 (as `closed`); each getHeader answered with the bid.
  - Gloas: the produceBlockV4 cases (beacon-api.md, produceBlockV4), in place of those above, on an anchor at epoch 0 with 8 active validators a slot whose `latest_block_hash` is 0x11 bytes, and B1: the self-build block of the proposer of the slot after the anchor's, as in the envelope cases of node-publish, published through publishBlockV2 at the start of its slot (200). The block of each: the spec's (gloas `validator.md`) on the store of the node's view, of the case's engine result, its `randao_reveal` of the proposer's test key.
    - `v4_empty_parent`: B1 without its envelope, so the payload builds on B1's empty variant, with a withdrawal request in the engine's result. At the slot's start: `include_payload` true in JSON, in SSZ by `Accept`, with an SSZ body, and with a body of one builder entry; then `include_payload` false; getExecutionPayloadEnvelope of the block in JSON and in SSZ (200), and of another root (404).
    - `v4_full_parent`: B1's envelope published (200), and payload attestation messages of three members of B1's PTC, of two data, posted in B1's slot (200): the payload builds on B1's payload, and the block holds the two aggregates.
    - `v4_bad_body`: in B1's slot on the anchor, produceBlockV4 with no body, with a body that is no `BuilderConfig`, with `Eth-Consensus-Version` fulu, and with an `include_payload` of neither value, then produceBlockV3 of the slot (each 400).
    - `v4_stateful`: two blobs in the engine's bundle. `include_payload` false, getExecutionPayloadEnvelope, the block signed and published (200), then the envelope signed and published with `Eth-Blob-Data-Included` false (200): the node takes the blobs and proofs of its produce cache. The case names the block's `root` and the `sidecars` (get_data_column_sidecars) the node must keep, as the node-publish cases do.
- Lantern's cases `<preset>-<fork>-node-publish.bin` of altair to gloas, made by tests/generator/node.py with the pinned spec, run as the node-produce cases: the empty_pool block of the node-produce cases on an anchor at epoch 0 (on_block's shuffling dependent root of a later epoch is a block of the store there), signed with its proposer's test key, from deneb in a `SignedBlockContents` with no blobs. The spec's gossip validation, state_transition and on_block give each block's verdict, which the generator checks.
  - The events, in each case but the closed ones: an eventstream of `block_gossip,blob_sidecar,data_column_sidecar` over HTTP/1.1 is open before the requests. After the case its bytes must be the event of each block whose check passes and of each sidecar the node publishes, in order, each in one chunk, the case's `events` (beacon-api.md).
  - `published`: the block with `broadcast_validation=consensus_and_equivocation` (200), getBlockRoot of `head` (the block's root), then the block again in SSZ with no level (200: a block the node holds).
  - `refused`: at `consensus`, the block signed with another validator's key, the block with `Eth-Consensus-Version` of the fork before, and the block with another `state_root` signed by its proposer (each 400); then getBlockRoot of `head` (the anchor's root).
  - `gossip`: the block with another `state_root` at the default level (202: it goes out, and its import fails); then getBlockRoot of `head` (the anchor's root).
  - `closed`: as `published`'s first request, with `closes` 40; then getBlockRoot of `head` (the block's root).
  - From deneb, the block with the commitments of two blobs (its state root and signature again), with the blobs, and the spec's proofs (deneb and electra compute_blob_kzg_proof; fulu compute_cells_and_kzg_proofs), the spec's sidecars (get_blob_sidecars; fulu get_data_column_sidecars_from_block) valid by the spec's gossip validation, and on_block taking the block with them: `blobs` at `consensus` in JSON and `blobs_ssz` at the default level in SSZ (200; getBlockRoot of `head`, the block's root); `bad_proof`, the proofs swapped (deneb and electra those of the two blobs, fulu those of cells 0 and 1 of the first blob) at `consensus` (400; the anchor's root); `blobs_closed`, `blobs`' request with `closes` 40 + the count of sidecars + 8.
  - publishBlindedBlockV2, in altair: `published_blinded`, the block of `published` through publishBlindedBlockV2 (200, as publishBlockV2).
  - The blinded cases, from bellatrix: the blinded block of `builder_bid` signed with its proposer's test key, on the anchor of the builder cases, published at the slot's start with `builder` 1; the runner answers each `POST /eth/v2/builder/blinded_blocks` with the case's `submits` entry k, or its last past them, and the requests of the builder calls must be the case's `builders`. The spec's gossip validation of the full block and its state_transition give the verdicts, which the generator checks.
    - `blinded_published`: at `consensus_and_equivocation` in JSON, then at the default level in SSZ; the builder answers 202, each request 200 with the builder call of the block's JSON. The block goes to no `NodeBlock`: getBlockRoot of `head` gives the anchor's root.
    - `blinded_refused`: at `consensus`, the block signed with another key, the block with `Eth-Consensus-Version` of the fork before, the block with another `state_root` signed by its proposer, and a header with a zero `block_hash` signed by its proposer (each 400, no builder call).
    - `blinded_builder_error`: the builder answers 400: 500.
    - `blinded_no_builder`: with `builder` 0: 500.
  - Each case names the block's `root` and the SSZ bytes of the `sidecars` the node must keep: after the requests, its `NodeBlob` entries of that root in `NODE_BLOB_VALID` must be those sidecars at their indices, each of them before fulu, and from fulu one for each column of `Node_columns`; none for the cases with no blobs and for `bad_proof`. The runner loads the KZG trusted setup for the sidecars' checks, and gives a step that asks for scratch twice the room, as the app does.
  - Gloas: the envelope cases (beacon-api.md, publishExecutionPayloadEnvelope), in place of those above, on an anchor at epoch 0 whose `latest_block_hash` is 0x11 bytes. The block of each: a self-build of the proposer of the slot after the anchor's, its bid of no value, with the `block_hash` of compute_execution_block_hash of its payload, signed with the test keys, and published through publishBlockV2 at `consensus` at the start of its slot (200). The spec's gossip validation and on_execution_payload_envelope give each verdict, which the generator checks.
    - The events: an eventstream of the case's `topics` over HTTP/1.1 is open before the requests, `block_gossip,execution_payload_gossip,execution_payload,execution_payload_available` but in `blobs_ssz`. After the case its bytes must be the case's `events`: the block's block_gossip event, then of a valid envelope its execution_payload_gossip, execution_payload (`execution_optimistic` false) and execution_payload_available events.
    - `envelope`: producePayloadAttestationData of the slot (204: the head is the anchor's block); the block; producePayloadAttestationData (`payload_present` false, `blob_data_available` true); the envelope at `consensus_and_equivocation` with `Eth-Blob-Data-Included` false (200); producePayloadAttestationData (true, true), and of the next slot (400).
    - `envelope_ssz`: the envelope in SSZ at the default level (200), then producePayloadAttestationData in SSZ (true, true).
    - `envelope_contents`: a `SignedExecutionPayloadEnvelopeContents` of the envelope with no blobs, with `Eth-Blob-Data-Included` true (200).
    - `refused`: the envelope signed with another key at `consensus`, with `Eth-Consensus-Version` fulu, and with another `beacon_block_root` (each 400); then the envelope (200).
    - `closed`: the envelope's request with `closes` 40, as `closed` above.
    - `blobs`: a block whose bid has the commitments of two blobs; its envelope in a Contents with the blobs and their cell proofs (compute_cells_and_kzg_proofs), in JSON at `consensus` (200), with producePayloadAttestationData before it (false, false) and after it (true, true). Its sidecars: those of get_data_column_sidecars.
    - `blobs_ssz`: as `blobs`, in SSZ at the default level, with a stream of `data_column_sidecar`: the event of each sidecar the node publishes, in order.
    - `no_blobs`: that block's envelope alone, with `Eth-Blob-Data-Included` false (400), then producePayloadAttestationData (false, false).
    - `bad_proof`: as `blobs`, the proofs of cells 0 and 1 of the first blob swapped (400).
  - Gloas: the `bid` case (beacon-api.md, publishExecutionPayloadBid), a valid bid from the API. The spec's gossip validations with one Seen give each verdict, which the generator checks.
    - The anchor: at `ANCHOR_EPOCH`, with the builders of the node-api anchor, its `latest_block_hash` 0x11 bytes, and its `current_justified_checkpoint` of its own epoch, so that the voting source of B1 is the store's justified checkpoint (filter_block_tree).
    - B1: the self-build block of the first slot of the second epoch after the anchor's. The shuffling dependent slot of its epoch is then not before the anchor's slot (get_ancestor reads no block before the anchor), and the anchor is the dependent root of the next slot's preferences.
    - The requests: B1 through publishBlockV2 at the start of its slot (200); its envelope (200), so that the Seen holds its payload; submitProposerPreferences of the next slot's proposer (200).
    - Then the bid of builder 0 for the next slot on B1 and its payload, with the fee recipient and gas limit of the preferences, signed with the builder's test key: before the payload attestation due time of B1's slot (IGNORE, 200); at it (VALID, 200); the same bid again (IGNORE: not the highest value, 200); a bid of a higher value signed with another key (REJECT, 400).
    - The events: a stream of `proposer_preferences,execution_payload_bid`; after the case, the preferences' event, then the valid bid's, each `{"version":"gloas","data":<its JSON>}`.
- Lantern's cases `<preset>-<fork>-node-events.bin` of altair to gloas, made by tests/generator/node.py with the pinned spec: one for each `fork_choice-get_head` and `fork_choice-on_block` case, named after its handler and its name, `get_head/` or `on_block/` and the case's name. Its part `events` is a list with the text of the events (beacon-api.md, eventstream) the node must send in each step of the case, from a replay of the steps with the spec module:
  - get_forkchoice_store of the anchor state and block; a tick: on_tick of the step's seconds times 1000; a valid block: on_block, then on_attestation with `is_from_block` true of each attestation of its body and on_attester_slashing of each attester slashing, with the step's blobs and proofs (deneb, electra) or columns (fulu) as the data of retrieve_blobs_and_proofs or retrieve_column_sidecars; an attestation and an attester slashing: on_attestation and on_attester_slashing; a step with `valid` false, or a block the store holds already, as the node skips it: no change. A valid step the spec module refuses, or a `checks` step whose head is not the replay's, stops the generator.
  - The texts of a step: a block event for a valid block; then, when get_head is not the head of the last head event (at first the anchor's root), a chain_reorg event when get_ancestor of the new head at the old head's slot is not the old head or that slot is not below the new head's, with the depth of beacon-api.md from get_ancestor of both heads at each slot, then a head event; then a finalized_checkpoint event when the store's finalized epoch is above that of the last one (at first the anchor store's).
  - `execution_optimistic`: true for a block from bellatrix whose payload has a nonzero `block_hash` and whose last `payload_status` step before its block step, of that hash, is `SYNCING` or `ACCEPTED`.
  - The runner runs the case in node mode with three event streams, opened after the anchor: of `head,head_v2,block,finalized_checkpoint` over HTTP/1.1, and of `block,chain_reorg` over HTTP/1.0, each with a `NODE_EV_API_SENT` after each send; and of `finalized_checkpoint,head,block` over HTTP/1.1 with none. After each step, the bytes of each stream's sends in the step, the chunks of HTTP/1.1 decoded, must be the step's texts of its topics (chain_reorg only in the second, head_v2 only in the first); the third must get a `NODE_ACT_API_CLOSE` in place of the event whose bytes, with the head's and those of the events before it, would pass `NODE_API_CHUNK`, and no more actions. After the case, a `NODE_EV_API_CLOSED` of each stream: the node must hold no `NodeApi` entry.
- Lantern's cases `<preset>-<fork>-node-blobs.bin` of deneb and electra, made by tests/generator/node.py with the pinned spec: one for each `fork_choice-on_block` case whose block steps have blobs, of the same name.
  - Each part is named after a block file of the case and holds the `BlobSidecar` SSZ bytes of get_blob_sidecars of the block and the step's blobs and proofs, as a list.
  - A step with fewer proofs than blobs gives the sidecars of the indices that have both.
- In gossip mode, the sidecars of a valid block go from the peer after the block, each on the blob_sidecar topic of its subnet; the node must import the block.
- In gossip mode in fulu, the node's `node_id` is as in the sync, and the column sidecars of the node's columns of a valid block go from the peer after the block, each on the data_column_sidecar topic of its subnet; the node must import the block.
- lantern_node_data_root: the runner checks it against the root of each `ssz_static` case of `AttestationData`.
- lantern_node_sync_subnets: the node-api cases of submitPoolSyncCommitteeSignatures: their answers and publishes come from the spec module's compute_subnets_for_sync_committee.
- lantern_node_sync_positions: the node-api cases of produceSyncCommitteeContribution: their answers come from the spec module's sync committee and the validator guide's rules.
- lantern_node_produce_check: the node-produce cases: their answers come from the spec module's block proposal; the builder cases need the health (`builder_unhealthy` its lack).
- lantern_node_payload_result: the node-produce cases: the engine's answer there is the spec module's payload in the JSON of execution-apis.
- lantern_node_produce_fold: the node-produce cases.
- lantern_node_produce_block: the node-produce cases.
- lantern_node_produce_bid: the node-produce cases of a builder.
- lantern_node_publish_decode: the node-publish cases.
- lantern_node_publish_sidecars: the node-publish cases.
- lantern_node_publish_check: the node-publish cases.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_node_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_run`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_protocols`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_import`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_block_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_proposers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attestation_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attester_duties`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_liveness`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_block_rewards`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_sync_rewards`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_reward_totals`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_attestation_rewards`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_ideal_reward`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_payload_parent`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sidecar_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_randao`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sync_committee`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_proposer_lookahead`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_ptc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_builders`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_weights`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_data_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_sync_subnets`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sync_positions`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_check`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_payload_result`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_fold`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_reconstruct`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_custody`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_check`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_eth1`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_bid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_publish_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_publish_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_publish_check`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pending`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_blinded_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_event_roots`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attestation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attester_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sig_input`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attestation_sig`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_blob_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_column_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_scan`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_anchor`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_anchor_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_state_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_upgrade`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_replay`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_backfill`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_block_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_state_checkpoints`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_node_new_payload`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_json`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_e1v_consider`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_e1v_match`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_e1v_same`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_act`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_aggregate`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_archive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_archive_base`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_archive_done`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_archive_queue`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_archive_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attnets`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_attnets_set`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_await`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_backfill_ask`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_backfill_link`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_blob_added`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_blob_held`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_blobs_held`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_block_entry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_body_item`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_checkpoint_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_early`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_el_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_children`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_column_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_column_raise_topics`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_columns_held`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_cross`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_custody_columns`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_custody_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_append`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_sidecar`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_db_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_drop_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_drop_peer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_drop_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_drop_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_end_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_engine_consume`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_engine_failed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_engine_next`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_engine_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_enr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_enr_entries`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_enr_pair`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_answer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_block_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_block_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_check_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_next`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_period`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_reach`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_snapshot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_eth1_snapshot_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_f_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_checkpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_opening`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_peer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_find_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_fork`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_free_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_free_responses`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_gossip_member`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_gossip_shed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_gossip_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_gossip_state_done`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_head`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_ids`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_import_now`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_json_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_lacks_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_lookup`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_lvh`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_max_blobs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_max_blocks`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_max_columns`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_message_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_message_run`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_message_status`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_new_blob`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_new_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_new_checkpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_new_id`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_next_peer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_notice`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_out_consume`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_out_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_out_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_p2p_append`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_p2p_left`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_p2p_notices`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_p2p_round`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_justified`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_payload_retry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_peer_custody`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_peer_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_peer_serves`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_peer_status`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pool_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pool_check_done`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pool_checks`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pool_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_pow_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_prepare`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_prepare_go`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_engine`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_fail_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_produce_payload`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_protocol`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_rebuild`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_recon_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_reconstruct_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_reorg_count`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_respond`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_response`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_reward_entry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_run_archive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_run_backfill`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_run_vote`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sampled`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_seg_end`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_serve`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_serve_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_serving`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_shed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_short_columns`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_side_end`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sidecar_ask`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sidecar_retry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_ssz_default`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_status_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_status_refresh`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_store_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_store_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_stream_list`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sub`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_subnet_topics`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_subnets_want`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_subscribe`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sync`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sync_gap`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_sync_values`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_syncnets_want`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_topics`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_try_import`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_type_of_kind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_validation`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_vote_counts`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_vote_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_votes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_window`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_node_work`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_add_signature`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_att_bits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_attestations`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_attester_slashings`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_bid_parts`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_blind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_blind_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_choice`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_contents`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_copy_bits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_differ`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_health`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_in_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_records`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_same_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_slashed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_standin`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_produce_takes_slashing`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_publish_blinded_transition`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_publish_gossip`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_publish_unblind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
