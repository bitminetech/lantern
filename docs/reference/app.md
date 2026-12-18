# Application

The binary: options, startup and the loop.

## Contents

### Functions

- [`lantern_app_options`](#function-lantern_app_options): reads the command line options.
- [`lantern_app_main`](#function-lantern_app_main): runs the beacon node.
- [`lantern_app_actions`](#function-lantern_app_actions): does the actions of a node step, in order.
- [`lantern_app_alloc`](#function-lantern_app_alloc): makes new memory for a pair of the App.
- [`lantern_app_api_action`](#function-lantern_app_api_action): does a node's NODE_ACT_API_SEND or NODE_ACT_API_CLOSE.
- [`lantern_app_api_close`](#function-lantern_app_api_close): closes a Beacon API connection.
- [`lantern_app_api_due`](#function-lantern_app_api_due): owes the node an API_SENT of a connection once its bytes in flight are few.
- [`lantern_app_api_flush`](#function-lantern_app_api_flush): sends the Beacon API's shell actions.
- [`lantern_app_api_note`](#function-lantern_app_api_note): queues a NODE_EV_API_SENT or NODE_EV_API_CLOSED for the next step.
- [`lantern_app_api_poll`](#function-lantern_app_api_poll): handles the Beacon API's sockets without waiting.
- [`lantern_app_api_read`](#function-lantern_app_api_read): reads the next request of a Beacon API slot.
- [`lantern_app_api_room`](#function-lantern_app_api_room): room for a shell action at the end of the Beacon API's actions.
- [`lantern_app_api_slot`](#function-lantern_app_api_slot): the slot of a Beacon API connection.
- [`lantern_app_api_start`](#function-lantern_app_api_start): starts the Beacon API and the node's identity texts.
- [`lantern_app_arg_path`](#function-lantern_app_arg_path): holds the path of an argument in APP_PATH.
- [`lantern_app_base58`](#function-lantern_app_base58): the base58btc text of bytes.
- [`lantern_app_base64url`](#function-lantern_app_base64url) decodes one group of a boot record.
- [`lantern_app_boot_nodes`](#function-lantern_app_boot_nodes): gives the node the records of --boot-nodes.
- [`lantern_app_buf_add`](#function-lantern_app_buf_add): adds a BufferId table entry.
- [`lantern_app_buf_drop`](#function-lantern_app_buf_drop) removes a BufferId table entry.
- [`lantern_app_buf_find`](#function-lantern_app_buf_find): the BufferId table entry of an id.
- [`lantern_app_buf_grow`](#function-lantern_app_buf_grow) sizes a doubled BufferId table.
- [`lantern_app_builder_answer`](#function-lantern_app_builder_answer): queues the NODE_EV_BUILDER of a builder slot's call.
- [`lantern_app_builder_conf`](#function-lantern_app_builder_conf): sets up the builder of --builder.
- [`lantern_app_builder_due`](#function-lantern_app_builder_due): moves the builder calls on after the shell's events.
- [`lantern_app_builder_event`](#function-lantern_app_builder_event): takes a shell event of a builder slot's connection.
- [`lantern_app_builder_fail`](#function-lantern_app_builder_fail): encodes a failed builder call as a NODE_EV_BUILDER.
- [`lantern_app_builder_handle`](#function-lantern_app_builder_handle): the Handle of a builder slot's connection.
- [`lantern_app_builder_request`](#function-lantern_app_builder_request): starts a NODE_ACT_BUILDER call.
- [`lantern_app_bytes_join`](#function-lantern_app_bytes_join): does a NODE_ACT_BYTES_JOIN.
- [`lantern_app_categories`](#function-lantern_app_categories) matches a category for --metrics.
- [`lantern_app_checkpoint`](#function-lantern_app_checkpoint): reads the anchor of --checkpoint-state and --checkpoint-block.
- [`lantern_app_db_append`](#function-lantern_app_db_append): does a NODE_ACT_DB_APPEND.
- [`lantern_app_db_archive`](#function-lantern_app_db_archive): does a NODE_ACT_DB_ARCHIVE.
- [`lantern_app_db_custody`](#function-lantern_app_db_custody): writes custody.bin when the custody of a NODE_ACT_DB_STATE changes.
- [`lantern_app_db_drop`](#function-lantern_app_db_drop): does a NODE_ACT_DB_DROP.
- [`lantern_app_db_exists`](#function-lantern_app_db_exists): whether a block segment's file is there.
- [`lantern_app_db_file`](#function-lantern_app_db_file): a path in the data directory.
- [`lantern_app_db_fit`](#function-lantern_app_db_fit) selects a Db field to grow for an anchor restart.
- [`lantern_app_db_history`](#function-lantern_app_db_history) sizes the history from the first and last segments.
- [`lantern_app_db_path`](#function-lantern_app_db_path): the path of a segment file in the data directory.
- [`lantern_app_db_record`](#function-lantern_app_db_record): the offset of a valid mapped ByteList, or zero.
- [`lantern_app_db_scan_all`](#function-lantern_app_db_scan_all): scans the segment files there for a start from anchor.ssz.
- [`lantern_app_db_start`](#function-lantern_app_db_start): sets up the history's files.
- [`lantern_app_db_state`](#function-lantern_app_db_state): writes anchor.ssz from a NODE_ACT_DB_STATE.
- [`lantern_app_db_write`](#function-lantern_app_db_write): writes the record of a NODE_ACT_DB_APPEND at the end of its segment file.
- [`lantern_app_decimal`](#function-lantern_app_decimal): reads a decimal number of an option.
- [`lantern_app_digits`](#function-lantern_app_digits): writes a fixed-width unsigned decimal number.
- [`lantern_app_discv5`](#function-lantern_app_discv5): runs a discv5 step and its actions.
- [`lantern_app_dotted`](#function-lantern_app_dotted): reads a dotted IPv4 address of an endpoint.
- [`lantern_app_dup`](#function-lantern_app_dup): copies bytes into new memory.
- [`lantern_app_dv_datagram`](#function-lantern_app_dv_datagram): takes a shell DATAGRAM of discv5's socket.
- [`lantern_app_dv_put`](#function-lantern_app_dv_put): queues an event for the next discv5 step.
- [`lantern_app_dv_start`](#function-lantern_app_dv_start): starts discv5 with the key of libp2p.
- [`lantern_app_engine_conf`](#function-lantern_app_engine_conf): sets up the execution engine of --execution-endpoint.
- [`lantern_app_engine_event`](#function-lantern_app_engine_event): takes a shell event of the engine's connection.
- [`lantern_app_engine_handle`](#function-lantern_app_engine_handle): the Handle of the engine's connection.
- [`lantern_app_engine_perform`](#function-lantern_app_engine_perform): does one shell action of the engine or the builder.
- [`lantern_app_engine_request`](#function-lantern_app_engine_request): does a NODE_ACT_ENGINE.
- [`lantern_app_engine_send`](#function-lantern_app_engine_send): sends the next bytes of the engine request.
- [`lantern_app_event_put`](#function-lantern_app_event_put): queues an event for the next node step.
- [`lantern_app_fail_status`](#function-lantern_app_fail_status): writes a failure line and gives 2.
- [`lantern_app_file_free`](#function-lantern_app_file_free): gives the memory of APP_FILE back.
- [`lantern_app_fork`](#function-lantern_app_fork): the fork of a slot.
- [`lantern_app_grow`](#function-lantern_app_grow): moves the node, the store or the Seen to new memory with more room.
- [`lantern_app_hex_digit`](#function-lantern_app_hex_digit): the value of a hex digit.
- [`lantern_app_identity_put`](#function-lantern_app_identity_put): completes the identity event in place.
- [`lantern_app_ipv4`](#function-lantern_app_ipv4): reads an IPv4 address of an option.
- [`lantern_app_key`](#function-lantern_app_key): makes the node's secp256k1 key.
- [`lantern_app_key_job`](#function-lantern_app_key_job): a job of lantern_app_pool: the keys of a range of validators checked.
- [`lantern_app_lc_grow`](#function-lantern_app_lc_grow): moves a light client store to a new buffer with twice the capacities.
- [`lantern_app_no_memory`](#function-lantern_app_no_memory): writes the no memory line and gives 2.
- [`lantern_app_lc_start`](#function-lantern_app_lc_start): makes the light client store as BufferId 2.
- [`lantern_app_line_base64url`](#function-lantern_app_line_base64url) encodes one group for the log line.
- [`lantern_app_line_clear`](#function-lantern_app_line_clear): empties the log line.
- [`lantern_app_line_end`](#function-lantern_app_line_end): writes the log line.
- [`lantern_app_line_hex`](#function-lantern_app_line_hex): adds hex digits to the log line.
- [`lantern_app_line_ip4`](#function-lantern_app_line_ip4): adds an IPv4 address to the log line.
- [`lantern_app_line_path`](#function-lantern_app_line_path): adds the path of APP_PATH to the log line.
- [`lantern_app_line_start`](#function-lantern_app_line_start): starts the log line.
- [`lantern_app_line_text`](#function-lantern_app_line_text): adds bytes to the log line.
- [`lantern_app_line_to`](#function-lantern_app_line_to): copies the log line into a text field of the identity's view.
- [`lantern_app_line_u64`](#function-lantern_app_line_u64): adds a decimal number to the log line.
- [`lantern_app_log_work`](#function-lantern_app_log_work): writes the log lines of a work that ran.
- [`lantern_app_loop`](#function-lantern_app_loop): the loop of the binary.
- [`lantern_app_map`](#function-lantern_app_map): new zeroed memory from the OS.
- [`lantern_app_met_answer`](#function-lantern_app_met_answer): answers a metrics request.
- [`lantern_app_met_close`](#function-lantern_app_met_close): closes a metrics connection.
- [`lantern_app_met_delay`](#function-lantern_app_met_delay): records the delay of a message.
- [`lantern_app_met_flush`](#function-lantern_app_met_flush): sends the metrics server's shell actions.
- [`lantern_app_met_obs`](#function-lantern_app_met_obs): records a value in an AppMetrics Histogram.
- [`lantern_app_met_poll`](#function-lantern_app_met_poll): handles the metrics server's sockets without waiting.
- [`lantern_app_met_room`](#function-lantern_app_met_room): room for a shell action at the end of the metrics server's actions.
- [`lantern_app_met_send`](#function-lantern_app_met_send): sends more of a metrics answer.
- [`lantern_app_met_slot`](#function-lantern_app_met_slot): the slot of a metrics connection.
- [`lantern_app_met_sources`](#function-lantern_app_met_sources): gathers the sources of the metrics.
- [`lantern_app_met_start`](#function-lantern_app_met_start): starts the metrics server.
- [`lantern_app_met_us`](#function-lantern_app_met_us): the monotonic microseconds.
- [`lantern_app_met_work`](#function-lantern_app_met_work): records the metrics of a work that ran.
- [`lantern_app_multiaddr`](#function-lantern_app_multiaddr): writes a multiaddr of the node into a field of the identity's view.
- [`lantern_app_name_is`](#function-lantern_app_name_is): whether two byte strings are equal.
- [`lantern_app_net`](#function-lantern_app_net): starts the node's network.
- [`lantern_app_number`](#function-lantern_app_number): reads a decimal number of an endpoint.
- [`lantern_app_p2p_events`](#function-lantern_app_p2p_events): passes the shell's events on.
- [`lantern_app_path`](#function-lantern_app_path): a path in the network directory.
- [`lantern_app_pool`](#function-lantern_app_pool): starts the pool of `--threads`, gives it to the StateCache, and checks the anchor state's keys on it.
- [`lantern_app_read`](#function-lantern_app_read): reads the file at APP_PATH into APP_FILE.
- [`lantern_app_regrow`](#function-lantern_app_regrow): moves a state to new memory with twice the StateRoom.
- [`lantern_app_sig_job`](#function-lantern_app_sig_job): a job of lantern_app_sigs: the signature checks of its share of the SigTable.
- [`lantern_app_sigs`](#function-lantern_app_sigs): checks the gossip attestation signatures of a step at once on the pool.
- [`lantern_app_space`](#function-lantern_app_space): skips white space of a text.
- [`lantern_app_start`](#function-lantern_app_start): the start of the binary.
- [`lantern_app_state_bytes`](#function-lantern_app_state_bytes): does a NODE_ACT_STATE_BYTES.
- [`lantern_app_state_cache`](#function-lantern_app_state_cache): makes the state caches of the app's config.
- [`lantern_app_step`](#function-lantern_app_step): runs lantern_node_step and the actions it gives.
- [`lantern_app_store_slot`](#function-lantern_app_store_slot): the current slot of the store.
- [`lantern_app_time_text`](#function-lantern_app_time_text): writes a time as UTC text.
- [`lantern_app_unmap`](#function-lantern_app_unmap): gives a pair of the App back to the OS.
- [`lantern_app_work`](#function-lantern_app_work): does a WORK action.
- [`lantern_app_work_data`](#function-lantern_app_work_data): the table entry of a work's data.
- [`lantern_app_work_entry`](#function-lantern_app_work_entry): the one-based row of an optional BufferId.

### Types

- [`ArgList`](#type-arglist): the command line arguments.
- [`Arg`](#type-arg): one argument of an `ArgList`.
- [`AppOptions`](#type-appoptions): the options of a run.
- [`ForkScheduleView`](#type-forkscheduleview): the portable fork schedule.
- [`StoreTimeView`](#type-storetimeview): the Store time fields used to calculate its slot.

## Spec

- Document: ARCHITECTURE.md section 2: the consuming application owns startup and the event loop. Lantern is that application for its own core.
- Section: the binary's startup from a network directory, and its loop over the node core, libp2p, discv5 and the execution engine.

- Use: the application code is core code: the same instructions on every OS of an ISA, `asm/core/<ISA>/app.s`. It calls the functions of [shell.md](shell.md) and the shell functions of asm-libp2p.

## Function `lantern_app_options`

Reads the command line options into an `AppOptions`.

### Signature

```
lantern_app_options(args, options, fault) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `args` | input | [`ArgList`](#type-arglist) |
| `options` | output | [`AppOptions`](#type-appoptions) |
| `fault` | output | u64: the index of the first faulty argument (the one that holds a faulty value), or the argument count when `--network-dir` is missing |

### Returns

- `LANTERN_OK`: `options` holds the options.
- `LANTERN_INVALID_OPTION`: an argument is not an option below, an option has no value or an empty one (`--supernode` or `--archive`: a value; `--metrics` may have an empty value), a number is not decimal digits of a value in its range, an address is not 4 decimal numbers of 0 to 255 with dots between them, a `--metrics` value is not names of categories or sub categories with commas between them, `--network-dir` is missing, one of `--checkpoint-state` and `--checkpoint-block` is given without the other, or `--archive` is given without `--data-dir`; a missing option's fault is the count of arguments.

### Function does

- Passes the numeric substring, a byte count and a separate output word to `lantern_app_decimal`. Checks the status before loading the parsed value.
- Takes each option as `--name value` or `--name=value`; `--supernode` and `--archive` as `--name` alone.
- `--network-dir` sets `network_dir`: a directory with `config.yaml` and `genesis.ssz`. Without it: required.
- `--execution-endpoint` sets `execution`: `host:port`, with or without `http://`. Without it: no execution engine.
- `--jwt-secret` sets `jwt_secret`: a file of 64 hex digits, with or without `0x`.
- `--boot-nodes` sets `boot_nodes`: ENRs (`enr:` and base64url), with commas between them.
- `--port` sets `port`: 1 to 65535: the TCP port of libp2p and the UDP port of discv5. Default: 9000.
- `--enr-address` sets `enr_address`: an IPv4 address in dotted decimal, for the node record.
- `--http-address` sets `http_address`: an IPv4 address in dotted decimal: the Beacon API listens on it. Default: 127.0.0.1.
- `--http-port` sets `http_port`: 1 to 65535: the Beacon API. Default: 5052.
- `--http-max-connections` sets `http_max_connections`: 1 to 4096: the Beacon API's connections at a time. Default: 64.
- `--target-peers` sets `target_peers`: 1 to 1024. Default: 64.
- `--threads` sets `threads`: 1 to 1024, the threads of lantern, its loop's included; above `SHELL_POOL_MAX` (64) the pool takes 64. Default: 4.
- `--data-dir` sets `data_dir`: a directory for the node's history: the segment files of [db.md](db.md). Without it: the node keeps its history in memory.
- `--checkpoint-state` sets `checkpoint_state`: a file of the SSZ bytes of a finalized `BeaconState`: the post-state of the checkpoint block. Without it: the node starts from `genesis.ssz`.
- `--checkpoint-block` sets `checkpoint_block`: a file of the SSZ bytes of that block's `SignedBeaconBlock`.
- `--log-level` sets `log_level`: `error`, `warn`, `info` or `debug`: the log lines of that level and the levels before it. Default: `info`.
- `--supernode`, alone, sets `supernode` to 1: the node custodies every custody group (node.md, `NODE_FLAG_SUPERNODE`). Default: 0: the groups of max(`SAMPLES_PER_SLOT`, `CUSTODY_REQUIREMENT`).
- `--builder` sets `builder`: `host:port` of a builder (mev-boost), with or without `http://`: the Builder API of builder-specs v0.6.1. Without it: no builder.
- `--archive`, alone, sets `archive` to 1: the node keeps a finalized state in its `Db` each `DB_ARCHIVE_DIFF` (256) slots, so any old state is a short replay (node.md, the archive). Default: 0: no state records.
- `--metrics` sets `metrics`: the metrics the metrics server serves, with commas between them: each a category, with all its sub categories, or `<category>.<sub>` ([metrics.md](metrics.md#type-metricentry)); an empty value: none, and no metrics server. Default: `beacon`.
- `--metrics-address` sets `metrics_address`: an IPv4 address in dotted decimal: the metrics server listens on it. Default: 127.0.0.1.
- `--metrics-port` sets `metrics_port`: 1 to 65535: the metrics server. Default: 8008.
- Keeps the last value of an option given twice.
- Drops `http://` at the start of `--execution-endpoint` and of `--builder`.
- Takes each `--metrics` name only in lowercase; a name given twice, or a sub category of a category also given, adds no more bits.
- `options` holds the defaults for the options not given; a text field is an `Arg` of the bytes of `args`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 144 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_options`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `args`, `options`, `fault`.

## Function `lantern_app_main`

Runs the beacon node until the process ends.

### Signature

```
lantern_app_main(args) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `args` | input | [`ArgList`](#type-arglist): the program's arguments, without its name |

### Returns

- 1: the options are faulty; a line on the standard error names the argument.
- 2: the start failed: a file is missing or faulty, or the OS gave no memory or no socket; a line on the standard error says which.

### Function does

- Reads the options with lantern_app_options.
- Reads `config.yaml` of the network directory with lantern_config_parse over the pinned config of the preset, and `genesis.ssz` with lantern_<fork>_node_anchor of the fork of its slot.
- A `StateCache` ([state.md](state.md#type-statecache)) for the anchor file's bytes / 121 + 65536 validators, from lantern_state_cache_size, lantern_shell_map and lantern_state_cache_init, at `CONFIG_STATE_CACHE` of the config before the store and the node start, so each state root of the node goes through it; with no memory for it, none. A `CommitteeCache` ([block-processing.md](block-processing.md#type-committeecache)) for as many validators, from lantern_committee_cache_size, lantern_shell_map and lantern_committee_cache_init, at `CONFIG_COMMITTEE_CACHE` the same way, and a `PubkeyCache` ([block-processing.md](block-processing.md#type-pubkeycache)) for as many, from lantern_pubkey_cache_size and lantern_pubkey_cache_init, at `CONFIG_PUBKEY_CACHE`. Then the pool of `--threads` (lantern_app_pool): its workers, the `StateCache`'s `pool`, and the anchor state's keys checked into the `PubkeyCache` with jobs on it.
- The startup caller writes the checked CommitteeCache size into a fresh private mapping and publishes its address only after initialization succeeds. A sizing or mapping failure skips that cache.
- Makes a new secp256k1 key. Starts the store (lantern_get_forkchoice_store), the node (lantern_node_init, with `NODE_FLAG_ENGINE` and `NODE_FLAG_ETH1` when it has an execution endpoint, `NODE_FLAG_DISCV5`, `NODE_FLAG_FEW_STATES` (a mainnet state is some hundreds of MB, and the blocks past F are some tens), `NODE_FLAG_SUPERNODE` with `--supernode`, `NODE_FLAG_BUILDER` with `--builder` and its text as the anchor's `builder_host`, and the anchor's `node_id`: keccak256 of the key's uncompressed point, x then y, in reverse byte order), the libp2p state with that key, and the discv5 state with the same key, the `ip` of `--enr-address`, and the `udp` and `tcp` of `--port`.
- Decodes the KZG trusted setup with crypto_kzg_trusted_setup_of_bytes: include/trusted_setup_4096.bin, the compressed points of `presets/<preset>/trusted_setups/trusted_setup_4096.json` of the pinned spec (the same file for both presets): the 4096 of `g1_lagrange`, the 4096 of `g1_monomial`, then the 65 of `g2_monomial`.
- Listens on TCP `--port` and binds UDP `--port` on every address, through the shell of asm-libp2p, gives each boot node to discv5, and listens for the Beacon API ([beacon-api.md](beacon-api.md)) on TCP `--http-address` and `--http-port`.
- A discv5 step when it has events or its WAKEUP is due (asm-discv5 node.md, discv5_step): with the datagrams of the UDP socket and the records to add as its events, a scratch of `DISCV5_SCRATCH_SIZE` bytes, and an `ActionList` whose room, its size less its 24 header bytes (`DISCV5_BL_FIXED`), is at least `DISCV5_ACTIONS_BASE` + events × `DISCV5_ACTIONS_PER_EVENT`: at the start for 64 events, and new memory from lantern_shell_map for more. A status other than `DISCV5_OK` gives a line `discv5: status <n>`, and the step's events are dropped.
- The case it fixes (lantern on Hoodi and mainnet, 2026-11-24): the room was counted with the header, 24 bytes short, so each step of 64 events or more gave `DISCV5_BUFFER_TOO_SMALL` and lost its datagrams; 64 or more queue up while the node loads its anchor.
- The Beacon API's connections, through a second shell context of asm-libp2p:
  - A new connection takes a free slot of `--http-max-connections`; with none free, it is refused. The node's `NodeRoom` has `api_streams` `--http-max-connections`, `pool` 4096 (`APP_POOL`): the pool's operations (node.md, `NodePool`), `proposers` 4096 (`APP_PROPOSERS`): the fee recipients of prepareBeaconProposer (node.md, `NodeProposer`), `eth1_blocks` and `eth1_deposits` 4096: the eth1 follower's window and deposits (node.md), and `responses` 16 (`APP_RESPONSES`) of `response_bytes` 13 MiB (`APP_RESPONSE_BYTES`): the replies to the node's own requests, each up to a chunk of `MAX_PAYLOAD_SIZE` (node.md, `NodeResponse`).
  - Its bytes join the slot's buffer of `APP_API_BUFFER` bytes: `APP_API_HEAD_MAX` (16384) + `APP_API_BODY_MAX` (1048576) + `APP_API_HEAD_MAX`.
  - While the slot waits for no answer, lantern_http_request reads the buffer with `head_max` `APP_API_HEAD_MAX` and `body_max` `APP_API_BODY_MAX`. `LANTERN_OK` or `LANTERN_INVALID_HTTP`: a `NODE_EV_API` of the slot's connection and the `HttpRequest`, and the slot waits for the answer. `LANTERN_HTTP_MORE` with a full buffer: a `NODE_EV_API` of an `HttpRequest` with `status` 413. The `used` bytes leave the buffer.
  - `NODE_ACT_API_SEND`: its bytes go to the connection; with `last` 1 the slot waits for no answer, and the buffer is read again. `NODE_ACT_API_CLOSE`: the connection closes once its bytes are sent: at once with no bytes in flight, else at the SENT event that leaves none, since the shell's CLOSE drops the bytes it still holds. An action of a slot's older connection, or of one that closes, is dropped.
  - A slot counts its bytes in flight: those of each `NODE_ACT_API_SEND` it took, less those of each SENT event of the shell. After a `NODE_ACT_API_SEND` with `last` 0, a `NODE_EV_API_SENT` of the connection goes to a later step once its bytes in flight are at most `APP_API_SEND_WINDOW` (131072) - `NODE_API_CHUNK` (65536), at once when they are already; so the shell's send buffer of `APP_API_SEND_WINDOW` bytes never overflows.
  - The shell's CLOSED of a slot's connection: a `NODE_EV_API_CLOSED` of it, and the slot is free.
  - A connection whose slot waits for no answer, with no bytes in 30000 ms (`APP_API_IDLE_MS`), closes; so does one that waits to close with no bytes sent in that time.
  - The connection of a slot is its index + 2^32 times its generation, which grows by 1 with each new connection of the slot.
  - A `NODE_EV_API_IDENTITY` at the start and at each record of discv5: the peer ID in base58btc, `enr:` and the record in base64url, `/ip4/<--enr-address>/tcp/<--port>/p2p/<peer ID>` and the same with `udp` (empty with no `--enr-address`), the version `lantern/v0.1.0`, and the commit of the build.
  - The commit of the build: the first 8 hex digits of the checkout's HEAD, which platform/objects.sh gives the assembler of app.s as `LANTERN_COMMIT`; 0 with no git checkout.
- With `--metrics` categories, the metrics server ([metrics.md](metrics.md)), through a third shell context of asm-libp2p:
  - It listens on TCP `--metrics-address` and `--metrics-port`, with `APP_MET_CONNS` (4) connections at a time, each with a send buffer of `APP_MET_WINDOW` (1 MiB); a new connection with no free slot is refused. A line `metrics on TCP <address>:<port>`; a failed listen gives `listen on TCP port <p>: error <n>` and status 2.
  - A connection's first `METRICS_HEAD_MAX` bytes go to lantern_metrics_answer, with the bits of `--metrics` and these sources: lantern_metrics_node of the node and the store; the head's `MetricsState` from lantern_<fork>_metrics_state of the fork of its state's slot, with the head block's bytes (a ByteList of no bytes when the app does not hold them), made again only when the head's `state_id` changes; the node's `NodeMetrics`; the app's `AppMetrics`.
  - `LANTERN_HTTP_MORE` waits for more bytes. `LANTERN_BUFFER_TOO_SMALL` doubles the answer's memory (`APP_MET_OUT`, 1 MiB, at first; the slot keeps it for its next connection), at most `APP_MET_TRIES` (8) times, after which the connection closes.
  - The answer goes in SENDs of at most `APP_MET_PIECE` (65536) bytes while the bytes in flight stay within `APP_MET_WINDOW`; once the last bytes are out and none is in flight, the connection closes.
  - A connection with no bytes in or out for `APP_API_IDLE_MS` closes.
- With an empty `--metrics`: no metrics server, and no socket for it.
- The metrics the app keeps (metrics.md, `AppMetrics`), whatever `--metrics` is:
  - Each work: its run time, from the clock of libp2p_shell_clock in microseconds, from before its first lantern_node_run to its WORK_DONE event, in the `work_seconds` Histogram of its kind's slot; a result other than `LANTERN_OK` adds 1 to `work_failures` of the slot. The slot of each kind is `METRIC_WORK_SLOTS` (include/metrics.inc), the kinds of each processing sub category together.
  - A GOSSIP work: by the topic of `arg` & 255 (13 or less, else 0) and its result (`LANTERN_VALID` accept, `LANTERN_GOSSIP_REJECT` reject, else ignore); its run time by topic; the counts and delays of the `beacon` category (the slot of an attestation at `NodeEvent_root`, of a block at bytes 100 to 108 of its `SignedBeaconBlock`).
  - A SERVE work: by the method of (`arg` / 256) & 255 (15 or less, else 0). A SLOTS work whose `arg`, or an IMPORT_BLOCK work whose block's slot (bytes 100 to 108 of its `SignedBeaconBlock`), is in a later epoch than the slot of its `state_a` before the run: an epoch transition and its run time (the import runs process_slots, so the epoch transition, inside it).
  - Each lantern_node_step: its run time.
  - The events of the libp2p shell that go to the node: RECEIVED and SENT add their bytes; ACCEPTED, CONNECTED, DIAL_FAILED and CLOSED add 1. Each datagram of discv5, each SEND of discv5, each NODE_FOUND and each discv5 status line add 1, as does each `NODE_ACT_DISCV5`.
  - Each log line written adds 1 by its level: error, warn, info, debug. Each `NODE_EV_API` adds 1; the first SEND of each answer adds 1 by the first digit of its status (2 to 5), and a 2xx to the successes.
  - Each `NODE_ACT_DB_APPEND` adds 1 and its buffer's bytes by kind (sidecar when its `sidecars` field is 1); `NODE_ACT_DB_ARCHIVE` 1 of kind state; `NODE_ACT_DB_DROP` 1; each `anchor.ssz` written 1, with its run time from before lantern_node_state_bytes to the synced directory; each `cannot write` line of the history 1.
- At each answer of the metrics server, `MetricsProcess`: lantern_shell_process ([shell.md](shell.md)), the BufferId table's entries and their bytes, the start's Unix time and the microseconds since it, the execution engine's connection state, and the Beacon API's slots in use.
- Loops: reads the clock; passes each libp2p shell event, each discv5 record found, each execution engine response and the time to lantern_node_step; performs its actions (on `LANTERN_BUFFER_TOO_SMALL` of lantern_node_step it grows the buffer that `short` names: the node with lantern_node_copy and twice the `NodeRoom` capacity that `room` names, or twice the room of the actions or the scratch; after 64 tries a line `a node step: no room in buffer <short>`); runs each work with lantern_node_run, with the KZG settings, and with more room when it asks; waits for the sockets of the libp2p context until the next wakeup, at most 100 ms (`APP_WAIT_MS`), and at most 5 ms (`APP_API_WAIT_MS`) while a Beacon API or metrics connection is open, since that wait does not see their sockets (they are read after it), and not at all while events wait for the next step.
- With `--builder`, each `NODE_ACT_BUILDER` takes a free slot of `APP_BUILDER_SLOTS` (4), as the node makes at most that many calls at a time (node.md, the builder calls): a new connection to the builder's address, through the execution engine's shell context, takes the request's bytes; what it reads joins the slot's buffer of `APP_BUILDER_BUFFER` (1048576) bytes. At the shell's CLOSED of the connection: a `NODE_EV_BUILDER` of the call with the bytes it read, or with the failure bit when it read none, and the slot is free. A full buffer, or `APP_BUILDER_MS` (10000) since the dial, closes the connection.
- `NODE_ACT_STATE_BYTES`: new memory from lantern_shell_map with lantern_node_state_bytes of the fork of the state's slot, kept as `NODE_ACT_BYTES_PUT` keeps bytes; with no memory, a ByteList of no bytes.
- `NODE_ACT_BYTES_JOIN`: new memory from lantern_shell_map with the ByteLists of the ids one after another, each at a multiple of 8, kept as `NODE_ACT_BYTES_PUT` keeps bytes; with no memory, or an id with no bytes, a ByteList of no bytes.
- `NODE_ACT_STATE_COPY` and `NODE_ACT_BYTES_PUT`: new memory from lantern_shell_map with a copy of the bytes. When the source is at a multiple of 8, a whole page of 4096 bytes that is all zero is not written, as the new memory is zero already: the OS keeps no memory for it, so a state's free room costs none. The last part of a page is copied, so a size that is no multiple of 8 (a state's) keeps this.
- The BufferId table: an entry of the id, the address and the size of each buffer the node's actions keep (`NODE_ACT_BYTES_PUT`, `NODE_ACT_STATE_COPY`, `NODE_ACT_BYTES_NEW`, `NODE_ACT_BYTES_JOIN`, `NODE_ACT_STATE_BYTES`). It starts with room for `APP_BUFS_CAP` (64) entries; a full table moves to new memory from lantern_shell_map with twice the room, and its old memory goes back to lantern_shell_unmap. With no memory for that, the new buffer is not kept, and a work of its id logs `an action's BufferId`.
- Writes a line `slot <s>, head 0x<the head root's first 8 bytes>, finalized epoch <e>, earliest slot <n>` to the standard output at each new slot of the store, with the node's `earliest_slot` (it falls as the backfill's blocks join the history), and a line `peers <n>` when the count of connected peers changes.
- With `--data-dir`: makes the directory (one already there will do), and starts the node with `NODE_FLAG_DB` and a `Db` room of `DB_SEGMENT_SLOTS` slots and `APP_DB_ROOTS` (4096) roots; a short room grows as the node's other parts do. The anchor's `archive_slots` is `DB_ARCHIVE_DIFF` (256) with `--archive`, else 0.
- The segment files of the history: `<dir>/b<n>.seg` for blocks, `<dir>/s<n>.seg` for sidecars and `<dir>/a<n>.seg` for states, with n the segment's number in decimal.
- `NODE_ACT_DB_APPEND`: one file of each kind stays open. A record of another segment closes it and opens that one with lantern_shell_open to append, cut to the record's offset with lantern_shell_truncate. The record goes in three appends: its `DbRecord`, its bytes, and zero bytes to a multiple of 8. A failure gives a line `cannot write <path>: error <n>` on the standard error, and the file closes, so the next record opens it again.
- A SERVE work whose data is a `NODE_DB_REF`: lantern_node_run gets the record's own ByteList, at its byte 56, in its segment file mapped with lantern_shell_map_file. Up to `APP_DB_MAP_COUNT` (4) files stay mapped, the oldest map going first; a record past a map's end maps its file again. A record not in its file, or whose ByteList header is not of its bytes, is a buffer the work does not name.
- An API_ENCODE or API_CHUNK work whose data is a `NODE_DB_REF` gets the record's ByteList as a SERVE work does. An API_CHUNK work's event has room for `NodeEvent_api_bytes` + 24 + `NODE_API_CHUNK` bytes.
- `NODE_ACT_DB_ARCHIVE`: the state's bytes in new memory from lantern_shell_map with lantern_node_state_bytes of the fork of its slot; above offset 0, the diff of lantern_db_state_diff against the record at offset 0 of the segment's file, mapped as a SERVE's record is, in new memory too. The record goes as a `NODE_ACT_DB_APPEND`'s does, in the state segments' open file, with the `DbRecord`'s ByteList header and `length` of its bytes; the memory is then freed. The node's next step gets a `NODE_EV_DB_ARCHIVE` of the segment, the offset and the `DbRecord`, of kind 0 after a failure, which also gives a `cannot write` line.
- A `NODE_WORK_ARCHIVE_LOAD` gets its `data` and its `state_b`, `NODE_DB_REF`s, as a SERVE work gets its `data`.
- `NODE_ACT_DB_DROP`: the segment's file goes: the open file of its kind closes when it is that segment, a map of it goes, and the file is deleted with lantern_shell_remove.
- `NODE_ACT_DB_STATE` of a block at the first slot of its epoch, above the slot of the last one this run wrote, so each finalized epoch whose first slot has a block (a restart begins at the last one, and syncs only the blocks after it; a restart's get_forkchoice_store takes the anchor's epoch for its checkpoints, and on_block looks up the checkpoint's block at that epoch's first slot, below a later anchor's block): the open segment files are synced; `<dir>/anchor.tmp` gets two ByteLists, the second at the first multiple of 8 after the first: lantern_node_state_bytes of the state, then the block's message, its bytes from 100 of the `SignedBeaconBlock`; it is synced, renamed over `<dir>/anchor.ssz`, and the directory is synced. A failure gives a `cannot write` line.
- Each `NODE_ACT_DB_STATE` whose `custody_count` and `custody_slot` are not those of the anchor or of the last one written: `<dir>/custody.bin` gets them, 16 bytes, synced. A failure gives a `cannot write` line.
- A start with `--checkpoint-state` and `--checkpoint-block`, and no `<dir>/anchor.ssz`, takes them in place of `genesis.ssz`: the two files go into one buffer in the form of `anchor.ssz` (the state's bytes, then the block's message from byte 100 of its `SignedBeaconBlock`) for lantern_node_anchor_block of the fork of the state's slot; a block file below 184 bytes gives a line `<path>: too short`. The anchor's `history_slot` is its slot. Then a line `checkpoint at slot <n>` on the standard output.
- A start with `--data-dir` and a `<dir>/custody.bin` of 16 bytes: the anchor's `custody_count` and `custody_slot` are its two u64.
- A start with `--data-dir` and a `<dir>/anchor.ssz` reads it in place of `genesis.ssz` and of the checkpoint files, with lantern_node_anchor_block of the fork of its state's slot. The first block segment file there, from 0 to the anchor's segment, gives the anchor's `history_slot`; the `Db` has room from it to the last block segment file there from the anchor's on, and a segment more, with a power of two of roots above twice those slots. After lantern_node_init, while the `Db`'s `first_slot` leaves its room short of that end (a start from a checkpoint puts it at the backfill's target, node.md), `db_slots` doubles, then `db_roots` while it is not above twice `db_slots`, as a short room grows. Then each segment file goes to lantern_node_db_scan, the blocks', then the sidecars', then the states', and a file with bytes after its last whole record is cut there. Then a line `restart at slot <n>` on the standard output. The node syncs the blocks after the anchor from its peers; those the `Db` holds already get no second record.
- The log: each line is the UTC time of lantern_shell_time_ms as `YYYY-MM-DD HH:MM:SS.mmm`, a space, its level in 5 characters (`ERROR`, `WARN `, `INFO ` or `DEBUG`), a space, the message and an LF. A line goes out when its level is at most `log_level`, in the order error, warn, info, debug: ERROR and WARN lines to the standard error, INFO and DEBUG lines to the standard output.
  - ERROR: the lines of a faulty option or a failed start, `cannot write`, and `a node step: no room`.
  - WARN: `block <slot> not imported: result <n>` for a `NODE_WORK_IMPORT_BLOCK` whose result is neither `LANTERN_VALID` nor `LANTERN_NEED_JUSTIFIED_STATE`.
  - INFO: the lines of the start, `checkpoint at slot`, `restart at slot`, the slot line and the `peers` line; and `block <slot> imported, <a> attestations` for a `NODE_WORK_IMPORT_BLOCK` with `LANTERN_VALID`, with the count of the event.
  - DEBUG: `work <kind> result <n>` for each work that lantern_node_run ran, with its `NODE_WORK_*` kind and result.
- Allocates scratch for twice the anchor-file extent plus 64 MiB, rounded up to eight bytes.
- Checks the initial allocation formulas and retry doubling for overflow before allocating or releasing their mappings.
- Writes the actual scratch extent into its first eight bytes before each call that takes it. Lists carved from its end stay 8-byte aligned.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_main`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `args`.

## Function `lantern_app_actions`

Does the actions of a node step, in order.

### Signature

```
lantern_app_actions()
```

### Function does

- First lantern_app_sigs: the gossip attestation signatures of the step, checked at once on the pool.
- Does BYTES_PUT, STATE_COPY, STATE_FREE and BYTES_FREE on the BufferId table, and each WORK with lantern_app_work, in the order of the step's actions.
- Hands each Beacon API, database, discv5, engine and builder action to its part of the app.
- For STATE_FREE and BYTES_FREE, look up the id and skip absent entries. Save the mapping address and size, call [lantern_app_buf_drop](#function-lantern_app_buf_drop) with the selected byte offset, and release the saved mapping only after success.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_actions`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_alloc`

Makes new memory for a pair of the App.

### Signature

```
lantern_app_alloc(pair, bytes) -> memory
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pair` | input | u64 in a register: the offset of an address and size pair in the App |
| `bytes` | input | u64 in a register |

### Function does

- The pair at the App + `pair` becomes new memory of `bytes` bytes, its first u64 the size.
- Returns the memory, or 0 when the OS gives none.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_alloc`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `pair`, `bytes`.

## Function `lantern_app_api_action`

Does a node's NODE_ACT_API_SEND or NODE_ACT_API_CLOSE.

### Signature

```
lantern_app_api_action(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Sends the action's bytes on its connection, or closes it.
- After the bytes with last 1, starts the slot's next request.
- Drops an action of a connection that is no longer open.
- Pass the view at slot offset 32 to [lantern_app_api_due](#function-lantern_app_api_due). On success with a nonzero flag, queue NODE_EV_API_SENT for that connection.
- Encode the connection notification with [lantern_app_api_note](#function-lantern_app_api_note) and submit the 24-byte event to [lantern_app_event_put](#function-lantern_app_event_put) on success.
- Pass payload capacity, used length and request size to [lantern_app_api_room](#function-lantern_app_api_room). Only on success, flush if the offset changed and reserve the bytes at the returned offset.
- To close a live connection, check its generation with [lantern_app_api_slot](#function-lantern_app_api_slot), reserve a CLOSE with [lantern_app_api_room](#function-lantern_app_api_room) and call [lantern_app_api_close](#function-lantern_app_api_close). A stale ID or insufficient room skips the close.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_action`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_api_close`

Write a CLOSE action for a live Beacon API connection and mark its slot as closing.

### Signature

```
lantern_app_api_close(view, mode, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the u64 connection ID |
| `mode` | state | pointer to the slot's u64 mode |
| `out` | output | pointer to a reserved 24-byte shell action |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Provide three pairwise disjoint, 8-byte aligned regions of 8, 8 and 24 bytes without address wrap. Keep the input stable and reserve the mode and action exclusively for writing, clear of code and the return address. All fields are public.
- Check the slot and generation, reserve room and keep the connection live throughout the call. Own the queued action until delivery and retain the slot until the shell reports CLOSED for that generation.

### Function does

- Write the size 24, action kind 5 and complete connection ID, then set the slot mode to 3 (closing).

### Function never

- Reads the previous mode or action, releases the slot, retains pointers, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 7 instructions on x86-64, 10 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_close`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `mode`, `out`.

### Reference

- [ETHLIB connection decoding and close record](../../lean/Reference/LanternReference/AppApiClose.lean), [guarded vectors](../../tests/generator/app_api_close.py) and [linked caller checks](../../tests/runner/check_app_api_close_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_api_close/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_api_close/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_api_close/Statement.lean).

## Function `lantern_app_api_due`

Consume a pending API_SENT notification once another chunk fits in the send window.

### Signature

```
lantern_app_api_due(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | state | pointer to two u64 words at slot offset 32, bytes in flight and notification pending |
| `out` | output | pointer to one u64 notification flag |

### Returns

- `LANTERN_OK` for every admitted call.

### Caller must

- Provide disjoint, 8-byte aligned extents of 16 and 8 bytes without address wrap. Borrow the view exclusively for reading and permit writes to the pending word. Reserve the output exclusively for writing. Keep both clear of code and the return address. All fields are public.
- Check status before using the flag. For a nonzero flag, queue NODE_EV_API_SENT for the connection that owns this slot.

### Function does

- If bytes in flight are at most 65,536 (`APP_API_SEND_WINDOW - NODE_API_CHUNK`), return the pending word in the output and clear it. Otherwise write zero to the output and preserve the pending word.
- Preserve every other byte, including bytes in flight.

### Function never

- Reads the old output, retains pointers, queues events, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 11 modeled instructions on x86-64 and RISC-V, 9 on ARM64.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_due`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB decoding and window rule](../../lean/Reference/LanternReference/AppApiDue.lean), [guarded vectors](../../tests/generator/app_api_due.py) and [linked caller checks](../../tests/runner/check_app_api_due_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_api_due/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_api_due/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_api_due/Statement.lean).

## Function `lantern_app_api_flush`

Sends the Beacon API's shell actions.

### Signature

```
lantern_app_api_flush()
```

### Function does

- Passes the queued shell actions to libp2p_shell_perform; their results come at the next poll.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_flush`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_api_note`

Encode a connection notification for the next node step.

### Signature

```
lantern_app_api_note(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the event kind and connection identifier as two u64 words |
| `out` | output | pointer to 24 bytes for the encoded node event |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Provide disjoint, 8-byte aligned extents of 16 and 24 bytes without address wrap. Hold the input stable for reading and reserve the output exclusively for writing, clear of code and the return address. Both fields are public.
- Use `NODE_EV_API_SENT` or `NODE_EV_API_CLOSED` for node notifications. On success pass the 24-byte result to [lantern_app_event_put](#function-lantern_app_event_put).

### Function does

- Write the byte length 24, the event kind and the full connection identifier as consecutive little-endian u64 words. Preserve every byte outside the output. The encoding is defined for all bit patterns of both fields.

### Function never

- Reads the old output, retains pointers, queues events, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 7 instructions on x86-64, 8 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_note`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB decoding and notification format](../../lean/Reference/LanternReference/AppApiNote.lean), [guarded vectors](../../tests/generator/app_api_note.py) and [linked caller checks](../../tests/runner/check_app_api_note_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_api_note/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_api_note/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_api_note/Statement.lean).

## Function `lantern_app_api_poll`

Handles the Beacon API's sockets without waiting.

### Signature

```
lantern_app_api_poll()
```

### Function does

- ACCEPTED takes a free slot (ADOPT) or gets a REFUSE.
- RECEIVED joins its slot's buffer, and the slot reads it.
- SENT ends a slot's draining once its bytes are out; CLOSED frees the slot.
- A slot that waits for no answer with no bytes for `APP_API_IDLE_MS` closes, as does a draining one.
- Then the shell actions go out.
- Pass the view at slot offset 32 to [lantern_app_api_due](#function-lantern_app_api_due). On success with a nonzero flag, queue NODE_EV_API_SENT for that connection.
- Encode the connection notification with [lantern_app_api_note](#function-lantern_app_api_note) and submit the 24-byte event to [lantern_app_event_put](#function-lantern_app_event_put) on success.
- Pass payload capacity, used length and request size to [lantern_app_api_room](#function-lantern_app_api_room). Only on success, flush if the offset changed and reserve the bytes at the returned offset.
- To close a live connection, check its generation with [lantern_app_api_slot](#function-lantern_app_api_slot), reserve a CLOSE with [lantern_app_api_room](#function-lantern_app_api_room) and call [lantern_app_api_close](#function-lantern_app_api_close). A stale ID or insufficient room skips the close.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 192 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_poll`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_api_read`

Reads the next request of a Beacon API slot.

### Signature

```
lantern_app_api_read(slot)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | state | the connection's slot |

### Function does

- When the slot waits for no answer: lantern_http_request of its bytes, then a NODE_EV_API of the request, or of a fault's status (413 for a full buffer with no whole request).
- The request's bytes leave the buffer, and the slot waits for the answer.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_read`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `slot`.

## Function `lantern_app_api_room`

Choose the payload offset for a Beacon API shell action.

### Signature

```
lantern_app_api_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to three u64 words giving payload capacity, bytes used and bytes requested |
| `out` | output | pointer to a u64 byte offset within the payload |

### Returns

- `LANTERN_BUFFER_TOO_SMALL` if the request exceeds capacity. Ignore the output.
- `LANTERN_OK` otherwise. The offset is the used length if the request fits in the remaining space, or zero if a flush is needed.

### Caller must

- Supply disjoint, 8-byte aligned extents of 24 and 8 bytes without address wrap. Keep the input stable and reserve the output exclusively for writing, clear of code and the return address. All fields are public.
- Exclude the 24-byte list header from capacity. For a live reservation, keep the action list exclusive, with its used length within capacity. On success flush if the offset changed, then set the used length to offset plus request and fill the action at that offset. Leave the list unchanged on failure.

### Function does

- Compare the request to the capacity and compare the used length to the difference. On success, the sum of the returned offset and the requested size is within capacity even for lengths near the u64 limit.

### Function never

- Reads the previous output, writes outside the output, retains pointers, changes the list, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 13 instructions on x86-64, 11 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB word decoding and action reservation](../../lean/Reference/LanternReference/AppApiRoom.lean), [guarded vectors](../../tests/generator/app_api_room.py) and [linked caller checks](../../tests/runner/check_app_api_room_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_api_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_api_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_api_room/Statement.lean).

## Function `lantern_app_api_slot`

The slot of a Beacon API connection.

### Signature

```
lantern_app_api_slot(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first slot in a table with a fixed stride |
| `query` | input | pointer to three little-endian u64 words holding the connection, slot count and byte stride |
| `out` | output | pointer to one little-endian u64 byte offset |

### Returns

- Returns `LANTERN_OK` (0) even when no slot matches.

### Caller must

- Supply eight-byte aligned addresses and a stride divisible by eight, at least 16 bytes for a nonempty table. The count and stride must describe the readable table without address wrap.
- Keep both inputs readable, the output writable and separate from the inputs, code and return address, and synchronize access until return. The table and query are public.

### Function does

- Uses the low 32 bits of the connection as the slot index. For an in-range index, checks the first word against the high 32 bits of the connection and requires a nonzero state in the second word.
- Writes the byte offset from the table base for an open slot of the right generation. Otherwise writes `2^64 - 1`. Offset zero denotes the first slot.

### Function never

- Reads a slot outside the table, reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_slot`, local to the App object.
- Convention: the core ABI for each ISA.
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64, and a0 through a2 on RISC-V.
- The leaf changes rdi, rax and rcx on x86-64, x0 and x9 through x11 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`AppApiSlot.spec`](../../lean/Reference/LanternReference/AppApiSlot.lean) uses the [App connection lookup](../../lean/Reference/LanternReference/AppConnectionSlot.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). Lantern defines the connection layout for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_api_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_api_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_api_slot/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public query and slot fields. Callers establish the memory and layout requirements. The loader preserves the checked code, mappings and ISA profile.
- The [linked checks](../../tests/runner/check_app_connection_slot_linked.py) cover the leaf bytes and argument setup at each call. [Vectors](../../tests/runner/app_connection_slot.c) exercise bounds, generations and slot states.

## Function `lantern_app_api_start`

Starts the Beacon API and the node's identity texts.

### Signature

```
lantern_app_api_start() -> status
```

### Returns

- 0: the API listens.
- 2: a line went to the standard error.

### Function does

- Opens a shell context with `--http-max-connections` slots that listens on `--http-address` and `--http-port`, and the slots' buffers.
- Writes the identity's texts, the peer id, the addresses and the version, and the build's commit, in a NODE_EV_API_IDENTITY. Complete the record with [lantern_app_identity_put](#function-lantern_app_identity_put) and pass all 984 bytes to lantern_app_event_put only on success.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 304 bytes on x86-64 (return address included), 304 bytes on ARM64, 304 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_api_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_arg_path`

Prepares a checkpoint path for the shell.

### Signature

```
lantern_app_arg_path(args, arg, path) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `args` | input | aligned base of the argument bytes, normally an [ArgList](#type-arglist) |
| `arg` | input | [Arg](#type-arg), an offset from that base and a length |
| `path` | state | u64 length followed by 4096 payload bytes |

### Returns

- `LANTERN_OK` on completion. The shell reports an excessive length when it tries to use the path.

### Caller must

- Pass 8-byte aligned pointers. The 16-byte argument descriptor must be readable. If the length is at most 4096, the indicated bytes must be readable. The ranges fit without wrapping. The writable 4104-byte path is separate from the descriptor and the source through the end of the requested slice.
- The App lends the length and payload at `APP_PATH + 16` and retains the ByteList header.

### Function does

- Set the length and replace that many payload bytes from the argument, preserving the remaining bytes. If the length exceeds 4096, store 4097 instead and preserve the entire payload. All inputs and state are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_arg_path`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x2, x9 to x12 and flags, rax, rcx, rdx, rdi, r8 and flags, a0, a2, t0 to t3.
- Argument order: `args`, `arg`, `path`.

### Reference

- [ETHLIB decoding and path copy](../../lean/Reference/LanternReference/AppArgPath.lean)

### Proofs

- `equal` covers the path copy and overflow sentinel, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_arg_path/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_arg_path/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_arg_path/Statement.lean).

## Function `lantern_app_base58`

The base58btc text of bytes.

### Signature

```
lantern_app_base58(bytes, n, out, work) -> length
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | `n` bytes, at most 48 |
| `n` | input | u64 in a register |
| `out` | output | the text |
| `work` | scratch | 72 bytes |

### Function does

- Writes a 1 for each leading zero byte, then the digits; returns the text's length.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 0 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_base58`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64: x0, x4, x9 to x15.
- Argument order: `bytes`, `n`, `out`, `work`.

## Function `lantern_app_base64url`

Decode one four-character base64url group for a boot record.

### Signature

```
lantern_app_base64url(view, table, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Little-endian u64 with four source bytes in memory order and four zero bytes |
| `table` | input | 256 little-endian u64 entries indexed by the byte value |
| `out` | output | One little-endian u64 holding the decoded group or invalid-character flags |

### Returns

- Returns `OK` (0) for every group, including those with invalid characters. The caller checks the output flags before using the decoded bytes.

### Caller must

- Lend public, 8-byte aligned regions of 8 and 2048 readable bytes and 8 exclusive writable bytes. The output must be disjoint from both inputs.
- Supply ETHLIB's RFC 4648 section 5 sextet number for each valid character and 2^24 otherwise. The proof requires agreement for the indexed entries. The linked check verifies all 256 entries.
- Supply ASCII A for any absent characters in the last group. Keep the original count to determine the number of output bytes.

### Function does

- Combine the four entries by shifting them left by 18, 12, 6 and 0 bits respectively and taking the bitwise OR. A valid result fits 24 bits. Invalid characters set the corresponding bits 42, 36, 30 or 24.
- The first decoded byte occupies bits 16 through 23, the second bits 8 through 15 and the last bits 0 through 7.

### Function never

- Reads the prior output, changes input bytes, calls another function or retains pointers.

### Effects

- Writes one output word.

### Limits

- Stack use including return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- L0, local to the app object. The core ABI receives pointers in the order `view`, `table`, `out`.

### Reference

- [AppBase64url.ref](../../lean/Reference/LanternReference/AppBase64url.lean) uses ETHLIB's `decodeSextet`. Theorems `packed`, `full`, `pair` and `triple` relate the packed number and canonical groups to `decodeList`. The boot option parser retains its own termination and partial-group rules.

### Proofs

- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_base64url/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_base64url/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_base64url/Statement.lean).

## Function `lantern_app_boot_nodes`

Gives the node the records of --boot-nodes.

### Signature

```
lantern_app_boot_nodes()
```

### Function does

- Queues a NODE_EV_ENR of each record of `--boot-nodes`, with commas between them.
- Writes a line on the standard error for a record that is not "enr:" and base64url.
- Decode groups of four through [lantern_app_base64url](#function-lantern_app_base64url). Stop at the first equals sign or the end. Fill a short final group with ASCII A, check status and reject invalid character flags before accepting the first n−1 bytes of a group of n characters. As before, discard leftover bits including a lone valid sextet. Reject a record exceeding 512 decoded bytes before queuing it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_boot_nodes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_buf_add`

Adds a BufferId table entry.

### Signature

```
lantern_app_buf_add(id, memory, bytes) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 in a register |
| `memory` | input | the buffer |
| `bytes` | input | u64 in a register |

### Returns

- 0: the table has the entry.
- 1: `id` is 0 or in use, or there is no memory.

### Function does

- When full, reject an inconsistent, zero or non-doublable capacity. Get the live and doubled byte lengths from [lantern_app_buf_grow](#function-lantern_app_buf_grow) and check status. Map the larger table, copy the live entries, publish the new base and capacity, then release the old mapping. Allocation failure leaves the old table intact.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 80 bytes on ARM64, 80 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_buf_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `id`, `memory`, `bytes`.

## Function `lantern_app_buf_drop`

Remove one occupied BufferId entry by moving the last row into its place.

### Signature

```
lantern_app_buf_drop(index, count, rows) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | Byte offset of the selected entry, little-endian u64 |
| `count` | state | Number of live entries, little-endian u64 |
| `rows` | state | Occupied prefix of the table, 24 bytes per entry, each an id, address and size in little-endian u64 words |

### Returns

- Returns `OK` (0) for every valid selection.

### Caller must

- Lend disjoint, 8-byte-aligned public regions. Supply 8 readable bytes for the index and 8 exclusively accessible bytes for the count. Establish the table extent independently and lend the live prefix exclusively for this call.
- The count must match the occupied prefix and the byte offset must select one complete row at a multiple of 24. The action handler checks the lookup before deriving the offset and saves the removed mapping for release.

### Function does

- Decrement count. Replace the selected row with all three original words of the final entry. Removing the final entry itself changes only the logical count.

### Function never

- Follows a recorded pointer, retains a pointer, calls another function or accesses the OS.

### Effects

- Writes only count and the selected row. The caller retains ownership of all mappings.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V. Takes 15 instructions on x86-64 and ARM64 and 16 on RISC-V.

### ABI

- L0, local to the app object. The core ABI takes pointers in the order `index`, `count`, `rows`.

### Reference

- [AppBufDrop.ref](../../lean/Reference/LanternReference/AppBufDrop.lean) decodes the count and the three source words with ETHLIB.

### Proofs

- See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_buf_drop/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_buf_drop/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_buf_drop/Statement.lean).

## Function `lantern_app_buf_find`

Look up a BufferId in the application buffer table.

### Signature

```
lantern_app_buf_find(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the buffer table |
| `query` | input | pointer to three little-endian u64 words (ID, count, byte stride) |
| `out` | output | pointer to a little-endian u64 index |

### Returns

- Returns `LANTERN_OK` (0) whether the ID was found or missing.

### Caller must

- Supply a readable table and query and a writable output word for the call.
  Derive the query count and stride from the actual extent of the table.
  Keep the output separate from the code and the return address.
  Synchronize access through return. The IDs and layout are public.
- The App uses a 24-byte stride with the BufferId at the start of each row.

### Function does

- Reads the ID at the start of each row in order, stopping at the first match.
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
- Symbol: `lantern_app_buf_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the status in x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rdi and rcx, and on RISC-V a0 and t0 to t2.
- Argument order: `table`, `query`, `out`.

### Reference

- [`AppBufFind.spec`](../../lean/Reference/LanternReference/AppBufFind.lean) uses the [shared first-match search](../../lean/Reference/LanternReference/NodeFindHandle.lean) on unsigned IDs decoded with pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). The table layout belongs to Lantern.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_buf_find/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_buf_find/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_buf_find/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public ID and table. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_app_connection_slot_linked.py) cover each direct call and the three-pointer argument setup. [Vectors](../../tests/runner/node_find_handle.c) exercise empty tables, missing IDs, duplicate matches and the 24-byte application stride.

## Function `lantern_app_buf_grow`

Compute the copy and mapping sizes for doubling the BufferId table.

### Signature

```
lantern_app_buf_grow(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Two little-endian u64 words giving capacity and live entry count |
| `out` | output | Two little-endian u64 words giving bytes to copy and bytes to map |

### Returns

- Returns `OK` (0) for a supported table.

### Caller must

- Lend two disjoint public 16-byte buffers with 8-byte alignment, the view readable and the output exclusively writable.
- Supply live ≤ capacity and capacity ≤ floor((2^64 − 1) / 48). The insertion path checks both bounds before growth.

### Function does

- Count 24 bytes per live entry and 24 bytes per entry in the doubled capacity. The latter size is twice the extent of the old mapping.

### Function never

- Reads old output, modifies the view, retains pointers or calls another function.

### Effects

- Writes the two lengths only. The insertion path owns both mappings.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- L0, local to the app object. The core ABI takes pointers in the order `view`, `out`.

### Reference

- [AppBufGrow.ref](../../lean/Reference/LanternReference/AppBufGrow.lean) uses ETHLIB word decoding. Theorem `coverage` bounds the copy, identifies the old extent and proves there is room for the next entry when capacity is positive.

### Proofs

- See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_buf_grow/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_buf_grow/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_buf_grow/Statement.lean).

## Function `lantern_app_builder_answer`

Queues the NODE_EV_BUILDER of a builder slot's call.

### Signature

```
lantern_app_builder_answer(slot, fields)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 in a register |
| `fields` | input | the slot's fields |

### Function does

- The call's NODE_EV_BUILDER joins the next step's events: with the bytes the builder sent, or with the failure bit when it sent none. In the latter case, pass the slot’s call word to [lantern_app_builder_fail](#function-lantern_app_builder_fail) and submit the 24-byte event to lantern_app_event_put only on success.
- The slot becomes free.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 80 bytes on ARM64, 80 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_answer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `slot`, `fields`.

## Function `lantern_app_builder_conf`

Sets up the builder of --builder.

### Signature

```
lantern_app_builder_conf() -> status
```

### Returns

- 0: done, or no `--builder`.
- 2: a line went to the standard error.

### Function does

- Passes the numeric substring, a byte count and a separate output word to `lantern_app_number`. Checks the status before loading the parsed value.
- With `--builder`: the builder's Address, the anchor's builder_host, and `NODE_FLAG_BUILDER` (app.md).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_conf`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_builder_due`

Moves the builder calls on after the shell's events.

### Signature

```
lantern_app_builder_due()
```

### Function does

- A call past `APP_BUILDER_MS` closes.
- An open call sends its request's next bytes as the shell's send buffer has room.
- A call to close (state 3) gets its CLOSE, then waits for CLOSED (state 4).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_due`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_builder_event`

Takes a shell event of a builder slot's connection.

### Signature

```
lantern_app_builder_event(event) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | a shell event of asm-libp2p |

### Function does

- Returns 1 when the event is of a builder slot's connection, which it then takes, else 0.
- CONNECTED opens the call, SENT frees its buffer, RECEIVED keeps the bytes (a full buffer closes it), DIAL_FAILED and CLOSED give the call's NODE_EV_BUILDER.
- Drops an event of an older connection of a slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `event`.

## Function `lantern_app_builder_fail`

Encode a failed builder call as a complete `NODE_EV_BUILDER` event.

### Signature

```
lantern_app_builder_fail(call, event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `call` | input | u64 call word |
| `event` | output | 24 bytes, three little-endian u64 words |

### Returns

- `LANTERN_OK` after writing all three words.

### Caller must

- Supply separate 8-byte aligned, non-wrapping buffers with independently known extents of 8 and 24 bytes. All input bits are public. Keep the call word stable until return.
- Supply the original builder call for a protocol event. The encoder accepts every u64 and preserves bits outside the failure flag. The caller owns the event and queues it only on success.

### Function does

- Write the size 24, the event kind 15 and the call word with bit 8 set. The encoding is independent of previous output bytes.

### Function never

- Accesses the App or its queue, calls another function, retains pointers or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 8 modeled instructions on x86-64 and 10 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_fail`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `call`, `event`.

### Reference

- [ETHLIB word decoding and event encoding](../../lean/Reference/LanternReference/AppBuilderFail.lean), [guarded vectors](../../tests/generator/app_builder_fail.py) and [linked transfers to the encoder and queue](../../tests/runner/check_app_builder_fail_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_builder_fail/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_builder_fail/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_builder_fail/Statement.lean).

## Function `lantern_app_builder_handle`

Packs the Handle of the builder connection.

### Signature

```
lantern_app_builder_handle(view, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to three consecutive unsigned 64-bit words |
| `handle` | output | pointer to an unsigned 64-bit Handle |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide non-wrapping regions aligned to eight bytes. Keep the input readable and the output writable and separate from the input, code, constants and callee stack through return. Synchronize conflicting accesses.
- Use public addresses and public little-endian unsigned words. Put the libp2p configuration's `max_connections` at offset 0, the relative slot at offset 8 and the generation at offset 16.
- For an application Handle use the zero-based builder slot index plus one as the relative slot. The sum of `max_connections` and the relative slot must fit in 32 bits for the two fields to remain separate.

### Function does

- Add the relative slot to `max_connections`. Write the bitwise OR of this sum and the generation shifted left by 32 bits, keeping the low 64 bits. For an application Handle the slot occupies the low half and the generation modulo 2^32 occupies the high half.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_handle`, local to the App object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0, x9 and x10 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`AppBuilderHandle.spec`](../../lean/Reference/LanternReference/AppBuilderHandle.lean) uses the [App handle calculation](../../lean/Reference/LanternReference/AppHandle.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The local shell format is the same for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_builder_handle/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_builder_handle/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_builder_handle/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. The instruction sequence is independent of all three input words.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_app_handle_linked.py) verify the call sites and leaf bytes in both application presets and all linked profiles. The [vector runner](../../tests/runner/app_handle.c) tests both page edges and an interior offset with read-only input and guarded output.

## Function does

- Returns the Handle: the slots after the engine's, at the slot's generation.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9; rax, rcx; a0, a7, t0.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `slot`, `fields`.

## Function `lantern_app_builder_request`

Starts a NODE_ACT_BUILDER call.

### Signature

```
lantern_app_builder_request(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- A free slot takes the request and dials the builder (app.md).
- With no free slot, encode the action’s call word with [lantern_app_builder_fail](#function-lantern_app_builder_fail) and submit the 24-byte event to lantern_app_event_put only on success. On allocation failure, use the empty answer path.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_builder_request`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_bytes_join`

Does a NODE_ACT_BYTES_JOIN.

### Signature

```
lantern_app_bytes_join(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Puts the ByteLists of the ids one after another in new memory, each at a multiple of 8, and keeps it as the new id's (app.md).
- With no memory, or an id with no bytes, keeps a ByteList of no bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_bytes_join`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_categories`

Select a category mask by matching one command-line name against a table row.

### Signature

```
lantern_app_categories(view, row, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | A 32-byte key containing a little-endian u64 name length and 24 name bytes |
| `row` | input | A little-endian u64 category mask followed by a 32-byte key |
| `out` | output | A little-endian u64 |

### Returns

- Returns OK (0). The output equals the row mask if all 32 key bytes match and zero otherwise.

### Caller must

- Lend aligned, public, readable buffers of 32 and 40 bytes and a separate 8-byte aligned writable output. All three start on 8-byte boundaries.
- The comparison accepts any key bytes and mask. For option parsing, use a nonempty name of at most 24 bytes with zero padding and rows with nonzero masks from the [option table](../../include/app_options.inc).

### Function does

- Compare the length and padded name byte for byte, including zero bytes, and select the matching mask.

### Function never

- Reads the prior result, retains pointers, modifies inputs or calls any other function.

### Effects

- Writes only the output word.

### Limits

- Stack use including return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- L0, local to the common object. Pass pointers to the key, row and result under the core ABI.

### Reference

- [AppCategories.ref](../../lean/Reference/LanternReference/AppCategories.lean) uses ETHLIB packed byte equality and little-endian decoding.

### Proofs

- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_categories/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_categories/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_categories/Statement.lean).

## Function `lantern_app_checkpoint`

Reads the anchor of --checkpoint-state and --checkpoint-block.

### Signature

```
lantern_app_checkpoint() -> status
```

### Returns

- 0: `APP_FILE` holds the anchor.
- 2: a line went to the standard error.

### Function does

- Writes the anchor in `APP_FILE` in the form of anchor.ssz: one ByteList of two, the state's bytes, then the block's message from byte 100 of its SignedBeaconBlock.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_checkpoint`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_db_append`

Does a NODE_ACT_DB_APPEND.

### Signature

```
lantern_app_db_append(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Calls lantern_app_db_write with the action and the table entry of its bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_append`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_db_archive`

Does a NODE_ACT_DB_ARCHIVE.

### Signature

```
lantern_app_db_archive(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Writes the state's SSZ bytes into new memory; above offset 0, the diff of them against the record at offset 0 of the segment's file, in new memory too.
- Writes the record as a DB_APPEND's is written, in the state segments' file, and frees the memory.
- Then the NODE_EV_DB_ARCHIVE of the segment, the offset and the record (kind 0 when none was written) joins the next step's events.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 432 bytes on x86-64 (return address included), 432 bytes on ARM64, 432 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_archive`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_db_custody`

Writes custody.bin when the custody of a NODE_ACT_DB_STATE changes.

### Signature

```
lantern_app_db_custody(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- When the action's custody_count and custody_slot differ from `AppDb_custody`: writes them to <dir>/custody.bin, 16 bytes, syncs it, and `AppDb_custody` takes them.
- A failure gives a "cannot write" line on the standard error.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_custody`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_db_drop`

Does a NODE_ACT_DB_DROP.

### Signature

```
lantern_app_db_drop(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Closes the open file of its kind when it is that segment, drops a map of it, then deletes the segment's file.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_drop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_db_exists`

Whether a block segment's file is there.

### Signature

```
lantern_app_db_exists(segment) -> flag
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `segment` | input | u64 in a register |

### Function does

- Returns 1 when the file opens to read, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_exists`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `segment`.

## Function `lantern_app_db_file`

Forms a path in the data directory.

### Signature

```
lantern_app_db_file(args, dir, name, suffix, path) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `args` | input | aligned base of the argument bytes |
| `dir` | input | [Arg](#type-arg), directory offset and byte count |
| `name` | input | aligned base of the filename bytes |
| `suffix` | input | filename offset and byte count, two u64 words |
| `path` | state | u64 length or overflow sentinel followed by 4096 payload bytes |

### Returns

- `LANTERN_OK` on completion. The shell reports an excessive length when it tries to use the path.

### Caller must

- Pass 8-byte aligned pointers. Each descriptor is 16 readable bytes. Both byte spans from their respective offsets are readable, the ranges fit without wrapping and the writable 4104-byte path is separate from all inputs.
- The caller selects the data directory from AppOptions. It prepares the filename descriptor in `APP_TMP[48:64]`, sets the ByteList size and offset and lends the length word and payload at byte offset 16.

### Function does

- Write the directory, a single slash and the filename, even when either span is empty. Set the length to the combined byte count including the slash, preserving the unused suffix. If the combined count exceeds 4096, set the length to 4097 and preserve the entire payload. Inputs and state are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_file`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes include x0, x2, x4, x9 to x12 and flags on ARM64, rax, rcx, rdx, rsi, rdi, r8 to r10 and flags on x86-64, and a0, a2, a4 and t0 to t3 on RISC-V.
- Argument order: `args`, `dir`, `name`, `suffix`, `path`.

### Reference

- [ETHLIB decoding and path construction](../../lean/Reference/LanternReference/AppDbFile.lean)

### Proofs

- `equal` covers the path and length sentinel, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_db_file/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_db_file/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_db_file/Statement.lean).

## Function `lantern_app_db_fit`

Choose the next field to double when fitting the Db to an anchor history.

### Signature

```
lantern_app_db_fit(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Three little-endian u64 words giving root capacity, slot capacity and required span |
| `out` | output | One little-endian u64 growth request |

### Returns

- Returns `OK` (0) for every view.

### Caller must

- Lend a readable 24-byte view and a disjoint exclusively writable 8-byte output, both public, in bounds and 8-byte aligned for this call.

### Function does

- Request slot growth (1) when the span exceeds slot capacity. Otherwise request root growth (2) unless the root capacity is strictly greater than twice the slot capacity. Return a request of 0 when both capacities suffice.
- Compare mathematical sizes without wrapping at 64 bits.

### Function never

- Reads old output, mutates the view, retains pointers, calls another function or accesses the OS.

### Effects

- Writes only the request. The caller owns all allocation and logging.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- L0, local to the app object. The core ABI takes pointers in the order `view`, `out`.

### Reference

- [AppDbFit.ref](../../lean/Reference/LanternReference/AppDbFit.lean) uses ETHLIB word decoding. Theorems `fits` and `progress` characterize all three outcomes.

### Proofs

- See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_db_fit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_db_fit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_db_fit/Statement.lean).

## Function `lantern_app_db_history`

Size the Db history for the block segment range discovered during startup.

### Signature

```
lantern_app_db_history(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | Two little-endian u64 words, the last and first segment indices inclusive |
| `out` | output | Two little-endian u64 words, history_slot and db_slots |

### Returns

- Returns `OK` (0) for every supported range.

### Caller must

- Provide two disjoint public 16-byte regions, both 8-byte aligned. Lend the view for reading and the output for exclusive writing for this call.
- Supply first ≤ last ≤ 2^49 − 3. Startup checks the bound before probing the anchor range and before accepting later files. The limit leaves room for a power-of-two root capacity above twice the largest possible slot count.

### Function does

- Write the first slot of the first segment and the slot count from that slot through the entire segment following the last. Each segment has 8192 slots.

### Function never

- Reads prior output bytes, retains a pointer, changes inputs, calls another function or accesses the OS.

### Effects

- Only the 16 output bytes change. Startup owns file discovery and root table allocation.

### Limits

- Ten instructions. Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- L0, local to the app object. Pass `view` then `out` using the section 6 core ABI.

### Reference

- [AppDbHistory.ref](../../lean/Reference/LanternReference/AppDbHistory.lean) uses ETHLIB little-endian word decoding. The theorem `coverage` establishes the exclusive end, minimum span and bound needed for root sizing.

### Proofs

- See the `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_db_history/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_db_history/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_db_history/Statement.lean).

## Function `lantern_app_db_path`

The path of a segment file in the data directory.

### Signature

```
lantern_app_db_path(kind, segment)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: 0 blocks, 1 sidecars, 2 states |
| `segment` | input | u64 in a register |

### Function does

- Writes <dir>/b<n>.seg, <dir>/s<n>.seg or <dir>/a<n>.seg as a ByteList at `APP_PATH`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_path`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `kind`, `segment`.

## Function `lantern_app_db_record`

Find the ByteList in a mapped DbRecord.

### Signature

```
lantern_app_db_record(bounds, segment, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bounds` | input | two little-endian u64 words holding the record offset and the mapped byte count |
| `segment` | input | the mapped bytes |
| `out` | output | one little-endian u64 offset from the start of the segment |

### Caller must

- Provide 8-byte aligned pointers to readable bounds (16 bytes), the readable segment of the stated size and a writable 8-byte output. All extents fit the address space and the output is disjoint from both inputs.
- Supply an 8-byte aligned record offset below 2^44, as encoded in a database BufferId.

### Function does

- Checks that the entire 80-byte header fits before reading its payload length at byte 72.
- Checks that the payload fits and the ByteList size and data offset at bytes 56 and 64 are respectively the payload length plus 24 and 24.
- Writes the record offset plus 56 on a hit or zero if any check fails.

### Returns

- Status 0 for both hits and misses.

### Function never

- Calls another function or makes an OS call.
- Reads payload bytes or changes the mapping.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_record`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `bounds`, `segment`, `out`.

## Function `lantern_app_db_scan_all`

Scans the segment files there for a start from anchor.ssz.

### Signature

```
lantern_app_db_scan_all() -> status
```

### Returns

- 0: done.
- 2: a line went to the standard error.

### Function does

- Passes each segment file there, the blocks', the sidecars', then the states', from the segment of history_slot to the end of the Db's room, to lantern_node_db_scan.
- Cuts a file with bytes after its last whole record there.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_scan_all`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_db_start`

Sets up the history's files.

### Signature

```
lantern_app_db_start()
```

### Function does

- No file open, no segment mapped.
- With a data directory: the node gets `NODE_FLAG_DB` and room for a segment of slots, and the directory is made; one already there will do, and a failure shows at its first file.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_db_state`

Writes anchor.ssz from a NODE_ACT_DB_STATE.

### Signature

```
lantern_app_db_state(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- For a block at the first slot of its epoch, above the slot of the last anchor this run wrote: syncs the open segment files.
- Writes <dir>/anchor.tmp: two ByteLists, the second at the first multiple of 8 after the first: the state's SSZ bytes, then those of its block's message.
- Syncs it, renames it over <dir>/anchor.ssz, and syncs the directory.
- A failure gives a line on the standard error.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 224 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_state`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_db_write`

Writes the record of a NODE_ACT_DB_APPEND at the end of its segment file.

### Signature

```
lantern_app_db_write(action, entry) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |
| `entry` | input | the table entry of the bytes |

### Returns

- 0: written.
- 1: a failure, with a line on the standard error; the file closes, so the next record opens it again.

### Function does

- Writes its DbRecord, its bytes and zero bytes to a multiple of 8.
- Opens a file that is not the open one of its kind, and cuts it to the record's offset first.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_db_write`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`, `entry`.

## Function `lantern_app_decimal`

Read a public decimal command-line option.

### Signature

```
lantern_app_decimal(text, count, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | Pointer to `n` bytes |
| `count` | input | Pointer to the little-endian u64 byte count `n` |
| `out` | output | Pointer to a writable little-endian u64 |

### Returns

- `LANTERN_OK` (0) for a nonempty string of ASCII digits whose value fits in a u64.
- `LANTERN_INVALID_OPTION` (61) for empty input, a byte outside 48 through 57, or overflow.

### Caller must

- Establish the readable extent of `text` independently of the count. No terminator or string alignment is required. The count must be readable and both words must be eight-byte aligned.
- Keep all ranges within the address space. Give the callee exclusive use of the output word, separate from inputs, code, constants and callee stack.
- Use public input and lengths. Invocation timing and use of the result are the caller's responsibility.

### Function does

- Accumulate digits in base ten, allowing leading zeroes. Check the product and sum before proceeding to the next digit.
- Write the complete value on success. Leave the output untouched on failure.

### Function never

- Reads past the given length, reads the previous output, writes outside the output word, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most `11*n + 9` instructions on x86-64, `14*n + 8` on ARM64 and `13*n + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_decimal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0, x1 and x9 to x12, on x86-64 rax, rdi, rsi, rdx, rcx, r9 and r10, and on RISC-V a0, a1 and t0 to t3.
- Argument order: `text`, `count`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppDecimal.lean) uses the [shared conversion](../../lean/Reference/LanternReference/AppDecimal.lean) with ETHLIB [decimalValue](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/KeyPath.lean) and [Uint64.ofNat?](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean).
- [Lean](../../tests/runner/lean/AppDecimalVectors.lean) checks the [vectors](../../tests/generator/app_decimal.py) for empty input, all single bytes, invalid digits in every position of a 20-byte string, leading zeroes and overflow. The [runner](../../tests/runner/app_decimal.c) tests the linked routine at both guard pages and an interior offset.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_decimal/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_decimal/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_decimal/Statement.lean) cover the status, result, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_decimal_linked.py) checks the identical parser bodies and the length calculation, argument setup, destination, status test and output load at the three calls. Caller range validation is a separate obligation.

## Function `lantern_app_digits`

Writes a fixed-width unsigned decimal number.

### Signature

```
lantern_app_digits(value, count, digits)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | u64 |
| `count` | input | positive u64 |
| `digits` | output | `count` bytes |

### Caller must

- Supply a positive count and a nonwrapping output range of that many bytes disjoint from both inputs. Each buffer starts at an eight-byte boundary. The input words may overlap.

### Function does

- Writes the rightmost `count` decimal digits of `value` in reading order. Pads on the left with ASCII zeros if needed.
- Returns `LANTERN_OK`.

### Function never

- Appends a terminator, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_digits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `count`, `digits`.

### Reference

- [ETHLIB JSON integer rendering with fixed-width fields](../../lean/Reference/LanternReference/AppDigits.lean)

### Proofs

- `equal` covers zero padding, truncation, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_digits/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_digits/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_digits/Statement.lean).

## Function `lantern_app_discv5`

Runs a discv5 step and its actions.

### Signature

```
lantern_app_discv5()
```

### Function does

- Runs discv5_step when it has events or its WAKEUP is due.
- Then does its actions: SEND as the shell's SEND_DATAGRAM, NODE_FOUND as a NODE_EV_ENR of the next node step, RECORD as a log line, WAKEUP as the next time. For a new record, update the identity texts. Complete the record with [lantern_app_identity_put](#function-lantern_app_identity_put) and pass all 984 bytes to lantern_app_event_put only on success.
- For each record encoding, take successive groups of up to three octets and zero-fill a short final group. Call [lantern_app_line_base64url](#function-lantern_app_line_base64url), check status and append one more character than the number of source bytes through lantern_app_line_text. An empty record appends nothing.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_discv5`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_dotted`

Read a dotted IPv4 address from a public endpoint.

### Signature

```
lantern_app_dotted(text, count, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | Pointer to `n` bytes |
| `count` | input | Pointer to the little-endian u64 byte count `n` |
| `out` | output | Pointer to a writable little-endian u64 |

### Returns

- `LANTERN_OK` (0) for exactly four decimal octets separated by ASCII dots.
- `LANTERN_INVALID_OPTION` (61) for any other input. The output is unchanged on failure.

### Caller must

- Provide eight-byte aligned argument buffers with non-wrapping extents. The text must have `n` readable bytes and the count must be readable. No terminator is required.
- Give the callee exclusive use of the output word, separate from inputs, code, constants and the callee stack. Keep the public text and count stable throughout the call.
- Each caller rejects text longer than 15 bytes before the call. It copies the remaining candidate into aligned stack space, passes separate length and result words and checks the returned status before loading the result.

### Function does

- Read one to three ASCII digits per octet, allowing leading zeroes. Reject empty octets, values above 255, extra characters and incorrect dot counts.
- Write the four octets in input order into the low four bytes of the output word and clear the upper four bytes.

### Function never

- Reads past the given length, reads the previous output, writes outside the output word, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most `24*n + 22` instructions on x86-64 and `24*n + 20` on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_dotted`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers changed include x0, x1 and x9 to x13 on ARM64, rax, rdi, rsi, rcx and r8 to r10 on x86-64, and a0, a1 and t0 to t5 on RISC-V.
- Argument order: `text`, `count`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppDotted.lean) uses the [shared conversion](../../lean/Reference/LanternReference/AppIpv4.lean) with ETHLIB [decimalValue](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/KeyPath.lean) to accumulate decimal digits. The shared parser inserts completed octets at the upper end of a four-byte word while shifting the earlier octets down by one byte.
- [Lean](../../tests/runner/lean/AppIpv4Vectors.lean) checks [2,048 vectors](../../tests/generator/app_ipv4.py) including all byte values in a digit position, leading zeroes and invalid octets. The [runner](../../tests/runner/app_ipv4.c) tests both linked routines with protected inputs and guarded outputs.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_dotted/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_dotted/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_dotted/Statement.lean) cover the status, result, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_ipv4_linked.py) checks the identical parser bodies and the length check, bounded copy, argument setup, destination, status test and output load at the three calls. Caller range validation is a separate obligation.

## Function `lantern_app_dup`

Copies bytes into new memory.

### Signature

```
lantern_app_dup(bytes, n) -> memory
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | `n` bytes |
| `n` | input | u64 in a register |

### Function does

- Returns new memory with a copy of the bytes, or 0.
- With a source at a multiple of 8, a whole page of the source that is all zero bytes is not written: the new memory is zero already, and the OS keeps no memory for a page nobody writes. The last part of a page is copied.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_dup`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `bytes`, `n`.

## Function `lantern_app_dv_datagram`

Routes a shell DATAGRAM to the discv5 queue.

### Signature

```
lantern_app_dv_datagram(event, socket, events, taken) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | one framed shell event |
| `socket` | input | u64 discv5 socket identifier |
| `events` | state | discv5 list with a 24-byte header and a payload |
| `taken` | output | u64 routing flag |

### Returns

- `LANTERN_OK` with `taken` set to 0 for another socket or event kind, 1 for this socket’s datagram.
- `LANTERN_BUFFER_TOO_SMALL` when a matching datagram of at most 1280 bytes cannot fit. Both the queue and the flag stay byte-for-byte unchanged.

### Caller must

- Pass 8-byte aligned pointers to ranges that fit without wrapping. Keep the queue and flag disjoint from each other and both inputs.
- Check the event extent independently. Its first two u64 words give the total bytes (at least 16) and kind. Kind 24 has a socket identifier at byte 16 and a payload count at byte 56. Its extent is 64 plus that count rounded up to eight bytes.
- Supply the list’s actual byte capacity at byte 0 and the used payload length at byte 16. The latter is a multiple of eight and fits after the header.

### Function does

- Leave the queue unchanged for unrelated events and consume oversized datagrams on this socket without queuing them.
- For a matching datagram of at most 1280 bytes, check space for the entire record. Append its length, type 1, port, family, IP address, count and padded payload. Increase the used length by the input extent minus eight. All data are public.

### Function never

- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_dv_datagram`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9 to x16 and flags, rax, r8 to r11 and flags, a0, a4, t0 to t6.
- Argument order: `event`, `socket`, `events`, `taken`.

### Reference

- [ETHLIB word decoding and discv5 record layout](../../lean/Reference/LanternReference/AppDvDatagram.lean).
- [Guarded routing and capacity vectors](../../tests/generator/app_dv_datagram.py) and [linked bodies and caller checks](../../tests/runner/check_app_dv_datagram_linked.py).
- `equal` covers routing, record conversion, queue length, status, rollback and unchanged bytes. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_dv_datagram/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_dv_datagram/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_dv_datagram/Statement.lean).

## Function `lantern_app_dv_put`

Appends a byte span to the next discv5 step’s event queue.

### Signature

```
lantern_app_dv_put(bytes, slice, events) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | aligned base of a byte span |
| `slice` | input | three u64 words holding the source offset, byte count and queue payload capacity |
| `events` | state | u64 used length followed by the queue payload |

### Returns

- `LANTERN_OK` after a complete append, including an empty one.
- `LANTERN_BUFFER_TOO_SMALL` when the requested count exceeds the remaining room. The queue stays byte-for-byte unchanged.

### Caller must

- Pass 8-byte aligned pointers. The 24-byte descriptor and requested byte span must be readable. The offset is 0 through 7. All ranges fit without wrapping.
- Provide the actual payload capacity. The writable queue consists of the length word plus that capacity, disjoint from both inputs. The used length must fit.
- The App lends the length and payload at the event list’s byte offset 16, passing the list size minus 24 as capacity via `APP_TMP[40:64]`. The caller is responsible for record framing.

### Function does

- Compare the requested count with capacity minus used length. When it fits, append exactly that many bytes from the offset, preserving the prefix and unused suffix. All data are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_dv_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x2, x9 to x12 and flags, rax, rcx, rdx, rdi, r8 and flags, a0, a2, t0 to t3.
- Argument order: `bytes`, `slice`, `events`.

### Reference

- [ETHLIB decoding and queue append](../../lean/Reference/LanternReference/AppDvPut.lean)

### Proofs

- `equal` covers the append, capacity failure, rollback, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_dv_put/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_dv_put/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_dv_put/Statement.lean).

## Function `lantern_app_dv_start`

Starts discv5 with the key of libp2p.

### Signature

```
lantern_app_dv_start() -> status
```

### Returns

- 0: started.
- 2: a line went to the standard error.

### Function does

- Makes the discv5 state, with `--enr-address` and `--port` in the record, its UDP socket on `--port`, and the record entry tcp.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 352 bytes on x86-64 (return address included), 368 bytes on ARM64, 352 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_dv_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_engine_conf`

Sets up the execution engine of --execution-endpoint.

### Signature

```
lantern_app_engine_conf() -> status
```

### Returns

- 0: done, or no `--execution-endpoint`.
- 2: a line went to the standard error.

### Function does

- Passes the numeric substring, a byte count and a separate output word to `lantern_app_number`. Checks the status before loading the parsed value.
- Pass the file data base, two offsets and an aligned result word to `lantern_app_space` before and after the secret. Add the returned offset to the data base to restore the cursor.
- Decode pairs of bytes with `lantern_app_hex_digit` and clear the three temporary stack words after each pair.

- With `--execution-endpoint`: the engine's Address, the anchor's engine_host, the jwt_secret of `--jwt-secret`, and `NODE_FLAG_ENGINE`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_conf`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_engine_event`

Takes a shell event of the engine's connection.

### Signature

```
lantern_app_engine_event(event) -> taken
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | a shell event of asm-libp2p |

### Function does

- Returns 1 when the event is of the engine's connection, which it then takes, else 0.
- CONNECTED opens it, SENT frees its buffer, RECEIVED gives a NODE_EV_ENGINE of the bytes.
- DIAL_FAILED and CLOSED end it, with a NODE_EV_ENGINE of failure while the node waits for an answer.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `event`.

## Function `lantern_app_engine_handle`

Packs the Handle of the engine connection.

### Signature

```
lantern_app_engine_handle(view, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to three consecutive unsigned 64-bit words |
| `handle` | output | pointer to an unsigned 64-bit Handle |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Provide non-wrapping regions aligned to eight bytes. Keep the input readable and the output writable and separate from the input, code, constants and callee stack through return. Synchronize conflicting accesses.
- Use public addresses and public little-endian unsigned words. Put the libp2p configuration's `max_connections` at offset 0, the relative slot at offset 8 and the generation at offset 16.
- For an application Handle use zero for the engine as the relative slot. The sum of `max_connections` and the relative slot must fit in 32 bits for the two fields to remain separate.

### Function does

- Add the relative slot to `max_connections`. Write the bitwise OR of this sum and the generation shifted left by 32 bits, keeping the low 64 bits. For an application Handle the slot occupies the low half and the generation modulo 2^32 occupies the high half.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_handle`, local to the App object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax and rcx on x86-64, x0, x9 and x10 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`AppEngineHandle.spec`](../../lean/Reference/LanternReference/AppEngineHandle.lean) uses the [App handle calculation](../../lean/Reference/LanternReference/AppHandle.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The local shell format is the same for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_engine_handle/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_engine_handle/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_engine_handle/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs compare executions with identical public input and placement. The instruction sequence is independent of all three input words.
- Callers establish the record and memory requirements. The loader must preserve the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_app_handle_linked.py) verify the call sites and leaf bytes in both application presets and all linked profiles. The [vector runner](../../tests/runner/app_handle.c) tests both page edges and an interior offset with read-only input and guarded output.

## Function does

- Returns the Handle: the slot after libp2p's, at its generation.

### Function never

- Calls another function.
- Writes memory.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x9; rax, rcx; a0, a7, t0.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_engine_perform`

Does one shell action of the engine or the builder.

### Signature

```
lantern_app_engine_perform(action, bytes)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | `bytes` bytes: a shell action |
| `bytes` | input | u64 in a register |

### Function does

- Puts the action in the ByteList at `APP_ENGINE_ACT` and passes it to libp2p_shell_perform; its results join the shell's events.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_perform`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`, `bytes`.

## Function `lantern_app_engine_request`

Does a NODE_ACT_ENGINE.

### Signature

```
lantern_app_engine_request(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- The request's bytes wait in `APP_ENGINE_OUT`; they go on the open connection, or after a DIAL of the engine's Address.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_request`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_engine_send`

Sends the next bytes of the engine request.

### Signature

```
lantern_app_engine_send()
```

### Function does

- Sends the request's next bytes on the open connection, as far as the shell's send buffer has room.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_engine_send`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_event_put`

Queues an event for the next node step.

### Signature

```
lantern_app_event_put(event, bytes) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | `bytes` bytes |
| `bytes` | input | u64 in a register |

### Returns

- 0: the event joined the next step's events.
- 1: there is no memory.

### Function does

- Grows the events when they are full.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_event_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `event`, `bytes`.

## Function `lantern_app_fail_status`

Writes a failure line and gives 2.

### Signature

```
lantern_app_fail_status(text, length, status) -> two
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | `length` bytes |
| `length` | input | u64 in a register |
| `status` | input | u64 in a register |

### Function does

- Writes the line "<text>: status <status>" on the standard error, then returns 2.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_fail_status`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `text`, `length`, `status`.

## Function `lantern_app_file_free`

Gives the memory of APP_FILE back.

### Signature

```
lantern_app_file_free()
```

### Function does

- Unmaps the memory of `APP_FILE`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_file_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_fork`

The fork of a slot.

### Signature

```
lantern_app_fork(slot, schedule, fork) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slot` | input | u64 |
| `schedule` | input | [`ForkScheduleView`](#type-forkscheduleview) |
| `fork` | output | u64 |

### Returns

- `LANTERN_OK` (0) for every admissible call.

### Caller must

- Provide complete, independently accessible extents of 8, 120 and 8 bytes in argument order. Align each base to 8 bytes and keep its full extent within the address space.
- Keep the output disjoint from both inputs, code, constants and the callee's stack. The inputs may overlap.
- Keep all buffers valid and protect them against conflicting access until return. Concurrent invocations may share input bytes when their outputs are disjoint from the other invocation's access.
- Provide the core ABI's executable entry, stack and valid return target under the supported OS and CPU profile. The caller controls its invocation timing and its use of the public result.

### Function does

- Computes the slot's epoch by dividing the slot by 32 for mainnet or 8 for minimal.
- Writes the number of the highest scheduled fork whose activation epoch is at most the slot's epoch. Phase 0 wins when none of Altair through Gloas is active.
- Uses only the slot and the activation epochs as inputs. Both are public.

### Function never

- Modifies either input or reads the old output.
- Allocates memory, invokes another function, makes an OS call or retains a buffer.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.
- The comparison visits at most seven epochs. The preset division uses a constant right shift. The architectural trace guarantee covers instruction addresses, branch paths and accessed addresses.

### ABI

- Role: L0.
- Symbol: `lantern_app_fork`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `slot`, `schedule`, `fork`.

### Reference

- [ETHLIB `Config.forkAtEpoch`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkSchedule.lean) and [`computeEpochAtSlot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean).
- [Lean adapter](../../lean/Reference/LanternReference/AppFork.lean) projects the portable schedule with Heze set to the largest u64. Every slot divided by its preset epoch size gives a smaller epoch.

### Proofs

- `equal` checks the actual core execution against the pinned fork schedule and epoch reference, with the baseline contract on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_fork/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_fork/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_fork/Statement.lean).

- The x86-64 model covers XMM, MXCSR and MMX. The ARM64 model covers vector registers and FPSR. The [x86-64](../../tests/runner/abi_x86_64.s) and [ARM64](../../tests/runner/abi_arm64.s) native guard code also observes the x87 control word and FPCR respectively.
- The RISC-V executable is verified in the Sail RAM window. For linked ELF images outside that window, the binding records the same address bias for the entry and the call sites.

### Test vectors

- The shared corpus covers 582 slot and schedule combinations across both presets. It includes the official activation schedules, every output fork number, coincident activations, maximum-width values and threshold boundaries. The [pinned Lean replay](../../tests/runner/app_fork_reference.lean) and [guarded native runner](../../tests/runner/app_fork.c) consume the same corpus.
- The [linker check](../../tests/runner/check_app_fork_linked.py) verifies the exact executable body, all six call sites, their argument setup and the output use in both presets and every shipped CPU profile.

## Type `ForkScheduleView`

The portable 120-byte fork-schedule prefix of `Config`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `GENESIS_FORK_VERSION` | Version in a u64 | Phase 0 version |
| 8 + 16 × i | `FORK_VERSION` | Version in a u64 | Version for fork i + 1, with i from 0 to 6 |
| 16 + 16 × i | `FORK_EPOCH` | u64 | Activation epoch for fork i + 1, with i from 0 to 6 |

### Rules

- The base is 8-byte aligned. Each slot, epoch and output word is little-endian. Version bytes and their padding do not influence fork selection.
- Fork numbers 0 through 7 represent Phase 0, Altair, Bellatrix, Capella, Deneb, Electra, Fulu and Gloas in that order.
- Epoch fields may hold any u64. An equal activation epoch selects the highest fork number among those activated.

## Function `lantern_app_grow`

Moves the node, the store or the Seen to new memory with more room.

### Signature

```
lantern_app_grow(kind, field) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: 0 the node, 1 the store, 2 the Seen |
| `field` | input | u64 in a register: the byte offset of a field of its room, or 2^64 - 1 for each field |

### Returns

- 0: moved.
- 1: there is no memory, or the copy failed.

### Function does

- Doubles that field of its room, or each field, and copies the value into the new memory with the copy function of its kind; the old memory goes back.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_grow`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `kind`, `field`.

## Function `lantern_app_hex_digit`

Decodes one ASCII hexadecimal digit of the engine secret.

### Signature

```
lantern_app_hex_digit(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to one unsigned 64-bit word |
| `out` | output | pointer to one unsigned 64-bit word |

### Returns

- Every admissible call returns `LANTERN_OK` (unsigned 64-bit zero).

### Caller must

- Use public addresses aligned to eight bytes and non-wrapping regions. Keep the input readable and the output writable and separate from the input, code, constants and callee stack through return. Synchronize conflicting accesses.
- Zero-extend the input byte to a little-endian word. The input and result are secret. The caller must protect both, including during preparation and subsequent use, and control invocation timing. This function authorizes no disclosure.

### Function does

- Write the little-endian value 0 through 15 for ASCII 0–9, A–F or a–f. Write 16 for every other byte.

### Function never

- Reads the original output value or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_hex_digit`, local to the App object.
- Convention: the core ABI for each ISA.
- The input and output pointers arrive in rdi and rsi on x86-64, x0 and x1 on ARM64, and a0 and a1 on RISC-V.
- The leaf changes rax, rcx and rdx on x86-64, x0 and x9 through x13 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`AppHexDigit.spec`](../../lean/Reference/LanternReference/AppHexDigit.lean) uses pinned ETHLIB [hexValue?](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Hex.lean#L44-L48) with both cases enabled and maps a missing value to 16.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_hex_digit/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_hex_digit/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_hex_digit/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace proofs permit different secret bytes at the same public addresses. The instruction sequence and accessed addresses are independent of the byte.
- The caller establishes the entry conditions. The loader preserves the checked code, mappings and ISA profile. The [linked-code checks](../../tests/runner/check_word_helpers_linked.py) check both call sites and the leaf bytes for both presets and all linked profiles. The [vector runner](../../tests/runner/word_helpers.c) checks read-only inputs and guarded outputs at both page edges and an interior offset.

## Function `lantern_app_identity_put`

Complete a `NODE_EV_API_IDENTITY` record in place for the next node step.

### Signature

```
lantern_app_identity_put(event) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | state | 984 bytes, 48 bytes of header followed by the 936-byte identity |

### Returns

- `LANTERN_OK` with the header complete and the identity unchanged.

### Caller must

- Provide exclusive access to 984 bytes at an 8-byte aligned, non-wrapping address, disjoint from the code and stack. Establish that extent independently. All bytes are public.
- Fill the identity before submitting the event to the node. The proof covers arbitrary initial bytes, including the header. The caller owns publication and the validity of the identity texts.

### Function does

- Write six little-endian words. The first three give the event size 984, kind 12 and reserved word 0. The ByteList header gives the extent 960, offset 24 and byte count 936.
- Preserve every payload byte at offsets 48 through 983.

### Function never

- Reads the payload, accesses the queue, calls another function, retains a pointer or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 8 modeled instructions on x86-64 and 14 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_identity_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`.

### Reference

- [ETHLIB header encoding and payload preservation](../../lean/Reference/LanternReference/AppIdentityPut.lean), [guarded vectors](../../tests/generator/app_identity_put.py) and [linked caller checks](../../tests/runner/check_app_identity_put_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_identity_put/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_identity_put/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_identity_put/Statement.lean).

## Function `lantern_app_ipv4`

Read a dotted IPv4 address from a public command-line option.

### Signature

```
lantern_app_ipv4(text, count, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | Pointer to `n` bytes |
| `count` | input | Pointer to the little-endian u64 byte count `n` |
| `out` | output | Pointer to a writable little-endian u64 |

### Returns

- `LANTERN_OK` (0) for exactly four decimal octets separated by ASCII dots.
- `LANTERN_INVALID_OPTION` (61) for any other input. The output is unchanged on failure.

### Caller must

- Provide eight-byte aligned argument buffers with non-wrapping extents. The text must have `n` readable bytes and the count must be readable. No terminator is required.
- Give the callee exclusive use of the output word, separate from inputs, code, constants and the callee stack. Keep the public text and count stable throughout the call.
- Each caller rejects text longer than 15 bytes before the call. It copies the remaining candidate into aligned stack space, passes separate length and result words and checks the returned status before loading the result.

### Function does

- Read one to three ASCII digits per octet, allowing leading zeroes. Reject empty octets, values above 255, extra characters and incorrect dot counts.
- Write the four octets in input order into the low four bytes of the output word and clear the upper four bytes.

### Function never

- Reads past the given length, reads the previous output, writes outside the output word, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most `24*n + 22` instructions on x86-64 and `24*n + 20` on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_ipv4`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers changed include x0, x1 and x9 to x13 on ARM64, rax, rdi, rsi, rcx and r8 to r10 on x86-64, and a0, a1 and t0 to t5 on RISC-V.
- Argument order: `text`, `count`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppIpv4.lean) uses the [shared conversion](../../lean/Reference/LanternReference/AppIpv4.lean) with ETHLIB [decimalValue](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/KeyPath.lean) to accumulate decimal digits. The shared parser inserts completed octets at the upper end of a four-byte word while shifting the earlier octets down by one byte.
- [Lean](../../tests/runner/lean/AppIpv4Vectors.lean) checks [2,048 vectors](../../tests/generator/app_ipv4.py) including all byte values in a digit position, leading zeroes and invalid octets. The [runner](../../tests/runner/app_ipv4.c) tests both linked routines with protected inputs and guarded outputs.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_ipv4/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_ipv4/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_ipv4/Statement.lean) cover the status, result, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_ipv4_linked.py) checks the identical parser bodies and the length check, bounded copy, argument setup, destination, status test and output load at the three calls. Caller range validation is a separate obligation.

## Function `lantern_app_key`

Makes the node's secp256k1 key.

### Signature

```
lantern_app_key() -> status
```

### Returns

- 0: `APP_KEY` holds the key.
- The statuses of the asm-crypto functions it calls.

### Function does

- Takes fresh random bytes below 2^255, and so below the order of the curve; a zero key tries again, up to 4 times.
- Writes the anchor's node_id: keccak256 of the key's point, x then y, in reverse byte order.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 336 bytes on x86-64 (return address included), 336 bytes on ARM64, 336 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_key`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_key_job`

A job of lantern_app_pool: the keys of a range of validators checked into the PubkeyCache.

### Signature

```
lantern_app_key_job(keys, index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | state | the `APP_KEYS` record: the first validator's key, the validators, the PubkeyCache |
| `index` | input | u64 in a register: the job |

### Function does

- crypto_bls_key_cache_fill of asm-crypto for the validators `APP_KEY_JOB` x `index` to the lower of `APP_KEY_JOB` x (`index` + 1) and the validators, less 1. The jobs' ranges hold no index in common, as crypto_bls_key_cache_fill requires of calls at the same time.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_key_job`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- A ShellJob function (shell.md): its status is not read.
- Argument order: `keys`, `index`.

## Function `lantern_app_lc_grow`

Moves a light client store to a new buffer with twice the capacities.

### Signature

```
lantern_app_lc_grow(entry) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the table entry of the store |

### Returns

- 0: moved.
- 1: there is no memory.

### Function does

- Copies the store with lantern_lc_store_copy into a buffer with twice the capacities of each part.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_lc_grow`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_app_no_memory`

Writes the no memory line and gives 2.

### Signature

```
lantern_app_no_memory() -> two
```

### Function does

- Writes the line "lantern: no memory" on the standard error, then returns 2.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_no_memory`, local to its object. Only x86-64 and RISC-V have it.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Only x86-64 and RISC-V have it.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_lc_start`

Makes the light client store as BufferId 2.

### Signature

```
lantern_app_lc_start() -> status
```

### Returns

- 0: the store is BufferId 2.
- 1: it could not be made.

### Function does

- Calls lantern_lc_store_init with the anchor state and block and the `APP_LC_*` capacities (node.md, lantern_node_init: Caller must).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_lc_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_line_base64url`

Encode one group for an unpadded base64url log line.

### Signature

```
lantern_app_line_base64url(view, table, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | A little-endian u64 containing 24 bits, first octet in bits 16 to 23, second in bits 8 to 15 and third in bits 0 to 7 |
| `table` | input | RFC 4648 section 5 alphabet, one ASCII code per little-endian u64 word |
| `out` | output | An 8-byte word containing four ASCII bytes in order then four zeros |

### Returns

- Returns `OK` (0) for every group.

### Caller must

- Lend a readable 8-byte view and 512-byte alphabet and an exclusively writable 8-byte output disjoint from both. These regions are public and 8-byte aligned for the call.
- Set the high 40 bits to zero. Supply the URL alphabet in sextet order. The proof needs the four indexed entries to agree with ETHLIB. The linked check binds the whole table.
- Fill missing low octets with zero in a final short group. Use just the first two characters for one source byte or three for two.

### Function does

- Encode the four sextets in descending significance with ETHLIB's URL alphabet.

### Function never

- Reads the prior output, changes inputs, retains pointers or calls another function.

### Effects

- Writes only the output word. The caller appends its used prefix to the line.

### Limits

- Stack use is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- L0, local to the app object. The core ABI takes pointers in the order `view`, `table`, `out`.

### Reference

- [AppLineBase64url.ref](../../lean/Reference/LanternReference/AppLineBase64url.lean) uses ETHLIB's `encodeSextet`. Theorems `full`, `pair` and `single` prove agreement with `encodeList` for every group length.

### Proofs

- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_base64url/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_base64url/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_base64url/Statement.lean).

## Function `lantern_app_line_clear`

Empty the application's temporary line before constructing an ENR string or multiaddress.

### Signature

```
lantern_app_line_clear(length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `length` | output | Pointer to the writable little-endian u64 length of the line ByteList |

### Returns

- `LANTERN_OK` (0) on every admitted call.

### Caller must

- Supply an eight-byte aligned, exclusively writable word disjoint from code, constants and the callee stack. Its previous contents may be arbitrary.
- Pass the address at `APP_LINE + 16` inside App for a log line. Keep that output address public and satisfy the core ABI entry and return conditions.

### Function does

- Write the length of an empty byte string to the complete output word. The application may then reuse the line storage.

### Function never

- Reads the previous length or the contents of the line.
- Changes the allocation, its capacity or any payload byte. Clearing the length leaves prior text in memory.
- Calls another function, performs an OS operation or retains the address.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- Three retired instructions including return on each ISA.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_clear`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `length`.

### Reference

- The [application adapter](../../lean/Reference/LanternReference/AppLineClear.lean) encodes the empty byte count with [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The application line is local storage.
- The [independent vectors](../../tests/generator/app_line_clear.py) cover every length through 512 and additional word patterns. [Lean](../../tests/runner/lean/AppLineClearVectors.lean) checks the reference and the [guarded runner](../../tests/runner/app_line_clear.c) checks the status, length, neighboring bytes and ABI.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_clear/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_clear/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_clear/Statement.lean) cover the write, status, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_line_clear_linked.py) checks both caller displacements and destinations in the application builds. Caller behavior outside the transfer is a separate obligation.
- The models omit x87 control state and ARM64 FPCR. RISC-V uses the scalar Sail RAM window with the recorded address bias and four-byte aligned code. Executable mapping is a loader assumption.

## Function does

- The log line becomes empty, so the text helpers then build a text in it.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_clear`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on RISC-V: a7.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_line_end`

Writes the log line.

### Signature

```
lantern_app_line_end(kind)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: `APP_LOG_INFO`, `APP_LOG_ERROR`, `APP_LOG_WARN` or `APP_LOG_DEBUG` |

### Function does

- When the kind's level is at most the log level: writes its time and level before the line and an LF after it, to the standard error for ERROR and WARN, else the standard output.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_end`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `kind`.

## Function `lantern_app_line_hex`

Adds lowercase hexadecimal digits to the log line.

### Signature

```
lantern_app_line_hex(bytes, slice, line) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | aligned base of a byte span |
| `slice` | input | two u64 words, byte offset and hexadecimal digit count |
| `line` | state | u64 length followed by 512 payload bytes |

### Returns

- `LANTERN_OK` on completion, including truncation and empty appends.

### Caller must

- Pass 8-byte aligned pointers. All ranges fit without wrapping. The writable 520-byte line is separate from the inputs. Its length is at most 512.
- Provide a readable 16-byte descriptor with offset 0 through 7. The requested `ceil(digit count / 2)` bytes from that offset in `bytes` must be readable. The leading bytes before the slice are never read.
- The App lends the length and fixed payload of its log ByteList. Callers put the descriptor in the last 16 bytes of `APP_TMP`, outside the line and the source span.

### Function does

- Append the first `min(digit count, 512 - length)` lowercase hexadecimal digits of the slice, high nibble first, to the line, increasing its length by that amount. Preserve the prior prefix and all bytes beyond the new end. An odd digit count or odd remaining space can leave a final high nibble without its low nibble. Inputs and line state are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_hex`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes include x0, x2, x9 to x14 and flags on ARM64, rax, rcx, rdx, rdi, rsi, r8 and flags on x86-64, and a0, a2 and t0 to t4 on RISC-V.
- Argument order: `bytes`, `slice`, `line`.

### Reference

- [ETHLIB byteHexDigits and bounded append](../../lean/Reference/LanternReference/AppLineHex.lean)

### Proofs

- `equal` covers the append, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_hex/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_hex/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_hex/Statement.lean).

## Function `lantern_app_line_ip4`

Appends an IPv4 address to the log line.

### Signature

```
lantern_app_line_ip4(address, line) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `address` | input | pointer to a u64 with the four octets in memory order in its first four bytes |
| `line` | state | pointer to a u64 length followed by 512 payload bytes |

### Returns

- `LANTERN_OK` even when the line is full or the address is truncated.

### Caller must

- Pass disjoint, 8-byte aligned ranges that fit in the address space. Provide 8 readable bytes for the address and 520 readable and writable bytes for the line.
- Set the current length to a value from 0 through 512. Both pointers, the address and the line are public.

### Function does

- Print each octet in unsigned decimal without leading zeros. Separate adjacent octets with one dot. For example, the bytes `c0 00 02 01` produce `192.0.2.1`.
- Append the longest prefix that fits and increase the length by the number of bytes appended.

### Function never

- Adds a terminator, modifies the existing prefix or changes unused bytes after the new end.
- Calls another function or makes an OS call.

### Effects

- The caller retains ownership of both ranges. The function writes only the length and appended bytes.

### Limits

- Four octets produce at most 15 bytes.
- The stack uses 8 bytes on x86-64 including the return address, and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0. The symbol `lantern_app_line_ip4` is local to the App object.
- The core ABI in section 6 passes `address` first and `line` second. The callers lend the address at App offset 80, 160 or 216 and the line at offset 4192.

### Reference

- The [Lean reference](../../lean/Reference/LanternReference/AppLineIp4.lean) uses ETHLIB integer rendering for each octet and Lantern’s line capacity.

### Proofs

- `equal` covers the status, length, appended bytes and unchanged memory. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_ip4/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_ip4/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_ip4/Statement.lean).
- The trace proofs cover the decimal loop, dot placement and truncation. The [linked checks](../../tests/runner/check_app_line_ip4_linked.py) cover all three call sites. The [vectors](../../tests/generator/app_line_ip4.py) cover every octet value in every position and every possible truncation length.

## Function `lantern_app_line_path`

Adds the path of APP_PATH to the log line.

### Signature

```
lantern_app_line_path(path, line) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `path` | input | the 4120-byte App path buffer, including its ByteList header |
| `line` | state | u64 length followed by 512 payload bytes |

### Returns

- `LANTERN_OK` on completion, including an empty or truncated append.

### Caller must

- Supply two disjoint, 8-byte aligned buffers with nonwrapping ranges. The path buffer has a size of 4120 at offset 0 and a payload offset of 24 at offset 8. The path count at offset 16 may be any u64, including the overlong marker 4097. The entire payload must be readable.
- Provide a writable 520-byte line with a length at most 512. The App lends its log ByteList from the length word onward.

### Function does

- Limit the path count to the 4096-byte payload and append the prefix that fits in the line. Since the room is at most 512 bytes, bounding the count by that room also enforces the path limit.
- Increase the line length by the number of bytes copied. Preserve the old prefix and all bytes beyond the new end. The path and line lengths are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_path`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `path`, `line`.

### Reference

- [ETHLIB decoding and bounded append](../../lean/Reference/LanternReference/AppLinePath.lean)

### Proofs

- `equal` covers the append, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_path/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_path/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_path/Statement.lean).

## Function `lantern_app_line_start`

Reserve the timestamp and level prefix at the beginning of an application log line.

### Signature

```
lantern_app_line_start(length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `length` | output | Pointer to the writable little-endian u64 length of the line ByteList |

### Returns

- `LANTERN_OK` (0) on every admitted call.

### Caller must

- Supply an eight-byte aligned, exclusively writable word disjoint from code, constants and the callee stack. Its previous contents may be arbitrary.
- Pass the address at `APP_LINE + 16` inside App for a log line. Keep that output address public and satisfy the core ABI entry and return conditions.

### Function does

- Set the complete output word to 30. The timestamp takes 23 bytes, the level five bytes, and the two spaces one byte each. The caller supplies a buffer large enough for the prefix before formatting the line.

### Function never

- Reads the previous length or the contents of the line.
- Changes the allocation, its capacity or any payload byte. The formatter fills the reserved bytes later.
- Calls another function, performs an OS operation or retains the address.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- Four retired instructions including return on each ISA.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `length`.

### Reference

- The [application adapter](../../lean/Reference/LanternReference/AppLineStart.lean) encodes the UTF-8 length of the log prefix specified by [APP_LOG_PREFIX](../../include/app.inc) with [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/ByteOrder.lean). The application line is local storage.
- The [independent vectors](../../tests/generator/app_line_start.py) cover every length through 512 and additional word patterns. [Lean](../../tests/runner/lean/AppLineStartVectors.lean) checks the reference and the [guarded runner](../../tests/runner/app_line_start.c) checks the status, length, neighboring bytes and ABI.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_start/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_start/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_start/Statement.lean) cover the write, status, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_line_start_linked.py) checks the argument setup and branch destinations of 32 x86-64 sites, 37 ARM64 sites and 32 RISC-V sites in the application builds. Caller behavior outside the transfer is a separate obligation.
- The models omit x87 control state and ARM64 FPCR. RISC-V uses the scalar Sail RAM window with the recorded address bias and four-byte aligned code. Executable mapping is a loader assumption.

## Function does

- Starts an empty line with room for the time and the level that lantern_app_line_end writes.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on RISC-V: t0, a7.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_line_text`

Adds bytes to the log line.

### Signature

```
lantern_app_line_text(bytes, slice, line) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | aligned base of a byte span |
| `slice` | input | two u64 words, byte offset and byte count |
| `line` | state | u64 length followed by 512 payload bytes |

### Returns

- `LANTERN_OK` on completion, including truncation and empty appends.

### Caller must

- Pass 8-byte aligned pointers. All ranges fit without wrapping. The writable 520-byte line is separate from the inputs. Its length is at most 512.
- Provide a readable 16-byte descriptor with offset 0 through 7. The requested bytes from that offset in `bytes` must be readable. The leading bytes before the slice are never read.
- The App lends the length and fixed payload of its log ByteList. Callers put the descriptor in the last 16 bytes of `APP_TMP`, outside the line and the source span.

### Function does

- Append the first `min(byte count, 512 - length)` bytes of the slice to the line, increasing its length by that amount. Preserve the prior prefix and all bytes beyond the new end. The lengths and offset are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_text`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes, on ARM64, x86-64, RISC-V: x0, x2, x9 to x12; rax, rcx, rdx, rdi, r8; a0, a2, t0 to t3.
- Argument order: `bytes`, `slice`, `line`.

### Reference

- [ETHLIB decoding and bounded append](../../lean/Reference/LanternReference/AppLineText.lean)

### Proofs

- `equal` covers the append, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_text/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_text/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_text/Statement.lean).

## Function `lantern_app_line_to`

Copies the log line into a text field of the identity's view.

### Signature

```
lantern_app_line_to(line, room, field) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `line` | input | u64 length followed by 512 log bytes |
| `room` | input | u64 field capacity in bytes, excluding the length word |
| `field` | output | u64 length followed by space for `room` bytes |

### Returns

- `LANTERN_OK` on completion, including an empty or truncated copy.

### Caller must

- Provide 8-byte aligned buffers with nonwrapping ranges. Keep the output disjoint from both inputs.
- Provide a log length at most 512 and a field capacity of 128 or 512.

### Function does

- Write the smaller of the log length and the field capacity into the field length.
- Copy that many bytes from the beginning of the log into the field. Leave unused room unchanged.

### Function never

- Reads the previous field contents, changes either input or makes an OS call.

### Effects

- Writes only the field length and the copied bytes.

### Limits

- Stack including the return address is 8 bytes on x86-64 and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_to`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `line`, `room`, `field`.

### Reference

- [AppLineTo.ref](../../lean/Reference/LanternReference/AppLineTo.lean) decodes the log length and capacity with ETHLIB and specifies the bounded copy.

### Proofs

- [`equal`](../../tests/runner/lean/Registered/ARM64/lantern_app_line_to/Statement.lean) covers the complete copy and return on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_to/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_to/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_to/Statement.lean).

## Function `lantern_app_line_u64`

Adds a decimal number to the log line.

### Signature

```
lantern_app_line_u64(value, line) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | pointer to a u64 |
| `line` | state | u64 length followed by 512 payload bytes |

### Returns

- `LANTERN_OK` even when the decimal text is truncated or the line is full.

### Caller must

- Pass separate, 8-byte aligned, nonwrapping ranges of 8 readable bytes and 520 readable and writable bytes. The current length must be at most 512.
- The App lends its log ByteList from the length word and stores the input in the last word of `APP_TMP`. Both values and all addresses are public.

### Function does

- Append the longest prefix of the unsigned decimal representation that fits in the remaining payload. Zero prints as `0`. All other numbers have no leading zeros.
- Update the length and preserve every payload byte outside the append.

### Function never

- Calls another function or makes an OS call.

### Limits

- At most 20 decimal digits.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_line_u64`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes include x0, x9 to x15 and flags on ARM64, rax, rcx, rdx, rdi, r8, r9 and flags on x86-64, and a0 and t0 to t6 on RISC-V.
- Argument order: `value`, `line`.

### Reference

- [ETHLIB JSON integer rendering and bounded append](../../lean/Reference/LanternReference/AppLineU64.lean)

### Proofs

- `equal` covers the append, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_line_u64/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_line_u64/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_line_u64/Statement.lean).

## Function `lantern_app_log_work`

Writes the log lines of a work that ran.

### Signature

```
lantern_app_log_work(kind, entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: the work's kind |
| `entry` | input | the work's data entry, or 0 |

### Function does

- Writes DEBUG work <kind> result <n> (app.md, the log).
- For a block's import: INFO block <slot> imported, <a> attestations, or WARN block <slot> not imported: result <n>.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 32 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_log_work`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On ARM64 it takes `entry` in x24 and `kind` in x26, the registers of lantern_app_work; on x86-64 in rsi and rdi, on RISC-V in a1 and a0.
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `kind`, `entry`.

## Function `lantern_app_loop`

The loop of the binary.

### Signature

```
lantern_app_loop()
```

### Function does

- Reads the clock; queues a NODE_EV_TICK of the time and the shell's events; runs lantern_node_step with libp2p; at each new slot runs lantern_seen_prune on the Seen with the store (networking.md) and writes a line.
- Then waits for the sockets until the node's wakeup, at most `APP_WAIT_MS`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 112 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_loop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_map`

New zeroed memory from the OS.

### Signature

```
lantern_app_map(bytes) -> memory
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | u64 in a register |

### Function does

- Returns memory of `bytes` bytes from lantern_shell_map, zeroed, or 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_map`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `bytes`.

## Function `lantern_app_met_answer`

Answers a metrics request.

### Signature

```
lantern_app_met_answer(index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the slot's index |

### Function does

- While the slot reads: lantern_metrics_answer of its request bytes in its answer's memory, which doubles while short, up to `APP_MET_TRIES` times; then the answer goes out.
- To close a live connection, check its generation with [lantern_app_met_slot](#function-lantern_app_met_slot), reserve a CLOSE with [lantern_app_met_room](#function-lantern_app_met_room) and call [lantern_app_met_close](#function-lantern_app_met_close). A stale ID or insufficient room skips the close.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_answer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `index`.

## Function `lantern_app_met_close`

Write a CLOSE action for a live metrics connection and mark its slot as closing.

### Signature

```
lantern_app_met_close(view, mode, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to the u64 connection ID |
| `mode` | state | pointer to the slot's u64 mode |
| `out` | output | pointer to a reserved 24-byte shell action |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Provide three pairwise disjoint, 8-byte aligned regions of 8, 8 and 24 bytes without address wrap. Keep the input stable and reserve the mode and action exclusively for writing, clear of code and the return address. All fields are public.
- Check the slot and generation, reserve room and keep the connection live throughout the call. Own the queued action until delivery and retain the slot until the shell reports CLOSED for that generation.

### Function does

- Write the size 24, action kind 5 and complete connection ID, then set the slot mode to 3 (closing).

### Function never

- Reads the previous mode or action, releases the slot, retains pointers, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 7 instructions on x86-64, 10 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_close`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `mode`, `out`.

### Reference

- [ETHLIB connection decoding and close record](../../lean/Reference/LanternReference/AppMetClose.lean), [guarded vectors](../../tests/generator/app_met_close.py) and [linked caller checks](../../tests/runner/check_app_met_close_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_met_close/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_met_close/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_met_close/Statement.lean).

## Function `lantern_app_met_delay`

Compute the nonnegative delay of a message relative to the start of its slot.

### Signature

```
lantern_app_met_delay(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to four u64 words holding slot, slot duration in ms, store time in ms and genesis time in ms |
| `out` | output | pointer to the u64 delay in microseconds |

### Returns

- `LANTERN_OK` on every admitted call.

### Caller must

- Supply disjoint, 8-byte aligned extents of 32 and 8 bytes without address wrap. Keep the input stable for reading and reserve the output exclusively for writing, clear of code and the return address. All fields are public.
- Use times on the same clock. Check status before recording the result with the delay bounds.

### Function does

- Compute the slot start using ETHLIB's checked millisecond arithmetic. A start beyond the u64 range lies after every possible clock reading and gives delay zero. For a representable start, the delay is the store time minus the slot start, floored at zero.
- Convert the delay to microseconds, saturating at the maximum u64. Write only this result. This prevents a wrapped slot start from creating a spurious sample and a wrapped conversion from understating a large delay.

### Function never

- Reads the old output, retains pointers, updates a histogram, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 20 instructions on x86-64, 21 on ARM64, 26 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_delay`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB slot timing and delay conversion](../../lean/Reference/LanternReference/AppMetDelay.lean), [guarded vectors](../../tests/generator/app_met_delay.py) and [linked caller checks](../../tests/runner/check_app_met_delay_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_met_delay/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_met_delay/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_met_delay/Statement.lean).

## Function `lantern_app_met_flush`

Sends the metrics server's shell actions.

### Signature

```
lantern_app_met_flush()
```

### Function does

- Passes the queued shell actions to libp2p_shell_perform; their results come at the next poll.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_flush`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_met_obs`

Records one public sample in an AppMetrics histogram.

### Signature

```
lantern_app_met_obs(histogram, bounds, value) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `histogram` | state | Pointer to a 112-byte Histogram |
| `bounds` | input | Pointer to a u64 bound selector |
| `value` | input | Pointer to a u64 sample in microseconds |

### Returns

- `LANTERN_OK` after the update.

### Caller must

- Supply 8-byte aligned pointers. Give the function exclusive access to the histogram. The two input words may coincide. Both must lie outside the histogram.
- Choose the default (0), KZG (1), delay (2) or work (4) bounds. The linked descriptor and limit tables must remain readable and immutable, separate from the histogram.

### Function does

- Passes all three pointers to [lantern_metrics_observe](metrics.md#function-lantern_metrics_observe).
- Increments the count, adds the sample to the sum and increments the first bucket whose upper bound includes the sample, or the overflow bucket. Arithmetic wraps modulo 2^64.

### Function never

- Writes outside the histogram and its private stack, branches on the old counters or makes an OS call.

### Limits

- The wrapper uses 16 bytes of stack on each ISA. Including the nested call and return addresses, the bound is 24 bytes on x86-64 and 16 bytes on ARM64 and RISC-V.
- The complete call takes at most 101 modeled steps on x86-64, 128 on ARM64 and 102 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_obs`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `histogram`, `bounds`, `value`.

### Reference

- The [wrapper contract](../../lean/Reference/LanternReference/AppMetObs.lean) uses the [histogram reference](../../lean/Reference/LanternReference/MetricsObserve.lean) directly. The [vector runner](../../tests/runner/app_met_obs.c) checks both guard placements, including aliased inputs.
- The [linked checks](../../tests/runner/check_app_met_obs_linked.py) bind the eleven call sites, wrapper, nested call and tables for each linked profile. Callers remain responsible for the input and ownership conditions.

### Proofs

- The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_met_obs/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_met_obs/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_met_obs/Statement.lean).

## Function `lantern_app_met_poll`

Handles the metrics server's sockets without waiting.

### Signature

```
lantern_app_met_poll()
```

### Function does

- ACCEPTED takes a free slot (ADOPT) or gets a REFUSE.
- RECEIVED joins a reading slot's request bytes, and the slot answers; SENT sends more of the answer; CLOSED frees the slot.
- A slot with no bytes for `APP_API_IDLE_MS` closes; then the shell actions go out (app.md).
- Pass payload capacity, used length and request size to [lantern_app_met_room](#function-lantern_app_met_room). Only on success, flush if the offset changed and reserve the bytes at the returned offset.
- To close a live connection, check its generation with [lantern_app_met_slot](#function-lantern_app_met_slot), reserve a CLOSE with [lantern_app_met_room](#function-lantern_app_met_room) and call [lantern_app_met_close](#function-lantern_app_met_close). A stale ID or insufficient room skips the close.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_poll`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_met_room`

Choose the payload offset for a metrics server shell action.

### Signature

```
lantern_app_met_room(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to three u64 words giving payload capacity, bytes used and bytes requested |
| `out` | output | pointer to a u64 byte offset within the payload |

### Returns

- `LANTERN_BUFFER_TOO_SMALL` if the request exceeds capacity. Ignore the output.
- `LANTERN_OK` otherwise. The offset is the used length if the request fits in the remaining space, or zero if a flush is needed.

### Caller must

- Supply disjoint, 8-byte aligned extents of 24 and 8 bytes without address wrap. Keep the input stable and reserve the output exclusively for writing, clear of code and the return address. All fields are public.
- Exclude the 24-byte list header from capacity. For a live reservation, keep the action list exclusive, with its used length within capacity. On success flush if the offset changed, then set the used length to offset plus request and fill the action at that offset. Leave the list unchanged on failure.

### Function does

- Compare the request to the capacity and compare the used length to the difference. On success, the sum of the returned offset and the requested size is within capacity even for lengths near the u64 limit.

### Function never

- Reads the previous output, writes outside the output, retains pointers, changes the list, calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- 13 instructions on x86-64, 11 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `view`, `out`.

### Reference

- [ETHLIB word decoding and action reservation](../../lean/Reference/LanternReference/AppMetRoom.lean), [guarded vectors](../../tests/generator/app_met_room.py) and [linked caller checks](../../tests/runner/check_app_met_room_linked.py).
- The `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_met_room/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_met_room/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_met_room/Statement.lean).

## Function `lantern_app_met_send`

Sends more of a metrics answer.

### Signature

```
lantern_app_met_send(index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | u64 in a register: the slot's index |

### Function does

- Sends more of the answer while the shell's send buffer has room, in SENDs of at most `APP_MET_PIECE` bytes.
- With the last bytes out and none in flight, the connection closes.
- Pass payload capacity, used length and request size to [lantern_app_met_room](#function-lantern_app_met_room). Only on success, flush if the offset changed and reserve the bytes at the returned offset.
- To close a live connection, check its generation with [lantern_app_met_slot](#function-lantern_app_met_slot), reserve a CLOSE with [lantern_app_met_room](#function-lantern_app_met_room) and call [lantern_app_met_close](#function-lantern_app_met_close). A stale ID or insufficient room skips the close.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_send`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `index`.

## Function `lantern_app_met_slot`

The slot of a metrics connection.

### Signature

```
lantern_app_met_slot(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | pointer to the first slot in a table with a fixed stride |
| `query` | input | pointer to three little-endian u64 words holding the connection, slot count and byte stride |
| `out` | output | pointer to one little-endian u64 byte offset |

### Returns

- Returns `LANTERN_OK` (0) even when no slot matches.

### Caller must

- Supply eight-byte aligned addresses and a stride divisible by eight, at least 16 bytes for a nonempty table. The count and stride must describe the readable table without address wrap.
- Keep both inputs readable, the output writable and separate from the inputs, code and return address, and synchronize access until return. The table and query are public.

### Function does

- Uses the low 32 bits of the connection as the slot index. For an in-range index, checks the first word against the high 32 bits of the connection and requires a nonzero state in the second word.
- Writes the byte offset from the table base for an open slot of the right generation. Otherwise writes `2^64 - 1`. Offset zero denotes the first slot.

### Function never

- Reads a slot outside the table, reads the original output or writes outside the output word.
- Calls another function or makes an OS call.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- Stack use is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_slot`, local to the App object.
- Convention: the core ABI for each ISA.
- The three pointers arrive in rdi, rsi and rdx on x86-64, x0 through x2 on ARM64, and a0 through a2 on RISC-V.
- The leaf changes rdi, rax and rcx on x86-64, x0 and x9 through x11 on ARM64, and a0 and t0 through t2 on RISC-V.

### Reference

- [`AppMetSlot.spec`](../../lean/Reference/LanternReference/AppMetSlot.lean) uses the [App connection lookup](../../lean/Reference/LanternReference/AppConnectionSlot.lean) with pinned ETHLIB [little-endian conversion](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). Lantern defines the connection layout for both presets.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_met_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_met_slot/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_met_slot/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public query and slot fields. Callers establish the memory and layout requirements. The loader preserves the checked code, mappings and ISA profile.
- The [linked checks](../../tests/runner/check_app_connection_slot_linked.py) cover the leaf bytes and argument setup at each call. [Vectors](../../tests/runner/app_connection_slot.c) exercise bounds, generations and slot states.

## Function `lantern_app_met_sources`

Gathers the sources of the metrics.

### Signature

```
lantern_app_met_sources()
```

### Function does

- Fills its table of the metrics sources, each then an argument of lantern_metrics_answer: lantern_metrics_node of the node and the store; the head state's values by lantern_<fork>_metrics_state, again only for a new head state; the node's counters; the app's run times.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_sources`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_met_start`

Starts the metrics server.

### Signature

```
lantern_app_met_start() -> status
```

### Returns

- 0: started, or no categories.
- 2: a line went to the standard error.

### Function does

- With `--metrics` categories: a shell context of `APP_MET_CONNS` connections that listens on `--metrics-address` and `--metrics-port`, and its buffers (app.md).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_met_us`

The monotonic microseconds.

### Signature

```
lantern_app_met_us() -> us
```

### Function does

- Returns the monotonic microseconds of libp2p_shell_clock.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_us`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_met_work`

Records the metrics of a work that ran.

### Signature

```
lantern_app_met_work(kind, entry)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | u64 in a register: the work's kind |
| `entry` | input | its data's table entry, or 0 |

### Function does

- Records its run time since `APP_MET_T0`, and a result other than `LANTERN_OK`, by kind (app.md, the metrics).
- Then by kind: gossip by topic and result, the requests served by method, the column times and counts, a published block, an epoch crossed.
- For valid attestations and imported gossip blocks, pass the message slot, duration and store times to [lantern_app_met_delay](#function-lantern_app_met_delay). On success pass pointers to the corresponding histogram, bound selector and sample to [lantern_app_met_obs](#function-lantern_app_met_obs).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_met_work`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `kind`, `entry`.

## Function `lantern_app_multiaddr`

Writes a multiaddr of the node into a field of the identity's view.

### Signature

```
lantern_app_multiaddr(transport, field)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `transport` | input | the text `tcp` or `udp` |
| `field` | output | a text field of the view |

### Function does

- Writes /ip4/<`--enr-address`>/<transport>/<`--port`>/p2p/<peer id>, or length 0 with no `--enr-address`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_multiaddr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `transport`, `field`.

## Function `lantern_app_name_is`

Compare two public byte strings, such as the ENR prefix or the host name `localhost`.

### Signature

```
lantern_app_name_is(a, lengths, b, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | Pointer to the first string of `a_n` bytes |
| `lengths` | input | Pointer to two little-endian u64 words, `a_n` followed by `b_n` |
| `b` | input | Pointer to the second string of `b_n` bytes |
| `out` | output | Pointer to a writable little-endian u64 flag |

### Returns

- `LANTERN_OK` (0) on every admitted call.

### Caller must

- Supply readable ranges of the stated lengths and an eight-byte aligned length pair. The strings may alias and need no terminator or alignment.
- Provide a separate eight-byte aligned output word. All data must be public. Keep writable storage disjoint from the inputs, code, constants and callee stack, with all ranges fitting in the address space.

### Function does

- Write 1 if the lengths and all corresponding bytes agree, including the case of two empty strings. Write 0 otherwise.
- Check lengths first and stop at the first differing byte.

### Function never

- Reads beyond either string, writes outside the output word, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most `10 * a_n + 10` instructions on x86-64 and ARM64, and `8 * a_n + 8` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_name_is`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0 to x2, x9 and x10, on x86-64 rax, rdi, rsi, rdx and r8, and on RISC-V a0 to a2, t0 and t1.
- Argument order: `a`, `lengths`, `b`, `out`.

### Reference

- The [application adapter](../../lean/Reference/LanternReference/AppNameIs.lean) compares the results of [ETHLIB packBytes](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean) for the two ranges.
- The [vectors](../../tests/generator/app_name_is.py) cover every pair of lengths through 32 bytes and each possible single-bit difference in a 32-byte string. [Lean](../../tests/runner/lean/AppNameIsVectors.lean) checks the reference and the [guarded runner](../../tests/runner/app_name_is.c) checks the linked code at page boundaries and unaligned interior addresses.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_name_is/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_name_is/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_name_is/Statement.lean) cover the write, status, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_name_is_linked.py) checks the length records, output addresses, call destinations and flag reloads in the boot node, engine and builder configuration routines. Caller behavior outside the transfer is a separate obligation.
- The models omit x87 control state and ARM64 FPCR. RISC-V uses the scalar Sail RAM window with the recorded address bias and four-byte aligned code. Executable mapping is a loader assumption.

## Function `lantern_app_net`

Starts the node's network.

### Signature

```
lantern_app_net() -> status
```

### Returns

- 0: started.
- 2: a line went to the standard error.

### Function does

- Makes the libp2p config from its template, the protocols of lantern_node_protocols and the key of lantern_app_key, then the libp2p state with libp2p_init.
- Makes the shell context with a slot for each connection, one for the execution engine and those of the builder, its events, and the engine's action.
- Listens on TCP `--port` on every IPv4 address, and writes a line of it.
- Starts the Beacon API, the metrics server and discv5, and gives the node the boot nodes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_net`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_number`

Read a public decimal port in an endpoint.

### Signature

```
lantern_app_number(text, count, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | Pointer to `n` bytes |
| `count` | input | Pointer to the little-endian u64 byte count `n` |
| `out` | output | Pointer to a writable little-endian u64 |

### Returns

- `LANTERN_OK` (0) for a nonempty string of ASCII digits whose value fits in a u64.
- `LANTERN_INVALID_OPTION` (61) for empty input, a byte outside 48 through 57, or overflow.

### Caller must

- Establish the readable extent of `text` independently of the count. No terminator or string alignment is required. The count must be readable and both words must be eight-byte aligned.
- Keep all ranges within the address space. Give the callee exclusive use of the output word, separate from inputs, code, constants and callee stack.
- Use public input and lengths. Invocation timing and use of the result are the caller's responsibility.

### Function does

- Accumulate digits in base ten, allowing leading zeroes. Check the product and sum before proceeding to the next digit.
- Write the complete value on success. Leave the output untouched on failure.

### Function never

- Reads past the given length, reads the previous output, writes outside the output word, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- At most `11*n + 9` instructions on x86-64, `14*n + 8` on ARM64 and `13*n + 7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_number`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0, x1 and x9 to x12, on x86-64 rax, rdi, rsi, rdx, rcx, r9 and r10, and on RISC-V a0, a1 and t0 to t3.
- Argument order: `text`, `count`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppNumber.lean) uses the [shared conversion](../../lean/Reference/LanternReference/AppDecimal.lean) with ETHLIB [decimalValue](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/KeyPath.lean) and [Uint64.ofNat?](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean).
- [Lean](../../tests/runner/lean/AppDecimalVectors.lean) checks the [vectors](../../tests/generator/app_decimal.py) for empty input, all single bytes, invalid digits in every position of a 20-byte string, leading zeroes and overflow. The [runner](../../tests/runner/app_decimal.c) tests the linked routine at both guard pages and an interior offset.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_number/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_number/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_number/Statement.lean) cover the status, result, frame, modeled ABI, instruction bounds and public traces.
- The [linked checker](../../tests/runner/check_app_decimal_linked.py) checks the identical parser bodies and the length calculation, argument setup, destination, status test and output load at the three calls. Caller range validation is a separate obligation.

## Function `lantern_app_p2p_events`

Passes the shell's events on.

### Signature

```
lantern_app_p2p_events()
```

### Function does

- Each event of the shell becomes a NODE_EV_P2P event of the next step, but those of the engine's, the builder's and discv5's connections, which their parts take.
- Pass the discv5 socket, queue and a separate flag to `lantern_app_dv_datagram`. On a short queue, count the datagram as consumed and drop it without reading the flag.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_p2p_events`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_path`

Forms a path in the network directory.

### Signature

```
lantern_app_path(args, dir, name, suffix, path) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `args` | input | aligned base of the argument bytes |
| `dir` | input | [Arg](#type-arg), directory offset and byte count |
| `name` | input | aligned base of the filename bytes |
| `suffix` | input | filename offset and byte count, two u64 words |
| `path` | state | u64 length or overflow sentinel followed by 4096 payload bytes |

### Returns

- `LANTERN_OK` on completion. The shell reports an excessive length when it tries to use the path.

### Caller must

- Pass 8-byte aligned pointers. Each descriptor is 16 readable bytes. Both byte spans from their respective offsets are readable, the ranges fit without wrapping and the writable 4104-byte path is separate from all inputs.
- The caller selects the network directory from AppOptions. It prepares the filename descriptor in `APP_TMP[48:64]`, sets the ByteList size and offset and lends the length word and payload at byte offset 16.

### Function does

- Write the directory, a single slash and the filename, even when either span is empty. Set the length to the combined byte count including the slash, preserving the unused suffix. If the combined count exceeds 4096, set the length to 4097 and preserve the entire payload. Inputs and state are public.

### Function never

- Calls another function.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_path`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes include x0, x2, x4, x9 to x12 and flags on ARM64, rax, rcx, rdx, rsi, rdi, r8 to r10 and flags on x86-64, and a0, a2, a4 and t0 to t3 on RISC-V.
- Argument order: `args`, `dir`, `name`, `suffix`, `path`.

### Reference

- [ETHLIB decoding and path construction](../../lean/Reference/LanternReference/AppPath.lean)

### Proofs

- `equal` covers the path and length sentinel, the unchanged bytes and the return status. See the expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_path/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_path/Statement.lean), [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_path/Statement.lean).

## Function `lantern_app_pool`

Starts the pool of `--threads`, gives it to the StateCache, and checks the anchor state's keys into the PubkeyCache on it.

### Signature

```
lantern_app_pool()
```

### Function does

- lantern_shell_pool_start of `APP_THREADS` with `threads` (shell.md): `threads` - 1 workers at most.
- With a StateCache at `CONFIG_STATE_CACHE`: its `pool` takes `APP_THREADS`, so each lantern_state_root of the node hashes its large trees on the pool.
- A worker that cannot start leaves the pool with the workers started: the node runs as with fewer threads.
- With a PubkeyCache at `CONFIG_PUBKEY_CACHE` and the anchor state: lantern_shell_pool_run of ceil(n / `APP_KEY_JOB`) jobs of lantern_app_key_job, n the state's validators, so each block and gossip check after the start finds the keys of those validators checked.

### Function never

- Makes an OS call other than through lantern_shell_pool_start and lantern_shell_pool_run.

### Limits

- Stack of its own: 64 bytes on x86-64 (return address included), 64 bytes on ARM64, 64 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_pool`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_read`

Reads the file at APP_PATH into APP_FILE.

### Signature

```
lantern_app_read() -> status
```

### Returns

- 0: read.
- 2: a line went to the standard error.

### Function does

- Reads the file with lantern_shell_read_file.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 16 bytes on ARM64, 16 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_read`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_regrow`

Moves a state to new memory with twice the StateRoom.

### Signature

```
lantern_app_regrow(entry) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | input | the state's BufferId table entry |

### Returns

- 0: moved.
- 1: the required size overflows u64, allocation fails or the copy fails.

### Function does

- Copies the state with lantern_beacon_state_copy of its fork into new memory with twice the App's StateRoom; the old memory goes back.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_regrow`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `entry`.

## Function `lantern_app_sig_job`

A job of lantern_app_sigs: the signature checks of its share of the SigTable.

### Signature

```
lantern_app_sig_job(record, index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `record` | state | the `APP_SIGS` record: the SigTable, the jobs n, then n scratches of `APP_SIG_SCRATCH` bytes |
| `index` | input | u64 in a register: the job |

### Function does

- For each entry k of the SigTable with k mod n the job: crypto_bls_verify of asm-crypto of its key, message and signature, its `valid` the result, with the job's own scratch.

### Function never

- Makes an OS call.
- Writes outside its share of the entries' `valid` and its scratch.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_sig_job`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- A ShellJob function (shell.md): its status is not read.
- Argument order: `record`, `index`.

## Function `lantern_app_sigs`

Before the actions of a step, checks the signatures of its beacon_attestation GOSSIP works at once on the pool, into the PubkeyCache's SigTable.

### Signature

```
lantern_app_sigs()
```

### Function does

- With a PubkeyCache and workers in the pool of `--threads`: empties the SigTable.
- For each WORK action of `NODE_WORK_GOSSIP` of the topic beacon_attestation: its bytes from the BYTES_PUT action of its `data` id before it, its head from its `state_a`, and lantern_node_sig_input into the next entry of the SigTable while it has room.
- With 2 or more entries: lantern_shell_pool_run of the lower of the entries, the workers + 1 and `APP_SIG_JOBS` (16) jobs of lantern_app_sig_job.
- Then lantern_app_actions does the actions in order; each GOSSIP work's signature check reads the SigTable (networking.md), so its result is the one of a check of its own.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_sigs`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_space`

Skip a run of whitespace in a bounded byte range.

### Signature

```
lantern_app_space(text, range, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `text` | input | Pointer to the start of the text bytes |
| `range` | input | Pointer to two little-endian u64 byte offsets, start and exclusive end |
| `out` | output | Pointer to a little-endian u64 byte offset |

### Returns

- `LANTERN_OK` (0).

### Caller must

- Pass eight-byte aligned buffers. Supply readable bytes from the text base to the exclusive end and a readable 16-byte range. The start must not exceed the end. Keep the writable output exclusive and separate from the inputs, code, constants and callee stack.
- Keep offsets, whitespace formatting, timing and the resulting cursor public. A confidential range may hold any non-whitespace bytes, including the hexadecimal digits of a JWT secret. The caller protects secret contents when preparing and using the text.

### Function does

- Write the position of the first byte from start to end that is neither space, horizontal tab, LF nor CR. Write end if there is no such byte. Vertical tab and form feed stop the scan.

### Function never

- Reads the byte at end, writes outside the result, retains pointers, calls another function or makes an OS call.

### Effects

- No external effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- With end offset `n`, at most `14*n+8` instructions on ARM64 and x86-64 and `13*n+7` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_space`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it changes on ARM64 are x0, x3, x4 and x9, on x86-64 rax, rcx, rdi and rsi, and on RISC-V a0, a1 and t0 to t2.
- Argument order: `text`, `range`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/AppSpace.lean) applies ETHLIB's `EthLib.Base.Json.whitespace` to each byte. The [vectors](../../tests/generator/app_space.py) cover all byte values, empty ranges, skipped prefixes and both stopping conditions. [Lean](../../tests/runner/lean/AppSpaceVectors.lean) checks both presets. The [guarded runner](../../tests/runner/app_space.c) checks preserved registers, input permissions and output guards.

### Proofs

- The expected `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_space/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_space/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_space/Statement.lean) cover the scan, frame, execution bounds and public traces.
- The [linked checker](../../tests/runner/check_app_space_linked.py) checks the arguments, destination and cursor reload at both calls in `lantern_app_engine_conf`.

## Function `lantern_app_start`

The start of the binary.

### Signature

```
lantern_app_start() -> status
```

### Returns

- 0: started.
- 2: a line went to the standard error.

### Function does

- Reads the config, the anchor of genesis.ssz, anchor.ssz or the checkpoint files, then makes the store, the node and the Seen (app.md).
- For history sizing on an anchor.ssz restart, probe block files from segment zero through the anchor segment. Take the first present segment, defaulting to the anchor segment. Extend the upper bound from the anchor through consecutive later segments until the first absent file. Report a memory error for an unsupported range. Pass both indices to [lantern_app_db_history](#function-lantern_app_db_history), check status, install both results and select the smallest power of two above twice db_slots as db_roots.
- On anchor.ssz restart after node initialization, fix the history end at history_slot plus the original db_slots. Subtract the Db first_slot and keep this span across growth. On each [fit request](#function-lantern_app_db_fit), check status and double the selected NodeRoom field with lantern_app_grow until the request is zero. Then scan the segments. Report a memory error if the span or doubling is invalid or growth fails.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.

## Function `lantern_app_state_bytes`

Does a NODE_ACT_STATE_BYTES.

### Signature

```
lantern_app_state_bytes(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Writes lantern_node_state_bytes of the fork of the state's slot into new memory, kept as the bytes of the new id.
- With no memory, keeps a ByteList of no bytes.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_state_bytes`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_state_cache`

Makes the state caches of the app's config.

### Signature

```
lantern_app_state_cache(bytes)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | u64 in a register: the anchor file's bytes |

### Function does

- Makes a StateCache, a CommitteeCache and a PubkeyCache for `bytes` / 121 + 65536 validators, at `CONFIG_STATE_CACHE` and `CONFIG_COMMITTEE_CACHE` of the app's config.
- If the CommitteeCache size overflows, skips its allocation and initialization and proceeds with preparing the PubkeyCache.
- If the PubkeyCache size overflows or its map returns zero, the app continues without a PubkeyCache.
- For a successful PubkeyCache size and map, writes the exact extent into the new buffer and initializes it with the same validator count. This supplies sufficient capacity. Publishes its address at `CONFIG_PUBKEY_CACHE` after initialization returns successfully.
- With no memory, makes none.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_state_cache`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `bytes`.

## Function `lantern_app_step`

Runs lantern_node_step and the actions it gives.

### Signature

```
lantern_app_step(p2p, tick) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p2p` | state | the libp2p state, or 0 with no network |
| `tick` | input | the Tick, or 0 with no network |

### Returns

- 0: done.
- 2: a line went to the standard error.

### Function does

- Runs lantern_node_step with the App's events, again with a larger node and actions while it asks for them.
- Then the accepted events leave the queue and the actions run.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_step`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `p2p`, `tick`.

## Function `lantern_app_store_slot`

Writes the current slot from the Store's time fields.

### Signature

```
lantern_app_store_slot(time_view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `time_view` | input | [`StoreTimeView`](#type-storetimeview) |
| `out` | output | 8-byte unsigned little-endian Slot |

### Returns

- `LANTERN_OK` (0) after writing the slot.

### Caller must

- Supply an 8-byte-aligned, readable 416-byte time view with a non-wrapping extent.
- Supply an 8-byte-aligned, writable 8-byte output with a non-wrapping extent.
- Keep the complete output disjoint from the input view, code, constants, and callee stack.
- Keep the borrowed ranges valid and free of conflicting accesses until return.
- Treat the time, genesis time, slot duration, and resulting slot as public. The caller controls invocation timing and use of the result.

### Function does

- Writes the unsigned quotient `(time_ms - genesis_time_ms) / slot_duration_ms` rounded down at or after genesis when the duration is positive.
- Writes zero before genesis or when the duration is zero.
- Writes all eight output bytes independently of their initial contents.

### Function never

- Reads the output or unused input bytes.
- Changes memory outside the output.
- Calls another function or makes an OS call.

### Limits

- Stack including the return record: 8 bytes on x86-64, 0 bytes on ARM64, 0 bytes on RISC-V.
- At most 780 retired instructions on every ISA. The positive-duration path at or after genesis uses 64 shift-and-subtract rounds.

### ABI

- Role: L0.
- Symbol: `lantern_app_store_slot`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `time_view`, `out`.

### Reference

- [Pinned ETHLIB `Store.getCurrentSlot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/ForkChoice/Store.lean#L549-L552) calls [`computeSlotAtTimeMs`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/Time.lean#L52-L61).
- The application maps ETHLIB's subtraction underflow and zero-divisor errors to a successful zero slot. Checked subtraction precedes the divisor check.

### Proofs

- The [Lean contract](../../lean/Reference/LanternReference/AppStoreSlot.lean) relates the three input words to the pinned ETHLIB result and the output write.
- The registered `equal` statements check execution, ABI preservation, writes, termination, and external effects. The accompanying checks cover public observations and retired instruction addresses on [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_store_slot/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_store_slot/Statement.lean), and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_store_slot/Statement.lean).
- Under the target timing model, the allowed arithmetic is fixed-width register arithmetic, comparisons, single-bit shifts, and conditional branches on public values. The two executions use the same retired instruction addresses and data access addresses whenever their public inputs and entry placement agree.

- The x86-64 model covers XMM, MXCSR and MMX, and the ARM64 model covers vector registers and FPSR. The native ABI guards check the [x87 control word](../../tests/runner/abi_x86_64.s) and [FPCR](../../tests/runner/abi_arm64.s).
- The RISC-V proof places the scalar executable bytes and readable words in the Sail RAM window. The linked-image check records a shared address bias when the linked entry and return addresses need rebasing into that window.

### Test vectors

- Each preset has 592 shared vectors across eight forks. They cover genesis boundaries, zero and large durations, full-width quotients, and two fills for unused bytes. The native guard and pinned [Lean reference replay](../../tests/runner/app_store_slot.lean) use the same binary corpus.
- The [linked-image check](../../tests/runner/check_app_store_slot_linked.py) verifies the body, call target, output pointer, output reload, unchanged-slot branch, update, and log call in both presets and all shipped profiles.

## Type `StoreTimeView`

The fixed byte range borrowed from a Store to calculate the current slot.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `time_ms` | u64 | Current Store time in milliseconds |
| 8 | `genesis_time_ms` | u64 | Genesis time in milliseconds |
| 16 | Unused bytes | 392 bytes | Arbitrary bytes |
| 408 | `slot_duration_ms` | u64 | Configured duration of a slot in milliseconds |

### Rules

- The view is 416 bytes, has 8-byte alignment, and stores each integer in little-endian order.
- In the app loop, the view starts at byte 8 of its [`Store`](fork-choice.md#type-store) allocation and ends before byte 424. The Store's fixed extent is 2224 bytes and its two variable parts follow it.
- The time fields occupy Store bytes 8 and 16. The duration starts at Config byte 120 inside Store byte 296.
- The view excludes the Store size header, the Store's variable parts, and the Config cache addresses.
- The app loop takes an independent output in its existing stack local at `L+8`, compares the written value with its last slot and uses the value when logging a new slot.

## Function `lantern_app_time_text`

Writes a time as UTC text.

### Signature

```
lantern_app_time_text(ms, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ms` | input | u64 Unix milliseconds |
| `out` | output | 23 bytes |

### Function does

- Writes YYYY-MM-DD HH:MM:SS.mmm of the UTC time, with civil_from_days of the days since 1970. Calls `lantern_app_digits` for each of the seven fields and returns `LANTERN_OK`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on each ISA (return address included on x86-64). The digit calls use an additional 8 bytes on x86-64.

### ABI

- Role: L0.
- Symbol: `lantern_app_time_text`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ms`, `out`.

## Function `lantern_app_unmap`

Gives a pair of the App back to the OS.

### Signature

```
lantern_app_unmap(pair)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pair` | input | u64 in a register: the offset of an address and size pair in the App |

### Function does

- Unmaps the memory with lantern_shell_unmap, and the pair becomes 0, 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_unmap`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `pair`.

## Function `lantern_app_work`

Does a WORK action.

### Signature

```
lantern_app_work(action)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `action` | input | the node's `NodeAction` |

### Function does

- Runs lantern_node_run with the work's buffers, again with more room while it asks for it; then its WORK_DONE event joins the next step's.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_work`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `action`.

## Function `lantern_app_work_data`

The table entry of a work's data.

### Signature

```
lantern_app_work_data(id, view) -> entry
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 in a register: the data's BufferId |
| `view` | input | u64 in a register: 0 data, 1 state_b |

### Function does

- For an ordinary BufferId, resolves a live row from `lantern_app_work_entry` to its table address. Passes through the absent and missing sentinels.
- Rejects misaligned database offsets and installs the view pointer only after a successful lookup in the cached or remapped segment.
- For a `NODE_DB_REF`: the AppDb's view entry `view` of its record in the segment, mapped again when the file grew past the map; or 2^64 - 1 when the record is not there.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_work_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the App in x19, rbx, s1.
- Argument order: `id`, `view`.

## Function `lantern_app_work_entry`

Looks up an optional BufferId in the work buffer table.

### Signature

```
lantern_app_work_entry(table, query, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Records starting with a u64 BufferId |
| `query` | input | Three u64 words giving the BufferId, record count and byte stride |
| `out` | output | One u64 result |

### Returns

- `OK` for every valid call.

### Caller must

- Provide 8-byte aligned buffers with accessible, non-wrapping extents. The table spans count times stride bytes. The stride is divisible by eight and at least eight for a nonempty table.
- Keep the public inputs stable and the writable output separate from both inputs throughout the call.

### Function does

- Writes zero for BufferId zero without reading any record.
- For any other BufferId, writes the first matching row numbered from one, or 2^64 − 1 if the table contains no match.
- The work, work-data and signature callers use 24-byte records. They preserve both sentinels and convert each live result to the address of the matching record.

### Function never

- Writes outside the output word.
- Calls another function or the OS.

### Limits

- Uses 8 bytes of stack on x86-64 for the return address and none on ARM64 or RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_app_work_entry`, local to its object.
- Convention: section 6 core ABI.
- Takes `table`, `query` and `out` in that order.

### Reference

- [AppWorkEntry.spec](../../lean/Reference/LanternReference/AppWorkEntry.lean) uses ETHLIB little-endian decoding for the local BufferId lookup.

### Proofs

- `equal` proves the lookup, memory access bounds, return convention and step bound.
- `publicTrace` and `controlTrace` prove the public observations and instruction path agree for equal public inputs.
- `nonVacuity` exhibits an admissible call.
- The expected statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_app_work_entry/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_app_work_entry/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_app_work_entry/Statement.lean).

## Type `ArgList`

The command line arguments, in one buffer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `args` | PartRef | The [`Arg`](#type-arg) entries, one for each argument, in order |
| 24 | `bytes` | PartRef | The bytes of the arguments, in UTF-8 |

### Rules

- Each `Arg` lies inside the `bytes` part.
- The shell's entry point builds it.

## Type `Arg`

One argument, as a place in the bytes of its `ArgList`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `start` | u64 | Where its bytes start, from the start of the `ArgList` |
| 8 | `length` | u64 | Its byte count, without a terminating zero |

## Type `AppOptions`

The options of a run. A text field is an [`Arg`](#type-arg) of the bytes of the `ArgList`; length 0 means not given.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `network_dir` | `Arg` | The network directory |
| 16 | `execution` | `Arg` | `host:port` of the execution engine, without `http://` |
| 32 | `jwt_secret` | `Arg` | The path of the JWT secret file |
| 48 | `boot_nodes` | `Arg` | The boot node records, with commas between them |
| 64 | `port` | u64 | The libp2p TCP and discv5 UDP port |
| 72 | `enr_address` | u64 | The IPv4 address, its 4 bytes in network order in the low bytes, or 0 |
| 80 | `http_port` | u64 | The Beacon API port |
| 88 | `target_peers` | u64 | The peers to keep |
| 96 | `data_dir` | `Arg` | The directory of the node's history |
| 112 | `checkpoint_state` | `Arg` | The path of the checkpoint state file |
| 128 | `checkpoint_block` | `Arg` | The path of the checkpoint block file |
| 144 | `log_level` | u64 | 0 error, 1 warn, 2 info, 3 debug |
| 152 | `http_address` | u64 | The Beacon API's IPv4 address, its 4 bytes in network order in the low bytes |
| 160 | `http_max_connections` | u64 | The Beacon API's connections at a time |
| 168 | `supernode` | u64 | 1 with `--supernode`, else 0 |
| 176 | `builder` | `Arg` | `host:port` of the builder, without `http://` |
| 192 | `archive` | u64 | 1 with `--archive`, else 0 |
| 200 | `metrics` | u64 | The bits of the metrics sub categories ([metrics.md](metrics.md#type-metricentry)) |
| 208 | `metrics_address` | u64 | The metrics server's IPv4 address, its 4 bytes in network order in the low bytes |
| 216 | `metrics_port` | u64 | The metrics server's port |
| 224 | | | Size |

## Test vectors

- tests/generator/app.py: command lines with their `AppOptions`, or the argument index of their fault. File: `<preset>-phase0-app-options.bin`.
- tests/app/start.sh and tests/app/start.ps1 (Windows): the binary of each target given a faulty option exits with 1 and its ERROR line, whose time has the form of the log and today's UTC date; given a network directory with no config.yaml, it exits with 2 and a "cannot read" line. CI runs them.
- tests/app/api.py, run by tests/app/start.sh and start.ps1: the binary started with `--http-max-connections 2` and the network directory that tests/generator/run.sh writes beside the vectors (tests/app/network.py, minimal, altair, 4096 validators at slot 0). On one connection, two getNodeVersion requests in one write and then a getHealth must give three responses, and the connection must stay open; on it then 50 getNodeVersion requests one after another, each sent once the one before is answered, must all be answered within 3 s; a third connection must be closed with no bytes while two are open; a request head of 16385 bytes must give 431 and the connection must close; a `DELETE` must give 405 with `Allow: GET`; getStateV2 of `head` as SSZ, read 16384 bytes at a time with a pause of 20 ms after each so that the shell's send buffer fills, must give the bytes of the directory's genesis.ssz with `Eth-Consensus-Version: altair`; as JSON, over HTTP/1.1 (chunked) and over HTTP/1.0 (closed after the body), a body whose `version` is `altair` and whose `data` has `slot` `"0"`, 4096 validators and the `genesis_validators_root` of genesis.ssz; getSpec must give the directory's config.yaml values of `CONFIG_NAME`, `GENESIS_FORK_VERSION`, `DEPOSIT_CHAIN_ID` and `SLOT_DURATION_MS` / 1000 as `SECONDS_PER_SLOT`, and the preset's `SLOTS_PER_EPOCH`; getForkSchedule phase0 and altair at epoch 0 with the config's versions; getDepositContract the config's `DEPOSIT_CHAIN_ID` and `DEPOSIT_CONTRACT_ADDRESS`; getNodeVersionV2 the code `LN`, the name `lantern`, the version `v0.1.0` and as commit the first 4 bytes of the checkout's HEAD (`0x00000000` with no git checkout); getStateValidators of `head`, chunked, the 4096 validators of genesis.ssz in order, each `active_ongoing` with its `pubkey` and `balance`; postStateValidators of a public key and an index, the two validators in index order; getStateValidator of an index, that validator; getEpochCommittees of `head`, 4 committees for each slot of epoch 0 in order, which hold each of the 4096 validators once; getProposerDuties of epoch 0, the slots 1 to 7 in order, each with the index of a validator and its `pubkey` in genesis.ssz, and as `dependent_root` the root of getBlockRoot of `genesis`; an event stream of `head`, `block` and `finalized_checkpoint` must give its head, and stay open with no bytes while a connection with no bytes must close within 31 s. tests/app/metrics.py, with `--metrics-port 18008`: GET of `/metrics`, twice, must give 200 with `Content-Type: text/plain; version=0.0.4; charset=utf-8`, a `Content-Length` of its body and whole families of Prometheus text with `libp2p_peers` and `beacon_head_slot`, then the close; GET of another path 404; POST 405 with `Allow: GET`.
- tests/app/burst.py, run by tests/app/start.sh and start.ps1 after api.py: 256 datagrams of 200 bytes that decode to no packet, sent at once to the binary's UDP `--port`; then its log must hold no line `discv5: status`.
- tests/app/network.py: a network directory (config.yaml, genesis.ssz) to run the binary with, alone or beside other clients.
- tests/app/trusted_setup.py: writes include/trusted_setup_4096.bin from the pinned spec, or with `--check` exits 1 when the file differs; CI's trusted-setup job runs the check.
- tests/app/devnet.sh: a devnet of ethpandaops/ethereum-package (tests/kurtosis/, at a pinned commit) of geth and one consensus client with all the validators, and the binary's image (platform/docker/Dockerfile) beside it with every consensus client's record as a boot node; lantern's head must reach slot 8, be a block of the client's chain and be within 2 slots of the client's head, at two checks a slot apart.
  - RESTART=1, beside lighthouse, CI's restart job: lantern with `--data-dir` and `--archive`; once its log shows finalized epoch 2 or later, it stops and starts again, must log `restart at slot` of the first slot of an epoch, and must follow again; from fulu, getNetworkIdentity's `custody_group_count` must be the one before the stop (custody.bin).
  - FORK=1, beside lighthouse, CI's fork job: electra at genesis and fulu at epoch 1 (no BPO fork), with 6-second slots; lantern's head must reach slot 40, past the fork.
  - ASSERTOOR=1, beside lighthouse, CI's assertoor job: 6-second slots, and Assertoor v0.1.2 (pinned by digest in tests/kurtosis/main.star) with lantern as its one consensus endpoint and the first geth as its execution endpoint. After lantern follows, Assertoor's test `lantern` must end in success within the wait: lantern ready and synced, its identity, then together the chain at epoch 3, two blocks from its event stream, a proposer duty, finality (2 finalized epochs, at most 3 unfinalized), attestation stats from its committees (95% target, 80% head, over 2 epochs), at most 2 reorgs an epoch, and no fork; then together, through lantern's pool POSTs (SHARD_COMMITTEE_PERIOD 1 in this devnet), two voluntary exits, two BLS to execution changes, a proposer slashing and an attester slashing of validators of ethereum-package's default mnemonic, each awaited until a block of the client includes it, and two epochs of attestations of its validators 128 and 129, which the devnet has (preregistered_validator_count 130) and no validator client runs, from their duties and lantern's produceAttestationData through submitPoolAttestationsV2. Those two vote only so, which is why the target floor is 95%.
  - CHECKPOINT=1, beside lighthouse, CI's checkpoint job: lantern, with `--data-dir` and `--archive` (the backfill's blocks go to its `Db`), starts from lighthouse's finalized block and its post-state, as SSZ from its Beacon API once its finalized epoch is 1 or more, must log `checkpoint at slot`, must follow, and its `earliest slot` must fall below the checkpoint's slot: the backfill takes lighthouse's blocks.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_app_options`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_app_main`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_actions`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_alloc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_action`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_flush`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_note`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_poll`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_api_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_arg_path`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_base58`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_base64url`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_boot_nodes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_buf_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_buf_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_buf_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_buf_grow`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_answer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_conf`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_due`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_fail`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_builder_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_bytes_join`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_categories`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_checkpoint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_append`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_archive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_custody`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_exists`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_file`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_fit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_history`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_path`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_record`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_scan_all`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_state`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_db_write`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_decimal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_digits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_discv5`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_dotted`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_dup`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_dv_datagram`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_dv_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_dv_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_conf`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_perform`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_request`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_engine_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_event_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_fail_status`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_file_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_fork`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_grow`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_hex_digit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_identity_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_ipv4`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_key_job`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_lc_grow`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_no_memory`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_lc_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_base64url`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_clear`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_end`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_hex`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_ip4`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_path`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_text`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_to`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_line_u64`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_log_work`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_loop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_map`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_answer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_delay`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_flush`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_obs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_poll`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_send`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_sources`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_us`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_met_work`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_multiaddr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_name_is`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_net`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_number`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_p2p_events`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_path`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_pool`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_regrow`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_sig_job`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_sigs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_space`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_state_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_state_cache`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_store_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_time_text`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_unmap`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_work`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_work_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_app_work_entry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
