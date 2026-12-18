# Node callable requirements

The [node reference](../docs/reference/node.md) defines the callable requirements for the node functions, including local helpers. Each name in its [function index](../docs/reference/node.md#functions) links to the authoritative contract for that symbol. The argument roles, extents, ownership, status, effects and resource bounds in those entries apply to all supported core targets.

The [step function](../docs/reference/node.md#function-lantern_node_step) coordinates list traversal, state changes and action delivery. Its [custody search](../docs/reference/node.md#function-lantern_node_custody_due) takes a borrowed expiry table and a query. Its [notice fold](../docs/reference/node.md#function-lantern_node_p2p_notices) processes one action at a time. Both return status and write their results into separate output buffers.

The [subscription driver](../docs/reference/node.md#function-lantern_node_subscribe) emits events for the [subnet topic masks](../docs/reference/node.md#function-lantern_node_subnet_topics) in each direction.

The [event handler](../docs/reference/node.md#function-lantern_node_event) applies [vote work limits](../docs/reference/node.md#function-lantern_node_votes) to the [block import counts](../docs/reference/node.md#function-lantern_node_vote_counts).

The [message handler](../docs/reference/node.md#function-lantern_node_message_run) applies [proposer cache selection](../docs/reference/node.md#function-lantern_node_gossip_state) before queuing gossip work.

The [producer check](../docs/reference/node.md#function-lantern_node_produce_check) builds the [builder health view](../docs/reference/node.md#function-lantern_produce_health) from one state.

[JSON descriptor selection](../docs/reference/node.md#function-lantern_node_type_of_kind) uses an immutable per-fork [kind directory](node_kind.inc).

[Body item](../docs/reference/node.md#function-lantern_node_body_item) takes a ByteList, a 16-byte query and a separate 24-byte output. Check status before loading any result word.

The [block producer](../docs/reference/node.md#function-lantern_node_produce_block) passes aligned bid, engine value and boost words to [builder choice](../docs/reference/node.md#function-lantern_produce_choice) and consumes the flag on success.
