# State callable requirements

The [state reference](../docs/reference/state.md) defines the callable requirements for the state functions and their local helpers. Its contracts specify argument roles, byte extents, ownership, status, effects and stack bounds on every core target.

[Cache sizing](../docs/reference/state.md#function-lantern_state_cache_size) and [cache initialization](../docs/reference/state.md#function-lantern_state_cache_init) both call the local [tree layout helper](../docs/reference/state.md#function-lantern_sr_layout) with the linked descriptor table for the selected fork and preset. Sizing passes a null tree pointer. Initialization first checks capacity using the sizing path and only then supplies the writable tree region after the 24-byte prefix.
