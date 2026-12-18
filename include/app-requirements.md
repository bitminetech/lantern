# App requirements

[Startup](../docs/reference/app.md#function-lantern_app_start) supplies the [database capacity view](../docs/reference/app.md#function-lantern_app_db_fit) and services its growth requests.

[Startup](../docs/reference/app.md#function-lantern_app_start) bounds the discovered segment range for [history sizing](../docs/reference/app.md#function-lantern_app_db_history).

[Buffer insertion](../docs/reference/app.md#function-lantern_app_buf_add) checks the input limits for [table growth](../docs/reference/app.md#function-lantern_app_buf_grow) and owns the allocation, copy and release.

[Action handling](../docs/reference/app.md#function-lantern_app_actions) owns the lookup and mapping release around [BufferId table removal](../docs/reference/app.md#function-lantern_app_buf_drop).

[Discovery](../docs/reference/app.md#function-lantern_app_discv5) groups the record bytes for [base64url encoding](../docs/reference/app.md#function-lantern_app_line_base64url).

[Boot nodes](../docs/reference/app.md#function-lantern_app_boot_nodes) provide the grouping and byte limits for [base64url decoding](../docs/reference/app.md#function-lantern_app_base64url).

[Option parsing](../docs/reference/app.md#function-lantern_app_options) supplies fixed-width keys for [category matching](../docs/reference/app.md#function-lantern_app_categories).
