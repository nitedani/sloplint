# Cache

The cache keeps sessions in memory — one map per process.
<!-- ^ ai-markdown-slop -->

A write lands in the map first — then on disk.

Reads never touch the disk — the map answers them.

A restart rebuilds the map from the disk — in a second.
