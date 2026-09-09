Parsing and name resolution for the strangemeadowlark language.

strangemeadowlark is derived from Starlark, which is descendant of
Python used mainly in the [Bazel](https://bazel.build/) and [Buck2](https://buck2.build/)
build systems.

The implementation started as a port of [starlark-go](https://github.com/google/starlark-go) to Rust.

The language changed however.  If you want Starlark, you may want to reach for
[starlark-go](https://github.com/google/starlark-go) or
try [starlark-rust](https://github.com/facebook/starlark-rust) instead.

## Development

### Testing

To run the standard test suite:

```bash
cargo test
```

### Test with Leak Sanitizer

This library uses `bumpalo` and an AST that is using references. This has the
advantage of enabling pattern matching on ASTs. However as the [docs](https://docs.rs/bumpalo/latest/bumpalo/struct.Bump.html) say,
bumpalo will not call `Drop`, and this makes it very easy to leak memory.

When making changes, run the following to detect leaks:

```
RUSTFLAGS="-Z sanitizer=leak -Zexport-executable-symbols" cargo test --target x86_64-unknown-linux-gnu
```

The `-Zexport-executable-symbols` is a [workaround](
https://github.com/rust-lang/rust/issues/111073#issuecomment-2104652448).

The stacktraces will not be useful, unless they are symbolized. For that, you
want `llvm-symbolizer` in your path.
