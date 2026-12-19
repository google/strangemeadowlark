rust_library(
    name = "mathlib",
    srcs = ["mathlib.rs"],
    edition = "2021",
)

rust_library(
    name = "greeter",
    srcs = ["greeter.rs"],
    deps = [":mathlib"],
    edition = "2021",
)

rust_binary(
    name = "hello_rust",
    srcs = ["main.rs"],
    deps = [":greeter"],
    edition = "2021",
)
