cc_library(
    name = "mathlib",
    srcs = ["mathlib.c"],
    hdrs = ["include/mathlib.h"],
    includes = ["include"],
)

cc_binary(
    name = "hello_c",
    srcs = ["main.c"],
    deps = [":mathlib"],
)
