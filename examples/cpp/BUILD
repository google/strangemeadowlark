cc_library(
    name = "formatter",
    srcs = ["formatter.cc"],
    hdrs = ["include/formatter.hpp"],
    includes = ["include"],
    copts = ["-std=c++17"],
)

cc_binary(
    name = "hello_cpp",
    srcs = ["main.cc"],
    deps = [":formatter"],
    copts = ["-std=c++17"],
)
