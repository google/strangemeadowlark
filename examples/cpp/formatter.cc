#include "formatter.hpp"

namespace example {
std::string format_sum(int a, int b) {
    return "Hello from C++! " + std::to_string(a) + " + " + std::to_string(b) +
           " = " + std::to_string(a + b);
}
}  // namespace example
