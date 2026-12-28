// Canonical supports in the paper. Each vector lists POSITIONS on B in A order.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <stdexcept>
#include <vector>

using Word = std::vector<int>;
inline const Word five{0, 2, 1, 4, 3};
inline const Word H9a{0, 2, 4, 6, 1, 8, 5, 3, 7};
inline const Word H9b{0, 2, 7, 4, 8, 6, 1, 5, 3};
inline const Word H13{0, 2, 11, 4, 9, 6, 10, 8, 12, 7, 1, 5, 3};
inline void insist(bool ok, const char *message) {
  if (!ok)
    throw std::runtime_error(message);
}

// For each choice of starting label, direction and first row, the first
// order becomes 0,1,...,n-1. Compare the corresponding positions in the other.
inline std::vector<Word> images(const Word &a) {
  const int n = int(a.size());
  std::vector<Word> out;
  for (int first = 0; first < n; first++)
    for (int step : {1, -1}) {
      Word b(n), inv(n);
      for (int i = 0; i < n; i++) {
        b[i] = (step * (a[(first + n + step * i) % n] - a[first]) + n) % n;
        inv[b[i]] = i;
      }
      out.push_back(b);
      out.push_back(inv);
    }
  return out;
}

using Monitor = int (*)();
inline void pulse(Monitor monitor) {
  if (!monitor())
    throw std::runtime_error("monitor interrupted");
}
