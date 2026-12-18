import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice2048.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2048 : Screened 2048 2053 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2053 : Screened 2053 2054 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2054 : Screened 2054 2055 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2055 : Screened 2055 2062 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2062 : Screened 2062 2063 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2063 : Screened 2063 2065 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2065 : Screened 2065 2066 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2066 : Screened 2066 2069 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2069 : Screened 2069 2073 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2073 : Screened 2073 2074 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2074 : Screened 2074 2075 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2075 : Screened 2075 2078 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2078 : Screened 2078 2079 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2079 : Screened 2079 2083 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2083 : Screened 2083 2086 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2086 : Screened 2086 2087 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2087 : Screened 2087 2089 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2089 : Screened 2089 2090 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2090 : Screened 2090 2091 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2091 : Screened 2091 2093 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2093 : Screened 2093 2094 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2094 : Screened 2094 2095 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2095 : Screened 2095 2098 :=
  screenPass (by decide +kernel)

theorem slice2048 : Screened 2048 2098 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2048 segment2053) (Screened.join segment2054 (Screened.join segment2055 segment2062))) (Screened.join (Screened.join segment2063 (Screened.join segment2065 segment2066)) (Screened.join segment2069 (Screened.join segment2073 segment2074)))) (Screened.join (Screened.join (Screened.join segment2075 (Screened.join segment2078 segment2079)) (Screened.join segment2083 (Screened.join segment2086 segment2087))) (Screened.join (Screened.join segment2089 (Screened.join segment2090 segment2091)) (Screened.join segment2093 (Screened.join segment2094 segment2095)))))

end BealWork.Sieve
end

/- Slice2098.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2098 : Screened 2098 2099 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2099 : Screened 2099 2102 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2102 : Screened 2102 2103 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2103 : Screened 2103 2105 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2105 : Screened 2105 2110 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2110 : Screened 2110 2111 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2111 : Screened 2111 2113 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2113 : Screened 2113 2114 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2114 : Screened 2114 2115 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2115 : Screened 2115 2118 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2118 : Screened 2118 2122 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2122 : Screened 2122 2123 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2123 : Screened 2123 2126 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2126 : Screened 2126 2129 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2129 : Screened 2129 2131 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2131 : Screened 2131 2134 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2134 : Screened 2134 2135 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2135 : Screened 2135 2136 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2136 : Screened 2136 2138 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2138 : Screened 2138 2139 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2139 : Screened 2139 2143 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2143 : Screened 2143 2145 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2145 : Screened 2145 2147 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2147 : Screened 2147 2148 :=
  screenPass (by decide +kernel)

theorem slice2098 : Screened 2098 2148 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2098 (Screened.join segment2099 segment2102)) (Screened.join segment2103 (Screened.join segment2105 segment2110))) (Screened.join (Screened.join segment2111 (Screened.join segment2113 segment2114)) (Screened.join segment2115 (Screened.join segment2118 segment2122)))) (Screened.join (Screened.join (Screened.join segment2123 (Screened.join segment2126 segment2129)) (Screened.join segment2131 (Screened.join segment2134 segment2135))) (Screened.join (Screened.join segment2136 (Screened.join segment2138 segment2139)) (Screened.join segment2143 (Screened.join segment2145 segment2147)))))

end BealWork.Sieve
end

/- Slice2148.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2148 : Screened 2148 2153 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2153 : Screened 2153 2154 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2154 : Screened 2154 2158 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2158 : Screened 2158 2159 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2159 : Screened 2159 2162 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2162 : Screened 2162 2163 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2163 : Screened 2163 2165 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2165 : Screened 2165 2166 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2166 : Screened 2166 2170 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2170 : Screened 2170 2171 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2171 : Screened 2171 2173 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2173 : Screened 2173 2174 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2174 : Screened 2174 2177 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2177 : Screened 2177 2178 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2178 : Screened 2178 2182 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2182 : Screened 2182 2183 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2183 : Screened 2183 2185 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2185 : Screened 2185 2186 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2186 : Screened 2186 2189 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2189 : Screened 2189 2190 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2190 : Screened 2190 2191 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2191 : Screened 2191 2194 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2194 : Screened 2194 2195 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2195 : Screened 2195 2198 :=
  screenPass (by decide +kernel)

theorem slice2148 : Screened 2148 2198 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2148 (Screened.join segment2153 segment2154)) (Screened.join segment2158 (Screened.join segment2159 segment2162))) (Screened.join (Screened.join segment2163 (Screened.join segment2165 segment2166)) (Screened.join segment2170 (Screened.join segment2171 segment2173)))) (Screened.join (Screened.join (Screened.join segment2174 (Screened.join segment2177 segment2178)) (Screened.join segment2182 (Screened.join segment2183 segment2185))) (Screened.join (Screened.join segment2186 (Screened.join segment2189 segment2190)) (Screened.join segment2191 (Screened.join segment2194 segment2195)))))

end BealWork.Sieve
end
