import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice2198.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2198 : Screened 2198 2199 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2199 : Screened 2199 2203 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2203 : Screened 2203 2204 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2204 : Screened 2204 2207 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2207 : Screened 2207 2210 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2210 : Screened 2210 2211 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2211 : Screened 2211 2215 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2215 : Screened 2215 2217 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2217 : Screened 2217 2218 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2218 : Screened 2218 2219 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2219 : Screened 2219 2222 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2222 : Screened 2222 2223 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2223 : Screened 2223 2230 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2230 : Screened 2230 2231 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2231 : Screened 2231 2233 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2233 : Screened 2233 2234 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2234 : Screened 2234 2237 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2237 : Screened 2237 2238 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2238 : Screened 2238 2242 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2242 : Screened 2242 2243 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2243 : Screened 2243 2245 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2245 : Screened 2245 2247 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2247 : Screened 2247 2251 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2251 : Screened 2251 2255 :=
  screenPass (by decide +kernel)

theorem slice2198 : Screened 2198 2255 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2198 (Screened.join segment2199 segment2203)) (Screened.join segment2204 (Screened.join segment2207 segment2210))) (Screened.join (Screened.join segment2211 (Screened.join segment2215 segment2217)) (Screened.join segment2218 (Screened.join segment2219 segment2222)))) (Screened.join (Screened.join (Screened.join segment2223 (Screened.join segment2230 segment2231)) (Screened.join segment2233 (Screened.join segment2234 segment2237))) (Screened.join (Screened.join segment2238 (Screened.join segment2242 segment2243)) (Screened.join segment2245 (Screened.join segment2247 segment2251)))))

end BealWork.Sieve
end

/- Slice2255.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2255 : Screened 2255 2256 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2256 : Screened 2256 2258 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2258 : Screened 2258 2259 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2259 : Screened 2259 2263 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2263 : Screened 2263 2266 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2266 : Screened 2266 2267 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2267 : Screened 2267 2269 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2269 : Screened 2269 2270 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2270 : Screened 2270 2271 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2271 : Screened 2271 2274 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2274 : Screened 2274 2278 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2278 : Screened 2278 2279 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2279 : Screened 2279 2282 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2282 : Screened 2282 2283 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2283 : Screened 2283 2287 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2287 : Screened 2287 2290 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2290 : Screened 2290 2291 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2291 : Screened 2291 2294 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2294 : Screened 2294 2297 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2297 : Screened 2297 2302 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2302 : Screened 2302 2303 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2303 : Screened 2303 2306 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2306 : Screened 2306 2307 :=
  screenPass (by decide +kernel)

theorem slice2255 : Screened 2255 2307 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2255 segment2256) (Screened.join segment2258 (Screened.join segment2259 segment2263))) (Screened.join (Screened.join segment2266 (Screened.join segment2267 segment2269)) (Screened.join segment2270 (Screened.join segment2271 segment2274)))) (Screened.join (Screened.join (Screened.join segment2278 (Screened.join segment2279 segment2282)) (Screened.join segment2283 (Screened.join segment2287 segment2290))) (Screened.join (Screened.join segment2291 (Screened.join segment2294 segment2297)) (Screened.join segment2302 (Screened.join segment2303 segment2306)))))

end BealWork.Sieve
end

/- Slice2307.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2307 : Screened 2307 2310 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2310 : Screened 2310 2314 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2314 : Screened 2314 2315 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2315 : Screened 2315 2317 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2317 : Screened 2317 2318 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2318 : Screened 2318 2319 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2319 : Screened 2319 2323 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2323 : Screened 2323 2326 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2326 : Screened 2326 2327 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2327 : Screened 2327 2330 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2330 : Screened 2330 2331 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2331 : Screened 2331 2335 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2335 : Screened 2335 2337 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2337 : Screened 2337 2338 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2338 : Screened 2338 2339 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2339 : Screened 2339 2342 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2342 : Screened 2342 2343 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2343 : Screened 2343 2346 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2346 : Screened 2346 2351 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2351 : Screened 2351 2353 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2353 : Screened 2353 2354 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2354 : Screened 2354 2357 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2357 : Screened 2357 2362 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2362 : Screened 2362 2363 :=
  screenPass (by decide +kernel)

theorem slice2307 : Screened 2307 2363 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2307 (Screened.join segment2310 segment2314)) (Screened.join segment2315 (Screened.join segment2317 segment2318))) (Screened.join (Screened.join segment2319 (Screened.join segment2323 segment2326)) (Screened.join segment2327 (Screened.join segment2330 segment2331)))) (Screened.join (Screened.join (Screened.join segment2335 (Screened.join segment2337 segment2338)) (Screened.join segment2339 (Screened.join segment2342 segment2343))) (Screened.join (Screened.join segment2346 (Screened.join segment2351 segment2353)) (Screened.join segment2354 (Screened.join segment2357 segment2362)))))

end BealWork.Sieve
end
