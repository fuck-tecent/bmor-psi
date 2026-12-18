import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice3072.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3072 : Screened 3072 3077 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3077 : Screened 3077 3082 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3082 : Screened 3082 3083 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3083 : Screened 3083 3086 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3086 : Screened 3086 3094 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3094 : Screened 3094 3097 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3097 : Screened 3097 3101 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3101 : Screened 3101 3106 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3106 : Screened 3106 3110 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3110 : Screened 3110 3113 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3113 : Screened 3113 3115 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3115 : Screened 3115 3118 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3118 : Screened 3118 3119 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3119 : Screened 3119 3122 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3122 : Screened 3122 3123 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3123 : Screened 3123 3130 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3130 : Screened 3130 3133 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3133 : Screened 3133 3137 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3137 : Screened 3137 3142 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3142 : Screened 3142 3143 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3143 : Screened 3143 3151 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3151 : Screened 3151 3155 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3155 : Screened 3155 3157 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3157 : Screened 3157 3158 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3158 : Screened 3158 3163 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3163 : Screened 3163 3167 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3167 : Screened 3167 3170 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3170 : Screened 3170 3173 :=
  screenPass (by decide +kernel)

theorem slice3072 : Screened 3072 3173 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3072 (Screened.join segment3077 segment3082)) (Screened.join (Screened.join segment3083 segment3086) (Screened.join segment3094 segment3097))) (Screened.join (Screened.join segment3101 (Screened.join segment3106 segment3110)) (Screened.join (Screened.join segment3113 segment3115) (Screened.join segment3118 segment3119)))) (Screened.join (Screened.join (Screened.join segment3122 (Screened.join segment3123 segment3130)) (Screened.join (Screened.join segment3133 segment3137) (Screened.join segment3142 segment3143))) (Screened.join (Screened.join segment3151 (Screened.join segment3155 segment3157)) (Screened.join (Screened.join segment3158 segment3163) (Screened.join segment3167 segment3170)))))

end BealWork.Sieve
end

/- Slice3173.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3173 : Screened 3173 3178 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3178 : Screened 3178 3179 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3179 : Screened 3179 3183 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3183 : Screened 3183 3190 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3190 : Screened 3190 3191 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3191 : Screened 3191 3197 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3197 : Screened 3197 3202 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3202 : Screened 3202 3203 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3203 : Screened 3203 3206 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3206 : Screened 3206 3214 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3214 : Screened 3214 3218 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3218 : Screened 3218 3223 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3223 : Screened 3223 3227 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3227 : Screened 3227 3230 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3230 : Screened 3230 3233 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3233 : Screened 3233 3238 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3238 : Screened 3238 3242 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3242 : Screened 3242 3243 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3243 : Screened 3243 3251 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3251 : Screened 3251 3257 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3257 : Screened 3257 3262 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3262 : Screened 3262 3263 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3263 : Screened 3263 3266 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3266 : Screened 3266 3274 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3274 : Screened 3274 3278 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3278 : Screened 3278 3279 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3279 : Screened 3279 3287 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3287 : Screened 3287 3290 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3290 : Screened 3290 3295 :=
  screenPass (by decide +kernel)

theorem slice3173 : Screened 3173 3295 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3173 (Screened.join segment3178 segment3179)) (Screened.join (Screened.join segment3183 segment3190) (Screened.join segment3191 segment3197))) (Screened.join (Screened.join segment3202 (Screened.join segment3203 segment3206)) (Screened.join (Screened.join segment3214 segment3218) (Screened.join segment3223 segment3227)))) (Screened.join (Screened.join (Screened.join segment3230 (Screened.join segment3233 segment3238)) (Screened.join (Screened.join segment3242 segment3243) (Screened.join segment3251 segment3257))) (Screened.join (Screened.join (Screened.join segment3262 segment3263) (Screened.join segment3266 segment3274)) (Screened.join (Screened.join segment3278 segment3279) (Screened.join segment3287 segment3290)))))

end BealWork.Sieve
end

/- Slice3295.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3295 : Screened 3295 3298 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3298 : Screened 3298 3302 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3302 : Screened 3302 3307 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3307 : Screened 3307 3310 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3310 : Screened 3310 3313 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3313 : Screened 3313 3317 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3317 : Screened 3317 3322 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3322 : Screened 3322 3323 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3323 : Screened 3323 3333 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3333 : Screened 3333 3337 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3337 : Screened 3337 3338 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3338 : Screened 3338 3343 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3343 : Screened 3343 3347 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3347 : Screened 3347 3354 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3354 : Screened 3354 3359 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3359 : Screened 3359 3367 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3367 : Screened 3367 3373 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3373 : Screened 3373 3377 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3377 : Screened 3377 3382 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3382 : Screened 3382 3385 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3385 : Screened 3385 3390 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3390 : Screened 3390 3395 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3395 : Screened 3395 3398 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3398 : Screened 3398 3403 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3403 : Screened 3403 3409 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3409 : Screened 3409 3410 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3410 : Screened 3410 3413 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3413 : Screened 3413 3418 :=
  screenPass (by decide +kernel)

theorem slice3295 : Screened 3295 3418 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3295 (Screened.join segment3298 segment3302)) (Screened.join (Screened.join segment3307 segment3310) (Screened.join segment3313 segment3317))) (Screened.join (Screened.join segment3322 (Screened.join segment3323 segment3333)) (Screened.join (Screened.join segment3337 segment3338) (Screened.join segment3343 segment3347)))) (Screened.join (Screened.join (Screened.join segment3354 (Screened.join segment3359 segment3367)) (Screened.join (Screened.join segment3373 segment3377) (Screened.join segment3382 segment3385))) (Screened.join (Screened.join segment3390 (Screened.join segment3395 segment3398)) (Screened.join (Screened.join segment3403 segment3409) (Screened.join segment3410 segment3413)))))

end BealWork.Sieve
end
