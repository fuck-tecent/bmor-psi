import Conjectures.Goldbach.BealFourBox.V001
import Mathlib
import Conjectures.Goldbach.BealFourBox.E000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
def er001t3162 : Expr 2 := .mul (.num 9) (.pow (.var 0) 3)
def er001t3165 : Expr 2 := .mul (.num 12) (.pow (.var 0) 3)
def er001t3170 : Expr 2 := .mul (.mul (.num 3) (.pow (.var 0) 2)) (.var 1)
def er001t3175 : Expr 2 := .mul (.mul (.num 54) (.pow (.var 0) 2)) (.var 1)
def er001t3178 : Expr 2 := .add (.add (.add (.mul (.mul er001t3162 (.pow er001t2790 8)) er001t2806) (.mul (.mul er001t3165 (.pow er001t2790 3)) (.pow er001t2806 6))) (.mul er001t3170 (.pow er001t2790 9))) (.mul (.mul er001t3175 (.pow er001t2790 4)) (.pow er001t2806 5))
def er001t3180 : Expr 2 := .mul (.mul (.num 54) (.var 0)) (.pow (.var 1) 2)
def er001t3185 : Expr 2 := .mul (.mul (.num 3) (.var 0)) (.pow (.var 1) 2)
def er001t3189 : Expr 2 := .mul (.num 12) (.pow (.var 1) 3)
def er001t3192 : Expr 2 := .add (.sub (.add er001t3178 (.mul (.mul er001t3180 (.pow er001t2790 5)) (.pow er001t2806 4))) (.mul er001t3185 (.pow er001t2806 9))) (.mul (.mul er001t3189 (.pow er001t2790 6)) (.pow er001t2806 3))
def er001t3193 : Expr 2 := .mul (.num 9) (.pow (.var 1) 3)
def er001t3197 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3192 (.mul (.mul er001t3193 er001t2790) (.pow er001t2806 8)))
def er001t3198 : Expr 2 := .mul er001t63 (.pow er001t39 3)
def er001t3205 : Expr 2 := .add (.neg (.mul (.num 8) (.mul er001t3198 er001t15))) (.mul (.num 640) (.mul er001t63 (.pow er001t15 6)))
def er001t3206 : Expr 2 := .mul (.num 10) (.pow (.var 0) 2)
def er001t3209 : Expr 2 := .mul (.num 30) (.pow (.var 0) 2)
def er001t3214 : Expr 2 := .mul (.mul (.num 2) (.var 0)) (.var 1)
def er001t3217 : Expr 2 := .add (.add (.mul (.mul er001t3206 (.pow er001t2790 9)) er001t2806) (.mul (.mul er001t3209 (.pow er001t2790 4)) (.pow er001t2806 6))) (.mul er001t3214 (.pow er001t2790 10))
def er001t3219 : Expr 2 := .mul (.mul (.num 72) (.var 0)) (.var 1)
def er001t3226 : Expr 2 := .mul (.num 30) (.pow (.var 1) 2)
def er001t3229 : Expr 2 := .add (.sub (.add er001t3217 (.mul (.mul er001t3219 (.pow er001t2790 5)) (.pow er001t2806 5))) (.mul er001t3214 (.pow er001t2806 10))) (.mul (.mul er001t3226 (.pow er001t2790 6)) (.pow er001t2806 4))
def er001t3230 : Expr 2 := .mul (.num 10) (.pow (.var 1) 2)
def er001t3234 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3229 (.mul (.mul er001t3230 er001t2790) (.pow er001t2806 9)))
def er001t3241 : Expr 2 := .sub (.mul (.num 9) (.mul (.pow er001t39 5) er001t15)) (.mul (.num 2016) (.mul (.pow er001t39 2) (.pow er001t15 6)))
def er001t3250 : Expr 2 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 0)) (.pow er001t2790 10)) er001t2806) (.mul (.mul (.mul (.num 66) (.var 0)) (.pow er001t2790 5)) (.pow er001t2806 6))) (.mul (.var 0) (.pow er001t2806 11))
def er001t3261 : Expr 2 := .sub (.add (.add er001t3250 (.mul (.var 1) (.pow er001t2790 11))) (.mul (.mul (.mul (.num 66) (.var 1)) (.pow er001t2790 6)) (.pow er001t2806 5))) (.mul (.mul (.mul (.num 11) (.var 1)) er001t2790) (.pow er001t2806 10))
def er001t3262 : Expr 2 := .mul (.neg (.num 144)) er001t3261
def er001t3269 : Expr 2 := .sub (.mul (.num 10) (.mul (.mul er001t63 (.pow er001t39 4)) er001t15)) (.mul (.num 5120) (.mul (.mul er001t63 er001t39) (.pow er001t15 6)))
def er001t3276 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow er001t2790 11) er001t2806) (.mul (.mul (.num 11) (.pow er001t2790 6)) (.pow er001t2806 6))) (.mul er001t2790 (.pow er001t2806 11)))
def er001t3288 : Expr 2 := .add (.add (.neg (.mul (.num 11) (.mul (.pow er001t39 6) er001t15))) (.mul (.num 11264) (.mul (.pow er001t39 3) (.pow er001t15 6)))) (.mul (.num 102400) (.pow er001t15 11))
def er001t3289 : Expr 2 := .mul (.num 20736) (.pow (.var 0) 4)
def er001t3300 : Expr 2 := .add (.add (.mul (.neg (.num 57)) (.pow (.var 1) 15)) (.mul (.mul (.num 247) (.pow (.var 1) 10)) (.pow (.var 0) 5))) (.mul (.mul (.num 171) (.pow (.var 1) 5)) (.pow (.var 0) 10))
def er001t3302 : Expr 2 := .mul er001t3289 (.add er001t3300 (.pow (.var 0) 15))
def er001t3311 : Expr 2 := .sub (.add (.mul (.mul (.mul (.num 11) er001t3302) (.pow (.var 1) 10)) (.var 0)) (.mul (.mul (.mul (.num 66) er001t3302) (.pow (.var 1) 5)) (.pow (.var 0) 6))) (.mul er001t3302 (.pow (.var 0) 11))
def er001t3312 : Expr 2 := .mul (.num 20736) (.pow (.var 1) 4)
def er001t3321 : Expr 2 := .sub (.sub (.add (.neg (.pow (.var 1) 15)) (.mul (.mul (.num 171) (.pow (.var 1) 10)) (.pow (.var 0) 5))) (.mul (.mul (.num 247) (.pow (.var 1) 5)) (.pow (.var 0) 10))) (.mul (.num 57) (.pow (.var 0) 15))
def er001t3322 : Expr 2 := .mul er001t3312 er001t3321
def er001t3332 : Expr 2 := .sub (.add (.add er001t3311 (.mul er001t3322 (.pow (.var 1) 11))) (.mul (.mul (.mul (.num 66) er001t3322) (.pow (.var 1) 6)) (.pow (.var 0) 5))) (.mul (.mul (.mul (.num 11) er001t3322) (.var 1)) (.pow (.var 0) 10))
def er001t3333 : Expr 2 := .mul (.neg (.num 144)) er001t3332
def er001t3343 : Expr 2 := .add (.add (.sub (.neg (.pow (.var 1) 30)) (.mul (.mul (.num 522) (.pow (.var 1) 25)) (.pow (.var 0) 5))) (.mul (.mul (.num 10005) (.pow (.var 1) 20)) (.pow (.var 0) 10))) (.mul (.mul (.num 10005) (.pow (.var 1) 10)) (.pow (.var 0) 20))
def er001t3348 : Expr 2 := .mul (.num 2985984) (.sub (.add er001t3343 (.mul (.mul (.num 522) (.pow (.var 1) 5)) (.pow (.var 0) 25))) (.pow (.var 0) 30))
def er001t3349 : Expr 2 := .neg er001t3348
def er001t3359 : Expr 2 := .mul (.mul (.num 2) er001t3302) er001t3322
def er001t3361 : Expr 2 := .add (.add (.mul (.mul (.mul (.num 10) (.pow er001t3302 2)) (.pow (.var 1) 9)) (.var 0)) (.mul (.mul (.mul (.num 30) (.pow er001t3302 2)) (.pow (.var 1) 4)) (.pow (.var 0) 6))) (.mul er001t3359 (.pow (.var 1) 10))
def er001t3373 : Expr 2 := .add (.sub (.add er001t3361 (.mul (.mul (.mul (.mul (.num 72) er001t3302) er001t3322) (.pow (.var 1) 5)) (.pow (.var 0) 5))) (.mul er001t3359 (.pow (.var 0) 10))) (.mul (.mul (.mul (.num 30) (.pow er001t3322 2)) (.pow (.var 1) 6)) (.pow (.var 0) 4))
def er001t3378 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3373 (.mul (.mul (.mul (.num 10) (.pow er001t3322 2)) (.var 1)) (.pow (.var 0) 9)))
def er001t3385 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 1) 11) (.var 0)) (.mul (.mul (.num 11) (.pow (.var 1) 6)) (.pow (.var 0) 6))) (.mul (.var 1) (.pow (.var 0) 11)))
def er001t3387 : Expr 2 := .neg (.pow er001t3385 4)
def er001t3399 : Expr 2 := .add (.add (.mul (.mul (.mul (.num 9) (.pow er001t3302 3)) (.pow (.var 1) 8)) (.var 0)) (.mul (.mul (.mul (.num 12) (.pow er001t3302 3)) (.pow (.var 1) 3)) (.pow (.var 0) 6))) (.mul (.mul (.mul (.num 3) (.pow er001t3302 2)) er001t3322) (.pow (.var 1) 9))
def er001t3409 : Expr 2 := .add (.add er001t3399 (.mul (.mul (.mul (.mul (.num 54) (.pow er001t3302 2)) er001t3322) (.pow (.var 1) 4)) (.pow (.var 0) 5))) (.mul (.mul (.mul (.mul (.num 54) er001t3302) (.pow er001t3322 2)) (.pow (.var 1) 5)) (.pow (.var 0) 4))
def er001t3418 : Expr 2 := .add (.sub er001t3409 (.mul (.mul (.mul (.num 3) er001t3302) (.pow er001t3322 2)) (.pow (.var 0) 9))) (.mul (.mul (.mul (.num 12) (.pow er001t3322 3)) (.pow (.var 1) 6)) (.pow (.var 0) 3))
def er001t3423 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3418 (.mul (.mul (.mul (.num 9) (.pow er001t3322 3)) (.var 1)) (.pow (.var 0) 8)))
def er001t3425 : Expr 2 := .mul er001t3348 (.pow er001t3385 3)
def er001t3437 : Expr 2 := .add (.add (.mul (.mul (.mul (.num 8) (.pow er001t3302 4)) (.pow (.var 1) 7)) (.var 0)) (.mul (.mul (.mul (.num 4) (.pow er001t3302 4)) (.pow (.var 1) 2)) (.pow (.var 0) 6))) (.mul (.mul (.mul (.num 4) (.pow er001t3302 3)) er001t3322) (.pow (.var 1) 8))
def er001t3447 : Expr 2 := .add (.add er001t3437 (.mul (.mul (.mul (.mul (.num 32) (.pow er001t3302 3)) er001t3322) (.pow (.var 1) 3)) (.pow (.var 0) 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow er001t3302 2)) (.pow er001t3322 2)) (.pow (.var 1) 4)) (.pow (.var 0) 4))
def er001t3456 : Expr 2 := .sub (.add er001t3447 (.mul (.mul (.mul (.mul (.num 32) er001t3302) (.pow er001t3322 3)) (.pow (.var 1) 5)) (.pow (.var 0) 3))) (.mul (.mul (.mul (.num 4) er001t3302) (.pow er001t3322 3)) (.pow (.var 0) 8))
def er001t3465 : Expr 2 := .sub (.add er001t3456 (.mul (.mul (.mul (.num 4) (.pow er001t3322 4)) (.pow (.var 1) 6)) (.pow (.var 0) 2))) (.mul (.mul (.mul (.num 8) (.pow er001t3322 4)) (.var 1)) (.pow (.var 0) 7))
def er001t3466 : Expr 2 := .mul (.neg (.num 144)) er001t3465
def er001t3475 : Expr 2 := .add (.add (.sub (.pow (.var 1) 20) (.mul (.mul (.num 228) (.pow (.var 1) 15)) (.pow (.var 0) 5))) (.mul (.mul (.num 494) (.pow (.var 1) 10)) (.pow (.var 0) 10))) (.mul (.mul (.num 228) (.pow (.var 1) 5)) (.pow (.var 0) 15))
def er001t3477 : Expr 2 := .mul (.neg (.num 20736)) (.add er001t3475 (.pow (.var 0) 20))
def er001t3483 : Expr 2 := .add (.mul (.num 4) (.mul (.pow er001t3477 3) (.pow er001t3385 2))) (.pow er001t3385 7)
def er001t3494 : Expr 2 := .add (.add (.mul (.mul (.mul (.num 7) (.pow er001t3302 5)) (.pow (.var 1) 6)) (.var 0)) (.mul (.mul (.pow er001t3302 5) (.var 1)) (.pow (.var 0) 6))) (.mul (.mul (.mul (.num 5) (.pow er001t3302 4)) er001t3322) (.pow (.var 1) 7))
def er001t3504 : Expr 2 := .add (.add er001t3494 (.mul (.mul (.mul (.mul (.num 15) (.pow er001t3302 4)) er001t3322) (.pow (.var 1) 2)) (.pow (.var 0) 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow er001t3302 3)) (.pow er001t3322 2)) (.pow (.var 1) 3)) (.pow (.var 0) 4))
def er001t3514 : Expr 2 := .add (.add er001t3504 (.mul (.mul (.mul (.mul (.num 50) (.pow er001t3302 2)) (.pow er001t3322 3)) (.pow (.var 1) 4)) (.pow (.var 0) 3))) (.mul (.mul (.mul (.mul (.num 15) er001t3302) (.pow er001t3322 4)) (.pow (.var 1) 5)) (.pow (.var 0) 2))
def er001t3526 : Expr 2 := .sub (.add (.sub er001t3514 (.mul (.mul (.mul (.num 5) er001t3302) (.pow er001t3322 4)) (.pow (.var 0) 7))) (.mul (.mul (.pow er001t3322 5) (.pow (.var 1) 6)) (.var 0))) (.mul (.mul (.mul (.num 7) (.pow er001t3322 5)) (.var 1)) (.pow (.var 0) 6))
def er001t3527 : Expr 2 := .mul (.neg (.num 144)) er001t3526
def er001t3534 : Expr 2 := .sub (.neg (.mul (.num 12) (.mul (.mul er001t3348 (.pow er001t3477 3)) er001t3385))) (.mul er001t3348 (.pow er001t3385 6))
def er001t3544 : Expr 2 := .add (.add (.mul (.mul (.mul (.num 42) (.pow er001t3302 6)) (.pow (.var 1) 5)) (.var 0)) (.mul (.pow er001t3302 6) (.pow (.var 0) 6))) (.mul (.mul (.mul (.num 42) (.pow er001t3302 5)) er001t3322) (.pow (.var 1) 6))
def er001t3554 : Expr 2 := .add (.add er001t3544 (.mul (.mul (.mul (.mul (.num 36) (.pow er001t3302 5)) er001t3322) (.var 1)) (.pow (.var 0) 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow er001t3302 4)) (.pow er001t3322 2)) (.pow (.var 1) 2)) (.pow (.var 0) 4))
def er001t3564 : Expr 2 := .add (.add er001t3554 (.mul (.mul (.mul (.mul (.num 400) (.pow er001t3302 3)) (.pow er001t3322 3)) (.pow (.var 1) 3)) (.pow (.var 0) 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow er001t3302 2)) (.pow er001t3322 4)) (.pow (.var 1) 4)) (.pow (.var 0) 2))
def er001t3573 : Expr 2 := .sub (.add er001t3564 (.mul (.mul (.mul (.mul (.num 36) er001t3302) (.pow er001t3322 5)) (.pow (.var 1) 5)) (.var 0))) (.mul (.mul (.mul (.num 42) er001t3302) (.pow er001t3322 5)) (.pow (.var 0) 6))
def er001t3581 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add er001t3573 (.mul (.pow er001t3322 6) (.pow (.var 1) 6))) (.mul (.mul (.mul (.num 42) (.pow er001t3322 6)) (.var 1)) (.pow (.var 0) 5)))
def er001t3592 : Expr 2 := .sub (.sub (.neg (.mul (.num 144) (.pow er001t3477 6))) (.mul (.num 196) (.mul (.pow er001t3477 3) (.pow er001t3385 5)))) (.mul (.num 7) (.pow er001t3385 10))
def er001t3599 : Expr 2 := .add (.add (.mul (.neg (.num 57)) (.pow (.var 0) 15)) (.mul (.mul (.num 247) (.pow (.var 0) 10)) (.pow (.var 1) 5))) (.mul (.mul (.num 171) (.pow (.var 0) 5)) (.pow (.var 1) 10))
def er001t3601 : Expr 2 := .mul er001t3312 (.add er001t3599 (.pow (.var 1) 15))
def er001t3612 : Expr 2 := .sub (.sub (.add (.neg (.pow (.var 0) 15)) (.mul (.mul (.num 171) (.pow (.var 0) 10)) (.pow (.var 1) 5))) (.mul (.mul (.num 247) (.pow (.var 0) 5)) (.pow (.var 1) 10))) (.mul (.num 57) (.pow (.var 1) 15))
def er001t3613 : Expr 2 := .mul er001t3289 er001t3612
def er001t3626 : Expr 2 := .add (.add (.add (.mul (.mul er001t3065 (.pow er001t3601 6)) er001t3613) (.mul (.mul (.pow (.var 0) 5) er001t3601) (.pow er001t3613 6))) (.mul er001t3072 (.pow er001t3601 7))) (.mul (.mul er001t3077 (.pow er001t3601 2)) (.pow er001t3613 5))
def er001t3641 : Expr 2 := .add (.add (.add er001t3626 (.mul (.mul er001t3082 (.pow er001t3601 3)) (.pow er001t3613 4))) (.mul (.mul er001t3087 (.pow er001t3601 4)) (.pow er001t3613 3))) (.mul (.mul er001t3092 (.pow er001t3601 5)) (.pow er001t3613 2))
def er001t3650 : Expr 2 := .sub (.add (.sub er001t3641 (.mul er001t3097 (.pow er001t3613 7))) (.mul (.mul (.pow (.var 1) 5) (.pow er001t3601 6)) er001t3613)) (.mul (.mul er001t3104 er001t3601) (.pow er001t3613 6))
def er001t3651 : Expr 2 := .mul (.neg (.num 144)) er001t3650
def er001t3658 : Expr 2 := .add (.mul (.num 52) (.mul er001t3198 (.pow er001t15 4))) (.mul er001t63 (.pow er001t15 9))
def er001t3669 : Expr 2 := .add (.add (.add (.mul (.mul er001t3113 (.pow er001t3601 7)) er001t3613) (.mul (.mul er001t3116 (.pow er001t3601 2)) (.pow er001t3613 6))) (.mul er001t3121 (.pow er001t3601 8))) (.mul (.mul er001t3126 (.pow er001t3601 3)) (.pow er001t3613 5))
def er001t3678 : Expr 2 := .sub (.add (.add er001t3669 (.mul (.mul er001t3131 (.pow er001t3601 4)) (.pow er001t3613 4))) (.mul (.mul er001t3136 (.pow er001t3601 5)) (.pow er001t3613 3))) (.mul er001t3141 (.pow er001t3613 8))
def er001t3685 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add er001t3678 (.mul (.mul er001t3145 (.pow er001t3601 6)) (.pow er001t3613 2))) (.mul (.mul er001t3149 er001t3601) (.pow er001t3613 7)))
def er001t3697 : Expr 2 := .add (.add (.neg (.mul (.num 48) (.mul (.pow er001t39 6) (.pow er001t15 3)))) (.mul (.num 88) (.mul (.pow er001t39 3) (.pow er001t15 8)))) (.pow er001t15 13)
def er001t3708 : Expr 2 := .add (.add (.add (.mul (.mul er001t3162 (.pow er001t3601 8)) er001t3613) (.mul (.mul er001t3165 (.pow er001t3601 3)) (.pow er001t3613 6))) (.mul er001t3170 (.pow er001t3601 9))) (.mul (.mul er001t3175 (.pow er001t3601 4)) (.pow er001t3613 5))
def er001t3717 : Expr 2 := .add (.sub (.add er001t3708 (.mul (.mul er001t3180 (.pow er001t3601 5)) (.pow er001t3613 4))) (.mul er001t3185 (.pow er001t3613 9))) (.mul (.mul er001t3189 (.pow er001t3601 6)) (.pow er001t3613 3))
def er001t3721 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3717 (.mul (.mul er001t3193 er001t3601) (.pow er001t3613 8)))
def er001t3723 : Expr 2 := .mul er001t63 (.pow er001t39 6)
def er001t3734 : Expr 2 := .sub (.sub (.mul (.num 432) (.mul er001t3723 (.pow er001t15 2))) (.mul (.num 136) (.mul er001t3198 (.pow er001t15 7)))) (.mul er001t63 (.pow er001t15 12))
def er001t3742 : Expr 2 := .add (.add (.mul (.mul er001t3206 (.pow er001t3601 9)) er001t3613) (.mul (.mul er001t3209 (.pow er001t3601 4)) (.pow er001t3613 6))) (.mul er001t3214 (.pow er001t3601 10))
def er001t3751 : Expr 2 := .add (.sub (.add er001t3742 (.mul (.mul er001t3219 (.pow er001t3601 5)) (.pow er001t3613 5))) (.mul er001t3214 (.pow er001t3613 10))) (.mul (.mul er001t3226 (.pow er001t3601 6)) (.pow er001t3613 4))
def er001t3755 : Expr 2 := .mul (.neg (.num 144)) (.sub er001t3751 (.mul (.mul er001t3230 er001t3601) (.pow er001t3613 9)))
def er001t3767 : Expr 2 := .sub (.add (.mul (.num 3456) (.mul (.pow er001t39 9) er001t15)) (.mul (.num 1232) (.mul (.pow er001t39 6) (.pow er001t15 6)))) (.mul (.num 200) (.mul (.pow er001t39 3) (.pow er001t15 11)))
def er001t3769 : Expr 2 := .sub er001t3767 (.pow er001t15 16)
def er001t3777 : Expr 2 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 0)) (.pow er001t3601 10)) er001t3613) (.mul (.mul (.mul (.num 66) (.var 0)) (.pow er001t3601 5)) (.pow er001t3613 6))) (.mul (.var 0) (.pow er001t3613 11))
def er001t3786 : Expr 2 := .sub (.add (.add er001t3777 (.mul (.var 1) (.pow er001t3601 11))) (.mul (.mul (.mul (.num 66) (.var 1)) (.pow er001t3601 6)) (.pow er001t3613 5))) (.mul (.mul (.mul (.num 11) (.var 1)) er001t3601) (.pow er001t3613 10))
def er001t3787 : Expr 2 := .mul (.neg (.num 144)) er001t3786
def er001t3799 : Expr 2 := .add (.sub (.neg (.mul (.num 20736) (.mul er001t63 (.pow er001t39 9)))) (.mul (.num 3312) (.mul er001t3723 (.pow er001t15 5)))) (.mul (.num 280) (.mul er001t3198 (.pow er001t15 10)))
def er001t3802 : Expr 2 := .add er001t3799 (.mul er001t63 (.pow er001t15 15))
def er001t3811 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow er001t3302 11) er001t3322) (.mul (.mul (.num 11) (.pow er001t3302 6)) (.pow er001t3322 6))) (.mul er001t3302 (.pow er001t3322 11)))
def er001t3826 : Expr 2 := .add (.sub (.neg (.mul (.num 98496) (.mul (.pow er001t3477 9) (.pow er001t3385 4)))) (.mul (.num 6992) (.mul (.pow er001t3477 6) (.pow er001t3385 9)))) (.mul (.num 380) (.mul (.pow er001t3477 3) (.pow er001t3385 14)))
def er001t3828 : Expr 2 := .add er001t3826 (.pow er001t3385 19)
def er001t3848 : Expr 6 := .mul (.pow (.var 4) 10) (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 0) 11) (.var 1)) (.mul (.mul (.num 11) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.var 0) (.pow (.var 1) 11))))
def er001t3866 : Expr 6 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 2)) (.pow (.var 0) 10)) (.var 1)) (.mul (.mul (.mul (.num 66) (.var 2)) (.pow (.var 0) 5)) (.pow (.var 1) 6))) (.mul (.var 2) (.pow (.var 1) 11))
def er001t3879 : Expr 6 := .sub (.add (.add er001t3866 (.mul (.var 3) (.pow (.var 0) 11))) (.mul (.mul (.mul (.num 66) (.var 3)) (.pow (.var 0) 6)) (.pow (.var 1) 5))) (.mul (.mul (.mul (.num 11) (.var 3)) (.var 0)) (.pow (.var 1) 10))
def er001t3880 : Expr 6 := .mul (.neg (.num 144)) er001t3879
def er001t3886 : Expr 6 := .mul (.num 10) (.pow (.var 2) 2)
def er001t3891 : Expr 6 := .mul (.num 30) (.pow (.var 2) 2)
def er001t3898 : Expr 6 := .mul (.mul (.num 2) (.var 2)) (.var 3)
def er001t3903 : Expr 6 := .mul (.mul (.num 72) (.var 2)) (.var 3)
def er001t3906 : Expr 6 := .add (.add (.add (.mul (.mul er001t3886 (.pow (.var 0) 9)) (.var 1)) (.mul (.mul er001t3891 (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul er001t3898 (.pow (.var 0) 10))) (.mul (.mul er001t3903 (.pow (.var 0) 5)) (.pow (.var 1) 5))
def er001t3910 : Expr 6 := .mul (.num 30) (.pow (.var 3) 2)
def er001t3915 : Expr 6 := .mul (.num 10) (.pow (.var 3) 2)
def er001t3919 : Expr 6 := .sub (.add (.sub er001t3906 (.mul er001t3898 (.pow (.var 1) 10))) (.mul (.mul er001t3910 (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul er001t3915 (.var 0)) (.pow (.var 1) 9))
def er001t3920 : Expr 6 := .mul (.neg (.num 144)) er001t3919
def er001t3927 : Expr 6 := .mul (.num 9) (.pow (.var 2) 3)
def er001t3932 : Expr 6 := .mul (.num 12) (.pow (.var 2) 3)
def er001t3939 : Expr 6 := .mul (.mul (.num 3) (.pow (.var 2) 2)) (.var 3)
def er001t3944 : Expr 6 := .mul (.mul (.num 54) (.pow (.var 2) 2)) (.var 3)
def er001t3947 : Expr 6 := .add (.add (.add (.mul (.mul er001t3927 (.pow (.var 0) 8)) (.var 1)) (.mul (.mul er001t3932 (.pow (.var 0) 3)) (.pow (.var 1) 6))) (.mul er001t3939 (.pow (.var 0) 9))) (.mul (.mul er001t3944 (.pow (.var 0) 4)) (.pow (.var 1) 5))
def er001t3949 : Expr 6 := .mul (.mul (.num 54) (.var 2)) (.pow (.var 3) 2)
def er001t3954 : Expr 6 := .mul (.mul (.num 3) (.var 2)) (.pow (.var 3) 2)
def er001t3958 : Expr 6 := .mul (.num 12) (.pow (.var 3) 3)
def er001t3962 : Expr 6 := .add (.sub (.add er001t3947 (.mul (.mul er001t3949 (.pow (.var 0) 5)) (.pow (.var 1) 4))) (.mul er001t3954 (.pow (.var 1) 9))) (.mul (.mul er001t3958 (.pow (.var 0) 6)) (.pow (.var 1) 3))
def er001t3963 : Expr 6 := .mul (.num 9) (.pow (.var 3) 3)
def er001t3968 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t3962 (.mul (.mul er001t3963 (.var 0)) (.pow (.var 1) 8)))
def er001t3975 : Expr 6 := .mul (.num 8) (.pow (.var 2) 4)
def er001t3980 : Expr 6 := .mul (.num 4) (.pow (.var 2) 4)
def er001t3986 : Expr 6 := .mul (.mul (.num 4) (.pow (.var 2) 3)) (.var 3)
def er001t3991 : Expr 6 := .mul (.mul (.num 32) (.pow (.var 2) 3)) (.var 3)
def er001t3994 : Expr 6 := .add (.add (.add (.mul (.mul er001t3975 (.pow (.var 0) 7)) (.var 1)) (.mul (.mul er001t3980 (.pow (.var 0) 2)) (.pow (.var 1) 6))) (.mul er001t3986 (.pow (.var 0) 8))) (.mul (.mul er001t3991 (.pow (.var 0) 3)) (.pow (.var 1) 5))
def er001t3997 : Expr 6 := .mul (.mul (.num 60) (.pow (.var 2) 2)) (.pow (.var 3) 2)
def er001t4002 : Expr 6 := .mul (.mul (.num 32) (.var 2)) (.pow (.var 3) 3)
def er001t4007 : Expr 6 := .mul (.mul (.num 4) (.var 2)) (.pow (.var 3) 3)
def er001t4009 : Expr 6 := .sub (.add (.add er001t3994 (.mul (.mul er001t3997 (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul er001t4002 (.pow (.var 0) 5)) (.pow (.var 1) 3))) (.mul er001t4007 (.pow (.var 1) 8))
def er001t4011 : Expr 6 := .mul (.num 4) (.pow (.var 3) 4)
def er001t4016 : Expr 6 := .mul (.num 8) (.pow (.var 3) 4)
def er001t4021 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add er001t4009 (.mul (.mul er001t4011 (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul er001t4016 (.var 0)) (.pow (.var 1) 7)))
def er001t4028 : Expr 6 := .mul (.num 7) (.pow (.var 2) 5)
def er001t4036 : Expr 6 := .mul (.mul (.num 5) (.pow (.var 2) 4)) (.var 3)
def er001t4041 : Expr 6 := .mul (.mul (.num 15) (.pow (.var 2) 4)) (.var 3)
def er001t4044 : Expr 6 := .add (.add (.add (.mul (.mul er001t4028 (.pow (.var 0) 6)) (.var 1)) (.mul (.mul (.pow (.var 2) 5) (.var 0)) (.pow (.var 1) 6))) (.mul er001t4036 (.pow (.var 0) 7))) (.mul (.mul er001t4041 (.pow (.var 0) 2)) (.pow (.var 1) 5))
def er001t4047 : Expr 6 := .mul (.mul (.num 50) (.pow (.var 2) 3)) (.pow (.var 3) 2)
def er001t4052 : Expr 6 := .mul (.mul (.num 50) (.pow (.var 2) 2)) (.pow (.var 3) 3)
def er001t4057 : Expr 6 := .mul (.mul (.num 15) (.var 2)) (.pow (.var 3) 4)
def er001t4060 : Expr 6 := .add (.add (.add er001t4044 (.mul (.mul er001t4047 (.pow (.var 0) 3)) (.pow (.var 1) 4))) (.mul (.mul er001t4052 (.pow (.var 0) 4)) (.pow (.var 1) 3))) (.mul (.mul er001t4057 (.pow (.var 0) 5)) (.pow (.var 1) 2))
def er001t4062 : Expr 6 := .mul (.mul (.num 5) (.var 2)) (.pow (.var 3) 4)
def er001t4069 : Expr 6 := .mul (.num 7) (.pow (.var 3) 5)
def er001t4072 : Expr 6 := .sub (.add (.sub er001t4060 (.mul er001t4062 (.pow (.var 1) 7))) (.mul (.mul (.pow (.var 3) 5) (.pow (.var 0) 6)) (.var 1))) (.mul (.mul er001t4069 (.var 0)) (.pow (.var 1) 6))
def er001t4073 : Expr 6 := .mul (.neg (.num 144)) er001t4072
def er001t4087 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 42) (.pow (.var 2) 6)) (.pow (.var 0) 5)) (.var 1)) (.mul (.pow (.var 2) 6) (.pow (.var 1) 6))) (.mul (.mul (.mul (.num 42) (.pow (.var 2) 5)) (.var 3)) (.pow (.var 0) 6))
def er001t4099 : Expr 6 := .add (.add er001t4087 (.mul (.mul (.mul (.mul (.num 36) (.pow (.var 2) 5)) (.var 3)) (.var 0)) (.pow (.var 1) 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow (.var 2) 4)) (.pow (.var 3) 2)) (.pow (.var 0) 2)) (.pow (.var 1) 4))
def er001t4110 : Expr 6 := .add (.add er001t4099 (.mul (.mul (.mul (.mul (.num 400) (.pow (.var 2) 3)) (.pow (.var 3) 3)) (.pow (.var 0) 3)) (.pow (.var 1) 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow (.var 2) 2)) (.pow (.var 3) 4)) (.pow (.var 0) 4)) (.pow (.var 1) 2))
def er001t4119 : Expr 6 := .sub (.add er001t4110 (.mul (.mul (.mul (.mul (.num 36) (.var 2)) (.pow (.var 3) 5)) (.pow (.var 0) 5)) (.var 1))) (.mul (.mul (.mul (.num 42) (.var 2)) (.pow (.var 3) 5)) (.pow (.var 1) 6))
def er001t4127 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add er001t4119 (.mul (.pow (.var 3) 6) (.pow (.var 0) 6))) (.mul (.mul (.mul (.num 42) (.pow (.var 3) 6)) (.var 0)) (.pow (.var 1) 5)))
def er001t4141 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 7) (.pow (.var 0) 5)) (.pow (.var 2) 6)) (.var 3)) (.mul (.mul (.pow (.var 0) 5) (.var 2)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 5) (.pow (.var 0) 4)) (.var 1)) (.pow (.var 2) 7))
def er001t4151 : Expr 6 := .add (.add er001t4141 (.mul (.mul (.mul (.mul (.num 15) (.pow (.var 0) 4)) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 3)) (.pow (.var 3) 4))
def er001t4161 : Expr 6 := .add (.add er001t4151 (.mul (.mul (.mul (.mul (.num 50) (.pow (.var 0) 2)) (.pow (.var 1) 3)) (.pow (.var 2) 4)) (.pow (.var 3) 3))) (.mul (.mul (.mul (.mul (.num 15) (.var 0)) (.pow (.var 1) 4)) (.pow (.var 2) 5)) (.pow (.var 3) 2))
def er001t4173 : Expr 6 := .sub (.add (.sub er001t4161 (.mul (.mul (.mul (.num 5) (.var 0)) (.pow (.var 1) 4)) (.pow (.var 3) 7))) (.mul (.mul (.pow (.var 1) 5) (.pow (.var 2) 6)) (.var 3))) (.mul (.mul (.mul (.num 7) (.pow (.var 1) 5)) (.var 2)) (.pow (.var 3) 6))
def er001t4174 : Expr 6 := .mul (.neg (.num 144)) er001t4173
def er001t4188 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 8) (.pow (.var 0) 4)) (.pow (.var 2) 7)) (.var 3)) (.mul (.mul (.mul (.num 4) (.pow (.var 0) 4)) (.pow (.var 2) 2)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 4) (.pow (.var 0) 3)) (.var 1)) (.pow (.var 2) 8))
def er001t4198 : Expr 6 := .add (.add er001t4188 (.mul (.mul (.mul (.mul (.num 32) (.pow (.var 0) 3)) (.var 1)) (.pow (.var 2) 3)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 4))
def er001t4208 : Expr 6 := .sub (.add er001t4198 (.mul (.mul (.mul (.mul (.num 32) (.var 0)) (.pow (.var 1) 3)) (.pow (.var 2) 5)) (.pow (.var 3) 3))) (.mul (.mul (.mul (.num 4) (.var 0)) (.pow (.var 1) 3)) (.pow (.var 3) 8))
def er001t4216 : Expr 6 := .sub (.add er001t4208 (.mul (.mul (.mul (.num 4) (.pow (.var 1) 4)) (.pow (.var 2) 6)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.num 8) (.pow (.var 1) 4)) (.var 2)) (.pow (.var 3) 7))
def er001t4217 : Expr 6 := .mul (.neg (.num 144)) er001t4216
def er001t4232 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 9) (.pow (.var 0) 3)) (.pow (.var 2) 8)) (.var 3)) (.mul (.mul (.mul (.num 12) (.pow (.var 0) 3)) (.pow (.var 2) 3)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 3) (.pow (.var 0) 2)) (.var 1)) (.pow (.var 2) 9))
def er001t4242 : Expr 6 := .add (.add er001t4232 (.mul (.mul (.mul (.mul (.num 54) (.pow (.var 0) 2)) (.var 1)) (.pow (.var 2) 4)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 54) (.var 0)) (.pow (.var 1) 2)) (.pow (.var 2) 5)) (.pow (.var 3) 4))
def er001t4251 : Expr 6 := .add (.sub er001t4242 (.mul (.mul (.mul (.num 3) (.var 0)) (.pow (.var 1) 2)) (.pow (.var 3) 9))) (.mul (.mul (.mul (.num 12) (.pow (.var 1) 3)) (.pow (.var 2) 6)) (.pow (.var 3) 3))
def er001t4256 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t4251 (.mul (.mul (.mul (.num 9) (.pow (.var 1) 3)) (.var 2)) (.pow (.var 3) 8)))
def er001t4267 : Expr 6 := .mul (.mul (.num 2) (.var 0)) (.var 1)
def er001t4270 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 10) (.pow (.var 0) 2)) (.pow (.var 2) 9)) (.var 3)) (.mul (.mul (.mul (.num 30) (.pow (.var 0) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 6))) (.mul er001t4267 (.pow (.var 2) 10))
def er001t4282 : Expr 6 := .add (.sub (.add er001t4270 (.mul (.mul (.mul (.mul (.num 72) (.var 0)) (.var 1)) (.pow (.var 2) 5)) (.pow (.var 3) 5))) (.mul er001t4267 (.pow (.var 3) 10))) (.mul (.mul (.mul (.num 30) (.pow (.var 1) 2)) (.pow (.var 2) 6)) (.pow (.var 3) 4))
def er001t4287 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t4282 (.mul (.mul (.mul (.num 10) (.pow (.var 1) 2)) (.var 2)) (.pow (.var 3) 9)))
def er001t4292 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 2) (.mul (.num 45) er001t4217)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 1) (.mul (.num 10) er001t4256)) (.mul (.var 5) er001t4287))))
def er001t4297 : Expr 6 := .add (.mul (.pow (.var 4) 5) (.mul (.num 252) er001t4073)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 4) (.mul (.num 30) er001t4127)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 3) (.mul (.num 120) er001t4174)) er001t4292))))
def er001t4302 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 7) (.mul (.num 120) er001t3968)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 6) (.mul (.num 210) er001t4021)) (.mul (.var 5) er001t4297))))
def er001t4307 : Expr 6 := .add er001t3848 (.mul (.var 5) (.add (.mul (.pow (.var 4) 9) (.mul (.num 10) er001t3880)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 8) (.mul (.num 45) er001t3920)) er001t4302))))
def er001t4337 : Expr 6 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 0)) (.pow (.var 2) 10)) (.var 3)) (.mul (.mul (.mul (.num 66) (.var 0)) (.pow (.var 2) 5)) (.pow (.var 3) 6))) (.mul (.var 0) (.pow (.var 3) 11))
def er001t4348 : Expr 6 := .sub (.add (.add er001t4337 (.mul (.var 1) (.pow (.var 2) 11))) (.mul (.mul (.mul (.num 66) (.var 1)) (.pow (.var 2) 6)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.num 11) (.var 1)) (.var 2)) (.pow (.var 3) 10))
def er001t4349 : Expr 6 := .mul (.neg (.num 144)) er001t4348
def er001t4354 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 2) (.mul (.num 45) er001t4256)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 1) (.mul (.num 10) er001t4287)) (.mul (.var 5) er001t4349))))
def er001t4359 : Expr 6 := .add (.mul (.pow (.var 4) 5) (.mul (.num 36) er001t4127)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 4) (.mul (.num 210) er001t4174)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 3) (.mul (.num 120) er001t4217)) er001t4354))))
def er001t4364 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 7) (.mul (.num 120) er001t4021)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 6) (.mul (.num 210) er001t4073)) (.mul (.var 5) er001t4359))))
def er001t4369 : Expr 6 := .add (.mul (.pow (.var 4) 10) er001t3880) (.mul (.var 5) (.add (.mul (.pow (.var 4) 9) (.mul (.num 10) er001t3920)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 8) (.mul (.num 45) er001t3968)) er001t4364))))
def er001t4398 : Expr 6 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 2) 11) (.var 3)) (.mul (.mul (.num 11) (.pow (.var 2) 6)) (.pow (.var 3) 6))) (.mul (.var 2) (.pow (.var 3) 11)))
def er001t4403 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 2) (.mul (.num 45) er001t4287)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 1) (.mul (.num 10) er001t4349)) (.mul (.var 5) er001t4398))))
def er001t4408 : Expr 6 := .add (.mul (.pow (.var 4) 5) (.mul (.num 252) er001t4174)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 4) (.mul (.num 210) er001t4217)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 3) (.mul (.num 120) er001t4256)) er001t4403))))
def er001t4413 : Expr 6 := .mul (.var 5) (.add (.mul (.pow (.var 4) 7) (.mul (.num 120) er001t4073)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 6) (.mul (.num 30) er001t4127)) (.mul (.var 5) er001t4408))))
def er001t4418 : Expr 6 := .add (.mul (.pow (.var 4) 10) er001t3920) (.mul (.var 5) (.add (.mul (.pow (.var 4) 9) (.mul (.num 10) er001t3968)) (.mul (.var 5) (.add (.mul (.pow (.var 4) 8) (.mul (.num 45) er001t4021)) er001t4413))))
def er001t4421 : Expr 6 := .add (.add (.mul (.pow (.var 4) 2) er001t4307) (.mul (.var 5) (.mul (.num 2) (.mul (.var 4) er001t4369)))) (.mul (.var 5) (.mul (.var 5) er001t4418))
def er001t4424 : Expr 6 := .add (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 2))
def er001t4428 : Expr 6 := .add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 3))
def er001t4438 : Expr 6 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow er001t4424 11) er001t4428) (.mul (.mul (.num 11) (.pow er001t4424 6)) (.pow er001t4428 6))) (.mul er001t4424 (.pow er001t4428 11)))
def er001t4448 : Expr 6 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 4)) (.pow (.var 2) 10)) (.var 3)) (.mul (.mul (.mul (.num 66) (.var 4)) (.pow (.var 2) 5)) (.pow (.var 3) 6))) (.mul (.var 4) (.pow (.var 3) 11))
def er001t4458 : Expr 6 := .sub (.add (.add er001t4448 (.mul (.var 5) (.pow (.var 2) 11))) (.mul (.mul (.mul (.num 66) (.var 5)) (.pow (.var 2) 6)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.num 11) (.var 5)) (.var 2)) (.pow (.var 3) 10))
def er001t4459 : Expr 6 := .mul (.neg (.num 144)) er001t4458
def er001t4470 : Expr 6 := .mul (.mul (.num 2) (.var 4)) (.var 5)
def er001t4472 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 10) (.pow (.var 4) 2)) (.pow (.var 2) 9)) (.var 3)) (.mul (.mul (.mul (.num 30) (.pow (.var 4) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 6))) (.mul er001t4470 (.pow (.var 2) 10))
def er001t4484 : Expr 6 := .add (.sub (.add er001t4472 (.mul (.mul (.mul (.mul (.num 72) (.var 4)) (.var 5)) (.pow (.var 2) 5)) (.pow (.var 3) 5))) (.mul er001t4470 (.pow (.var 3) 10))) (.mul (.mul (.mul (.num 30) (.pow (.var 5) 2)) (.pow (.var 2) 6)) (.pow (.var 3) 4))
def er001t4489 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t4484 (.mul (.mul (.mul (.num 10) (.pow (.var 5) 2)) (.var 2)) (.pow (.var 3) 9)))
def er001t4502 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 9) (.pow (.var 4) 3)) (.pow (.var 2) 8)) (.var 3)) (.mul (.mul (.mul (.num 12) (.pow (.var 4) 3)) (.pow (.var 2) 3)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 3) (.pow (.var 4) 2)) (.var 5)) (.pow (.var 2) 9))
def er001t4512 : Expr 6 := .add (.add er001t4502 (.mul (.mul (.mul (.mul (.num 54) (.pow (.var 4) 2)) (.var 5)) (.pow (.var 2) 4)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 54) (.var 4)) (.pow (.var 5) 2)) (.pow (.var 2) 5)) (.pow (.var 3) 4))
def er001t4521 : Expr 6 := .add (.sub er001t4512 (.mul (.mul (.mul (.num 3) (.var 4)) (.pow (.var 5) 2)) (.pow (.var 3) 9))) (.mul (.mul (.mul (.num 12) (.pow (.var 5) 3)) (.pow (.var 2) 6)) (.pow (.var 3) 3))
def er001t4526 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t4521 (.mul (.mul (.mul (.num 9) (.pow (.var 5) 3)) (.var 2)) (.pow (.var 3) 8)))
def er001t4539 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 8) (.pow (.var 4) 4)) (.pow (.var 2) 7)) (.var 3)) (.mul (.mul (.mul (.num 4) (.pow (.var 4) 4)) (.pow (.var 2) 2)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 4) (.pow (.var 4) 3)) (.var 5)) (.pow (.var 2) 8))
def er001t4549 : Expr 6 := .add (.add er001t4539 (.mul (.mul (.mul (.mul (.num 32) (.pow (.var 4) 3)) (.var 5)) (.pow (.var 2) 3)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow (.var 4) 2)) (.pow (.var 5) 2)) (.pow (.var 2) 4)) (.pow (.var 3) 4))
def er001t4558 : Expr 6 := .sub (.add er001t4549 (.mul (.mul (.mul (.mul (.num 32) (.var 4)) (.pow (.var 5) 3)) (.pow (.var 2) 5)) (.pow (.var 3) 3))) (.mul (.mul (.mul (.num 4) (.var 4)) (.pow (.var 5) 3)) (.pow (.var 3) 8))
def er001t4567 : Expr 6 := .sub (.add er001t4558 (.mul (.mul (.mul (.num 4) (.pow (.var 5) 4)) (.pow (.var 2) 6)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.num 8) (.pow (.var 5) 4)) (.var 2)) (.pow (.var 3) 7))
def er001t4568 : Expr 6 := .mul (.neg (.num 144)) er001t4567
def er001t4580 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 7) (.pow (.var 4) 5)) (.pow (.var 2) 6)) (.var 3)) (.mul (.mul (.pow (.var 4) 5) (.var 2)) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 5) (.pow (.var 4) 4)) (.var 5)) (.pow (.var 2) 7))
def er001t4590 : Expr 6 := .add (.add er001t4580 (.mul (.mul (.mul (.mul (.num 15) (.pow (.var 4) 4)) (.var 5)) (.pow (.var 2) 2)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow (.var 4) 3)) (.pow (.var 5) 2)) (.pow (.var 2) 3)) (.pow (.var 3) 4))
def er001t4600 : Expr 6 := .add (.add er001t4590 (.mul (.mul (.mul (.mul (.num 50) (.pow (.var 4) 2)) (.pow (.var 5) 3)) (.pow (.var 2) 4)) (.pow (.var 3) 3))) (.mul (.mul (.mul (.mul (.num 15) (.var 4)) (.pow (.var 5) 4)) (.pow (.var 2) 5)) (.pow (.var 3) 2))
def er001t4612 : Expr 6 := .sub (.add (.sub er001t4600 (.mul (.mul (.mul (.num 5) (.var 4)) (.pow (.var 5) 4)) (.pow (.var 3) 7))) (.mul (.mul (.pow (.var 5) 5) (.pow (.var 2) 6)) (.var 3))) (.mul (.mul (.mul (.num 7) (.pow (.var 5) 5)) (.var 2)) (.pow (.var 3) 6))
def er001t4613 : Expr 6 := .mul (.neg (.num 144)) er001t4612
def er001t4624 : Expr 6 := .add (.add (.mul (.mul (.mul (.num 42) (.pow (.var 4) 6)) (.pow (.var 2) 5)) (.var 3)) (.mul (.pow (.var 4) 6) (.pow (.var 3) 6))) (.mul (.mul (.mul (.num 42) (.pow (.var 4) 5)) (.var 5)) (.pow (.var 2) 6))
def er001t4634 : Expr 6 := .add (.add er001t4624 (.mul (.mul (.mul (.mul (.num 36) (.pow (.var 4) 5)) (.var 5)) (.var 2)) (.pow (.var 3) 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow (.var 4) 4)) (.pow (.var 5) 2)) (.pow (.var 2) 2)) (.pow (.var 3) 4))
def er001t4644 : Expr 6 := .add (.add er001t4634 (.mul (.mul (.mul (.mul (.num 400) (.pow (.var 4) 3)) (.pow (.var 5) 3)) (.pow (.var 2) 3)) (.pow (.var 3) 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow (.var 4) 2)) (.pow (.var 5) 4)) (.pow (.var 2) 4)) (.pow (.var 3) 2))
def er001t4653 : Expr 6 := .sub (.add er001t4644 (.mul (.mul (.mul (.mul (.num 36) (.var 4)) (.pow (.var 5) 5)) (.pow (.var 2) 5)) (.var 3))) (.mul (.mul (.mul (.num 42) (.var 4)) (.pow (.var 5) 5)) (.pow (.var 3) 6))
def er001t4661 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add er001t4653 (.mul (.pow (.var 5) 6) (.pow (.var 2) 6))) (.mul (.mul (.mul (.num 42) (.pow (.var 5) 6)) (.var 2)) (.pow (.var 3) 5)))
def er001t4673 : Expr 6 := .add (.add (.add (.mul (.mul er001t4028 (.pow (.var 4) 6)) (.var 5)) (.mul (.mul (.pow (.var 2) 5) (.var 4)) (.pow (.var 5) 6))) (.mul er001t4036 (.pow (.var 4) 7))) (.mul (.mul er001t4041 (.pow (.var 4) 2)) (.pow (.var 5) 5))
def er001t4682 : Expr 6 := .add (.add (.add er001t4673 (.mul (.mul er001t4047 (.pow (.var 4) 3)) (.pow (.var 5) 4))) (.mul (.mul er001t4052 (.pow (.var 4) 4)) (.pow (.var 5) 3))) (.mul (.mul er001t4057 (.pow (.var 4) 5)) (.pow (.var 5) 2))
def er001t4691 : Expr 6 := .sub (.add (.sub er001t4682 (.mul er001t4062 (.pow (.var 5) 7))) (.mul (.mul (.pow (.var 3) 5) (.pow (.var 4) 6)) (.var 5))) (.mul (.mul er001t4069 (.var 4)) (.pow (.var 5) 6))
def er001t4692 : Expr 6 := .mul (.neg (.num 144)) er001t4691
def er001t4704 : Expr 6 := .add (.add (.add (.mul (.mul er001t3975 (.pow (.var 4) 7)) (.var 5)) (.mul (.mul er001t3980 (.pow (.var 4) 2)) (.pow (.var 5) 6))) (.mul er001t3986 (.pow (.var 4) 8))) (.mul (.mul er001t3991 (.pow (.var 4) 3)) (.pow (.var 5) 5))
def er001t4713 : Expr 6 := .sub (.add (.add er001t4704 (.mul (.mul er001t3997 (.pow (.var 4) 4)) (.pow (.var 5) 4))) (.mul (.mul er001t4002 (.pow (.var 4) 5)) (.pow (.var 5) 3))) (.mul er001t4007 (.pow (.var 5) 8))
def er001t4720 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add er001t4713 (.mul (.mul er001t4011 (.pow (.var 4) 6)) (.pow (.var 5) 2))) (.mul (.mul er001t4016 (.var 4)) (.pow (.var 5) 7)))
def er001t4733 : Expr 6 := .add (.add (.add (.mul (.mul er001t3927 (.pow (.var 4) 8)) (.var 5)) (.mul (.mul er001t3932 (.pow (.var 4) 3)) (.pow (.var 5) 6))) (.mul er001t3939 (.pow (.var 4) 9))) (.mul (.mul er001t3944 (.pow (.var 4) 4)) (.pow (.var 5) 5))
def er001t4742 : Expr 6 := .add (.sub (.add er001t4733 (.mul (.mul er001t3949 (.pow (.var 4) 5)) (.pow (.var 5) 4))) (.mul er001t3954 (.pow (.var 5) 9))) (.mul (.mul er001t3958 (.pow (.var 4) 6)) (.pow (.var 5) 3))
def er001t4746 : Expr 6 := .mul (.neg (.num 144)) (.sub er001t4742 (.mul (.mul er001t3963 (.var 4)) (.pow (.var 5) 8)))
def er001t4758 : Expr 6 := .add (.add (.add (.mul (.mul er001t3886 (.pow (.var 4) 9)) (.var 5)) (.mul (.mul er001t3891 (.pow (.var 4) 4)) (.pow (.var 5) 6))) (.mul er001t3898 (.pow (.var 4) 10))) (.mul (.mul er001t3903 (.pow (.var 4) 5)) (.pow (.var 5) 5))
def er001t4767 : Expr 6 := .sub (.add (.sub er001t4758 (.mul er001t3898 (.pow (.var 5) 10))) (.mul (.mul er001t3910 (.pow (.var 4) 6)) (.pow (.var 5) 4))) (.mul (.mul er001t3915 (.var 4)) (.pow (.var 5) 9))
def er001t4768 : Expr 6 := .mul (.neg (.num 144)) er001t4767
def er001t4773 : Expr 6 := .mul (.var 1) (.add (.mul (.pow (.var 0) 2) (.mul (.num 45) er001t4720)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 1) (.mul (.num 10) er001t4746)) (.mul (.var 1) er001t4768))))
def er001t4778 : Expr 6 := .add (.mul (.pow (.var 0) 5) (.mul (.num 252) er001t4613)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 4) (.mul (.num 30) er001t4661)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 3) (.mul (.num 120) er001t4692)) er001t4773))))
def er001t4783 : Expr 6 := .mul (.var 1) (.add (.mul (.pow (.var 0) 7) (.mul (.num 120) er001t4526)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 6) (.mul (.num 210) er001t4568)) (.mul (.var 1) er001t4778))))
def er001t4788 : Expr 6 := .add (.mul (.pow (.var 0) 10) er001t4398) (.mul (.var 1) (.add (.mul (.pow (.var 0) 9) (.mul (.num 10) er001t4459)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 8) (.mul (.num 45) er001t4489)) er001t4783))))
def er001t4812 : Expr 6 := .sub (.add (.mul (.mul (.mul (.num 11) (.var 2)) (.pow (.var 4) 10)) (.var 5)) (.mul (.mul (.mul (.num 66) (.var 2)) (.pow (.var 4) 5)) (.pow (.var 5) 6))) (.mul (.var 2) (.pow (.var 5) 11))
def er001t4821 : Expr 6 := .sub (.add (.add er001t4812 (.mul (.var 3) (.pow (.var 4) 11))) (.mul (.mul (.mul (.num 66) (.var 3)) (.pow (.var 4) 6)) (.pow (.var 5) 5))) (.mul (.mul (.mul (.num 11) (.var 3)) (.var 4)) (.pow (.var 5) 10))
def er001t4822 : Expr 6 := .mul (.neg (.num 144)) er001t4821
def er001t4832 : Expr 6 := .mul (.var 1) (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.var 4) 11) (.var 5)) (.mul (.mul (.num 11) (.pow (.var 4) 6)) (.pow (.var 5) 6))) (.mul (.var 4) (.pow (.var 5) 11))))
def er001t4837 : Expr 6 := .add (.mul (.pow (.var 0) 3) (.mul (.num 120) er001t4746)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 2) (.mul (.num 45) er001t4768)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 1) (.mul (.num 10) er001t4822)) er001t4832))))
def er001t4842 : Expr 6 := .mul (.var 1) (.add (.mul (.pow (.var 0) 5) (.mul (.num 252) er001t4692)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 4) (.mul (.num 210) er001t4720)) (.mul (.var 1) er001t4837))))
def er001t4847 : Expr 6 := .add (.mul (.pow (.var 0) 8) (.mul (.num 45) er001t4568)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 7) (.mul (.num 120) er001t4613)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 6) (.mul (.num 30) er001t4661)) er001t4842))))
def er001t4876 : Expr 6 := .mul (.var 1) (.add (.mul (.pow (.var 0) 2) (.mul (.num 45) er001t4746)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 1) (.mul (.num 10) er001t4768)) (.mul (.var 1) er001t4822))))
def er001t4881 : Expr 6 := .add (.mul (.pow (.var 0) 5) (.mul (.num 36) er001t4661)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 4) (.mul (.num 210) er001t4692)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 3) (.mul (.num 120) er001t4720)) er001t4876))))
def er001t4886 : Expr 6 := .mul (.var 1) (.add (.mul (.pow (.var 0) 7) (.mul (.num 120) er001t4568)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 6) (.mul (.num 210) er001t4613)) (.mul (.var 1) er001t4881))))
def er001t4891 : Expr 6 := .add (.mul (.pow (.var 0) 10) er001t4459) (.mul (.var 1) (.add (.mul (.pow (.var 0) 9) (.mul (.num 10) er001t4489)) (.mul (.var 1) (.add (.mul (.pow (.var 0) 8) (.mul (.num 45) er001t4526)) er001t4886))))
def er001t4893 : Expr 6 := .sub (.mul er001t4788 (.add (.mul (.pow (.var 0) 10) er001t4489) (.mul (.var 1) (.add (.mul (.pow (.var 0) 9) (.mul (.num 10) er001t4526)) (.mul (.var 1) er001t4847))))) (.pow er001t4891 2)
def er001t4898 : Expr 6 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4))
def er001t4905 : Expr 6 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))
def er001t4919 : Expr 6 := .add (.add (.sub (.pow er001t4898 20) (.mul (.mul (.num 228) (.pow er001t4898 15)) (.pow er001t4905 5))) (.mul (.mul (.num 494) (.pow er001t4898 10)) (.pow er001t4905 10))) (.mul (.mul (.num 228) (.pow er001t4898 5)) (.pow er001t4905 15))
def er001t4927 : Expr 6 := .mul (.mul (.neg (.num 20736)) (.add er001t4919 (.pow er001t4905 20))) (.pow (.sub (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) 2)
def er001t4931 : Expr 1 := .var 0
def er001t4932 : Expr 1 := .mul (.pow (.neg (.num 1)) 0) er001t4931
def er001t4936 : Expr 0 := .num 0
def er001t4937 : Expr 0 := .mul (.pow (.neg (.num 1)) 1) er001t4936
def er001t4941 : Expr 2 := .mul (.var 0) (.var 1)
def er001t4942 : Expr 2 := .mul (.pow (.neg (.num 1)) 2) er001t4941
def er001t4945 : Expr 2 := .mul (.pow (.neg (.num 1)) 3) (.mul (.num 2) er001t4941)
def er001t4946 : Expr 2 := .mul (.neg (.num 1)) (.var 0)
def er001t4948 : Expr 2 := .mul (.num 2) (.mul er001t4946 (.var 1))
def er001t4952 : Expr 2 := .neg (.mul (.num 3) (.mul (.pow (.var 0) 2) (.var 1)))
def er001t4953 : Expr 2 := .mul (.pow (.neg (.num 1)) 4) er001t4952
def er001t4961 : Expr 3 := .mul (.pow (.neg (.num 1)) 5) (.neg (.mul (.num 4) (.mul (.mul (.var 0) (.var 1)) (.var 2))))
def er001t4962 : Expr 3 := .mul (.neg (.num 1)) (.var 0)
def er001t4966 : Expr 3 := .neg (.mul (.num 4) (.mul (.mul er001t4962 (.var 1)) (.var 2)))
def er001t4971 : Expr 2 := .add (.mul (.num 35) (.mul (.pow (.var 0) 3) (.var 1))) (.mul (.num 80) (.pow (.var 1) 6))
def er001t4972 : Expr 2 := .mul (.pow (.neg (.num 1)) 6) er001t4971
def er001t4979 : Expr 3 := .mul (.pow (.neg (.num 1)) 7) (.mul (.num 6) (.mul (.mul (.var 0) (.pow (.var 1) 2)) (.var 2)))
def er001t4982 : Expr 3 := .mul (.num 6) (.mul (.mul er001t4962 (.pow (.var 1) 2)) (.var 2))
def er001t4989 : Expr 2 := .add (.neg (.mul (.num 7) (.mul (.pow (.var 0) 4) (.var 1)))) (.mul (.num 128) (.mul (.var 0) (.pow (.var 1) 6)))
def er001t4990 : Expr 2 := .mul (.pow (.neg (.num 1)) 8) er001t4989
def er001t4994 : Expr 3 := .mul (.var 0) (.pow (.var 1) 3)
def er001t4999 : Expr 3 := .mul (.var 0) (.pow (.var 2) 6)
def er001t5002 : Expr 3 := .mul (.pow (.neg (.num 1)) 9) (.add (.neg (.mul (.num 8) (.mul er001t4994 (.var 2)))) (.mul (.num 640) er001t4999))
def er001t5003 : Expr 3 := .mul er001t4962 (.pow (.var 1) 3)
def er001t5007 : Expr 3 := .mul er001t4962 (.pow (.var 2) 6)
def er001t5009 : Expr 3 := .add (.neg (.mul (.num 8) (.mul er001t5003 (.var 2)))) (.mul (.num 640) er001t5007)
def er001t5015 : Expr 2 := .sub (.mul (.num 9) (.mul (.pow (.var 0) 5) (.var 1))) (.mul (.num 2016) (.mul (.pow (.var 0) 2) (.pow (.var 1) 6)))
def er001t5016 : Expr 2 := .mul (.pow (.neg (.num 1)) 10) er001t5015
def er001t5027 : Expr 3 := .mul (.pow (.neg (.num 1)) 11) (.sub (.mul (.num 10) (.mul (.mul (.var 0) (.pow (.var 1) 4)) (.var 2))) (.mul (.num 5120) (.mul (.mul (.var 0) (.var 1)) (.pow (.var 2) 6))))
def er001t5033 : Expr 3 := .sub (.mul (.num 10) (.mul (.mul er001t4962 (.pow (.var 1) 4)) (.var 2))) (.mul (.num 5120) (.mul (.mul er001t4962 (.var 1)) (.pow (.var 2) 6)))
def er001t5042 : Expr 2 := .add (.add (.neg (.mul (.num 11) (.mul (.pow (.var 0) 6) (.var 1)))) (.mul (.num 11264) (.mul (.pow (.var 0) 3) (.pow (.var 1) 6)))) (.mul (.num 102400) (.pow (.var 1) 11))
def er001t5043 : Expr 2 := .mul (.pow (.neg (.num 1)) 12) er001t5042
def er001t5046 : Expr 1 := .mul (.pow (.neg (.num 1)) 1) (.neg er001t4931)
def er001t5048 : Expr 1 := .neg (.mul (.neg (.num 1)) er001t4931)
def er001t5051 : Expr 1 := .neg (.pow er001t4931 4)
def er001t5052 : Expr 1 := .mul (.pow (.neg (.num 1)) 2) er001t5051
def er001t5054 : Expr 2 := .mul (.pow (.neg (.num 1)) 3) (.mul (.var 0) (.pow (.var 1) 3))
def er001t5055 : Expr 2 := .mul er001t4946 (.pow (.var 1) 3)
def er001t5058 : Expr 2 := .add (.mul (.num 4) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.pow (.var 1) 7)
def er001t5059 : Expr 2 := .mul (.pow (.neg (.num 1)) 4) er001t5058
def er001t5064 : Expr 3 := .mul (.pow (.neg (.num 1)) 5) (.sub (.neg (.mul (.num 12) (.mul er001t4994 (.var 2)))) er001t4999)
def er001t5067 : Expr 3 := .sub (.neg (.mul (.num 12) (.mul er001t5003 (.var 2)))) er001t5007
def er001t5074 : Expr 2 := .sub (.sub (.neg (.mul (.num 144) (.pow (.var 0) 6))) (.mul (.num 196) (.mul (.pow (.var 0) 3) (.pow (.var 1) 5)))) (.mul (.num 7) (.pow (.var 1) 10))
def er001t5075 : Expr 2 := .mul (.pow (.neg (.num 1)) 6) er001t5074
def er001t5083 : Expr 3 := .mul (.pow (.neg (.num 1)) 7) (.add (.mul (.num 52) (.mul er001t4994 (.pow (.var 2) 4))) (.mul (.var 0) (.pow (.var 2) 9)))
def er001t5087 : Expr 3 := .add (.mul (.num 52) (.mul er001t5003 (.pow (.var 2) 4))) (.mul er001t4962 (.pow (.var 2) 9))
def er001t5095 : Expr 2 := .add (.add (.neg (.mul (.num 48) (.mul (.pow (.var 0) 6) (.pow (.var 1) 3)))) (.mul (.num 88) (.mul (.pow (.var 0) 3) (.pow (.var 1) 8)))) (.pow (.var 1) 13)
def er001t5096 : Expr 2 := .mul (.pow (.neg (.num 1)) 8) er001t5095
def er001t5098 : Expr 3 := .mul (.var 0) (.pow (.var 1) 6)
def er001t5110 : Expr 3 := .mul (.pow (.neg (.num 1)) 9) (.sub (.sub (.mul (.num 432) (.mul er001t5098 (.pow (.var 2) 2))) (.mul (.num 136) (.mul er001t4994 (.pow (.var 2) 7)))) (.mul (.var 0) (.pow (.var 2) 12)))
def er001t5111 : Expr 3 := .mul er001t4962 (.pow (.var 1) 6)
def er001t5118 : Expr 3 := .sub (.sub (.mul (.num 432) (.mul er001t5111 (.pow (.var 2) 2))) (.mul (.num 136) (.mul er001t5003 (.pow (.var 2) 7)))) (.mul er001t4962 (.pow (.var 2) 12))
def er001t5126 : Expr 2 := .sub (.add (.mul (.num 3456) (.mul (.pow (.var 0) 9) (.var 1))) (.mul (.num 1232) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))) (.mul (.num 200) (.mul (.pow (.var 0) 3) (.pow (.var 1) 11)))
def er001t5128 : Expr 2 := .sub er001t5126 (.pow (.var 1) 16)
def er001t5129 : Expr 2 := .mul (.pow (.neg (.num 1)) 10) er001t5128
def er001t5141 : Expr 3 := .add (.sub (.neg (.mul (.num 20736) (.mul (.var 0) (.pow (.var 1) 9)))) (.mul (.num 3312) (.mul er001t5098 (.pow (.var 2) 5)))) (.mul (.num 280) (.mul er001t4994 (.pow (.var 2) 10)))
def er001t5144 : Expr 3 := .mul (.pow (.neg (.num 1)) 11) (.add er001t5141 (.mul (.var 0) (.pow (.var 2) 15)))
def er001t5153 : Expr 3 := .add (.sub (.neg (.mul (.num 20736) (.mul er001t4962 (.pow (.var 1) 9)))) (.mul (.num 3312) (.mul er001t5111 (.pow (.var 2) 5)))) (.mul (.num 280) (.mul er001t5003 (.pow (.var 2) 10)))
def er001t5155 : Expr 3 := .add er001t5153 (.mul er001t4962 (.pow (.var 2) 15))
def er001t5165 : Expr 2 := .add (.sub (.neg (.mul (.num 98496) (.mul (.pow (.var 0) 9) (.pow (.var 1) 4)))) (.mul (.num 6992) (.mul (.pow (.var 0) 6) (.pow (.var 1) 9)))) (.mul (.num 380) (.mul (.pow (.var 0) 3) (.pow (.var 1) 14)))
def er001t5167 : Expr 2 := .add er001t5165 (.pow (.var 1) 19)
def er001t5168 : Expr 2 := .mul (.pow (.neg (.num 1)) 12) er001t5167
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc0 : (Expr.sub er001t65 er001t66).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc1 : (Expr.sub er001t85 er001t98).test (hintsOfList [some [1,0,0],none,some [0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc2 : (Expr.sub er001t121 er001t142).test (hintsOfList [some [1,0,0],none,some [0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc3 : (Expr.sub er001t174 er001t251).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc4 : (Expr.sub er001t276 er001t327).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc5 : (Expr.sub er001t452 er001t453).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc6 : (Expr.sub er001t501 er001t504).test (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc7 : (Expr.sub er001t505 er001t510).test (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc8 : (Expr.sub er001t511 er001t514).test (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc9 : (Expr.sub er001t515 er001t519).test (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc10 : (Expr.sub er001t551 er001t580).test (hintsOfList [none,some [1,1,0,0],none,some [8,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc11 : (Expr.sub er001t581 er001t587).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc12 : (Expr.sub er001t581 er001t590).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc13 : (Expr.sub er001t593 er001t598).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc14 : (Expr.sub er001t599 er001t603).test (hintsOfList [none,some [1,1,0,0],none,some [0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc15 : (Expr.sub er001t656 er001t701).test (hintsOfList [none,none,some [0,1,1,0],some [1,0,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc16 : (Expr.sub er001t97 er001t703).test (hintsOfList [some [1,0,0],none,some [0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc17 : (Expr.sub er001t742 er001t764).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc18 : (Expr.sub er001t801 er001t832).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc19 : (Expr.sub er001t876 er001t914).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc20 : (Expr.sub er001t963 er001t1006).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc21 : (Expr.sub er001t1054 er001t1100).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc22 : (Expr.sub er001t1157 er001t1205).test (hintsOfList [some [1,0,0,0,0],none,none,some [0,0,1,1,0],some [0,1,0,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc23 : (Expr.sub er001t1241 er001t1243).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc24 : (Expr.sub er001t1270 er001t1272).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc25 : (Expr.sub er001t1296 er001t1298).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc26 : (Expr.sub er001t1319 er001t1321).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc27 : (Expr.sub er001t1339 er001t1341).test (hintsOfList [some [1,0,0,0,0],none,some [0,1,1,0,0],none,some [0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc28 : (Expr.sub er001t85 er001t98).test (hintsOfList [some [1,0,0],none,some [0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc29 : (Expr.sub er001t1365 er001t1389).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc30 : (Expr.sub er001t1418 er001t1443).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc31 : (Expr.sub er001t1479 er001t1514).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc32 : (Expr.sub er001t1555 er001t1599).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc33 : (Expr.sub er001t1643 er001t1693).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc34 : (Expr.sub er001t1740 er001t1805).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc35 : (Expr.sub er001t1849 er001t1898).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc36 : (Expr.sub er001t1939 er001t1990).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc37 : (Expr.sub er001t2026 er001t2076).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc38 : (Expr.sub er001t2105 er001t2157).test (hintsOfList [none,none,some [1,1,1,0,0],none,some [0,-1,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc39 : (Expr.sub er001t2187 er001t2526).test (hintsOfList [none,none,none,some [0,1,1,1,0],some [1,0,-1,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc40 : (Expr.sub er001t2541 er001t2780).test (hintsOfList [none,none,none,some [1,1,1,1,0],some [1,0,1,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc41 : (Expr.sub er001t2817 er001t66).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc42 : (Expr.sub er001t2854 er001t2855).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc43 : (Expr.sub er001t2899 er001t2901).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc44 : (Expr.sub er001t2950 er001t2954).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc45 : (Expr.sub er001t3002 er001t3006).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc46 : (Expr.sub er001t3057 er001t3064).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc47 : (Expr.sub er001t3108 er001t3112).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc48 : (Expr.sub er001t3153 er001t3161).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc49 : (Expr.sub er001t3197 er001t3205).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc50 : (Expr.sub er001t3234 er001t3241).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc51 : (Expr.sub er001t3262 er001t3269).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc52 : (Expr.sub er001t3276 er001t3288).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc53 : (Expr.sub er001t3333 er001t3349).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc54 : (Expr.sub er001t3378 er001t3387).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc55 : (Expr.sub er001t3423 er001t3425).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc56 : (Expr.sub er001t3466 er001t3483).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc57 : (Expr.sub er001t3527 er001t3534).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc58 : (Expr.sub er001t3581 er001t3592).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc59 : (Expr.sub er001t3651 er001t3658).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc60 : (Expr.sub er001t3685 er001t3697).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc61 : (Expr.sub er001t3721 er001t3734).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc62 : (Expr.sub er001t3755 er001t3769).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc63 : (Expr.sub er001t3787 er001t3802).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc64 : (Expr.sub er001t3811 er001t3828).test (hintsOfList [none,some [1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc65 : (Expr.sub er001t4421 er001t4438).test (hintsOfList [none,none,none,some [1,1,1,1,0,0],some [-1,-1,0,0,1,0],some [1,1,0,0,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc66 : (Expr.sub er001t4893 er001t4927).test (hintsOfList [none,some [1,1,0,0,0,0],none,some [-1,0,1,1,0,0],none,some [1,0,0,0,1,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc67 : (Expr.sub er001t4932 er001t4931).test (hintsOfList [some [1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc68 : (Expr.sub er001t4937 er001t4936).test (hintsOfList []) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc69 : (Expr.sub er001t4942 er001t4941).test (hintsOfList [some [1,0],some [0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc70 : (Expr.sub er001t4945 er001t4948).test (hintsOfList [some [1,0],some [0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc71 : (Expr.sub er001t4953 er001t4952).test (hintsOfList [some [1,0],some [0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc72 : (Expr.sub er001t4961 er001t4966).test (hintsOfList [some [1,0,0],some [0,1,0],some [0,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc73 : (Expr.sub er001t4972 er001t4971).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc74 : (Expr.sub er001t4979 er001t4982).test (hintsOfList [some [1,0,0],some [0,1,0],some [0,0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc75 : (Expr.sub er001t4990 er001t4989).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc76 : (Expr.sub er001t5002 er001t5009).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc77 : (Expr.sub er001t5016 er001t5015).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc78 : (Expr.sub er001t5027 er001t5033).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc79 : (Expr.sub er001t5043 er001t5042).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc80 : (Expr.sub er001t4932 er001t4931).test (hintsOfList [some [1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc81 : (Expr.sub er001t5046 er001t5048).test (hintsOfList [some [1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc82 : (Expr.sub er001t5052 er001t5051).test (hintsOfList [some [1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc83 : (Expr.sub er001t5054 er001t5055).test (hintsOfList [some [1,0],some [0,1]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc84 : (Expr.sub er001t5059 er001t5058).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc85 : (Expr.sub er001t5064 er001t5067).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc86 : (Expr.sub er001t5075 er001t5074).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc87 : (Expr.sub er001t5083 er001t5087).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc88 : (Expr.sub er001t5096 er001t5095).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc89 : (Expr.sub er001t5110 er001t5118).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc90 : (Expr.sub er001t5129 er001t5128).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc91 : (Expr.sub er001t5144 er001t5155).test (hintsOfList [some [1,0,0],none,some [0,5,3]]) = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem er001tc92 : (Expr.sub er001t5168 er001t5167).test (hintsOfList [none,some [5,3]]) = 0 := by decide +kernel
end OAI.NumberTheory.Beal.Tactic.PackedRing
