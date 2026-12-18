import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice3418.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3418 : Screened 3418 3422 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3422 : Screened 3422 3427 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3427 : Screened 3427 3434 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3434 : Screened 3434 3439 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3439 : Screened 3439 3443 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3443 : Screened 3443 3449 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3449 : Screened 3449 3457 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3457 : Screened 3457 3458 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3458 : Screened 3458 3459 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3459 : Screened 3459 3467 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3467 : Screened 3467 3473 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3473 : Screened 3473 3478 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3478 : Screened 3478 3479 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3479 : Screened 3479 3485 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3485 : Screened 3485 3490 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3490 : Screened 3490 3493 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3493 : Screened 3493 3498 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3498 : Screened 3498 3502 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3502 : Screened 3502 3503 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3503 : Screened 3503 3511 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3511 : Screened 3511 3517 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3517 : Screened 3517 3521 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3521 : Screened 3521 3527 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3527 : Screened 3527 3530 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3530 : Screened 3530 3533 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3533 : Screened 3533 3538 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3538 : Screened 3538 3541 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3541 : Screened 3541 3542 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3542 : Screened 3542 3543 :=
  screenPass (by decide +kernel)

theorem slice3418 : Screened 3418 3543 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3418 (Screened.join segment3422 segment3427)) (Screened.join (Screened.join segment3434 segment3439) (Screened.join segment3443 segment3449))) (Screened.join (Screened.join segment3457 (Screened.join segment3458 segment3459)) (Screened.join (Screened.join segment3467 segment3473) (Screened.join segment3478 segment3479)))) (Screened.join (Screened.join (Screened.join segment3485 (Screened.join segment3490 segment3493)) (Screened.join (Screened.join segment3498 segment3502) (Screened.join segment3503 segment3511))) (Screened.join (Screened.join (Screened.join segment3517 segment3521) (Screened.join segment3527 segment3530)) (Screened.join (Screened.join segment3533 segment3538) (Screened.join segment3541 segment3542)))))

end BealWork.Sieve
end

/- Slice3543.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3543 : Screened 3543 3553 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3553 : Screened 3553 3558 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3558 : Screened 3558 3563 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3563 : Screened 3563 3569 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3569 : Screened 3569 3578 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3578 : Screened 3578 3585 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3585 : Screened 3585 3590 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3590 : Screened 3590 3593 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3593 : Screened 3593 3598 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3598 : Screened 3598 3602 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3602 : Screened 3602 3607 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3607 : Screened 3607 3614 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3614 : Screened 3614 3622 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3622 : Screened 3622 3629 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3629 : Screened 3629 3637 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3637 : Screened 3637 3641 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3641 : Screened 3641 3647 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3647 : Screened 3647 3657 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3657 : Screened 3657 3661 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3661 : Screened 3661 3665 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3665 : Screened 3665 3671 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3671 : Screened 3671 3678 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3678 : Screened 3678 3683 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3683 : Screened 3683 3689 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3689 : Screened 3689 3697 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3697 : Screened 3697 3707 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3707 : Screened 3707 3710 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3710 : Screened 3710 3713 :=
  screenPass (by decide +kernel)

theorem slice3543 : Screened 3543 3713 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3543 (Screened.join segment3553 segment3558)) (Screened.join (Screened.join segment3563 segment3569) (Screened.join segment3578 segment3585))) (Screened.join (Screened.join segment3590 (Screened.join segment3593 segment3598)) (Screened.join (Screened.join segment3602 segment3607) (Screened.join segment3614 segment3622)))) (Screened.join (Screened.join (Screened.join segment3629 (Screened.join segment3637 segment3641)) (Screened.join (Screened.join segment3647 segment3657) (Screened.join segment3661 segment3665))) (Screened.join (Screened.join segment3671 (Screened.join segment3678 segment3683)) (Screened.join (Screened.join segment3689 segment3697) (Screened.join segment3707 segment3710)))))

end BealWork.Sieve
end

/- Slice3713.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3713 : Screened 3713 3722 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3722 : Screened 3722 3730 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3730 : Screened 3730 3734 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3734 : Screened 3734 3742 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3742 : Screened 3742 3745 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3745 : Screened 3745 3755 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3755 : Screened 3755 3763 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3763 : Screened 3763 3770 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3770 : Screened 3770 3778 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3778 : Screened 3778 3782 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3782 : Screened 3782 3787 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3787 : Screened 3787 3793 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3793 : Screened 3793 3802 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3802 : Screened 3802 3805 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3805 : Screened 3805 3814 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3814 : Screened 3814 3818 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3818 : Screened 3818 3827 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3827 : Screened 3827 3830 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3830 : Screened 3830 3833 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3833 : Screened 3833 3838 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3838 : Screened 3838 3842 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3842 : Screened 3842 3846 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3846 : Screened 3846 3857 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3857 : Screened 3857 3863 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3863 : Screened 3863 3874 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3874 : Screened 3874 3882 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3882 : Screened 3882 3890 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3890 : Screened 3890 3898 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3898 : Screened 3898 3902 :=
  screenPass (by decide +kernel)

theorem slice3713 : Screened 3713 3902 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3713 (Screened.join segment3722 segment3730)) (Screened.join (Screened.join segment3734 segment3742) (Screened.join segment3745 segment3755))) (Screened.join (Screened.join segment3763 (Screened.join segment3770 segment3778)) (Screened.join (Screened.join segment3782 segment3787) (Screened.join segment3793 segment3802)))) (Screened.join (Screened.join (Screened.join segment3805 (Screened.join segment3814 segment3818)) (Screened.join (Screened.join segment3827 segment3830) (Screened.join segment3833 segment3838))) (Screened.join (Screened.join (Screened.join segment3842 segment3846) (Screened.join segment3857 segment3863)) (Screened.join (Screened.join segment3874 segment3882) (Screened.join segment3890 segment3898)))))

end BealWork.Sieve
end

/- Slice3902.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3902 : Screened 3902 3907 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3907 : Screened 3907 3913 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3913 : Screened 3913 3922 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3922 : Screened 3922 3929 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3929 : Screened 3929 3937 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3937 : Screened 3937 3943 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3943 : Screened 3943 3955 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3955 : Screened 3955 3959 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3959 : Screened 3959 3967 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3967 : Screened 3967 3973 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3973 : Screened 3973 3982 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3982 : Screened 3982 3985 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3985 : Screened 3985 3994 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3994 : Screened 3994 3998 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3998 : Screened 3998 4003 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4003 : Screened 4003 4010 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4010 : Screened 4010 4015 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4015 : Screened 4015 4022 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4022 : Screened 4022 4030 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4030 : Screened 4030 4037 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4037 : Screened 4037 4043 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4043 : Screened 4043 4054 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4054 : Screened 4054 4058 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4058 : Screened 4058 4063 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4063 : Screened 4063 4070 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4070 : Screened 4070 4078 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4078 : Screened 4078 4083 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4083 : Screened 4083 4090 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4090 : Screened 4090 4096 :=
  screenPass (by decide +kernel)

theorem slice3902 : Screened 3902 4096 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment3902 (Screened.join segment3907 segment3913)) (Screened.join (Screened.join segment3922 segment3929) (Screened.join segment3937 segment3943))) (Screened.join (Screened.join segment3955 (Screened.join segment3959 segment3967)) (Screened.join (Screened.join segment3973 segment3982) (Screened.join segment3985 segment3994)))) (Screened.join (Screened.join (Screened.join segment3998 (Screened.join segment4003 segment4010)) (Screened.join (Screened.join segment4015 segment4022) (Screened.join segment4030 segment4037))) (Screened.join (Screened.join (Screened.join segment4043 segment4054) (Screened.join segment4058 segment4063)) (Screened.join (Screened.join segment4070 segment4078) (Screened.join segment4083 segment4090)))))

end BealWork.Sieve
end
