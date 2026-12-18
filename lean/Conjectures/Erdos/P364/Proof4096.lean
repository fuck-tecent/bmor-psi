import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice4096.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4096 : Screened 4096 4102 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4102 : Screened 4102 4103 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4103 : Screened 4103 4115 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4115 : Screened 4115 4123 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4123 : Screened 4123 4130 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4130 : Screened 4130 4138 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4138 : Screened 4138 4142 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4142 : Screened 4142 4147 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4147 : Screened 4147 4157 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4157 : Screened 4157 4166 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4166 : Screened 4166 4178 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4178 : Screened 4178 4186 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4186 : Screened 4186 4193 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4193 : Screened 4193 4201 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4201 : Screened 4201 4210 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4210 : Screened 4210 4217 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4217 : Screened 4217 4223 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4223 : Screened 4223 4237 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4237 : Screened 4237 4243 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4243 : Screened 4243 4253 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4253 : Screened 4253 4261 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4261 : Screened 4261 4270 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4270 : Screened 4270 4274 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4274 : Screened 4274 4282 :=
  screenPass (by decide +kernel)

theorem slice4096 : Screened 4096 4282 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment4096 (Screened.join segment4102 segment4103)) (Screened.join segment4115 (Screened.join segment4123 segment4130))) (Screened.join (Screened.join segment4138 (Screened.join segment4142 segment4147)) (Screened.join segment4157 (Screened.join segment4166 segment4178)))) (Screened.join (Screened.join (Screened.join segment4186 (Screened.join segment4193 segment4201)) (Screened.join segment4210 (Screened.join segment4217 segment4223))) (Screened.join (Screened.join segment4237 (Screened.join segment4243 segment4253)) (Screened.join segment4261 (Screened.join segment4270 segment4274)))))

end BealWork.Sieve
end

/- Slice4282.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4282 : Screened 4282 4290 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4290 : Screened 4290 4298 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4298 : Screened 4298 4303 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4303 : Screened 4303 4310 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4310 : Screened 4310 4318 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4318 : Screened 4318 4322 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4322 : Screened 4322 4331 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4331 : Screened 4331 4342 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4342 : Screened 4342 4349 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4349 : Screened 4349 4358 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4358 : Screened 4358 4367 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4367 : Screened 4367 4378 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4378 : Screened 4378 4386 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4386 : Screened 4386 4397 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4397 : Screened 4397 4405 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4405 : Screened 4405 4417 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4417 : Screened 4417 4427 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4427 : Screened 4427 4435 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4435 : Screened 4435 4442 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4442 : Screened 4442 4453 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4453 : Screened 4453 4463 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4463 : Screened 4463 4474 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4474 : Screened 4474 4485 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4485 : Screened 4485 4494 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4494 : Screened 4494 4502 :=
  screenPass (by decide +kernel)

theorem slice4282 : Screened 4282 4502 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment4282 (Screened.join segment4290 segment4298)) (Screened.join segment4303 (Screened.join segment4310 segment4318))) (Screened.join (Screened.join segment4322 (Screened.join segment4331 segment4342)) (Screened.join segment4349 (Screened.join segment4358 segment4367)))) (Screened.join (Screened.join (Screened.join segment4378 (Screened.join segment4386 segment4397)) (Screened.join segment4405 (Screened.join segment4417 segment4427))) (Screened.join (Screened.join segment4435 (Screened.join segment4442 segment4453)) (Screened.join (Screened.join segment4463 segment4474) (Screened.join segment4485 segment4494)))))

end BealWork.Sieve
end

/- Slice4502.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4502 : Screened 4502 4510 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4510 : Screened 4510 4517 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4517 : Screened 4517 4522 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4522 : Screened 4522 4529 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4529 : Screened 4529 4538 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4538 : Screened 4538 4549 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4549 : Screened 4549 4562 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4562 : Screened 4562 4570 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4570 : Screened 4570 4578 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4578 : Screened 4578 4586 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4586 : Screened 4586 4602 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4602 : Screened 4602 4613 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4613 : Screened 4613 4622 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4622 : Screened 4622 4630 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4630 : Screened 4630 4637 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4637 : Screened 4637 4646 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4646 : Screened 4646 4663 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4663 : Screened 4663 4677 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4677 : Screened 4677 4685 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4685 : Screened 4685 4697 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4697 : Screened 4697 4710 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4710 : Screened 4710 4722 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4722 : Screened 4722 4733 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4733 : Screened 4733 4742 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4742 : Screened 4742 4759 :=
  screenPass (by decide +kernel)

theorem slice4502 : Screened 4502 4759 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment4502 (Screened.join segment4510 segment4517)) (Screened.join segment4522 (Screened.join segment4529 segment4538))) (Screened.join (Screened.join segment4549 (Screened.join segment4562 segment4570)) (Screened.join segment4578 (Screened.join segment4586 segment4602)))) (Screened.join (Screened.join (Screened.join segment4613 (Screened.join segment4622 segment4630)) (Screened.join segment4637 (Screened.join segment4646 segment4663))) (Screened.join (Screened.join segment4677 (Screened.join segment4685 segment4697)) (Screened.join (Screened.join segment4710 segment4722) (Screened.join segment4733 segment4742)))))

end BealWork.Sieve
end

/- Slice4759.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4759 : Screened 4759 4773 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4773 : Screened 4773 4785 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4785 : Screened 4785 4795 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4795 : Screened 4795 4811 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4811 : Screened 4811 4823 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4823 : Screened 4823 4838 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4838 : Screened 4838 4854 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4854 : Screened 4854 4862 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4862 : Screened 4862 4870 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4870 : Screened 4870 4882 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4882 : Screened 4882 4890 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4890 : Screened 4890 4903 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4903 : Screened 4903 4918 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4918 : Screened 4918 4930 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4930 : Screened 4930 4942 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4942 : Screened 4942 4954 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4954 : Screened 4954 4967 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4967 : Screened 4967 4979 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4979 : Screened 4979 4993 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment4993 : Screened 4993 5005 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5005 : Screened 5005 5018 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5018 : Screened 5018 5030 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5030 : Screened 5030 5039 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5039 : Screened 5039 5062 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5062 : Screened 5062 5078 :=
  screenPass (by decide +kernel)

theorem slice4759 : Screened 4759 5078 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment4759 (Screened.join segment4773 segment4785)) (Screened.join segment4795 (Screened.join segment4811 segment4823))) (Screened.join (Screened.join segment4838 (Screened.join segment4854 segment4862)) (Screened.join segment4870 (Screened.join segment4882 segment4890)))) (Screened.join (Screened.join (Screened.join segment4903 (Screened.join segment4918 segment4930)) (Screened.join segment4942 (Screened.join segment4954 segment4967))) (Screened.join (Screened.join segment4979 (Screened.join segment4993 segment5005)) (Screened.join (Screened.join segment5018 segment5030) (Screened.join segment5039 segment5062)))))

end BealWork.Sieve
end
