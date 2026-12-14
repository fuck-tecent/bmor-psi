import Conjectures.Erdos.P1017.Final09
import Conjectures.Erdos.P1017.Cover1
import Conjectures.Erdos.P1017.Cover2
import Conjectures.Erdos.P1017.Cover3
import Conjectures.Erdos.P1017.Cover4
import Conjectures.Erdos.P1017.Cover5
import Conjectures.Erdos.P1017.Cover6

/-
Erdős 1017. The proof and the piecewise benchmark are due to Plasma AI.
https://github.com/plasma-ai/erdos-1017/tree/cf0e7c8e9f8da1a295e0e98ed819802abb80ad48
Apache-2.0, see LICENSE at the root of this repository.

Graphon portions by Cameron Freer, copyright (c) 2026 Cameron Freer.
https://github.com/cameronfreer/graphon/tree/9f7be59fa754d260a544b4cfd83d6a5b94f7552e
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
All these portions are licensed under the Apache License, Version 2.0.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, the software is
distributed on an AS IS basis, without warranties or conditions of any kind.
See the License for the specific language governing permissions and limitations.

Adaptation for the frozen statement. Ported to v4.36.0, reorganized into
bounded modules, adjusted measure theory arguments, and split the Bernstein
tensors by their first index. Repeated finite trees share definitions. The
same cover checker handles every leaf and the kernel checks all identities.
The last step restricts the uniform estimate to the dense range.
-/

-- Reassemble the independently checked subdivisions.
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t4116 : cover 66 (IBox.mk 4 4 1 4 3 3 6 3) = true :=
  cover_of_split t4068 t4115
theorem t4117 : cover 67 (IBox.mk 4 4 0 3 3 3 6 3) = true :=
  cover_of_split t4057 t4116
theorem t4169 : cover 68 (IBox.mk 2 3 0 3 3 3 6 3) = true :=
  cover_of_split t4117 t4168
theorem t4171 : cover 69 (IBox.mk 2 3 0 3 3 3 3 2) = true :=
  cover_of_split t4169 t4170
theorem t4172 : cover 70 (IBox.mk 2 3 0 3 1 2 3 2) = true :=
  cover_of_split t4054 t4171
theorem t4272 : cover 71 (IBox.mk 2 3 0 2 1 2 3 2) = true :=
  cover_of_split t4172 t4271
theorem t4402 : cover 72 (IBox.mk 1 2 0 2 1 2 3 2) = true :=
  cover_of_split t4272 t4401
theorem t4403 : cover 73 (IBox.mk 1 2 0 2 1 2 1 1) = true :=
  cover_of_split t4045 t4402
theorem t4404 : cover 74 (IBox.mk 1 2 0 2 0 1 1 1) = true :=
  cover_of_split t1598 t4403
theorem t4790 : cover 75 (IBox.mk 1 2 0 1 0 1 1 1) = true :=
  cover_of_split t4404 t4789
theorem t4791 : cover 76 (IBox.mk 0 1 0 1 0 1 1 1) = true :=
  cover_of_split t1289 t4790
theorem t4792 : cover 77 (IBox.mk 0 1 0 1 0 1 0 0) = true :=
  cover_of_split t88 t4791
theorem t8329 : cover 67 (IBox.mk 7 4 0 3 5 3 6 3) = true :=
  cover_of_split t8293 t8328
theorem t8330 : cover 68 (IBox.mk 3 3 0 3 5 3 6 3) = true :=
  cover_of_split t8278 t8329
theorem t8332 : cover 69 (IBox.mk 3 3 0 3 5 3 3 2) = true :=
  cover_of_split t8330 t8331
theorem t8333 : cover 70 (IBox.mk 3 3 0 3 2 2 3 2) = true :=
  cover_of_split t8219 t8332
theorem t8633 : cover 71 (IBox.mk 3 3 0 2 2 2 3 2) = true :=
  cover_of_split t8333 t8632
theorem t8634 : cover 72 (IBox.mk 1 2 0 2 2 2 3 2) = true :=
  cover_of_split t8090 t8633
theorem t8635 : cover 73 (IBox.mk 1 2 0 2 2 2 1 1) = true :=
  cover_of_split t7293 t8634
theorem t9097 : cover 74 (IBox.mk 1 2 0 2 1 1 1 1) = true :=
  cover_of_split t8635 t9096
theorem t9397 : cover 75 (IBox.mk 1 2 0 1 1 1 1 1) = true :=
  cover_of_split t9097 t9396
theorem t9398 : cover 76 (IBox.mk 0 1 0 1 1 1 1 1) = true :=
  cover_of_split t7028 t9397
theorem t9399 : cover 77 (IBox.mk 0 1 0 1 1 1 0 0) = true :=
  cover_of_split t4805 t9398
theorem t9400 : cover 78 (IBox.mk 0 1 0 1 0 0 0 0) = true :=
  cover_of_split t4792 t9399
theorem t9436 : cover 79 (IBox.mk 0 1 0 0 0 0 0 0) = true :=
  cover_of_split t9400 t9435
theorem t12455 : cover 62 (IBox.mk 22 5 4 5 4 4 10 4) = true :=
  cover_of_split t12429 t12454
theorem t12509 : cover 63 (IBox.mk 22 5 2 4 4 4 10 4) = true :=
  cover_of_split t12455 t12508
theorem t12625 : cover 64 (IBox.mk 11 4 2 4 4 4 10 4) = true :=
  cover_of_split t12509 t12624
theorem t12633 : cover 65 (IBox.mk 11 4 2 4 4 4 5 3) = true :=
  cover_of_split t12625 t12632
theorem t12817 : cover 66 (IBox.mk 11 4 2 4 2 3 5 3) = true :=
  cover_of_split t12633 t12816
theorem t12975 : cover 67 (IBox.mk 11 4 1 3 2 3 5 3) = true :=
  cover_of_split t12817 t12974
theorem t12976 : cover 68 (IBox.mk 5 3 1 3 2 3 5 3) = true :=
  cover_of_split t12402 t12975
theorem t12977 : cover 69 (IBox.mk 5 3 1 3 2 3 2 2) = true :=
  cover_of_split t11911 t12976
theorem t13511 : cover 70 (IBox.mk 5 3 1 3 1 2 2 2) = true :=
  cover_of_split t12977 t13510
theorem t13512 : cover 71 (IBox.mk 5 3 0 2 1 2 2 2) = true :=
  cover_of_split t11784 t13511
theorem t13513 : cover 72 (IBox.mk 2 2 0 2 1 2 2 2) = true :=
  cover_of_split t11549 t13512
theorem t13603 : cover 73 (IBox.mk 2 2 0 2 1 2 1 1) = true :=
  cover_of_split t13513 t13602
theorem t13604 : cover 74 (IBox.mk 2 2 0 2 0 1 1 1) = true :=
  cover_of_split t9906 t13603
theorem t14172 : cover 75 (IBox.mk 2 2 0 1 0 1 1 1) = true :=
  cover_of_split t13604 t14171
theorem t16575 : cover 63 (IBox.mk 26 5 2 4 6 4 11 4) = true :=
  cover_of_split t16549 t16574
theorem t16627 : cover 64 (IBox.mk 13 4 2 4 6 4 11 4) = true :=
  cover_of_split t16575 t16626
theorem t16628 : cover 65 (IBox.mk 13 4 2 4 6 4 5 3) = true :=
  cover_of_split t16526 t16627
theorem t16682 : cover 66 (IBox.mk 13 4 2 4 3 3 5 3) = true :=
  cover_of_split t16628 t16681
theorem t16778 : cover 67 (IBox.mk 13 4 1 3 3 3 5 3) = true :=
  cover_of_split t16682 t16777
theorem t16779 : cover 68 (IBox.mk 6 3 1 3 3 3 5 3) = true :=
  cover_of_split t16493 t16778
theorem t16780 : cover 69 (IBox.mk 6 3 1 3 3 3 2 2) = true :=
  cover_of_split t16224 t16779
theorem t16781 : cover 70 (IBox.mk 6 3 1 3 1 2 2 2) = true :=
  cover_of_split t16203 t16780
theorem t16782 : cover 71 (IBox.mk 6 3 0 2 1 2 2 2) = true :=
  cover_of_split t14414 t16781
theorem t20220 : cover 72 (IBox.mk 3 2 0 2 1 2 2 2) = true :=
  cover_of_split t16782 t20219
theorem t20252 : cover 73 (IBox.mk 3 2 0 2 1 2 1 1) = true :=
  cover_of_split t20220 t20251
theorem t20253 : cover 74 (IBox.mk 3 2 0 2 0 1 1 1) = true :=
  cover_of_split t14225 t20252
theorem t20715 : cover 67 (IBox.mk 15 4 2 3 2 3 4 3) = true :=
  cover_of_split t20695 t20714
theorem t20716 : cover 68 (IBox.mk 7 3 2 3 2 3 4 3) = true :=
  cover_of_split t20656 t20715
theorem t20860 : cover 69 (IBox.mk 7 3 2 3 2 3 2 2) = true :=
  cover_of_split t20716 t20859
theorem t20996 : cover 70 (IBox.mk 7 3 2 3 1 2 2 2) = true :=
  cover_of_split t20860 t20995
theorem t21086 : cover 71 (IBox.mk 7 3 1 2 1 2 2 2) = true :=
  cover_of_split t20996 t21085
theorem t21087 : cover 72 (IBox.mk 3 2 1 2 1 2 2 2) = true :=
  cover_of_split t20611 t21086
theorem t21091 : cover 73 (IBox.mk 3 2 1 2 1 2 1 1) = true :=
  cover_of_split t21087 t21090
theorem t21092 : cover 74 (IBox.mk 3 2 1 2 0 1 1 1) = true :=
  cover_of_split t20254 t21091
theorem t21093 : cover 75 (IBox.mk 3 2 0 1 0 1 1 1) = true :=
  cover_of_split t20253 t21092
theorem t21094 : cover 76 (IBox.mk 1 1 0 1 0 1 1 1) = true :=
  cover_of_split t14172 t21093
theorem t21095 : cover 77 (IBox.mk 1 1 0 1 0 1 0 0) = true :=
  cover_of_split t9649 t21094
theorem t23467 : cover 78 (IBox.mk 1 1 0 1 0 0 0 0) = true :=
  cover_of_split t21095 t23466
theorem t23761 : cover 79 (IBox.mk 1 1 0 0 0 0 0 0) = true :=
  cover_of_split t23467 t23760
theorem t23762 : cover 80 (IBox.mk 0 0 0 0 0 0 0 0) = true :=
  cover_of_split t9436 t23761
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem cover_root : cover 80 IBox.root = true := Cov.t23762
end Erdos1017.MiddleE2LargeUniversal.FixedPoint

-- FinalAssembly
section
noncomputable section
open Set
namespace Erdos1017
theorem densityLimit_le_benchmark (d : ℝ) (hd : d ∈ Icc (0 : ℝ) (1 / 2)) :
    FractionalGraph.densityLimit d ≤ benchmark d :=
  densityLimit_le_benchmark_of_cover MiddleE2LargeUniversal.FixedPoint.cover_root d hd
theorem uniform_asymptotic_proved : UniformAsymptotic :=
  uniformAsymptotic_of_cover MiddleE2LargeUniversal.FixedPoint.cover_root
end Erdos1017
end
end

-- Solution
section
namespace Erdos1017
theorem uniform_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, k ≤ n.choose 2 →
        |(f n k : ℝ) / (n : ℝ) ^ 2 - benchmark ((k : ℝ) / (n : ℝ) ^ 2)| < ε :=
  uniform_asymptotic_proved
end Erdos1017
end

set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.P1017 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let partition {V : Type} (G : SimpleGraph V) (P : Finset (Finset V)) :=
  (∀ S ∈ P, 2 ≤ S.card ∧ G.IsClique (S : Set V)) ∧
  ∀ u v : V, G.Adj u v → ∃! S, S ∈ P ∧ u ∈ S ∧ v ∈ S;
let f (n k : ℕ) := sInf {m : ℕ | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k →
  ∃ P : Finset (Finset (Fin n)), partition G P ∧ P.card ≤ m};
let splitIndex (r : ℝ) : ℕ := max 1 ⌈(1 - r) / r⌉₊;
let splitValue (r : ℝ) : ℝ :=
  if r = 0 then 0 else
    let j : ℝ := splitIndex r
    (-(2 * j + 1) * r ^ 2 + 2 * (j + 1) * r - 1) / (j * (j + 1));
let sigmaZero : ℝ := (3 + Real.sqrt 21) / 6;
let epsilonStar : ℝ := (51 - 9 * Real.sqrt 21) / 100;
let mixedDenominator (s : ℝ) : ℝ := s ^ 2 + 8 * s + 2;
let mixedDensity (s : ℝ) : ℝ :=
  (2 + 16 * s + 33 * s ^ 2 - 15 * s ^ 4) / (2 * mixedDenominator s ^ 2);
let mixedValue (s : ℝ) : ℝ :=
  (6 + 46 * s + 85 * s ^ 2 - 16 * s ^ 3 - 16 * s ^ 4) /
    (6 * mixedDenominator s ^ 2);
let mixedRootPolynomial (s : ℝ) : ℝ := 29 * s ^ 3 - 16 * s ^ 2 - 14 * s - 2;
let sigmaD : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc 1 (11 / 10) ∧ mixedRootPolynomial s = 0};
let epsilonD : ℝ := mixedDensity sigmaD;
let mixedInverse (e : ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc sigmaD sigmaZero ∧ mixedDensity s = e};
let mixedCurve (e : ℝ) : ℝ :=
  if e ≤ epsilonStar then splitValue (Real.sqrt (2 * e))
  else if e ≤ epsilonD then mixedValue (mixedInverse e)
  else e;
let twoHeadDenominator (z : ℝ) : ℝ := z ^ 2 + z - 1;
let twoHeadDensity (z : ℝ) : ℝ :=
  z ^ 2 * (13 * z ^ 2 - 16 * z + 5) / (16 * twoHeadDenominator z ^ 2);
let twoHeadValue (z : ℝ) : ℝ :=
  twoHeadDensity z + (3 * z - 2) ^ 2 * (1 - z) * (3 * z - 1) /
    (24 * twoHeadDenominator z ^ 2);
let twoHeadRootPolynomial (z : ℝ) : ℝ :=
  -95 * z ^ 4 + 18 * z ^ 3 + 193 * z ^ 2 - 168 * z + 40;
let zC : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (3 / 4) (4 / 5) ∧ twoHeadRootPolynomial z = 0};
let epsilonC : ℝ := twoHeadDensity zC;
let twoHeadInverse (e : ℝ) : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (2 / 3) zC ∧ twoHeadDensity z = e};
let twoHeadCurve (e : ℝ) : ℝ :=
  if e = 0 then 0
  else if e ≤ epsilonC then splitValue (Real.sqrt (2 * e))
  else twoHeadValue (twoHeadInverse e);
let benchmark (d : ℝ) : ℝ :=
  if d ≤ 1 / 4 then d
  else if d < 1 / 2 then
    max (mixedCurve (1 / 2 - d)) (twoHeadCurve (1 / 2 - d))
  else 0;
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n^2 < 4*k → k ≤ n.choose 2 →
  |(f n k : ℝ) / (n : ℝ)^2 - benchmark ((k : ℝ) / (n : ℝ)^2)| < ε
)) := by
  dsimp only
  intro ε he
  obtain ⟨N,hn⟩ := Erdos1017.uniform_asymptotic ε he
  filter_upwards [Filter.eventually_ge_atTop N] with n h
  intro k _ hk
  exact hn n h k hk
