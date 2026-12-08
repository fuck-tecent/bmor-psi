import Conjectures.Erdos.P1038.Part021

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
namespace Erdos1038
noncomputable section
theorem evalTaoCaseThreePotentialInterval_contains
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseThreePotentialInterval precision T = some R) :
    R.Contains (taoCaseThreePotential t) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseThreePotentialInterval, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogT : RatInterval.logDyadic? precision T with
      | none =>
          simp [evalTaoCaseThreePotentialInterval, hS, hlogT] at hEval
      | some logT =>
          cases hFM : evalTaoLogPrimitiveInterval precision
              (RatInterval.sub M T) with
          | none =>
              simp [evalTaoCaseThreePotentialInterval, hS, M,
                hlogT, hFM] at hEval
          | some FM =>
              let XA := RatInterval.sub (RatInterval.point (163 / 100)) T
              cases hFa : evalTaoLogPrimitiveInterval precision XA with
              | none =>
                  simp [evalTaoCaseThreePotentialInterval, hS,
                    hlogT, XA, hFa] at hEval
              | some Fa =>
                  let XB := RatInterval.sub
                    (RatInterval.point (1919 / 1000)) T
                  cases hFb : evalTaoLogPrimitiveInterval precision XB with
                  | none =>
                      simp [evalTaoCaseThreePotentialInterval, hS,
                        hlogT, XA, hFa, XB, hFb] at hEval
                  | some Fb =>
                      cases hAbsM : RatInterval.abs?
                          (RatInterval.sub M T) with
                      | none =>
                          simp [evalTaoCaseThreePotentialInterval, hS, M,
                            hlogT, hFM, XA, hFa, XB, hFb,
                            hAbsM] at hEval
                      | some absM =>
                          cases hLogM : RatInterval.logDyadic? precision absM with
                          | none =>
                              simp [evalTaoCaseThreePotentialInterval, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                          | some logM =>
                              simp [evalTaoCaseThreePotentialInterval, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                              subst R
                              have hSContains := RatInterval.fastSqrt_contains
                                (RatInterval.point_contains (2 : Rat)) hS
                              have hM : M.Contains taoUpperEdge := by
                                simpa only [M, taoUpperEdge,
                                  Rat.cast_ofNat] using!
                                  RatInterval.mul_contains
                                    (RatInterval.point_contains (2 : Rat))
                                    hSContains
                              have hMT := RatInterval.sub_contains hM hT
                              have hFMContains :=
                                evalTaoLogPrimitiveInterval_contains hMT hFM
                              have hA :
                                  (RatInterval.point (163 / 100)).Contains
                                    taoCaseThreeLeftA := by
                                simpa only [taoCaseThreeLeftA, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (163 / 100 : Rat)
                              have hB :
                                  (RatInterval.point (1919 / 1000)).Contains
                                    taoCaseThreeLeftB := by
                                simpa only [taoCaseThreeLeftB, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains
                                    (1919 / 1000 : Rat)
                              have hFaContains :=
                                evalTaoLogPrimitiveInterval_contains
                                  (RatInterval.sub_contains hA hT) hFa
                              have hFbContains :=
                                evalTaoLogPrimitiveInterval_contains
                                  (RatInterval.sub_contains hB hT) hFb
                              have hlogTContains :=
                                RatInterval.logDyadic_contains hT hlogT
                              have hlogMContains := RatInterval.logDyadic_contains
                                (RatInterval.abs_contains hMT hAbsM) hLogM
                              have hWeightA :
                                  (RatInterval.point
                                    (192829 / 1000000)).Contains
                                      taoCaseThreeA := by
                                simpa only [taoCaseThreeA, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains
                                    (192829 / 1000000 : Rat)
                              have hWeightB :
                                  (RatInterval.point (28 / 125)).Contains
                                    taoCaseThreeB := by
                                simpa only [taoCaseThreeB, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (28 / 125 : Rat)
                              have hWeightC :
                                  (RatInterval.point (31 / 200)).Contains
                                    taoCaseThreeC := by
                                simpa only [taoCaseThreeC, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (31 / 200 : Rat)
                              have hValue := RatInterval.sub_contains
                                (RatInterval.add_contains
                                  (RatInterval.add_contains
                                    (RatInterval.neg_contains hlogTContains)
                                    (RatInterval.mul_contains hWeightA
                                      (RatInterval.sub_contains hFMContains
                                        hFaContains)))
                                  (RatInterval.mul_contains hWeightB
                                    (RatInterval.sub_contains hFMContains
                                      hFbContains)))
                                (RatInterval.mul_contains hWeightC
                                  hlogMContains)
                              simpa only [taoCaseThreePotential] using! hValue
theorem taoCaseThreePotential_neg_of_interval_certificate
    {precision : Nat} {T : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hcert : ∃ R,
      evalTaoCaseThreePotentialInterval precision T = some R ∧ R.hi < 0) :
    taoCaseThreePotential t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := evalTaoCaseThreePotentialInterval_contains hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
def evalTaoCaseThreeDerivativeInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let invT ← RatInterval.inv? T
  let MT := RatInterval.sub M T
  let absM ← RatInterval.abs? MT
  let logM ← RatInterval.logDyadic? precision absM
  let absA ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (163 / 100)) T)
  let logA ← RatInterval.logDyadic? precision absA
  let absB ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (1919 / 1000)) T)
  let logB ← RatInterval.logDyadic? precision absB
  let invM ← RatInterval.inv? MT
  pure (RatInterval.add
    (RatInterval.add
      (RatInterval.add (RatInterval.neg invT)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub logM logA)))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub logM logB)))
    (RatInterval.mul (RatInterval.point (31 / 200)) invM))
theorem evalTaoCaseThreeDerivativeInterval_contains
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseThreeDerivativeInterval precision T = some R) :
    R.Contains (taoCaseThreePotentialDerivative t) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseThreeDerivativeInterval, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hInvT : RatInterval.inv? T with
      | none =>
          simp [evalTaoCaseThreeDerivativeInterval, hS, hInvT] at hEval
      | some invT =>
          let MT := RatInterval.sub M T
          cases hAbsM : RatInterval.abs? MT with
          | none =>
              simp [evalTaoCaseThreeDerivativeInterval, hS, M, MT,
                hInvT, hAbsM] at hEval
          | some absM =>
              cases hLogM : RatInterval.logDyadic? precision absM with
              | none =>
                  simp [evalTaoCaseThreeDerivativeInterval, hS, M, MT,
                    hInvT, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := RatInterval.sub
                    (RatInterval.point (163 / 100)) T
                  cases hAbsA : RatInterval.abs? XA with
                  | none =>
                      simp [evalTaoCaseThreeDerivativeInterval, hS,
                        hInvT, XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : RatInterval.logDyadic? precision absA with
                      | none =>
                          simp [evalTaoCaseThreeDerivativeInterval, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          let XB := RatInterval.sub
                            (RatInterval.point (1919 / 1000)) T
                          cases hAbsB : RatInterval.abs? XB with
                          | none =>
                              simp [evalTaoCaseThreeDerivativeInterval,
                                hS, hInvT, XA,
                                hAbsA, XB, hAbsB] at hEval
                          | some absB =>
                              cases hLogB : RatInterval.logDyadic? precision absB with
                              | none =>
                                  simp [evalTaoCaseThreeDerivativeInterval,
                                    hS, hInvT, XA,
                                    hAbsA, XB, hAbsB,
                                    hLogB] at hEval
                              | some logB =>
                                  cases hInvM : RatInterval.inv? MT with
                                  | none =>
                                      simp [evalTaoCaseThreeDerivativeInterval,
                                        hS, M, MT, hInvT, hAbsM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                  | some invM =>
                                      simp [evalTaoCaseThreeDerivativeInterval,
                                        hS, M, MT, hInvT, hAbsM, hLogM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                      subst R
                                      have hSContains :=
                                        RatInterval.fastSqrt_contains
                                          (RatInterval.point_contains
                                            (2 : Rat)) hS
                                      have hM : M.Contains taoUpperEdge := by
                                        simpa only [M, taoUpperEdge,
                                          Rat.cast_ofNat] using!
                                          RatInterval.mul_contains
                                            (RatInterval.point_contains
                                              (2 : Rat)) hSContains
                                      have hMT := RatInterval.sub_contains hM hT
                                      have hA :
                                          (RatInterval.point (163 / 100)).Contains
                                            taoCaseThreeLeftA := by
                                        simpa only [taoCaseThreeLeftA,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (163 / 100 : Rat)
                                      have hB :
                                          (RatInterval.point
                                            (1919 / 1000)).Contains
                                              taoCaseThreeLeftB := by
                                        simpa only [taoCaseThreeLeftB,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (1919 / 1000 : Rat)
                                      have hlogMContains :=
                                        RatInterval.logDyadic_contains
                                          (RatInterval.abs_contains hMT hAbsM)
                                          hLogM
                                      have hlogAContains :=
                                        RatInterval.logDyadic_contains
                                          (RatInterval.abs_contains
                                            (RatInterval.sub_contains hA hT)
                                            hAbsA) hLogA
                                      have hlogBContains :=
                                        RatInterval.logDyadic_contains
                                          (RatInterval.abs_contains
                                            (RatInterval.sub_contains hB hT)
                                            hAbsB) hLogB
                                      have hInvTContains :=
                                        RatInterval.inv_contains hT hInvT
                                      have hInvMContains :=
                                        RatInterval.inv_contains hMT hInvM
                                      have hWeightA :
                                          (RatInterval.point
                                            (192829 / 1000000)).Contains
                                              taoCaseThreeA := by
                                        simpa only [taoCaseThreeA,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (192829 / 1000000 : Rat)
                                      have hWeightB :
                                          (RatInterval.point (28 / 125)).Contains
                                            taoCaseThreeB := by
                                        simpa only [taoCaseThreeB,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (28 / 125 : Rat)
                                      have hWeightC :
                                          (RatInterval.point (31 / 200)).Contains
                                            taoCaseThreeC := by
                                        simpa only [taoCaseThreeC,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (31 / 200 : Rat)
                                      have hValue := RatInterval.add_contains
                                        (RatInterval.add_contains
                                          (RatInterval.add_contains
                                            (RatInterval.neg_contains
                                              hInvTContains)
                                            (RatInterval.mul_contains hWeightA
                                              (RatInterval.sub_contains
                                                hlogMContains
                                                hlogAContains)))
                                          (RatInterval.mul_contains hWeightB
                                            (RatInterval.sub_contains
                                              hlogMContains hlogBContains)))
                                        (RatInterval.mul_contains hWeightC
                                          hInvMContains)
                                      simpa only [taoCaseThreePotentialDerivative,
                                        neg_div, one_div, one_mul] using! hValue
def evalTaoCaseThreePotentialAtLeftA
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (163 / 100)
  let B0 := RatInterval.point (1919 / 1000)
  let logA ← RatInterval.logDyadic? precision A0
  let FM ← evalTaoLogPrimitiveInterval precision (RatInterval.sub M A0)
  let FB ← evalTaoLogPrimitiveInterval precision (RatInterval.sub B0 A0)
  let absM ← RatInterval.abs? (RatInterval.sub M A0)
  let logM ← RatInterval.logDyadic? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logA)
        (RatInterval.mul (RatInterval.point (192829 / 1000000)) FM))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub FM FB)))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))
theorem evalTaoCaseThreePotentialAtLeftA_contains
    {precision : Nat} {R : RatInterval}
    (hEval : evalTaoCaseThreePotentialAtLeftA precision = some R) :
    R.Contains (taoCaseThreePotential taoCaseThreeLeftA) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseThreePotentialAtLeftA, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (163 / 100)
      let B0 := RatInterval.point (1919 / 1000)
      cases hlogA : RatInterval.logDyadic? precision A0 with
      | none =>
          simp [evalTaoCaseThreePotentialAtLeftA, hS, A0, hlogA] at hEval
      | some logA =>
          cases hFM : evalTaoLogPrimitiveInterval precision
              (RatInterval.sub M A0) with
          | none =>
              simp [evalTaoCaseThreePotentialAtLeftA, hS, M, A0,
                hlogA, hFM] at hEval
          | some FM =>
              cases hFB : evalTaoLogPrimitiveInterval precision
                  (RatInterval.sub B0 A0) with
              | none =>
                  simp [evalTaoCaseThreePotentialAtLeftA, hS, A0,
                    B0, hlogA, hFB] at hEval
              | some FB =>
                  cases hAbsM : RatInterval.abs?
                      (RatInterval.sub M A0) with
                  | none =>
                      simp [evalTaoCaseThreePotentialAtLeftA, hS, M, A0,
                        B0, hlogA, hFM, hFB, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : RatInterval.logDyadic? precision absM with
                      | none =>
                          simp [evalTaoCaseThreePotentialAtLeftA, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [evalTaoCaseThreePotentialAtLeftA, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := RatInterval.fastSqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains
                                (RatInterval.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.Contains taoCaseThreeLeftA := by
                            simpa only [A0, taoCaseThreeLeftA, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.Contains taoCaseThreeLeftB := by
                            simpa only [B0, taoCaseThreeLeftB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (RatInterval.sub_contains hM hA) hFM
                          have hFBContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (RatInterval.sub_contains hB hA) hFB
                          have hlogAContains :=
                            RatInterval.logDyadic_contains hA hlogA
                          have hlogMContains := RatInterval.logDyadic_contains
                            (RatInterval.abs_contains
                              (RatInterval.sub_contains hM hA) hAbsM) hLogM
                          have hWeightA :
                              (RatInterval.point
                                (192829 / 1000000)).Contains
                                  taoCaseThreeA := by
                            simpa only [taoCaseThreeA, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (RatInterval.point (28 / 125)).Contains
                                taoCaseThreeB := by
                            simpa only [taoCaseThreeB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (RatInterval.point (31 / 200)).Contains
                                taoCaseThreeC := by
                            simpa only [taoCaseThreeC, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (31 / 200 : Rat)
                          have hValue := RatInterval.sub_contains
                            (RatInterval.add_contains
                              (RatInterval.add_contains
                                (RatInterval.neg_contains hlogAContains)
                                (RatInterval.mul_contains hWeightA
                                  hFMContains))
                              (RatInterval.mul_contains hWeightB
                                (RatInterval.sub_contains hFMContains
                                  hFBContains)))
                            (RatInterval.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold taoCaseThreePotential
                          rw [sub_self, taoLogPrimitive_zero]
                          ring
def evalTaoCaseThreePotentialAtLeftB
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (163 / 100)
  let B0 := RatInterval.point (1919 / 1000)
  let logB ← RatInterval.logDyadic? precision B0
  let FM ← evalTaoLogPrimitiveInterval precision (RatInterval.sub M B0)
  let FA ← evalTaoLogPrimitiveInterval precision (RatInterval.sub A0 B0)
  let absM ← RatInterval.abs? (RatInterval.sub M B0)
  let logM ← RatInterval.logDyadic? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logB)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub FM FA)))
      (RatInterval.mul (RatInterval.point (28 / 125)) FM))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))
theorem evalTaoCaseThreePotentialAtLeftB_contains
    {precision : Nat} {R : RatInterval}
    (hEval : evalTaoCaseThreePotentialAtLeftB precision = some R) :
    R.Contains (taoCaseThreePotential taoCaseThreeLeftB) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseThreePotentialAtLeftB, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (163 / 100)
      let B0 := RatInterval.point (1919 / 1000)
      cases hlogB : RatInterval.logDyadic? precision B0 with
      | none =>
          simp [evalTaoCaseThreePotentialAtLeftB, hS, B0, hlogB] at hEval
      | some logB =>
          cases hFM : evalTaoLogPrimitiveInterval precision
              (RatInterval.sub M B0) with
          | none =>
              simp [evalTaoCaseThreePotentialAtLeftB, hS, M, B0,
                hlogB, hFM] at hEval
          | some FM =>
              cases hFA : evalTaoLogPrimitiveInterval precision
                  (RatInterval.sub A0 B0) with
              | none =>
                  simp [evalTaoCaseThreePotentialAtLeftB, hS, A0,
                    B0, hlogB, hFA] at hEval
              | some FA =>
                  cases hAbsM : RatInterval.abs?
                      (RatInterval.sub M B0) with
                  | none =>
                      simp [evalTaoCaseThreePotentialAtLeftB, hS, M, A0,
                        B0, hlogB, hFM, hFA, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : RatInterval.logDyadic? precision absM with
                      | none =>
                          simp [evalTaoCaseThreePotentialAtLeftB, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [evalTaoCaseThreePotentialAtLeftB, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := RatInterval.fastSqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains
                                (RatInterval.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.Contains taoCaseThreeLeftA := by
                            simpa only [A0, taoCaseThreeLeftA, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.Contains taoCaseThreeLeftB := by
                            simpa only [B0, taoCaseThreeLeftB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (RatInterval.sub_contains hM hB) hFM
                          have hFAContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (RatInterval.sub_contains hA hB) hFA
                          have hlogBContains :=
                            RatInterval.logDyadic_contains hB hlogB
                          have hlogMContains := RatInterval.logDyadic_contains
                            (RatInterval.abs_contains
                              (RatInterval.sub_contains hM hB) hAbsM) hLogM
                          have hWeightA :
                              (RatInterval.point
                                (192829 / 1000000)).Contains
                                  taoCaseThreeA := by
                            simpa only [taoCaseThreeA, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (RatInterval.point (28 / 125)).Contains
                                taoCaseThreeB := by
                            simpa only [taoCaseThreeB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (RatInterval.point (31 / 200)).Contains
                                taoCaseThreeC := by
                            simpa only [taoCaseThreeC, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (31 / 200 : Rat)
                          have hValue := RatInterval.sub_contains
                            (RatInterval.add_contains
                              (RatInterval.add_contains
                                (RatInterval.neg_contains hlogBContains)
                                (RatInterval.mul_contains hWeightA
                                  (RatInterval.sub_contains hFMContains
                                    hFAContains)))
                              (RatInterval.mul_contains hWeightB hFMContains))
                            (RatInterval.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold taoCaseThreePotential
                          rw [sub_self, taoLogPrimitive_zero]
                          ring
def evalTaoCaseThreeTangentInterval
    (precision : Nat) (q x : Rat) : Option RatInterval := do
  let P ← evalTaoCaseThreePotentialInterval precision (RatInterval.point q)
  let D ← evalTaoCaseThreeDerivativeInterval precision (RatInterval.point q)
  pure (RatInterval.add P
    (RatInterval.mul D (RatInterval.point (x - q))))
theorem evalTaoCaseThreeTangentInterval_contains
    {precision : Nat} {q x : Rat} {R : RatInterval}
    (hEval : evalTaoCaseThreeTangentInterval precision q x = some R) :
    R.Contains (taoCaseThreePotential (q : ℝ) +
      taoCaseThreePotentialDerivative (q : ℝ) * ((x : ℝ) - (q : ℝ))) := by
  cases hP : evalTaoCaseThreePotentialInterval precision
      (RatInterval.point q) with
  | none => simp [evalTaoCaseThreeTangentInterval, hP] at hEval
  | some P =>
      cases hD : evalTaoCaseThreeDerivativeInterval precision
          (RatInterval.point q) with
      | none =>
          simp [evalTaoCaseThreeTangentInterval, hP, hD] at hEval
      | some D =>
          simp [evalTaoCaseThreeTangentInterval, hP, hD] at hEval
          subst R
          exact RatInterval.add_contains
            (evalTaoCaseThreePotentialInterval_contains
              (RatInterval.point_contains q) hP)
            (RatInterval.mul_contains
              (evalTaoCaseThreeDerivativeInterval_contains
                (RatInterval.point_contains q) hD)
              (by simpa only [Rat.cast_sub] using!
                RatInterval.point_contains (x - q)))
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
set_option maxRecDepth 100000 in
def taoCaseThreeTangentPointRat : Rat := 8771 / 4000
set_option maxRecDepth 100000 in
theorem taoCaseThree_floor_certificate :
    ∃ R, evalTaoCaseThreePotentialInterval 50
      (RatInterval.point (953 / 1250)) = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_leftA_certificate :
    ∃ R, evalTaoCaseThreePotentialAtLeftA 50 = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_leftB_certificate :
    ∃ R, evalTaoCaseThreePotentialAtLeftB 50 = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_left_tangent_certificate :
    ∃ R, evalTaoCaseThreeTangentInterval 50
      taoCaseThreeTangentPointRat (1919 / 1000) = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_right_tangent_certificate :
    ∃ R, evalTaoCaseThreeTangentInterval 50
      taoCaseThreeTangentPointRat (253 / 100) = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_transition_certificate :
    ∃ R, evalTaoCaseThreePotentialInterval 50
      ⟨253 / 100, 51 / 20⟩ = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThree_ceiling_certificate :
    ∃ R, evalTaoCaseThreePotentialInterval 80
      (RatInterval.point (27987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_floor_neg :
    taoCaseThreePotential taoCaseThreeInputFloor < 0 := by
  have hPoint := RatInterval.point_contains (953 / 1250 : Rat)
  have hContains :
      (RatInterval.point (953 / 1250)).Contains
        taoCaseThreeInputFloor := by
    simpa only [taoCaseThreeInputFloor, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_floor_certificate
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_leftA_neg :
    taoCaseThreePotential taoCaseThreeLeftA < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftA_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftA_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_leftB_neg :
    taoCaseThreePotential taoCaseThreeLeftB < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftB_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftB_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_ceiling_neg :
    taoCaseThreePotential taoCaseThreeInputCeiling < 0 := by
  have hPoint := RatInterval.point_contains (27987 / 10000 : Rat)
  have hContains :
      (RatInterval.point (27987 / 10000)).Contains
        taoCaseThreeInputCeiling := by
    simpa only [taoCaseThreeInputCeiling, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_ceiling_certificate
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_neg_on_transition :
    ∀ t ∈ Icc (253 / 100 : ℝ) (51 / 20 : ℝ),
      taoCaseThreePotential t < 0 := by
  intro t ht
  have hContains : (RatInterval.mk (253 / 100) (51 / 20)).Contains t := by
    simpa only [RatInterval.Contains, Rat.cast_div,
      Rat.cast_ofNat] using! ht
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_transition_certificate
set_option maxRecDepth 100000 in
private theorem taoCaseThree_left_tangent_neg :
    taoCaseThreePotential (taoCaseThreeTangentPointRat : ℝ) +
      taoCaseThreePotentialDerivative (taoCaseThreeTangentPointRat : ℝ) *
        (taoCaseThreeLeftB - (taoCaseThreeTangentPointRat : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_left_tangent_certificate
  have hContains := evalTaoCaseThreeTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  have hValue := hContains.2.trans_lt hhiReal
  simpa only [taoCaseThreeLeftB, Rat.cast_div,
    Rat.cast_ofNat] using! hValue
set_option maxRecDepth 100000 in
private theorem taoCaseThree_right_tangent_neg :
    taoCaseThreePotential (taoCaseThreeTangentPointRat : ℝ) +
      taoCaseThreePotentialDerivative (taoCaseThreeTangentPointRat : ℝ) *
        ((253 / 100 : ℝ) - (taoCaseThreeTangentPointRat : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_right_tangent_certificate
  have hContains := evalTaoCaseThreeTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_neg_on_concave_right :
    ∀ t ∈ Icc taoCaseThreeLeftB (253 / 100 : ℝ),
      taoCaseThreePotential t < 0 := by
  intro t ht
  let q : ℝ := taoCaseThreeTangentPointRat
  have hqOpen : q ∈ Ioo taoCaseThreeLeftB (253 / 100 : ℝ) := by
    constructor <;>
      norm_num [q, taoCaseThreeTangentPointRat, taoCaseThreeLeftB]
  have hq : q ∈ Icc taoCaseThreeLeftB (253 / 100 : ℝ) :=
    ⟨hqOpen.1.le, hqOpen.2.le⟩
  have hqPos : 0 < q := by
    norm_num [q, taoCaseThreeTangentPointRat]
  have hM : taoUpperEdge - q ≠ 0 := by
    have hqM : q < taoUpperEdge := by
      have hqC : q < (253 / 100 : ℝ) := hqOpen.2
      have hCM : (253 / 100 : ℝ) < taoUpperEdge := by
        unfold taoUpperEdge
        nlinarith [seven_fifths_lt_sqrt_two]
      exact hqC.trans hCM
    exact (sub_pos.mpr hqM).ne'
  have ha : taoCaseThreeLeftA - q ≠ 0 := by
    have : taoCaseThreeLeftA < q :=
      tao_case_three_leftA_lt_leftB.trans hqOpen.1
    exact (sub_neg.mpr this).ne
  have hb : taoCaseThreeLeftB - q ≠ 0 :=
    (sub_neg.mpr hqOpen.1).ne
  have hderiv : HasDerivAt taoCaseThreePotential
      (taoCaseThreePotentialDerivative q) q :=
    hasDerivAt_taoCaseThreePotential hqPos.ne' hM ha hb
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    taoCaseThreePotential_concaveOn_right hq ht hderiv
  by_cases hD : 0 ≤ taoCaseThreePotentialDerivative q
  · have hdelta : t - q ≤ (253 / 100 : ℝ) - q := by
      linarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left hdelta hD
    calc
      taoCaseThreePotential t ≤
          taoCaseThreePotential q +
            taoCaseThreePotentialDerivative q * (t - q) := htangent
      _ ≤ taoCaseThreePotential q +
          taoCaseThreePotentialDerivative q *
            ((253 / 100 : ℝ) - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_right_tangent_neg
  · have hDnonpos : taoCaseThreePotentialDerivative q ≤ 0 :=
      le_of_not_ge hD
    have hdelta : taoCaseThreeLeftB - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDnonpos
    calc
      taoCaseThreePotential t ≤
          taoCaseThreePotential q +
            taoCaseThreePotentialDerivative q * (t - q) := htangent
      _ ≤ taoCaseThreePotential q +
          taoCaseThreePotentialDerivative q *
            (taoCaseThreeLeftB - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_left_tangent_neg
set_option maxRecDepth 100000 in
theorem taoCaseThreePotential_neg_on_input :
    ∀ t ∈ Icc taoCaseThreeInputFloor taoCaseThreeInputCeiling,
      taoCaseThreePotential t < 0 := by
  intro t ht
  by_cases hta : t ≤ taoCaseThreeLeftA
  · have hle := taoCaseThreePotential_convexOn_left.le_max_of_mem_Icc
      ⟨le_rfl, tao_case_three_inputFloor_lt_leftA.le⟩
      ⟨tao_case_three_inputFloor_lt_leftA.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt taoCaseThreePotential_floor_neg
      taoCaseThreePotential_leftA_neg)
  · have hat : taoCaseThreeLeftA < t := lt_of_not_ge hta
    by_cases htb : t ≤ taoCaseThreeLeftB
    · exact (taoCaseThreePotential_strictMonoOn_middle.monotoneOn
        ⟨hat.le, htb⟩
        ⟨tao_case_three_leftA_lt_leftB.le, le_rfl⟩ htb).trans_lt
          taoCaseThreePotential_leftB_neg
    · have hbt : taoCaseThreeLeftB < t := lt_of_not_ge htb
      by_cases htc : t ≤ (253 / 100 : ℝ)
      · exact taoCaseThreePotential_neg_on_concave_right t ⟨hbt.le, htc⟩
      · have hct : (253 / 100 : ℝ) < t := lt_of_not_ge htc
        by_cases htd : t ≤ (51 / 20 : ℝ)
        · exact taoCaseThreePotential_neg_on_transition t ⟨hct.le, htd⟩
        · have hdt : (51 / 20 : ℝ) < t := lt_of_not_ge htd
          have hDneg : taoCaseThreePotential (51 / 20 : ℝ) < 0 :=
            taoCaseThreePotential_neg_on_transition _ ⟨by norm_num, le_rfl⟩
          have hle := taoCaseThreePotential_convexOn_upper.le_max_of_mem_Icc
            ⟨le_rfl, tao_case_three_transitionHigh_lt_inputCeiling.le⟩
            ⟨tao_case_three_transitionHigh_lt_inputCeiling.le, le_rfl⟩
            ⟨hdt.le, ht.2⟩
          exact hle.trans_lt (max_lt hDneg
            taoCaseThreePotential_ceiling_neg)
set_option maxRecDepth 100000 in
theorem tao_case_three_trial_potential_neg
    {t0 : ℝ}
    (ht0Lower : taoCaseThreeCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoTwoIntervalEndpointTrialPotential
        taoCaseThreeA taoCaseThreeLeftA
        taoCaseThreeB taoCaseThreeLeftB
        taoCaseThreeC taoUpperEdge t < 0 :=
  tao_case_three_reduction taoCaseThreePotential_neg_on_input
    ht0Lower ht0Upper
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
theorem taoCaseThreeTrialMeasure_potential_neg
    {t0 : ℝ}
    (ht0Lower : taoCaseThreeCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoTrialMeasurePotential taoCaseThreeTrialMeasure t < 0 := by
  intro t ht
  have hinput := tao_case_three_center_interval_mem_input
    ht0Lower ht0Upper ht
  have htPos : 0 < t :=
    tao_case_three_inputFloor_pos.trans_le hinput.1
  rw [taoCaseThreeTrialMeasure_potential htPos]
  exact taoCaseThreePotential_neg_on_input t hinput
theorem ae_taoCaseThreeTrialMeasure_source_support
    {t0 : ℝ} (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling) :
    ∀ᵐ s ∂taoCaseThreeTrialMeasure,
      s = 0 ∨ s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [ae_taoCaseThreeTrialMeasure_mem] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hleft : t0 - 1 < taoCaseThreeLeftA := by
      unfold taoCaseThreeCenterCeiling taoCaseThreeLeftA at *
      linarith
    exact hleft.trans_le hs.1
theorem taoCaseThreeTrialMeasure_singleton_on_rootInterval
    {t0 s : ℝ}
    (ht0Lower : taoCaseThreeCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling)
    (hs : s ∈ Icc (t0 - 1) (t0 + 1)) :
    taoCaseThreeTrialMeasure {s} = 0 := by
  apply taoCaseThreeTrialMeasure_singleton
  · have hleftPos : 0 < t0 - 1 := by
      unfold taoCaseThreeCenterFloor at ht0Lower
      norm_num at ht0Lower ⊢
      linarith
    exact ne_of_gt (hleftPos.trans_le hs.1)
  · have hsUpper : s < taoUpperEdge := by
      have hceiling : taoCaseThreeInputCeiling < taoUpperEdge :=
        tao_case_three_inputCeiling_lt_upperEdge
      unfold taoCaseThreeCenterCeiling taoCaseThreeInputCeiling at *
      linarith [hs.2]
    exact ne_of_lt hsUpper
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem false_of_taoCaseThree_normalizedCenter
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hfarLeft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f)
    (hcaseLower : taoCaseThreeCenterFloor ≤ taoNormalizedCenter f hf)
    (hcaseUpper : taoNormalizedCenter f hf ≤
      taoCaseThreeCenterCeiling) :
    False := by
  let t0 := taoNormalizedCenter f hf
  obtain ⟨Q, hQleft, hQupper, hQF, _⟩ :=
    exists_closedTarget_quantileData_of_le hf hfarLeft hvolume
  have hQleftCenter : Q.left = t0 - 1 := by
    simpa [t0, taoNormalizedSourceLeft] using! hQleft
  have hQF' : Q.F =
      volumeCumulative (taoNormalizedRightTarget f hf) Q.left := by
    rw [hQleft]
    exact hQF
  have hleftPositive : 0 < t0 - 1 := by
    simpa [t0, taoNormalizedSourceLeft] using!
      taoNormalizedSourceLeft_pos hf hfarLeft
  have hzeroQleft : 0 < Q.left := by
    rw [hQleftCenter]
    exact hleftPositive
  have hcenteredZero :
      Q.centeredRearrangement t0 0 =
        closedUnitSublevelLeft f hf := by
    rw [QuantileData.centeredRearrangement,
      Q.rearrangement_of_lt_left hzeroQleft]
    dsimp [t0, taoNormalizedCenter]
    ring
  have hsupport : ∀ᵐ s ∂taoCaseThreeTrialMeasure,
      (s < Q.left ∧
          Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper := by
    filter_upwards [ae_taoCaseThreeTrialMeasure_source_support
      hcaseUpper] with s hs
    rcases hs with rfl | hsInterval
    · left
      refine ⟨hzeroQleft, ?_⟩
      rw [hcenteredZero]
      exact (closedUnitSublevelLeft_isLeast hf).1
    · right
      rw [hQleftCenter, hQupper]
      exact hsInterval
  have hbasicSupport : ∀ᵐ s ∂taoCaseThreeTrialMeasure,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hsingleton : ∀ s ∈ Icc (t0 - 1) (t0 + 1),
      taoCaseThreeTrialMeasure {s} = 0 := by
    intro s hs
    exact taoCaseThreeTrialMeasure_singleton_on_rootInterval
      hcaseLower hcaseUpper hs
  have htargetMem : ∀ᵐ s ∂taoCaseThreeTrialMeasure,
      Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact hsFixed.2
    · have hnormalized :=
        Q.rearrangement_mem_of_volumeCumulative_of_isClosed
          (taoNormalizedRightTarget f hf) hQF'
          (isClosed_taoNormalizedRightTarget hf) hsInterval
      have htarget := hnormalized.1
      change Q.rearrangement s + closedUnitSublevelLeft f hf ∈
        closedUnitSublevelSet f at htarget
      change Q.rearrangement s - t0 ∈ closedUnitSublevelSet f
      simpa [t0, taoNormalizedCenter, sub_eq_add_neg] using! htarget
  have hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |Q.extendedInverseCoordinate (t + t0) - s|)
        taoCaseThreeTrialMeasure := by
    intro t _
    exact integrable_log_t_sub_taoCaseThreeTrialMeasure
      (Q.extendedInverseCoordinate (t + t0))
  have htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |t - Q.centeredRearrangement t0 s|)
        taoCaseThreeTrialMeasure := by
    intro t ht
    have htLeft : Q.left ≤ t + t0 := by
      rw [hQleftCenter]
      linarith [ht.1]
    have hs0Mem :=
      Q.extendedInverseCoordinate_mem_centeredRootInterval
        t0 hQleftCenter ht
    exact Q.integrable_log_sub_centeredRearrangement
      taoCaseThreeTrialMeasure f hf t0 ht htLeft hbasicSupport
      (hsingleton _ hs0Mem) (hsource t ht) htargetMem
  apply Q.false_of_normalizedCenteredQuantile_pushforward
    f hf taoCaseThreeTrialMeasure hQleft hQF'
  · simpa [t0] using! hsupport
  · simpa [t0] using! hsingleton
  · simpa [t0] using! hsource
  · simpa [t0] using! htarget
  · simpa [t0] using!
      (taoCaseThreeTrialMeasure_potential_neg hcaseLower hcaseUpper)
end
end Erdos1038
end
section
open scoped BigOperators
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
private theorem one_le_multiset_map_prod
    {α : Type*} (s : Multiset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 1 ≤ g x) :
    1 ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hg x (by simp))
        (ih fun y hy ↦ hg y (by simp [hy]))
private theorem multiset_factor_eq_one_of_prod_le_one
    {α : Type*} [DecidableEq α] (s : Multiset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 1 ≤ g x)
    (hprod : (s.map g).prod ≤ 1) :
    ∀ x ∈ s, g x = 1 := by
  intro x hx
  have hrest : 1 ≤ ((s.erase x).map g).prod :=
    one_le_multiset_map_prod (s.erase x) g fun y hy ↦
      hg y (Multiset.mem_of_mem_erase hy)
  have hfactor :
      (s.map g).prod = g x * ((s.erase x).map g).prod := by
    conv_lhs => rw [← Multiset.cons_erase hx]
    simp
  have hxone : 1 ≤ g x := hg x hx
  have hxnonneg : 0 ≤ g x := zero_le_one.trans hxone
  rw [hfactor] at hprod
  nlinarith [mul_nonneg hxnonneg (sub_nonneg.mpr hrest)]
private theorem root_endpoint_distance_product
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    |Real.sqrt 2 - r| * |-Real.sqrt 2 - r| = 2 - r ^ 2 := by
  rw [abs_of_nonneg (by linarith [one_lt_sqrt_two, hr.2]),
    abs_of_nonpos (by linarith [one_lt_sqrt_two, hr.1])]
  nlinarith [sqrt_two_sq]
private theorem roots_eq_replicate_endpoints_of_subset
    {f : Polynomial ℝ}
    (hroot : ∀ r ∈ f.roots, r = -1 ∨ r = 1) :
    f.roots = Multiset.replicate (f.roots.count (-1)) (-1) +
      Multiset.replicate (f.roots.count 1) 1 := by
  classical
  rw [Multiset.ext]
  intro r
  by_cases hrn : r = -1
  · subst r
    simp only [Multiset.count_add, Multiset.count_replicate]
    norm_num
  by_cases hrp : r = 1
  · subst r
    simp only [Multiset.count_add, Multiset.count_replicate]
    norm_num
  have hrnot : r ∉ f.roots := by
    intro hr
    exact (hroot r hr).elim hrn hrp
  rw [Multiset.count_eq_zero.mpr hrnot, Multiset.count_add,
    Multiset.count_replicate, Multiset.count_replicate]
  simp [Ne.symm hrn, Ne.symm hrp]
theorem extremal_of_closedUnitSublevel_endpoints
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf = -Real.sqrt 2)
    (hright : closedUnitSublevelRight f hf = Real.sqrt 2) :
    ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m := by
  let s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := sqrt_two_sq
  have hsone : 1 < s := one_lt_sqrt_two
  have hspos : 0 < s + 1 := by linarith
  have hsne : s + 1 ≠ 1 := by linarith
  have hleftMem : -s ∈ closedUnitSublevelSet f := by
    simpa [s, hleft] using! (closedUnitSublevelLeft_isLeast hf).1
  have hrightMem : s ∈ closedUnitSublevelSet f := by
    simpa [s, hright] using! (closedUnitSublevelRight_isGreatest hf).1
  have hevalLeft : |f.eval (-s)| ≤ 1 := hleftMem
  have hevalRight : |f.eval s| ≤ 1 := hrightMem
  have hprodEval :
      |f.eval s| * |f.eval (-s)| =
        (f.roots.map fun r ↦ 2 - r ^ 2).prod := by
    rw [hf.abs_eval_eq_prod_abs_roots,
      hf.abs_eval_eq_prod_abs_roots, ← Multiset.prod_map_mul]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro r hr
    simpa [s] using! root_endpoint_distance_product (hf.root_mem_Icc hr)
  have hfactorOne : ∀ r ∈ f.roots, 2 - r ^ 2 = 1 := by
    apply multiset_factor_eq_one_of_prod_le_one f.roots
        (fun r ↦ 2 - r ^ 2)
    · intro r hr
      have hrsq : r ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one r).2 ((abs_le).2 (hf.root_mem_Icc hr))
      linarith
    · rw [← hprodEval]
      nlinarith [abs_nonneg (f.eval s), abs_nonneg (f.eval (-s)),
        mul_nonneg (sub_nonneg.mpr hevalRight) (sub_nonneg.mpr hevalLeft)]
  have hrootEndpoints : ∀ r ∈ f.roots, r = -1 ∨ r = 1 := by
    intro r hr
    have hsq : r ^ 2 = 1 := by linarith [hfactorOne r hr]
    have hmul : (r - 1) * (r + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hroots := roots_eq_replicate_endpoints_of_subset hrootEndpoints
  let a := f.roots.count (-1)
  let b := f.roots.count 1
  have hevalRightFormula : |f.eval s| = (s + 1) ^ a * (s - 1) ^ b := by
    rw [hf.abs_eval_eq_prod_abs_roots, hroots]
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
    simp only [sub_neg_eq_add]
    change |s + 1| ^ a * |s - 1| ^ b =
      (s + 1) ^ a * (s - 1) ^ b
    rw [abs_of_pos hspos, abs_of_pos (sub_pos.mpr hsone)]
  have hprodFactors : (f.roots.map fun r ↦ 2 - r ^ 2).prod = 1 := by
    apply le_antisymm
    · rw [← hprodEval]
      nlinarith [abs_nonneg (f.eval s), abs_nonneg (f.eval (-s)),
        mul_nonneg (sub_nonneg.mpr hevalRight) (sub_nonneg.mpr hevalLeft)]
    · apply one_le_multiset_map_prod
      intro r hr
      have hrsq : r ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one r).2 ((abs_le).2 (hf.root_mem_Icc hr))
      linarith
  have hprodEvalOne : |f.eval s| * |f.eval (-s)| = 1 := by
    rw [hprodEval, hprodFactors]
  have hevalRightOne : |f.eval s| = 1 := by
    apply le_antisymm hevalRight
    nlinarith [abs_nonneg (f.eval s), abs_nonneg (f.eval (-s)),
      mul_nonneg (abs_nonneg (f.eval s)) (sub_nonneg.mpr hevalLeft)]
  have heqPowers : (s + 1) ^ a = (s + 1) ^ b := by
    have hpair : (s - 1) * (s + 1) = 1 := by nlinarith [hs]
    have hpairPow : (s - 1) ^ b * (s + 1) ^ b = 1 := by
      rw [← mul_pow, hpair, one_pow]
    calc
      (s + 1) ^ a = (s + 1) ^ a * 1 := by ring
      _ = (s + 1) ^ a * ((s - 1) ^ b * (s + 1) ^ b) := by rw [hpairPow]
      _ = ((s + 1) ^ a * (s - 1) ^ b) * (s + 1) ^ b := by ring
      _ = (s + 1) ^ b := by rw [← hevalRightFormula, hevalRightOne, one_mul]
  have hab : a = b := pow_right_injective₀ hspos hsne heqPowers
  let m := a
  have hroots' : f.roots = Multiset.replicate m (-1) +
      Multiset.replicate m 1 := by
    change f.roots = Multiset.replicate a (-1) +
      Multiset.replicate b 1 at hroots
    rw [← hab] at hroots
    simpa [m] using! hroots
  have hmpos : 0 < m := by
    have hcard : 0 < f.roots.card := Multiset.card_pos.mpr (roots_ne_zero hf)
    rw [hroots'] at hcard
    simpa [m] using! hcard
  refine ⟨m, hmpos, ?_⟩
  rw [hf.splits.eq_prod_roots_of_monic hf.monic, hroots']
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate]
  change (X - C (-1 : ℝ)) ^ m * (X - C (1 : ℝ)) ^ m =
    (X ^ 2 - 1) ^ m
  rw [← mul_pow]
  congr 1
  simp only [map_neg, map_one]
  ring
theorem extremal_of_sublevelVolume_eq_of_endpoint_bounds
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : -Real.sqrt 2 ≤ closedUnitSublevelLeft f hf)
    (hright : closedUnitSublevelRight f hf ≤ Real.sqrt 2)
    (hvolume : sublevelVolume f =
      ENNReal.ofReal (2 * Real.sqrt 2)) :
    ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m := by
  let l := closedUnitSublevelLeft f hf
  let r := closedUnitSublevelRight f hf
  have hlmem : l ∈ closedUnitSublevelSet f :=
    (closedUnitSublevelLeft_isLeast hf).1
  have hrmem : r ∈ closedUnitSublevelSet f :=
    (closedUnitSublevelRight_isGreatest hf).1
  have hlr : l ≤ r := (closedUnitSublevelLeft_isLeast hf).2 hrmem
  have hmeasure := measure_mono (μ := volume)
    (closedUnitSublevelSet_subset_endpoints hf)
  rw [volume_closedUnitSublevelSet hf, hvolume, Real.volume_Icc] at hmeasure
  have hdiam : 2 * Real.sqrt 2 ≤ r - l := by
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hlr)).mp hmeasure
  have hlefteq : l = -Real.sqrt 2 := by
    dsimp [l, r] at hleft hright ⊢
    dsimp [l, r] at hdiam
    linarith
  have hrighteq : r = Real.sqrt 2 := by
    dsimp [l, r] at hleft hright ⊢
    dsimp [l, r] at hdiam
    linarith
  exact extremal_of_closedUnitSublevel_endpoints hf hlefteq hrighteq
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Polynomial
namespace Erdos1038
noncomputable section
def TaoSharpLeftEndpointControl : Prop :=
  ∀ f : Polynomial ℝ, ∀ hf : IsAdmissible f,
    ENNReal.ofReal (2 * Real.sqrt 2) ≤ sublevelVolume f →
      -Real.sqrt 2 ≤ closedUnitSublevelLeft f hf
theorem polynomial_upper_bound_of_taoSharpLeftEndpointControl
    (hTao : TaoSharpLeftEndpointControl) (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    sublevelVolume f ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
  apply le_of_not_gt
  intro hvolume
  obtain ⟨g, hg, hsame, hleft⟩ :=
    exists_left_oriented_of_volume_gt hf hvolume
  have hbound := hTao g hg (by rw [hsame]; exact hvolume.le)
  linarith
theorem polynomial_upper_equality_iff_of_taoSharpLeftEndpointControl
    (hTao : TaoSharpLeftEndpointControl) (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
      ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m := by
  constructor
  · intro hvolume
    have hthreshold : ENNReal.ofReal (2 * Real.sqrt 2) ≤
        sublevelVolume f := hvolume.ge
    have hleft := hTao f hf hthreshold
    have hreflectedThreshold : ENNReal.ofReal (2 * Real.sqrt 2) ≤
        sublevelVolume (rootReflection f) := by
      rw [sublevelVolume_rootReflection, hvolume]
    have hright := hTao (rootReflection f) hf.reflection
      hreflectedThreshold
    rw [closedUnitSublevelLeft_rootReflection hf] at hright
    exact extremal_of_sublevelVolume_eq_of_endpoint_bounds hf
      hleft (by linarith) hvolume
  · rintro ⟨m, hm, rfl⟩
    exact sublevelVolume_extremal hm
theorem mainTheorem_upper_clauses_of_taoSharpLeftEndpointControl
    (hTao : TaoSharpLeftEndpointControl) :
    supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) ∧
    (∀ m : ℕ, 0 < m →
      IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2)) ∧
    (∀ f : Polynomial ℝ, IsAdmissible f →
      (sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
        ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m)) := by
  refine ⟨supremumLength_eq_proposed
    (polynomial_upper_bound_of_taoSharpLeftEndpointControl hTao), ?_, ?_⟩
  · exact extremalPolynomial_attains
  · exact polynomial_upper_equality_iff_of_taoSharpLeftEndpointControl hTao
end
end Erdos1038
end
section
open scoped ENNReal
open Polynomial Set
namespace Erdos1038
noncomputable section
theorem taoSharpLeftEndpointControl_of_caseThree
    (hcaseThree : ∀ {f : Polynomial ℝ} (hf : IsAdmissible f),
      closedUnitSublevelLeft f hf < -Real.sqrt 2 →
      ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f →
      taoNormalizedCenter f hf ∈
        Icc taoCaseThreeCenterFloor taoCaseThreeCenterCeiling → False) :
    TaoSharpLeftEndpointControl := by
  intro f hf hvolume
  apply le_of_not_gt
  intro hfarLeft
  let t0 := taoNormalizedCenter f hf
  by_cases hcaseOne : t0 < taoCaseOneCeiling
  · obtain ⟨Q, hQleft, hQupper, hQF, _⟩ :=
      exists_closedTarget_quantileData_of_le hf hfarLeft hvolume
    have hQF' : Q.F =
        volumeCumulative (taoNormalizedRightTarget f hf) Q.left := by
      rw [hQleft]
      exact hQF
    exact false_of_tao_case_one_quantile Q f hf hfarLeft
      (by simpa [t0] using! hcaseOne) hQleft hQupper hQF'
  · have hcaseThreeLower : taoCaseThreeCenterFloor ≤ t0 := by
      have hnotLower : taoCaseOneCeiling ≤ t0 := le_of_not_gt hcaseOne
      simpa [taoCaseOneCeiling, taoCaseThreeCenterFloor] using! hnotLower
    by_cases hcaseTwo : taoCaseTwoCenterFloor ≤ t0
    · exact false_of_taoCaseTwo_normalizedCenter hf hfarLeft hvolume
        (by simpa [t0] using! hcaseTwo)
    · have hcaseThreeUpper : t0 ≤ taoCaseThreeCenterCeiling := by
        have hupper : t0 ≤ taoCaseTwoCenterFloor := le_of_not_ge hcaseTwo
        simpa [taoCaseTwoCenterFloor, taoCaseThreeCenterCeiling] using! hupper
      exact hcaseThree hf hfarLeft hvolume
        (by simpa [t0] using!
          (show t0 ∈ Icc taoCaseThreeCenterFloor
              taoCaseThreeCenterCeiling from
            ⟨hcaseThreeLower, hcaseThreeUpper⟩))
theorem mainTheorem_upper_clauses_of_caseThree
    (hcaseThree : ∀ {f : Polynomial ℝ} (hf : IsAdmissible f),
      closedUnitSublevelLeft f hf < -Real.sqrt 2 →
      ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f →
      taoNormalizedCenter f hf ∈
        Icc taoCaseThreeCenterFloor taoCaseThreeCenterCeiling → False) :
    supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) ∧
    (∀ m : ℕ, 0 < m →
      IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2)) ∧
    (∀ f : Polynomial ℝ, IsAdmissible f →
      (sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
        ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m)) :=
  mainTheorem_upper_clauses_of_taoSharpLeftEndpointControl
    (taoSharpLeftEndpointControl_of_caseThree hcaseThree)
theorem taoSharpLeftEndpointControl : TaoSharpLeftEndpointControl := by
  apply taoSharpLeftEndpointControl_of_caseThree
  intro f hf hfarLeft hvolume hcaseThree
  exact false_of_taoCaseThree_normalizedCenter hf hfarLeft hvolume
    hcaseThree.1 hcaseThree.2
theorem mainTheorem_upper_clauses :
    supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) ∧
    (∀ m : ℕ, 0 < m →
      IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2)) ∧
    (∀ f : Polynomial ℝ, IsAdmissible f →
      (sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
        ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m)) :=
  mainTheorem_upper_clauses_of_taoSharpLeftEndpointControl
    taoSharpLeftEndpointControl
end
end Erdos1038
end
section
open scoped ENNReal symmDiff
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
variable {α : Type*}
def negativeSet (f : α → ℝ) : Set α := {x | f x < 0}
def negativeIndicator (f : α → ℝ) : α → ℝ :=
  (negativeSet f).indicator fun _ ↦ 1
theorem measurableSet_negativeSet [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    MeasurableSet (negativeSet f) := by
  exact measurableSet_lt hf measurable_const
theorem stronglyMeasurable_negativeIndicator [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) :
    StronglyMeasurable (negativeIndicator f) := by
  exact stronglyMeasurable_const.indicator (measurableSet_negativeSet hf)
theorem negativeSet_symmDiff_subset_error {f g : α → ℝ} :
    negativeSet f ∆ negativeSet g ⊆ {x | |g x| ≤ |f x - g x|} := by
  intro x hx
  rw [symmDiff_def] at hx
  rcases hx with hx | hx
  · have hf_neg : f x < 0 := hx.1
    have hg_nonneg : 0 ≤ g x := le_of_not_gt hx.2
    change |g x| ≤ |f x - g x|
    rw [abs_of_nonneg hg_nonneg,
      abs_of_nonpos (sub_nonpos.mpr (hf_neg.le.trans hg_nonneg))]
    linarith
  · have hg_neg : g x < 0 := hx.1
    have hf_nonneg : 0 ≤ f x := le_of_not_gt hx.2
    change |g x| ≤ |f x - g x|
    rw [abs_of_nonpos hg_neg.le,
      abs_of_nonneg (sub_nonneg.mpr (hg_neg.le.trans hf_nonneg))]
    linarith
theorem negativeSet_symmDiff_subset_small_union_error {f g : α → ℝ} (δ : ℝ) :
    negativeSet f ∆ negativeSet g ⊆
      {x | |g x| ≤ δ} ∪ {x | δ ≤ |f x - g x|} := by
  intro x hx
  have hcross := negativeSet_symmDiff_subset_error hx
  rcases le_total |g x| δ with hsmall | hlarge
  · exact Or.inl hsmall
  · exact Or.inr (hlarge.trans hcross)
theorem measure_negativeSet_symmDiff_le [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (δ : ℝ) :
    μ (negativeSet f ∆ negativeSet g) ≤
      μ {x | |g x| ≤ δ} + μ {x | δ ≤ |f x - g x|} := by
  exact (measure_mono (negativeSet_symmDiff_subset_small_union_error δ)).trans
    (measure_union_le _ _)
theorem tendsto_negativeIndicator_apply_of_ne_zero {v : ℕ → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun n ↦ if v n < 0 then (1 : ℝ) else 0) atTop
      (𝓝 (if a < 0 then (1 : ℝ) else 0)) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hev : ∀ᶠ n in atTop, v n < 0 :=
      hv.eventually (isOpen_Iio.mem_nhds ha_neg)
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hev] with n hn
    simp [hn, ha_neg]
  · have hev : ∀ᶠ n in atTop, 0 < v n :=
      hv.eventually (isOpen_Ioi.mem_nhds ha_pos)
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hev] with n hn
    simp [not_lt_of_ge hn.le, not_lt_of_ge ha_pos.le]
theorem tendstoInMeasure_negativeIndicator [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n))
    (huv : TendstoInMeasure μ u atTop v)
    (hv_zero : μ {x | v x = 0} = 0) :
    TendstoInMeasure μ (fun n ↦ negativeIndicator (u n)) atTop
      (negativeIndicator v) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ (stronglyMeasurable_negativeIndicator (hu n)).aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (huv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  have hv_ne : ∀ᵐ x ∂μ, v x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! hv_zero
  filter_upwards [hae, hv_ne] with x hx hx0
  simpa only [negativeIndicator, negativeSet, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, Function.comp_def] using!
    tendsto_negativeIndicator_apply_of_ne_zero hx hx0
theorem one_le_edist_negativeIndicator_iff {f g : α → ℝ} {x : α} :
    (1 : ℝ≥0∞) ≤ edist (negativeIndicator f x) (negativeIndicator g x) ↔
      x ∈ negativeSet f ∆ negativeSet g := by
  by_cases hf : x ∈ negativeSet f <;> by_cases hg : x ∈ negativeSet g <;>
    simp [negativeIndicator, hf, hg, symmDiff_def]
theorem tendsto_measure_negativeSet_symmDiff [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n))
    (huv : TendstoInMeasure μ u atTop v)
    (hv_zero : μ {x | v x = 0} = 0) :
    Tendsto (fun n ↦ μ (negativeSet (u n) ∆ negativeSet v)) atTop (𝓝 0) := by
  have hind := tendstoInMeasure_negativeIndicator hu huv hv_zero
  simpa only [one_le_edist_negativeIndicator_iff, Set.ofPred_mem_eq] using!
    hind (1 : ℝ≥0∞) (by simp)
theorem eLpNorm_one_negativeIndicator_sub_eq [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (negativeIndicator f - negativeIndicator g) 1 μ =
      μ (negativeSet f ∆ negativeSet g) := by
  simp only [negativeIndicator]
  rw [eLpNorm_indicator_sub_indicator (fun _ : α ↦ (1 : ℝ))
    (measurableSet_negativeSet hf).nullMeasurableSet
    (measurableSet_negativeSet hg).nullMeasurableSet]
  rw [eLpNorm_indicator_const
    ((measurableSet_negativeSet hf).symmDiff
      (measurableSet_negativeSet hg)).nullMeasurableSet
    (by simp) (by simp)]
  simp
theorem tendsto_eLpNorm_one_negativeIndicator_sub [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (huv : TendstoInMeasure μ u atTop v)
    (hv_zero : μ {x | v x = 0} = 0) :
    Tendsto
      (fun n ↦ eLpNorm (negativeIndicator (u n) - negativeIndicator v) 1 μ)
      atTop (𝓝 0) := by
  have hsymm := tendsto_measure_negativeSet_symmDiff hu huv hv_zero
  have heq :
      (fun n ↦ eLpNorm (negativeIndicator (u n) - negativeIndicator v) 1 μ) =
        fun n ↦ μ (negativeSet (u n) ∆ negativeSet v) := by
    funext n
    exact eLpNorm_one_negativeIndicator_sub_eq (hu n) hv
  rw [heq]
  exact hsymm
theorem tendsto_measureReal_negativeSet [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (huv : TendstoInMeasure μ u atTop v)
    (hv_zero : μ {x | v x = 0} = 0) :
    Tendsto (fun n ↦ μ.real (negativeSet (u n))) atTop
      (𝓝 (μ.real (negativeSet v))) := by
  have hsymm := tendsto_measure_negativeSet_symmDiff hu huv hv_zero
  have hsymm_real :
      Tendsto (fun n ↦ μ.real (negativeSet (u n) ∆ negativeSet v)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using!
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsymm
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ ?_) hsymm_real
  simpa only [Real.norm_eq_abs] using!
    abs_measureReal_sub_le_measureReal_symmDiff
      (measurableSet_negativeSet (hu n)).nullMeasurableSet
      (measurableSet_negativeSet hv).nullMeasurableSet
theorem tendsto_measure_negativeSet [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (huv : TendstoInMeasure μ u atTop v)
    (hv_zero : μ {x | v x = 0} = 0) :
    Tendsto (fun n ↦ μ (negativeSet (u n))) atTop
      (𝓝 (μ (negativeSet v))) := by
  apply (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top μ _) (measure_ne_top μ _)).mp
  simpa only [measureReal_def] using!
    tendsto_measureReal_negativeSet hu hv huv hv_zero
end
end Erdos1038
end
section
open scoped ENNReal
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
variable {α : Type*}
theorem tendsto_measure_negativeSet_of_tendsto_Lp
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ}
    (huv : Tendsto u atTop (𝓝 v))
    (hv_zero : μ {x | v x = 0} = 0) :
    Tendsto (fun n ↦ μ (negativeSet fun x ↦ u n x)) atTop
      (𝓝 (μ (negativeSet fun x ↦ v x))) := by
  exact tendsto_measure_negativeSet
    (fun n ↦ (Lp.stronglyMeasurable (u n)).measurable)
    (Lp.stronglyMeasurable v).measurable
    (tendstoInMeasure_of_tendsto_Lp huv) hv_zero
theorem tendsto_volume_negativeSetOn_Icc_of_tendsto_Lp
    {a b : ℝ} {u : ℕ → Lp ℝ 1 (volume.restrict (Icc a b))}
    {v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (huv : Tendsto u atTop (𝓝 v))
    (hv_zero : volume {x | x ∈ Icc a b ∧ v x = 0} = 0) :
    Tendsto (fun n ↦ volume {x | x ∈ Icc a b ∧ u n x < 0}) atTop
      (𝓝 (volume {x | x ∈ Icc a b ∧ v x < 0})) := by
  have hv_zero_restrict :
      (volume.restrict (Icc a b)) {x | v x = 0} = 0 := by
    rw [Measure.restrict_apply
      (measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable measurable_const)]
    rw [← hv_zero]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  have h := tendsto_measure_negativeSet_of_tendsto_Lp huv hv_zero_restrict
  have hu_measure (n : ℕ) :
      (volume.restrict (Icc a b)) (negativeSet fun x ↦ u n x) =
        volume {x | x ∈ Icc a b ∧ u n x < 0} := by
    rw [Measure.restrict_apply
      (measurableSet_negativeSet (Lp.stronglyMeasurable (u n)).measurable)]
    congr 1
    ext x
    simp only [negativeSet, mem_inter_iff, mem_ofPred_eq, and_comm]
  have hv_measure :
      (volume.restrict (Icc a b)) (negativeSet fun x ↦ v x) =
        volume {x | x ∈ Icc a b ∧ v x < 0} := by
    rw [Measure.restrict_apply
      (measurableSet_negativeSet (Lp.stronglyMeasurable v).measurable)]
    congr 1
    ext x
    simp only [negativeSet, mem_inter_iff, mem_ofPred_eq, and_comm]
  simpa only [hu_measure, hv_measure] using! h
theorem tendsto_volume_negativeSetOn_Icc_logarithmicPotentialLp_of_weak
    {P : ℕ → ProbabilityMeasure ℝ} {P₀ : ProbabilityMeasure ℝ}
    (hP : Tendsto P atTop (𝓝 P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀)
    {a b : ℝ} (hab : a ≤ b)
    (hzero : volume {x | x ∈ Icc a b ∧
      logarithmicPotentialLp a b hab P₀ hs₀ x = 0} = 0) :
    Tendsto
      (fun n ↦ volume {x | x ∈ Icc a b ∧
        logarithmicPotentialLp a b hab (P n) (hs n) x < 0})
      atTop
      (𝓝 (volume {x | x ∈ Icc a b ∧
        logarithmicPotentialLp a b hab P₀ hs₀ x < 0})) := by
  exact tendsto_volume_negativeSetOn_Icc_of_tendsto_Lp
    (tendsto_logarithmicPotentialLp_of_weak hP hs hs₀ hab) hzero
theorem tendsto_volume_negativeSetOn_negTwo_two_logarithmicPotentialLp_of_weak
    {P : ℕ → ProbabilityMeasure ℝ} {P₀ : ProbabilityMeasure ℝ}
    (hP : Tendsto P atTop (𝓝 P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P₀ hs₀ x = 0} = 0) :
    Tendsto
      (fun n ↦ volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num) (P n) (hs n) x < 0})
      atTop
      (𝓝 (volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num) P₀ hs₀ x < 0})) := by
  exact tendsto_volume_negativeSetOn_Icc_logarithmicPotentialLp_of_weak
    hP hs hs₀ (by norm_num) hzero
end
end Erdos1038
end
section
open scoped ENNReal Real BigOperators Polynomial BoundedContinuousFunction
open Filter MeasureTheory Set Polynomial Topology
namespace Erdos1038
noncomputable section
section UniformAverages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def multisetAverage (s : Multiset E) : E :=
  (s.card : ℝ)⁻¹ • s.sum
def uniformAverageSet (S : Set E) : Set E :=
  {x | ∃ s : Multiset E, s ≠ 0 ∧ (∀ y ∈ s, y ∈ S) ∧ multisetAverage s = x}
theorem mem_uniformAverageSet_singleton {S : Set E} {x : E} (hx : x ∈ S) :
    x ∈ uniformAverageSet S := by
  refine ⟨{x}, by simp, ?_, by simp [multisetAverage]⟩
  intro y hy
  rw [Multiset.mem_singleton.mp hy]
  exact hx
theorem mem_uniformAverageSet_rational_segment {S : Set E}
    {x y : E} (hx : x ∈ uniformAverageSet S) (hy : y ∈ uniformAverageSet S)
    {k n : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    ((k : ℝ) / n) • x + (((n - k : ℕ) : ℝ) / n) • y ∈
      uniformAverageSet S := by
  obtain ⟨s, hs0, hsS, rfl⟩ := hx
  obtain ⟨t, ht0, htS, rfl⟩ := hy
  let u : Multiset E := (k * t.card) • s + ((n - k) * s.card) • t
  have hscard : 0 < s.card := Multiset.card_pos.mpr hs0
  have htcard : 0 < t.card := Multiset.card_pos.mpr ht0
  have hucard : u.card = n * s.card * t.card := by
    simp only [u, Multiset.card_add, Multiset.card_nsmul]
    calc
      k * t.card * s.card + (n - k) * s.card * t.card =
          (k + (n - k)) * s.card * t.card := by ring
      _ = n * s.card * t.card := by rw [Nat.add_sub_of_le hkn]
  have hu0 : u ≠ 0 := by
    apply Multiset.card_pos.mp
    rw [hucard]
    positivity
  refine ⟨u, hu0, ?_, ?_⟩
  · intro z hz
    simp only [u, Multiset.mem_add, Multiset.mem_nsmul] at hz
    rcases hz with ⟨_, hzs⟩ | ⟨_, hzt⟩
    · exact hsS z hzs
    · exact htS z hzt
  · simp only [multisetAverage, u, Multiset.sum_add, Multiset.sum_nsmul, hucard]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hscard0 : (s.card : ℝ) ≠ 0 := by positivity
    have htcard0 : (t.card : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_mul, Nat.cast_sub hkn, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_add, smul_smul]
    have hcoef_s :
        ((n : ℝ) * s.card * t.card)⁻¹ * ((k : ℝ) * t.card) =
          ((k : ℝ) / n) * (s.card : ℝ)⁻¹ := by
      field_simp
    have hcoef_t :
        ((n : ℝ) * s.card * t.card)⁻¹ * (((n : ℝ) - k) * s.card) =
          (((n : ℝ) - k) / n) * (t.card : ℝ)⁻¹ := by
      field_simp
    rw [hcoef_s, hcoef_t]
theorem convex_closure_uniformAverageSet (S : Set E) :
    Convex ℝ (closure (uniformAverageSet S)) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  obtain ⟨xs, hxs, hxlim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨ys, hys, hylim⟩ := mem_closure_iff_seq_limit.mp hy
  have ha_one : a ≤ 1 := by linarith
  let q : ℕ → ℝ := fun m ↦
    (⌊a * ((m + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((m + 1 : ℕ) : ℝ)
  let r : ℕ → ℝ := fun m ↦
    (((m + 1 : ℕ) - ⌊a * ((m + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) /
      ((m + 1 : ℕ) : ℝ)
  have hcast : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto q atTop (𝓝 a) := by
    exact (tendsto_nat_floor_mul_div_atTop ha).comp hcast
  have hfloor (m : ℕ) :
      ⌊a * ((m + 1 : ℕ) : ℝ)⌋₊ ≤ m + 1 := by
    apply Nat.floor_le_of_le
    have hm : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hr : Tendsto r atTop (𝓝 b) := by
    have hsub : Tendsto (fun m ↦ (1 : ℝ) - q m) atTop (𝓝 (1 - a)) :=
      tendsto_const_nhds.sub hq
    have hb_eq : 1 - a = b := by linarith
    rw [hb_eq] at hsub
    convert! hsub using 1
    funext m
    simp only [r, q, Nat.cast_sub (hfloor m)]
    have hm0 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  let z : ℕ → E := fun m ↦ q m • xs m + r m • ys m
  have hzmem (m : ℕ) : z m ∈ uniformAverageSet S := by
    exact mem_uniformAverageSet_rational_segment (hxs m) (hys m)
      (hfloor m) (Nat.succ_pos m)
  have hzlim : Tendsto z atTop (𝓝 (a • x + b • y)) :=
    (hq.smul hxlim).add (hr.smul hylim)
  exact mem_closure_iff_seq_limit.mpr ⟨z, hzmem, hzlim⟩
theorem closedConvexHull_subset_closure_uniformAverageSet (S : Set E) :
    closedConvexHull ℝ S ⊆ closure (uniformAverageSet S) := by
  apply closedConvexHull_min
  · intro x hx
    exact subset_closure (mem_uniformAverageSet_singleton hx)
  · exact convex_closure_uniformAverageSet S
  · exact isClosed_closure
end UniformAverages
def uniformMultisetProbability {α : Type*} [MeasurableSpace α]
    (s : Multiset α) (hs : s ≠ 0) : ProbabilityMeasure α :=
  ⟨(multisetCountPMF s hs).toMeasure, inferInstance⟩
theorem integral_uniformMultisetProbability {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Multiset α) (hs : s ≠ 0)
    (g : α → ℝ) :
    ∫ x, g x ∂(uniformMultisetProbability s hs : Measure α) =
      (s.map g).sum / (s.card : ℝ) := by
  classical
  let p : PMF α := multisetCountPMF s hs
  have hfinite : p.support.Finite := by
    change (multisetCountPMF s hs).support.Finite
    rw [multisetCountPMF_support]
    exact s.toFinset.finite_toSet
  have hintOn : IntegrableOn g p.support p.toMeasure :=
    IntegrableOn.of_finite hfinite
  have hint : Integrable g p.toMeasure := by
    rw [← p.restrict_toMeasure_support]
    exact hintOn
  change ∫ x, g x ∂p.toMeasure = _
  rw [PMF.integral_eq_tsum p g hint]
  rw [tsum_eq_sum (s := s.toFinset)]
  · rw [Finset.sum_multiset_map_count, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [p, multisetCountPMF_apply]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp only [nsmul_eq_mul]
    ring
  · intro x hx
    have hx' : x ∉ s := by simpa using! hx
    simp only [p, multisetCountPMF_apply]
    rw [Multiset.count_eq_zero.mpr hx']
    simp
theorem integral_uniformMultisetProbability_eq_multisetAverage
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Multiset α) (hs : s ≠ 0) (g : α → ℝ) :
    ∫ x, g x ∂(uniformMultisetProbability s hs : Measure α) =
      multisetAverage (s.map g) := by
  rw [integral_uniformMultisetProbability]
  simp only [multisetAverage, Multiset.card_map, smul_eq_mul, inv_mul_eq_div]
def momentVector (d : ℕ) (x : RootInterval) : Fin d → ℝ :=
  fun k ↦ (x.1) ^ (k : ℕ)
theorem continuous_momentVector (d : ℕ) : Continuous (momentVector d) := by
  apply continuous_pi
  intro k
  exact continuous_subtype_val.pow k
abbrev MomentSpace (d : ℕ) := Fin d → ℝ
def momentVectorBCF (d : ℕ) : RootInterval →ᵇ MomentSpace d :=
  BoundedContinuousFunction.mkOfCompact ⟨momentVector d, continuous_momentVector d⟩
theorem momentVectorBCF_apply (d : ℕ) (x : RootInterval) :
    momentVectorBCF d x = momentVector d x :=
  rfl
theorem exists_multiset_map_eq_of_forall_mem_range
    {X Y : Type*} (F : X → Y) (t : Multiset Y)
    (ht : ∀ y ∈ t, y ∈ range F) :
    ∃ s : Multiset X, s.map F = t := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons y t ih =>
      obtain ⟨x, hx⟩ := ht y (by simp)
      obtain ⟨s, hs⟩ := ih (fun z hz ↦ ht z (by simp [hz]))
      refine ⟨x ::ₘ s, ?_⟩
      simp only [Multiset.map_cons, hx, hs]
theorem integral_momentVector_mem_closure_uniformAverageSet
    (Q : ProbabilityMeasure RootInterval) (d : ℕ) :
    (∫ x, momentVector d x ∂(Q : Measure RootInterval)) ∈
      closure (uniformAverageSet (range (momentVector d))) := by
  apply closedConvexHull_subset_closure_uniformAverageSet
  apply convex_closedConvexHull.integral_mem isClosed_closedConvexHull
  · exact Eventually.of_forall fun x ↦ subset_closedConvexHull (mem_range_self x)
  · simpa only [momentVectorBCF_apply] using! (momentVectorBCF d).integrable (Q : Measure RootInterval)
theorem exists_rootMultiset_moment_approx
    (Q : ProbabilityMeasure RootInterval) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Multiset RootInterval, s ≠ 0 ∧
      ‖multisetAverage (s.map (momentVector d)) -
        ∫ x, momentVector d x ∂(Q : Measure RootInterval)‖ < ε := by
  have hclosure := integral_momentVector_mem_closure_uniformAverageSet Q d
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hclosure ε hε
  obtain ⟨t, ht0, htRange, havg⟩ := hz
  obtain ⟨s, hsmap⟩ := exists_multiset_map_eq_of_forall_mem_range
    (momentVector d) t htRange
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs, Multiset.map_zero] at hsmap
    exact ht0 hsmap.symm
  refine ⟨s, hs0, ?_⟩
  have havg' : multisetAverage (s.map (momentVector d)) = z := by
    rw [hsmap]
    exact havg
  rw [havg']
  simpa only [dist_eq_norm, norm_sub_rev] using! hdist
def approximatingRootMultiset (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    Multiset RootInterval :=
  Classical.choose (exists_rootMultiset_moment_approx Q (n + 1)
    (show 0 < (1 : ℝ) / (n + 1) by positivity))
theorem approximatingRootMultiset_ne_zero
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    approximatingRootMultiset Q n ≠ 0 :=
  (Classical.choose_spec (exists_rootMultiset_moment_approx Q (n + 1)
    (show 0 < (1 : ℝ) / (n + 1) by positivity))).1
theorem approximatingRootMultiset_moment_error
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    ‖multisetAverage ((approximatingRootMultiset Q n).map (momentVector (n + 1))) -
      ∫ x, momentVector (n + 1) x ∂(Q : Measure RootInterval)‖ <
        (1 : ℝ) / (n + 1) :=
  (Classical.choose_spec (exists_rootMultiset_moment_approx Q (n + 1)
    (show 0 < (1 : ℝ) / (n + 1) by positivity))).2
theorem multisetAverage_map_apply {ι : Type*} [Fintype ι]
    (s : Multiset (ι → ℝ)) (i : ι) :
    multisetAverage (s.map fun f ↦ f i) = multisetAverage s i := by
  have hsum : (s.map fun f ↦ f i).sum = s.sum i := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons f s ih => simp [ih]
  simp only [multisetAverage, Multiset.card_map, smul_eq_mul, Pi.smul_apply]
  rw [hsum]
theorem tendsto_multisetAverage_pow_approximatingRootMultiset
    (Q : ProbabilityMeasure RootInterval) (k : ℕ) :
    Tendsto
      (fun n ↦ multisetAverage
        ((approximatingRootMultiset Q n).map fun x ↦ (x.1) ^ k))
      atTop (𝓝 (∫ x, (x.1) ^ k ∂(Q : Measure RootInterval))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heps : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < ε :=
    hinv.eventually (Iio_mem_nhds hε)
  rw [eventually_atTop] at heps
  obtain ⟨N, hN⟩ := heps
  refine ⟨max N k, ?_⟩
  intro n hn
  have hnε : (1 : ℝ) / (n + 1) < ε := hN n ((le_max_left N k).trans hn)
  have hkn : k ≤ n := (le_max_right N k).trans hn
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
  have hint :
      (∫ x, momentVector (n + 1) x ∂(Q : Measure RootInterval)) i =
        ∫ x, (x.1) ^ k ∂(Q : Measure RootInterval) := by
    have hvecint : Integrable (momentVector (n + 1)) (Q : Measure RootInterval) := by
      simpa only [momentVectorBCF_apply] using!
        (momentVectorBCF (n + 1)).integrable (Q : Measure RootInterval)
    simpa only [momentVector, i] using!
      ((ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).integral_comp_comm
        hvecint).symm
  have havg :
      multisetAverage
          ((approximatingRootMultiset Q n).map fun x ↦ (x.1) ^ k) =
        multisetAverage
          ((approximatingRootMultiset Q n).map (momentVector (n + 1))) i := by
    simpa only [Multiset.map_map, Function.comp_apply, momentVector, i] using!
      (multisetAverage_map_apply
        ((approximatingRootMultiset Q n).map (momentVector (n + 1))) i)
  rw [dist_eq_norm, havg, ← hint, ← Pi.sub_apply]
  exact (norm_le_pi_norm _ i).trans_lt
    ((approximatingRootMultiset_moment_error Q n).trans hnε)
def empiricalApproximation (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    ProbabilityMeasure RootInterval :=
  uniformMultisetProbability (approximatingRootMultiset Q n)
    (approximatingRootMultiset_ne_zero Q n)
theorem integral_empiricalApproximation
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) (g : RootInterval → ℝ) :
    ∫ x, g x ∂(empiricalApproximation Q n : Measure RootInterval) =
      multisetAverage ((approximatingRootMultiset Q n).map g) := by
  exact integral_uniformMultisetProbability_eq_multisetAverage _ _ _
theorem tendsto_integral_pow_empiricalApproximation
    (Q : ProbabilityMeasure RootInterval) (k : ℕ) :
    Tendsto
      (fun n ↦ ∫ x, (x.1) ^ k ∂(empiricalApproximation Q n : Measure RootInterval))
      atTop (𝓝 (∫ x, (x.1) ^ k ∂(Q : Measure RootInterval))) := by
  simpa only [integral_empiricalApproximation] using!
    tendsto_multisetAverage_pow_approximatingRootMultiset Q k
theorem integral_polynomial_eval_rootInterval
    (R : ProbabilityMeasure RootInterval) (p : Polynomial ℝ) :
    ∫ x, p.eval x.1 ∂(R : Measure RootInterval) =
      ∑ k ∈ p.support, p.coeff k *
        ∫ x, (x.1) ^ k ∂(R : Measure RootInterval) := by
  classical
  have hfun : (fun x : RootInterval ↦ p.eval x.1) =
      fun x : RootInterval ↦ ∑ k ∈ p.support, p.coeff k * (x.1) ^ k := by
    funext x
    rw [p.eval_eq_sum, Polynomial.sum_def]
  rw [hfun, integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k hk
    let f : RootInterval →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ p.coeff k * (x.1) ^ k, by fun_prop⟩
    exact f.integrable (R : Measure RootInterval)
theorem tendsto_integral_polynomial_empiricalApproximation
    (Q : ProbabilityMeasure RootInterval) (p : Polynomial ℝ) :
    Tendsto
      (fun n ↦ ∫ x, p.eval x.1 ∂(empiricalApproximation Q n : Measure RootInterval))
      atTop (𝓝 (∫ x, p.eval x.1 ∂(Q : Measure RootInterval))) := by
  simp_rw [integral_polynomial_eval_rootInterval]
  exact tendsto_finsetSum p.support fun k hk ↦
    (tendsto_integral_pow_empiricalApproximation Q k).const_mul (p.coeff k)
theorem tendsto_empiricalApproximation
    (Q : ProbabilityMeasure RootInterval) :
    Tendsto (empiricalApproximation Q) atTop (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let fc : C(RootInterval, ℝ) := ⟨f, f.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap
    (-1) 1 fc (ε / 3) (by linarith)
  have hpoly := tendsto_integral_polynomial_empiricalApproximation Q p
  rw [Metric.tendsto_atTop] at hpoly
  obtain ⟨N, hN⟩ := hpoly (ε / 3) (by linarith)
  have herror (R : ProbabilityMeasure RootInterval) :
      dist (∫ x, f x ∂(R : Measure RootInterval))
        (∫ x, p.eval x.1 ∂(R : Measure RootInterval)) ≤ ε / 3 := by
    have hfint : Integrable f (R : Measure RootInterval) := f.integrable _
    let pf : RootInterval →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ p.eval x.1, by fun_prop⟩
    have hpint : Integrable (fun x : RootInterval ↦ p.eval x.1)
        (R : Measure RootInterval) := by
      simpa only [pf] using! pf.integrable (R : Measure RootInterval)
    rw [dist_eq_norm, ← integral_sub hfint hpint]
    calc
      ‖∫ x, f x - p.eval x.1 ∂(R : Measure RootInterval)‖ ≤
          (ε / 3) * (R : Measure RootInterval).real univ := by
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall fun x ↦ by
          have hx :=
            (p.toContinuousMapOn RootInterval - fc).norm_coe_le_norm x
          have hx' := hx.trans (le_of_lt hp)
          simpa only [Polynomial.toContinuousMapOn_apply, fc,
            ContinuousMap.sub_apply, norm_sub_rev] using! hx'
      _ = ε / 3 := by simp
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    dist (∫ x, f x ∂(empiricalApproximation Q n : Measure RootInterval))
        (∫ x, f x ∂(Q : Measure RootInterval)) ≤
        dist (∫ x, f x ∂(empiricalApproximation Q n : Measure RootInterval))
            (∫ x, p.eval x.1 ∂(empiricalApproximation Q n : Measure RootInterval)) +
          (dist (∫ x, p.eval x.1 ∂(empiricalApproximation Q n : Measure RootInterval))
              (∫ x, p.eval x.1 ∂(Q : Measure RootInterval)) +
            dist (∫ x, p.eval x.1 ∂(Q : Measure RootInterval))
              (∫ x, f x ∂(Q : Measure RootInterval))) := by
      let A := ∫ x, f x ∂(empiricalApproximation Q n : Measure RootInterval)
      let B := ∫ x, p.eval x.1 ∂(empiricalApproximation Q n : Measure RootInterval)
      let C := ∫ x, p.eval x.1 ∂(Q : Measure RootInterval)
      let D := ∫ x, f x ∂(Q : Measure RootInterval)
      change dist A D ≤ dist A B + (dist B C + dist C D)
      calc
        dist A D ≤ dist A B + dist B D := dist_triangle A B D
        _ ≤ dist A B + (dist B C + dist C D) := by
          gcongr
          exact dist_triangle B C D
    _ < ε := by
      have hleft := herror (empiricalApproximation Q n)
      have hmiddle := hN n hn
      have hright :
          dist (∫ x, p.eval x.1 ∂(Q : Measure RootInterval))
            (∫ x, f x ∂(Q : Measure RootInterval)) ≤ ε / 3 := by
        simpa only [dist_comm] using! herror Q
      linarith
def polynomialOfRootMultiset (s : Multiset RootInterval) : Polynomial ℝ :=
  ((s.map ((↑) : RootInterval → ℝ)).map fun r ↦ X - C r).prod
theorem polynomialOfRootMultiset_monic (s : Multiset RootInterval) :
    (polynomialOfRootMultiset s).Monic := by
  exact Polynomial.monic_multisetProd_X_sub_C
    (s.map ((↑) : RootInterval → ℝ))
theorem roots_polynomialOfRootMultiset (s : Multiset RootInterval) :
    (polynomialOfRootMultiset s).roots =
      s.map ((↑) : RootInterval → ℝ) := by
  exact Polynomial.roots_multiset_prod_X_sub_C _
theorem natDegree_polynomialOfRootMultiset (s : Multiset RootInterval) :
    (polynomialOfRootMultiset s).natDegree = s.card := by
  rw [polynomialOfRootMultiset,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
theorem polynomialOfRootMultiset_ne_one {s : Multiset RootInterval} (hs : s ≠ 0) :
    polynomialOfRootMultiset s ≠ 1 := by
  intro hone
  have hdegree : (polynomialOfRootMultiset s).natDegree = 0 := by
    rw [hone]
    simp
  rw [natDegree_polynomialOfRootMultiset, Multiset.card_eq_zero] at hdegree
  exact hs hdegree
theorem isAdmissible_polynomialOfRootMultiset
    {s : Multiset RootInterval} (hs : s ≠ 0) :
    IsAdmissible (polynomialOfRootMultiset s) := by
  refine ⟨polynomialOfRootMultiset_monic s,
    polynomialOfRootMultiset_ne_one hs, ?_⟩
  rw [roots_polynomialOfRootMultiset]
  have hfilter :
      (s.map ((↑) : RootInterval → ℝ)).filter
        (fun x ↦ x ∈ Icc (-1 : ℝ) 1) =
          s.map ((↑) : RootInterval → ℝ) := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact r.2
  rw [hfilter, Multiset.card_map, natDegree_polynomialOfRootMultiset]
def approximatingPolynomial (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    Polynomial ℝ :=
  polynomialOfRootMultiset (approximatingRootMultiset Q n)
theorem approximatingPolynomial_admissible
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    IsAdmissible (approximatingPolynomial Q n) :=
  isAdmissible_polynomialOfRootMultiset
    (approximatingRootMultiset_ne_zero Q n)
def uniformRealRootMultisetProbability (s : Multiset RootInterval) (hs : s ≠ 0) :
    ProbabilityMeasure ℝ :=
  uniformMultisetProbability (s.map ((↑) : RootInterval → ℝ))
    (fun h ↦ hs (Multiset.map_eq_zero.mp h))
theorem empiricalRootProbability_polynomialOfRootMultiset
    (s : Multiset RootInterval) (hs : s ≠ 0) :
    empiricalRootProbability (polynomialOfRootMultiset s)
        (isAdmissible_polynomialOfRootMultiset hs) =
      uniformRealRootMultisetProbability s hs := by
  apply ProbabilityMeasure.toMeasure_injective
  change (multisetCountPMF (polynomialOfRootMultiset s).roots _).toMeasure =
    (multisetCountPMF (s.map ((↑) : RootInterval → ℝ)) _).toMeasure
  simp only [roots_polynomialOfRootMultiset]
theorem empiricalRootProbability_approximatingPolynomial
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) :
    empiricalRootProbability (approximatingPolynomial Q n)
        (approximatingPolynomial_admissible Q n) =
      uniformRealRootMultisetProbability (approximatingRootMultiset Q n)
        (approximatingRootMultiset_ne_zero Q n) := by
  exact empiricalRootProbability_polynomialOfRootMultiset _ _
theorem integral_uniformRealRootMultisetProbability
    (s : Multiset RootInterval) (hs : s ≠ 0) (g : ℝ → ℝ) :
    ∫ x, g x ∂(uniformRealRootMultisetProbability s hs : Measure ℝ) =
      multisetAverage (s.map fun r ↦ g r.1) := by
  rw [uniformRealRootMultisetProbability]
  rw [integral_uniformMultisetProbability_eq_multisetAverage]
  congr 1
  simp only [Multiset.map_map, Function.comp_apply]
theorem integral_uniformRealRootMultisetProbability_eq_empiricalApproximation
    (Q : ProbabilityMeasure RootInterval) (n : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(uniformRealRootMultisetProbability
        (approximatingRootMultiset Q n)
        (approximatingRootMultiset_ne_zero Q n) : Measure ℝ) =
      ∫ r, g r.1 ∂(empiricalApproximation Q n : Measure RootInterval) := by
  rw [integral_uniformRealRootMultisetProbability,
    integral_empiricalApproximation]
theorem integral_probabilityMeasureToRootInterval
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) (g : ℝ → ℝ) :
    ∫ r, g r.1 ∂(probabilityMeasureToRootInterval P hP : Measure RootInterval) =
      ∫ x, g x ∂(P : Measure ℝ) := by
  change (∫ r : RootInterval, g r.1 ∂(Measure.comap
    ((↑) : RootInterval → ℝ) (P : Measure ℝ))) = ∫ x, g x ∂(P : Measure ℝ)
  rw [integral_subtype_comap measurableSet_Icc g]
  have hmem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ RootInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hP
  rw [Measure.restrict_eq_self_of_ae_mem hmem]
theorem tendsto_empiricalRootProbability_approximatingPolynomial
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    Tendsto
      (fun n ↦
        let Q := probabilityMeasureToRootInterval P hP
        empiricalRootProbability (approximatingPolynomial Q n)
          (approximatingPolynomial_admissible Q n))
      atTop (𝓝 P) := by
  let Q := probabilityMeasureToRootInterval P hP
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let fsub : RootInterval →ᵇ ℝ :=
    f.compContinuous ⟨((↑) : RootInterval → ℝ), continuous_subtype_val⟩
  have hsub :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_empiricalApproximation Q)) fsub
  have hleft (n : ℕ) :
      (∫ x, f x ∂(empiricalRootProbability (approximatingPolynomial Q n)
        (approximatingPolynomial_admissible Q n) : Measure ℝ)) =
        ∫ r, f r.1 ∂(empiricalApproximation Q n : Measure RootInterval) := by
    rw [empiricalRootProbability_approximatingPolynomial]
    exact integral_uniformRealRootMultisetProbability_eq_empiricalApproximation Q n f
  have hright :
      (∫ r, f r.1 ∂(Q : Measure RootInterval)) =
        ∫ x, f x ∂(P : Measure ℝ) := by
    exact integral_probabilityMeasureToRootInterval P hP f
  simpa only [Q, hleft, hright, fsub,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using! hsub
def recoveryPolynomial (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) (n : ℕ) : Polynomial ℝ :=
  approximatingPolynomial (probabilityMeasureToRootInterval P hP) n
theorem recoveryPolynomial_admissible (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) (n : ℕ) :
    IsAdmissible (recoveryPolynomial P hP n) :=
  approximatingPolynomial_admissible _ n
def recoveryEmpiricalRootProbability (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) (n : ℕ) : ProbabilityMeasure ℝ :=
  empiricalRootProbability (recoveryPolynomial P hP n)
    (recoveryPolynomial_admissible P hP n)
theorem recoveryEmpiricalRootProbability_supported (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) (n : ℕ) :
    IsRootIntervalSupported (recoveryEmpiricalRootProbability P hP n) :=
  empiricalRootProbability_supported_Icc _ _
theorem tendsto_recoveryEmpiricalRootProbability
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    Tendsto (recoveryEmpiricalRootProbability P hP) atTop (𝓝 P) := by
  simpa only [recoveryEmpiricalRootProbability, recoveryPolynomial] using!
    tendsto_empiricalRootProbability_approximatingPolynomial P hP
theorem tendsto_volume_negativeSetOn_negTwo_two_recoveryPotential
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P hP x = 0} = 0) :
    Tendsto
      (fun n ↦ volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num)
          (recoveryEmpiricalRootProbability P hP n)
          (recoveryEmpiricalRootProbability_supported P hP n) x < 0})
      atTop
      (𝓝 (volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num) P hP x < 0})) := by
  exact tendsto_volume_negativeSetOn_negTwo_two_logarithmicPotentialLp_of_weak
    (tendsto_recoveryEmpiricalRootProbability P hP)
    (recoveryEmpiricalRootProbability_supported P hP) hP hzero
theorem exists_admissiblePolynomials_empiricalRootProbability_tendsto
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ empiricalRootProbability (f n).1 (f n).2)
        atTop (𝓝 P) := by
  let Q := probabilityMeasureToRootInterval P hP
  let f : ℕ → AdmissiblePolynomial := fun n ↦
    ⟨approximatingPolynomial Q n, approximatingPolynomial_admissible Q n⟩
  refine ⟨f, ?_⟩
  simpa only [f, Q] using!
    tendsto_empiricalRootProbability_approximatingPolynomial P hP
end
end Erdos1038
end
section
open scoped ENNReal Real BigOperators Polynomial
open Filter MeasureTheory Set Polynomial Topology
namespace Erdos1038
noncomputable section
theorem integral_empiricalRootProbability_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Polynomial ℝ) (hf : IsAdmissible f)
    (g : ℝ → E) :
    ∫ r, g r ∂(empiricalRootProbability f hf : Measure ℝ) =
      (f.natDegree : ℝ)⁻¹ • (f.roots.map g).sum := by
  let p : PMF ℝ := empiricalRootPMF f hf
  have hfinite : p.support.Finite := by
    rw [empiricalRootPMF_support f hf]
    exact rootSet_finite f
  have hintOn : IntegrableOn g p.support p.toMeasure :=
    MeasureTheory.IntegrableOn.of_finite hfinite
  have hint : Integrable g p.toMeasure := by
    rw [← p.restrict_toMeasure_support]
    exact hintOn
  change ∫ r, g r ∂p.toMeasure = _
  rw [PMF.integral_eq_tsum p g hint]
  classical
  rw [tsum_eq_sum (s := f.roots.toFinset)]
  · rw [Finset.sum_multiset_map_count, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    dsimp [p, empiricalRootPMF]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [hf.card_roots_eq_natDegree]
    rw [div_eq_mul_inv, mul_comm]
    simp only [mul_smul, Nat.cast_smul_eq_nsmul]
  · intro r hr
    have hr' : r ∉ f.roots := by simpa using! hr
    dsimp [p, empiricalRootPMF]
    rw [Multiset.count_eq_zero.mpr hr']
    simp
theorem memLp_empiricalPotential_Icc
    (f : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b) :
    MemLp (empiricalPotential f) 1 (volume.restrict (Icc a b)) := by
  rw [memLp_one_iff_integrable]
  have hsum (s : Multiset ℝ) :
      IntegrableOn (fun x ↦ (s.map fun r ↦ logKernel r x).sum)
        (Icc a b) volume := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      simpa only [Multiset.map_cons, Multiset.sum_cons] using!
        (integrableOn_logKernel_Icc (t := r) hab).add ih
  have h := (hsum f.roots).const_mul (f.natDegree : ℝ)⁻¹
  simpa only [empiricalPotential, logKernel] using! h
theorem logarithmicPotentialLp_empirical_ae
    (f : Polynomial ℝ) (hf : IsAdmissible f) {a b : ℝ} (hab : a ≤ b) :
    logarithmicPotentialLp a b hab (empiricalRootProbability f hf)
        (empiricalRootProbability_supported_Icc f hf) =ᵐ[volume.restrict (Icc a b)]
      empiricalPotential f := by
  rw [logarithmicPotentialLp_eq_integral hab (empiricalRootProbability f hf)
      (empiricalRootProbability_supported_Icc f hf),
    integral_empiricalRootProbability_banach]
  have hsum (s : Multiset ℝ) :
      (s.map fun r ↦ logKernelLp a b r hab).sum =ᵐ[volume.restrict (Icc a b)]
        fun x ↦ (s.map fun r ↦ logKernel r x).sum := by
    induction s using Multiset.induction_on with
    | empty =>
      simpa only [Multiset.map_zero, Multiset.sum_zero] using!
        (Lp.coeFn_zero ℝ 1 (volume.restrict (Icc a b)))
    | cons r s ih =>
      filter_upwards [Lp.coeFn_add (logKernelLp a b r hab)
          (s.map fun r ↦ logKernelLp a b r hab).sum,
        logKernelLp_coeFn hab, ih] with x hadd hr hs
      simpa only [Multiset.map_cons, Multiset.sum_cons] using!
        hadd.trans (congrArg₂ (· + ·) hr hs)
  filter_upwards [Lp.coeFn_smul (f.natDegree : ℝ)⁻¹
      (f.roots.map fun r ↦ logKernelLp a b r hab).sum,
    hsum f.roots] with x hsmul hsumx
  rw [hsmul]
  change (f.natDegree : ℝ)⁻¹ *
      (f.roots.map fun r ↦ logKernelLp a b r hab).sum x = empiricalPotential f x
  rw [hsumx]
  rfl
theorem potentialNegativeSet_subset_Icc_negTwo_two
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    potentialNegativeSet f ⊆ Icc (-2 : ℝ) 2 := by
  intro x hx
  by_cases hroot : x ∈ rootSet f
  · have hxroot : x ∈ f.roots := mem_rootSet_iff.mp hroot
    have hI := hf.root_mem_Icc hxroot
    constructor
    · linarith [hI.1]
    · linarith [hI.2]
  · have hsub : x ∈ sublevelSet f :=
      (empiricalPotential_neg_iff_sublevel hf hroot).mp hx
    exact Ioo_subset_Icc_self (hf.sublevelSet_subset_Ioo hsub)
theorem sublevelVolume_eq_volume_empiricalPotential_negativeOn_negTwo_two
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    sublevelVolume f =
      volume {x | x ∈ Icc (-2 : ℝ) 2 ∧ empiricalPotential f x < 0} := by
  rw [sublevelVolume_eq_volume_potentialNegativeSet hf]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨potentialNegativeSet_subset_Icc_negTwo_two hf hx, hx⟩
  · exact fun hx ↦ hx.2
theorem volume_logarithmicPotentialLp_empirical_negativeOn_negTwo_two
    (f : Polynomial ℝ) (hf : IsAdmissible f) :
    volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num)
          (empiricalRootProbability f hf)
          (empiricalRootProbability_supported_Icc f hf) x < 0} =
      sublevelVolume f := by
  rw [sublevelVolume_eq_volume_empiricalPotential_negativeOn_negTwo_two hf]
  apply measure_congr
  have hae := logarithmicPotentialLp_empirical_ae f hf (a := -2) (b := 2) (by norm_num)
  change ∀ᵐ x ∂volume.restrict (Icc (-2 : ℝ) 2),
    logarithmicPotentialLp (-2) 2 (by norm_num)
      (empiricalRootProbability f hf)
      (empiricalRootProbability_supported_Icc f hf) x =
        empiricalPotential f x at hae
  have hae' := (ae_restrict_iff' measurableSet_Icc).mp hae
  filter_upwards [hae'] with x hx
  change (x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num)
        (empiricalRootProbability f hf)
        (empiricalRootProbability_supported_Icc f hf) x < 0) ↔
    (x ∈ Icc (-2 : ℝ) 2 ∧ empiricalPotential f x < 0)
  by_cases hmem : x ∈ Icc (-2 : ℝ) 2
  · simp only [hmem, true_and]
    rw [hx hmem]
  · simp only [hmem, false_and]
theorem tendsto_sublevelVolume_recoveryPolynomial
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P hP x = 0} = 0) :
    Tendsto
      (fun n ↦ sublevelVolume (recoveryPolynomial P hP n)) atTop
      (𝓝 (volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num) P hP x < 0})) := by
  have h := tendsto_volume_negativeSetOn_negTwo_two_recoveryPotential P hP hzero
  convert! h using 1
  funext n
  symm
  simpa only [recoveryEmpiricalRootProbability] using!
    volume_logarithmicPotentialLp_empirical_negativeOn_negTwo_two
      (recoveryPolynomial P hP n) (recoveryPolynomial_admissible P hP n)
theorem exists_admissiblePolynomials_sublevelVolume_tendsto
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P hP x = 0} = 0) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
          logarithmicPotentialLp (-2) 2 (by norm_num) P hP x < 0})) := by
  let f : ℕ → AdmissiblePolynomial := fun n ↦
    ⟨recoveryPolynomial P hP n, recoveryPolynomial_admissible P hP n⟩
  refine ⟨f, ?_⟩
  simpa only [f] using! tendsto_sublevelVolume_recoveryPolynomial P hP hzero
theorem exists_admissiblePolynomials_sublevelVolume_tendsto_of_eq
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P hP x = 0} = 0)
    {V : ℝ≥0∞}
    (hvolume : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num) P hP x < 0} = V) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 V) := by
  simpa only [hvolume] using!
    exists_admissiblePolynomials_sublevelVolume_tendsto P hP hzero
end
end Erdos1038
end
