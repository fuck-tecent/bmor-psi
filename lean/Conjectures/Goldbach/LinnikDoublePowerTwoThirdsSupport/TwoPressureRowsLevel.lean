import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDetectDefs
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoScale
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsCert
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressurePoly

/- TwoTruncDefs -/
section

/-! Finite exclusion of the smallest prime factors. -/
namespace Lin2.Trunc
open Finset
noncomputable section

def partialSum (y j n : ℕ) : ℝ :=
  ∑ d ∈ ((n.primeFactors.filter fun p => p < y).powerset.filter fun s => s.card < j),
    (-1 : ℝ) ^ d.card

def sift (y n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, y ≤ p then 1 else 0

def y (N : ℕ) : ℕ := ⌈Real.exp (Real.log (N : ℝ) ^ (0.6 : ℝ))⌉₊

def j (N : ℕ) : ℕ := ⌈Real.log (N : ℝ) ^ (0.2 : ℝ)⌉₊

end
end Lin2.Trunc

end

/- TwoDetectSize -/
section

/-! Simultaneous bounds for the mean and the absolute coefficient sum
of a detector at a variable scale. -/
namespace Lin2
open Finset Filter
noncomputable section

def Detector.total {N : ℕ} {A : Set ℝ} (P : Detector N A) : ℝ :=
  ∑ h ∈ P.freq, ‖P.coeff h‖

def Detector.good {N : ℕ} {A : Set ℝ} (P : Detector N A) (Z : ℕ) (η : ℝ) : Prop :=
  (Z:ℝ)^2 * ‖P.coeff 0‖ + P.total ≤ (Z:ℝ)^(1-η)

def Digital (α r : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/10 ∧ ∀ᶠ N : ℕ in atTop,
    ∀ Z : ℕ, Trunc.y N ≤ 2*Z → (Z : ℝ) ≤ (N:ℝ)^α →
      ∃ P : Detector N (band (len N) r), P.good Z η

def Detector.restrict {N : ℕ} {A B : Set ℝ} (P : Detector N A) (hs : B ⊆ A) :
    Detector N B where
  val := P.val
  freq := P.freq
  coeff := P.coeff
  zero_mem := P.zero_mem
  small := P.small
  nonneg := P.nonneg
  detects x hx := P.detects x (hs hx)
  expansion := P.expansion

theorem Detector.good.restrict {N Z : ℕ} {η : ℝ} {A B : Set ℝ} {P : Detector N A}
    (hp : P.good Z η) (hs : B ⊆ A) : (P.restrict hs).good Z η := hp

end
end Lin2

end

/- TwoDirectionDefs -/
section

/-! A polynomial test for a supporting half-plane and a detector on a variable set. -/

namespace Lin2
open Filter

def DigitalOn (α : ℝ) (A : ℕ → Set ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/10 ∧ ∀ᶠ N : ℕ in atTop,
    ∀ Z : ℕ, Trunc.y N ≤ 2*Z → (Z : ℝ) ≤ (N:ℝ)^α →
      ∃ P : Detector N (A (len N)), P.good Z η

namespace Pressure

def Test (α r : ℝ) (u : ℂ) : Prop :=
  ∃ (p : Polynomial ℝ) (T : ℕ) (B G : ℝ) (A : Finset (ℝ × ℝ)),
    0 < T ∧ α * Real.log 2 + 0.000004 ≤ B ∧ G + 0.000004 ≤ B ∧
    (∀ a ∈ A, Bound u a.1 a.2) ∧
    (∀ y : ℝ, ((99785298/100000000)*r + (1/50)*u.re)/(1+1/50) ≤ y → 1 ≤ p.eval y) ∧
    (∀ y : ℝ, |y| ≤ 1 → ∃ a ∈ A,
      |p.eval y| ≤ Real.exp ((T:ℝ)*(-B + a.1*y - a.2))) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(p.map (algebraMap ℝ ℂ)).eval z‖ ≤ Real.exp ((T:ℝ)*G))

end Pressure
end Lin2

end

/- TwoPressureTest -/
section

/-! Normalize each polynomial by its certified value at the edge of
the half-plane. Neither the degree nor the number of slopes varies with L. -/
namespace Lin2.Pressure
open Polynomial

theorem test_of_bounds {i : ℕ} (hi : i < 25) {α r : ℝ}
    (ps : Roots) (D H E : ℝ) (hH : RealOK i ps H) (hE : CircleOK ps E)
    (hD : LowerOK ps D (((99785298/100000000)*r + (1/50)*(net[i]!).val.re)/(1+1/50)))
    (hh : α * Real.log 2 + 0.000004 ≤ D-H) (he : (E-D)+0.000004 ≤ D-H) :
    Test α r (net[i]!).val := by
  classical
  let price (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ)/100, (p.2 : ℝ)/100000000)
  let A := ((charges i).map price).toFinset
  let c := Real.exp (-(10000000*D))
  refine ⟨C c * rawPoly ps, 10000000, D-H, E-D, A, by decide, hh, he, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact charges_bound hi huv
  · intro y hy
    rw [eval_mul, eval_C]
    exact (show 1 = c * Real.exp (10000000*D) by
      rw [show c = Real.exp (-(10000000*D)) by rfl, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero]).le.trans (mul_le_mul_of_nonneg_left (hD.eval y hy) (Real.exp_pos _).le)
  · intro y hy
    obtain ⟨u,v,huv,hb⟩ := hH.eval y hy
    refine ⟨price (u,v), List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,v),huv,rfl⟩), ?_⟩
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (show 0 < c from Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ c from (Real.exp_pos _).le)).trans_eq ?_
    simp only [c, price, ← Real.exp_add, Nat.cast_ofNat]
    congr 1
    ring
  · intro z hz
    rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, norm_mul,
      Complex.coe_algebraMap, Complex.norm_of_nonneg (show 0 ≤ c from (Real.exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_left (hE.eval z hz)
      (show 0 ≤ c from (Real.exp_pos _).le)).trans_eq ?_
    simp only [c, ← Real.exp_add, Nat.cast_ofNat]
    congr 1
    ring

end Lin2.Pressure

end

/- TwoPressureRowsLevel -/
section

/-! On each layer use a rational abscissa rounded towards the roots.
This decreases all the positive distances in the normalizing product. -/

namespace Lin2.Pressure.Rows

private theorem lower_log {ps : Roots} {y : ℤ} (hy : ∀ p ∈ ps, root p < y) :
    10000000 * price (lowerI ps y) ≤ logAt ps (coord y) := by
  have hb : (lowerI ps y : ℝ) ≤ 100000000 * logAt ps (coord y) := by
    unfold lowerI logAt
    rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro p hp
    have hh := (div_le_iff₀ (by norm_num : (0:ℝ) < 100000000)).mp
      (logLo_bound (sub_pos.mpr (hy p hp)) (show (0:ℤ) < S by decide))
    rw [mul_comm] at hh
    have he : |coord y - rt p| = (↑(y - root p) : ℝ)/S := by
      rw [← coord_root, abs_of_pos (sub_pos.mpr (coord_mono (hy p hp)))]
      simp only [coord, ← sub_div, Int.cast_sub]
      norm_num [S]
    simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast, he]
    rw [mul_left_comm (100000000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  unfold price
  linarith only [hb]

private theorem abscissa_le {u : Dir} (hu : u.ok = true) (R : ℕ) :
    coord (abscissa u R) ≤
    ((99785298/100000000) * ((R:ℝ)/10000) + (1/50)*u.val.re)/(1+1/50) := by
  have hu' : 0 < u.l := (of_decide_eq_true hu).1
  have hp : (0:ℝ) < u.l := by exact_mod_cast hu'
  have hh : abscissa u R * (102 * 10000 * u.l) ≤
      100 * (R : ℤ) * 99785298 * u.l + 2 * u.x * S * 10000 :=
    Int.ediv_mul_le _ (by positivity)
  have hr := (Int.cast_le (R := ℝ)).mpr hh
  simp only [S, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hr
  rw [coord, Dir.val_re]
  field_simp
  linarith only [hr]

private theorem lower_test {i : ℕ} (hi : i < 25) {ps : Roots} {H E : ℤ} {t : ℕ × ℕ}
    (hH : RealOK i ps (price H)) (hE : CircleOK ps (price E))
    (hl : level i ps H E t = true) :
    Test ((t.1:ℝ)/240) ((t.2:ℝ)/10000) (net[i]!).val := by
  simp only [level, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hy,h1⟩,h2⟩ := hl
  let y := abscissa (net[i]!) t.2
  refine test_of_bounds hi ps (price (lowerI ps y)) (price H) (price E) hH hE
    ⟨coord y, abscissa_le (net_ok i hi) _, ?_, lower_log hy⟩ ?_ ?_
  · intro p hp
    rw [← coord_root]
    exact coord_mono (hy p hp)
  · have h1' := (Int.cast_le (R := ℝ)).mpr h1
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at h1'
    have hlog : 100000000 * Real.log 2 ≤ (logUp 2 1 : ℝ) := by
      rw [mul_comm]
      simpa only [Int.cast_ofNat, Int.cast_one, div_one] using
        ((le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)).mp
          (logUp_bound (show (0:ℤ) < 2 by decide) (show (0:ℤ) < 1 by decide)))
    have ht := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) t.1)
    unfold price y
    linarith only [ht, h1']
  · have h2' := (Int.cast_le (R := ℝ)).mpr h2
    simp only [Int.cast_add, Int.cast_sub, Int.cast_ofNat] at h2'
    unfold price y
    linarith only [h2']

theorem to_test {i : ℕ} (hi : i < 25)
    (hs : ∃ ws : List Witness, ws.all (Witness.check i) = true ∧ covered ws = true) :
    ∀ t ∈ Grid.angles, Test ((t.1:ℝ)/240) ((t.2:ℝ)/10000) (net[i]!).val := by
  obtain ⟨ws,hc,ha⟩ := hs
  intro t ht
  obtain ⟨w,hw,htw⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha t ht)
  have hv := List.all_eq_true.mp hc w hw
  simp only [Witness.check, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨_,hr⟩,he⟩,hl⟩ := hv
  exact lower_test hi (chain_sound hr) (arc_sound he)
    (List.all_eq_true.mp hl t (of_decide_eq_true htw))

end Lin2.Pressure.Rows

end
