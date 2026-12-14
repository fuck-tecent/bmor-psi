import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitMatrices

noncomputable section
namespace Goldbach.Splits
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField

structure Good (N x : ℕ) : Prop where
  pos : 0 < x
  lt : x < N
  prim : x.Coprime N
  small : (rad (x * (N-x) * N) : ℝ) ≤ N

variable {N x y : ℕ}

lemma Good.prod_pos (hx : Good N x) : 0 < x * (N-x) * N :=
  Nat.mul_pos (Nat.mul_pos hx.pos (Nat.sub_pos_of_lt hx.lt)) (hx.pos.trans hx.lt)

lemma forms_pos (hx : Good N x) (hy : Good N y) (i : Fin 7) : 0 < forms N x y i := by
  have := hx.pos
  have := hy.pos
  have := hx.lt
  have := hy.lt
  fin_cases i <;> norm_num [forms] <;> omega

lemma forms_le (hx : Good N x) (hy : Good N y) (i : Fin 7) : forms N x y i ≤ N := by
  have := hx.pos
  have := hy.lt
  have := hx.lt
  fin_cases i <;> norm_num [forms] <;> omega

lemma height_point (hx : Good N x) (hy : Good N y) :
    projectiveHeight (point N x y) = log (N : ℝ) :=
  height_nat (forms_le hx hy) 0 3 rfl rfl

lemma radical_point (hx : Good N x) (hy : Good N y) :
    radical (point N x y) ≤ 2 * log (N : ℝ) + log ((y-x+1 : ℕ) : ℝ) := by
  let u := rad (x * (N-x) * N)
  let v := rad (y * (N-y) * N)
  have hu : 0 < u := rad_pos hx.prod_pos
  have hv : 0 < v := rad_pos hy.prod_pos
  refine le_trans (rad_cover (m := u * v * (y-x+1)) (by positivity) (forms_pos hx hy) ?_) ?_
  · intro p hp i hi
    have a (h : p ∣ x * (N-x) * N) : p ∣ u * v * (y-x+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_rad hp hx.prod_pos h) _) _
    have b (h : p ∣ y * (N-y) * N) : p ∣ u * v * (y-x+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_rad hp hy.prod_pos h) _) _
    fin_cases i
    · exact a (dvd_mul_of_dvd_right hi _)
    · exact a (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _)
    · exact b (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _)
    · exact (hp.not_dvd_one hi).elim
    · exact a (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)
    · exact b (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)
    · exact dvd_mul_of_dvd_right hi _
  · rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), two_mul]
    exact add_le_add (add_le_add (log_le_log (by positivity) hx.small)
      (log_le_log (by positivity) hy.small)) le_rfl

def chooseBasis (x y : ℕ) : Place ℚ → Fin 6
  | .inf _ => 1
  | .fin v =>
    if v.resPrime.val ∣ x then (if v.resPrime.val ∣ y then 2 else 3)
    else (if v.resPrime.val ∣ y then 4 else 5)

lemma Good.prime (hx : Good N x) {p : ℕ} (hp : p.Prime) (hd : p ∣ x) : ¬ p ∣ N-x :=
  fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, h⟩
    ((Nat.coprime_sub_self_right hx.lt.le).mpr hx.prim)

lemma fin_max (v : FinPlace ℚ) (N x y : ℕ) : v.place.abvMax (point N x y) = 1 := by
  refine le_antisymm (v.place.abvMax_le zero_le_one (fun _ => fin_le v _)) ?_
  have h := v.place.le_abvMax (Set.finite_range (point N x y)) 3
  change v.abv ((1 : ℕ) : ℚ) ≤ _ at h
  rwa [Nat.cast_one, map_one] at h

lemma fin_lam (v : FinPlace ℚ) {i : Fin 7} (h : ¬v.resPrime.val ∣ forms N x y i) :
    lam (point N x y) v.place i = 0 := by
  unfold lam
  rw [fin_max]
  change log 1 - log (v.abv (forms N x y i : ℚ)) = 0
  rw [fin_one v h, sub_self]

lemma inf_max (v : InfinitePlace ℚ) (hx : Good N x) (hy : Good N y) :
    (Place.inf v).abvMax (point N x y) = N := by
  refine le_antisymm ((Place.inf v).abvMax_le (by positivity) ?_) ?_
  · intro i
    change v (forms N x y i : ℚ) ≤ _
    rw [InfinitePlace.map_natCast]
    exact_mod_cast forms_le hx hy i
  · have h := (Place.inf v).le_abvMax (Set.finite_range (point N x y)) 0
    change v (N : ℚ) ≤ _ at h
    rwa [InfinitePlace.map_natCast] at h

lemma inf_lam (v : InfinitePlace ℚ) (hx : Good N x) (hy : Good N y) (i : Fin 7) :
    lam (point N x y) (.inf v) i = log (N : ℝ) - log (forms N x y i : ℝ) := by
  unfold lam
  rw [inf_max v hx hy]
  change _ - log (v (forms N x y i : ℚ)) = _
  rw [InfinitePlace.map_natCast]

lemma finite_omitted (v : FinPlace ℚ) (hx : Good N x) (hy : Good N y) :
    (∑ i, lam (point N x y) v.place i) =
      ∑ i, lam (point N x y) v.place (idx (chooseBasis x y v.place) i) := by
  let l := lam (point N x y) v.place
  have one : l 3 = 0 := fin_lam v v.resPrime.property.not_dvd_one
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty]
  have left : v.resPrime.val ∣ x → l 4 = 0 :=
    fun h => fin_lam v (hx.prime v.resPrime.property h)
  have right : v.resPrime.val ∣ y → l 5 = 0 :=
    fun h => fin_lam v (hy.prime v.resPrime.property h)
  have left' : ¬v.resPrime.val ∣ x → l 1 = 0 := fun h => fin_lam v h
  have right' : ¬v.resPrime.val ∣ y → l 2 = 0 := fun h => fin_lam v h
  change l 0 + (l 1 + (l 2 + (l 3 + (l 4 + (l 5 + (l 6 + 0)))))) = _
  rw [one]
  by_cases h : v.resPrime.val ∣ x
  · rw [left h]
    by_cases h' : v.resPrime.val ∣ y
    · rw [right h']
      simp [l, FinPlace.place, chooseBasis, idx, h, h', add_assoc]
    · rw [right' h']
      simp [l, FinPlace.place, chooseBasis, idx, h, h', add_assoc]
  · rw [left' h]
    by_cases h' : v.resPrime.val ∣ y
    · rw [right h']
      simp [l, FinPlace.place, chooseBasis, idx, h, h', add_assoc]
      ac_rfl
    · rw [right' h']
      simp [l, FinPlace.place, chooseBasis, idx, h, h', add_assoc]

lemma total_mean (hx : Good N x) (hy : Good N y) :
    4 * log (N : ℝ) + log (y : ℝ) + log ((N-x : ℕ) : ℝ) + log ((N-y : ℕ) : ℝ) ≤
      Gauge.mean (fun v => ∑ i, lam (point N x y) v (idx (chooseBasis x y v) i)) := by
  have hall := hasMean_sum_lam (point N x y)
  rw [height_point hx hy, Fintype.card_fin] at hall
  let E := 3 * log (N : ℝ) - log (y : ℝ) - log ((N-x : ℕ) : ℝ) - log ((N-y : ℕ) : ℝ)
  have h := hall.sub (Gauge.hasMean_arch E)
  convert h.le (light_sum_lam (point N x y) (fun v => idx (chooseBasis x y v))).hasMean ?_ using 1
  · unfold E; push_cast; ring
  intro v
  cases v with
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v), sub_zero]
    exact (finite_omitted v hx hy).le
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v), Fin.sum_univ_four]
    simp [Fin.sum_univ_succ, inf_lam v hx hy, E, idx, chooseBasis, forms]
    linarith

end Goldbach.Splits
