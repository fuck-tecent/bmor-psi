import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GoodPairs

noncomputable section
namespace PreGcd

open Finset

/- A code determines at most one ordered pair. Surjectivity onto the pairs to
be charged suffices, even if some codes do not arise from any such pair. -/
private theorem charge {I J : Type*} (s : Finset I) (t : Finset J)
    (f : I → ℝ) (g : J → ℝ) (dec : J → I)
    (hg : ∀ j, 0 ≤ g j) (h : ∀ i ∈ s, ∃ j ∈ t, dec j = i ∧ f i ≤ g j) :
    (∑ i ∈ s, f i) ≤ ∑ j ∈ t, g j := by
  classical
  have ht : ∀ i ∈ s, f i ≤ ∑ j ∈ t, if i = dec j then g j else 0 := by
    intro i hi
    obtain ⟨j, hj, rfl, hb⟩ := h i hi
    refine hb.trans ?_
    have hsingle := single_le_sum (s := t)
      (f := fun k => if dec j = dec k then g k else 0)
      (fun k _ => by split; exact hg k; exact le_rfl) hj
    simpa only [ite_true] using hsingle
  refine (sum_le_sum ht).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : dec j ∈ s
  · simp [hj]
  · simp [hj, hg j]

private abbrev Source := Σ _ : ℕ, ℕ × ℕ
private abbrev Lo := Σ _ : ℕ, ℕ × ℕ × ℕ
private abbrev Hi := Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ
private abbrev Code := Lo ⊕ (Bool × Hi)

private def arena (X W : ℕ) : Finset Code :=
  ((unitsTo W X.sqrt).sigma (low X W)).disjSum
    (univ ×ˢ ((unitsTo W X.sqrt).sigma fun v =>
      (unitsTo W (v-1)).sigma fun u => high X W u v))

private def weight (X : ℕ) : Code → ℝ
  | .inl z => z.1
  | .inr z => (X:ℝ) / z.2.1

private def flipped (s : Bool) (x y : ℕ) : ℕ × ℕ :=
  if s then (y,x) else (x,y)

private def decode : Code → Source
  | .inl ⟨d, (t,u,v)⟩ => ⟨t, (d*u,d*v)⟩
  | .inr (s, ⟨v, ⟨u, (t,d)⟩⟩) => ⟨t, flipped s (d*u) (d*v)⟩

private theorem weight_nonneg (X : ℕ) : ∀ z, 0 ≤ weight X z := by
  rintro (z|z) <;> simp only [weight] <;> positivity

private theorem arena_weight (X W : ℕ) :
    (∑ z ∈ arena X W, weight X z) =
      (∑ d ∈ unitsTo W X.sqrt, (d:ℝ) * (low X W d).card) +
      2 * (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        ((X:ℝ)/v) * (high X W u v).card) := by
  rw [arena, sum_disjSum, sum_product]
  simp only [sum_sigma]
  simp only [weight, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_bool, Nat.cast_ofNat]
  simp only [mul_comm]

private theorem pair_coprime {W X t d u : ℕ} (hW : Suitable W) (hX : W^16 ≤ X)
    (h : pairOK X W t d u) : d.Coprime W ∧ u.Coprime W := by
  have hgt : W < W*t - d*u := by
    by_contra! hle
    exact (not_le.mpr h.2.2.2) ((Nat.pow_le_pow_left hle 16).trans hX)
  have hc : (W*t - d*u).Coprime W :=
    h.2.1.coprime_iff_not_dvd.mpr fun hd => hgt.not_ge (Nat.le_of_dvd hW.1 hd)
  apply Nat.coprime_mul_iff_left.mp
  refine Nat.coprime_of_dvd fun p hp hpu hpW => ?_
  have hd : p ∣ W*t - d*u := Nat.dvd_sub (dvd_mul_of_dvd_left hpW _) hpu
  exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) hpW

private theorem large_witness {W X t d u v : ℕ} (s : Bool) (ht : t ∈ Icc 1 (X/W))
    (hd : X.sqrt < d) (hu : 0 < u) (huv : u < v) (hv : d*v ≤ X)
    (hcu : u.Coprime W) (hcv : v.Coprime W)
    (hou : pairOK X W t d u) (hov : pairOK X W t d v) :
    ∃ z ∈ arena X W, decode z = ⟨t, flipped s (d*u) (d*v)⟩ ∧ (d:ℝ) ≤ weight X z := by
  have hv0 := hu.trans huv
  have hvd := Nat.lt_of_mul_lt_mul_left (hv.trans_lt (Nat.sqrt_lt.mp hd))
  have hvs : v ≤ X.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_right v hvd.le).trans hv)
  have hrv : v ∈ unitsTo W X.sqrt := mem_filter.mpr ⟨mem_Icc.mpr ⟨hv0,hvs⟩,hcv⟩
  have hru : u ∈ unitsTo W (v-1) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,by omega⟩,hcu⟩
  have hrd : d ∈ Icc 1 (X/v) := mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hv0).mpr hv⟩
  have hh : (t,d) ∈ high X W u v :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ht,hrd⟩,hou,hov⟩
  refine ⟨.inr (s, ⟨v, ⟨u, (t,d)⟩⟩), ?_, rfl, ?_⟩
  · exact inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_univ _,
      mem_sigma.mpr ⟨hrv,mem_sigma.mpr ⟨hru,hh⟩⟩⟩)
  · change (d:ℝ) ≤ (X:ℝ) / v
    exact (le_div_iff₀ (by exact_mod_cast hv0 : (0:ℝ) < v)).mpr (by exact_mod_cast hv)

private theorem witness {W X t d u v : ℕ} (hW : Suitable W) (hX : W^16 ≤ X)
    (ht : t ∈ Icc 1 (X/W)) (hd : 0 < d) (hu : d*u ∈ Icc 1 X) (hv : d*v ∈ Icc 1 X)
    (hne : u ≠ v) (hou : pairOK X W t d u) (hov : pairOK X W t d v) :
    ∃ z ∈ arena X W, decode z = ⟨t, (d*u,d*v)⟩ ∧ (d:ℝ) ≤ weight X z := by
  obtain ⟨hcd,hcu⟩ := pair_coprime hW hX hou
  have hcv := (pair_coprime hW hX hov).2
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  have hu0 := (Nat.mul_pos_iff_of_pos_left hd).mp hu1
  have hv0 := (Nat.mul_pos_iff_of_pos_left hd).mp hv1
  by_cases hs : d ≤ X.sqrt
  · have hrd : d ∈ unitsTo W X.sqrt := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hs⟩,hcd⟩
    have hru : u ∈ Icc 1 (X/d) := mem_Icc.mpr
      ⟨hu0, (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_comm _ _).trans_le hu2)⟩
    have hrv : v ∈ Icc 1 (X/d) := mem_Icc.mpr
      ⟨hv0, (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_comm _ _).trans_le hv2)⟩
    have hl : (t,u,v) ∈ low X W d :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ht, mem_product.mpr ⟨hru,hrv⟩⟩,hou,hov⟩
    exact ⟨.inl ⟨d, (t,u,v)⟩, inl_mem_disjSum.mpr (mem_sigma.mpr ⟨hrd,hl⟩), rfl, le_rfl⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact large_witness false ht (lt_of_not_ge hs) hu0 h hv2 hcu hcv hou hov
  · exact large_witness true ht (lt_of_not_ge hs) hv0 h hu2 hcv hcu hov hou

theorem good_score_split {W X : ℕ} (hW : Suitable W) (hX : W^16 ≤ X) :
    (∑ t ∈ times W X, ∑ z ∈ goodPairs X W t, (Nat.gcd z.1 z.2 : ℝ)) ≤
      (∑ d ∈ unitsTo W X.sqrt, (d:ℝ) * (low X W d).card) +
      2 * (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        ((X:ℝ)/v) * (high X W u v).card) := by
  rw [← arena_weight X W]
  let s : Finset Source := (times W X).sigma (goodPairs X W)
  let f : Source → ℝ := fun i => Nat.gcd i.2.1 i.2.2
  suffices (∑ i ∈ s, f i) ≤ ∑ j ∈ arena X W, weight X j by
    simpa only [s, f, sum_sigma] using this
  refine charge s (arena X W) f (weight X) decode (weight_nonneg X) ?_
  rintro ⟨t,x,y⟩ hi
  obtain ⟨ht, hxy⟩ := mem_sigma.mp hi
  have htt : t ∈ Icc 1 (X/W) := (mem_filter.mp ht).1
  obtain ⟨hxy,hne,hox,hoy⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  let d := x.gcd y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hx).1
  obtain ⟨u, hu : x = d * u⟩ := Nat.gcd_dvd_left x y
  obtain ⟨v, hv : y = d * v⟩ := Nat.gcd_dvd_right x y
  have huv : u ≠ v := by
    rintro rfl
    exact hne (hu.trans hv.symm)
  have hou : pairOK X W t d u := by simpa only [pairOK, one_mul, hu] using hox
  have hov : pairOK X W t d v := by simpa only [pairOK, one_mul, hv] using hoy
  obtain ⟨z, hz, hdec, hw⟩ := witness hW hX htt hd (hu ▸ hx) (hv ▸ hy) huv hou hov
  rw [← hu, ← hv] at hdec
  exact ⟨z, hz, hdec, hw⟩

end PreGcd
