import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEdgeBox
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriTot -/
section

/-! Bounds for the reciprocal density of the units and the multiplicity of
the ordered prime tuples. Once one representation of a given product is
chosen, every other representation uses only primes in the first one. -/

open Finset Filter
namespace Tri

private theorem tot_le_divisors {q : ℕ} (hq : 0 < q) :
    q ≤ q.totient * q.divisors.card := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun _ hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem tot_small : ∀ᶠ x : ℕ in atTop, ∀ q ∈ Icc 1 (4*x),
    (q:ℝ) ≤ (q.totient:ℝ)*L x := by
  filter_upwards [tau_ten, eventually_ge_atTop 4] with x ht hx
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have hu : q ≤ x^10 := h₂.trans <| (Nat.mul_le_mul_right x hx).trans <|
    (sq x).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hd := ht q h₁ (by exact_mod_cast hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q.totient))
  exact_mod_cast tot_le_divisors (q := q) h₁

theorem tot_small_two : ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ 2*x →
    (q:ℝ) ≤ L x * q.totient := by
  filter_upwards [tot_small] with x hx
  intro q hq hu
  rw [mul_comm]
  exact hx q (mem_Icc.mpr ⟨hq, by omega⟩)

private theorem coord_prime {x k : ℕ} {a b u : Fin k → ℕ}
    (hu : u ∈ tuples x a b) (i : Fin k) : (u i).Prime :=
  (mem_filter.mp (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).1).2

private theorem val_prime {x k p : ℕ} {a b u : Fin k → ℕ}
    (hu : u ∈ tuples x a b) (hp : p.Prime) (hd : p ∣ val u) :
    ∃ i : Fin k, u i = p := by
  obtain ⟨i,_,hi⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd (f := u) (s := univ) hd
  exact ⟨i,((Nat.prime_dvd_prime_iff_eq hp (coord_prime hu i)).mp hi).symm⟩

private theorem tuple_count {x k z : ℕ} (a b : Fin k → ℕ) :
    ((tuples x a b).filter (fun u => val u = z)).card ≤ k^k := by
  rcases ((tuples x a b).filter (fun u => val u = z)).eq_empty_or_nonempty with h|⟨u,hu⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  obtain ⟨hu,huz⟩ := mem_filter.mp hu
  let S := univ.image u
  have hS : S.card ≤ k := card_image_le.trans_eq (by simp)
  have hi : (tuples x a b).filter (fun v => val v = z) ⊆
      Fintype.piFinset (fun _ : Fin k => S) := by
    intro v hv
    obtain ⟨hv,hvz⟩ := mem_filter.mp hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hd : v i ∣ val u := by
      rw [huz, ← hvz]
      exact dvd_prod_of_mem v (mem_univ i)
    obtain ⟨j,hj⟩ := val_prime hu (coord_prime hv i) hd
    exact mem_image.mpr ⟨j, mem_univ _, hj⟩
  refine (card_le_card hi).trans ?_
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left hS k

theorem coeff_small : ∀ᶠ x : ℕ in atTop, ∀ {k : ℕ}, k ≤ 7 →
    ∀ a b : Fin k → ℕ, SmallCoeffs x (coeff x k a b) := by
  filter_upwards [l_big (7^7), eventually_ge_atTop 2] with x hl hx
  intro k hk a b
  constructor
  · intro z _
    rw [coeff, abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans ?_ hl
    exact_mod_cast (tuple_count (x := x) (z := z) a b).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by decide : 0 < 7) hk))
  · intro z _ hn p hp hd
    have hn' : ((tuples x a b).filter (fun u => val u = z)).card ≠ 0 := by
      intro h
      exact hn (by rw [coeff, h, Nat.cast_zero])
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hn')
    obtain ⟨hu,huz⟩ := mem_filter.mp hu
    rw [← huz] at hd
    obtain ⟨i,hi⟩ := val_prime hu hp hd
    have hheight := (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2
    rw [hi, height] at hheight
    have hx₁ : (1:ℝ) < x := by exact_mod_cast (show 1 < x from hx)
    have hx₀ := zero_lt_one.trans hx₁
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) (Nat.cast_pos.mpr hp.pos)).mp
    rw [Real.log_rpow hx₀, show (0.0676:ℝ) = 676/10000 by norm_num]
    exact (le_div_iff₀ (Real.log_pos hx₁)).mp hheight

end Tri

end

/- TriEdge -/
section

/-! Split the boundary into two vertical strips and two thin product bands.
Each piece has a similar product of horizontal and sectional diameters. -/

open Finset Filter
namespace Tri
open EdgeBox

private def vertical (x U : ℕ) (c : ℝ) (n m : ℕ) : Prop :=
  |(n:ℝ)-c| ≤ U / L x ^ 80 ∧ (m:ℝ) ≤ 4 * M x U

private def band (x U : ℕ) (c : ℝ) (n m : ℕ) : Prop :=
  (U:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ 3*U ∧ |(m:ℝ)*n-c| ≤ x / L x ^ 80

private theorem split_bound (x y U q : ℕ) :
    edgeMass x y U q ≤
    (cost x q (vertical x U U) + cost x q (vertical x U (2*U))) +
    (cost x q (band x U x) + cost x q (band x U y)) := by
  refine le_trans ?_ (add_le_add (union_le x q _ _) (union_le x q _ _))
  refine le_trans ?_ (union_le x q _ _)
  apply EdgeBox.mono (P := edge x y U)
  rintro n m ⟨_, _, hn, hn', hm, h | h | h | h⟩
  · exact .inl (.inl ⟨h, hm⟩)
  · exact .inl (.inr ⟨h, hm⟩)
  · exact .inr (.inl ⟨hn, hn', h⟩)
  · exact .inr (.inr ⟨hn, hn', h⟩)

private theorem widths {x D Q U : ℕ} (h : Scale x D Q U) :
    L x ^ 80 ≤ (U:ℝ) ∧ (Q:ℝ) * L x ^ 80 ≤ M x U ∧ Q ≤ x := by
  have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.hx)
  rw [l_pow]
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h.u_lower, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right h.q_upper (by positivity)).trans ?_
    rw [← Real.rpow_add h.x_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h.m_lower
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine h.q_upper.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.39832:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)

private theorem vertical_le {x D Q U q : ℕ} (h : Scale x D Q U) (hq : Q ≤ q)
    (hc : q.Coprime (2*x)) (hL : 1 ≤ L x) (ht : (q:ℝ) ≤ (q.totient:ℝ)*L x)
    (c : ℝ) :
    cost x q (vertical x U c) ≤ 96*L x*U*M x U / ((Q:ℝ)*L x^80) := by
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨hu, hm, _⟩ := widths h
  have hr : 1 ≤ 3*(U:ℝ)/L x^80 :=
    (one_le_div (by positivity)).mpr (by linarith only [hu, h.u_pos])
  have ht' : (Q:ℝ) ≤ 4*M x U := by
    have hh := (le_mul_of_one_le_right h.q_pos.le (one_le_pow₀ hL (n := 80))).trans hm
    linarith only [hh,h.m_pos]
  refine (cost_le h.hq hq hc hL ht hr ht' _ ?_ ?_).trans_eq (by ring)
  · intro n m n' m' ha hb
    have h0 : 0 ≤ (U:ℝ)/L x^80 := by positivity
    rw [mul_div_assoc]
    linarith only [(abs_le.mp ha.1).2, (abs_le.mp hb.1).1, h0]
  · intro n m m' ha _
    exact (sub_le_self _ (Nat.cast_nonneg m')).trans ha.2

private theorem band_le {x D Q U q : ℕ} (h : Scale x D Q U) (hq : Q ≤ q)
    (hc : q.Coprime (2*x)) (hL : 1 ≤ L x) (ht : (q:ℝ) ≤ (q.totient:ℝ)*L x)
    (c : ℝ) :
    cost x q (band x U c) ≤ 96*L x*U*M x U / ((Q:ℝ)*L x^80) := by
  have hL' := zero_lt_one.trans_le hL
  have hu := h.u_pos
  have hm := h.m_pos
  have hr : 1 ≤ 3*(U:ℝ) := by
    have h1 : (1:ℝ) ≤ U := by exact_mod_cast h.hu
    linarith only [h1]
  have ht' : (Q:ℝ) ≤ 4*M x U / L x^80 :=
    (le_div_iff₀ (by positivity)).mpr ((widths h).2.1.trans (by linarith only [hm]))
  refine (cost_le h.hq hq hc hL ht hr ht' _ ?_ ?_).trans_eq (by ring)
  · intro n m n' m' ha _
    exact (sub_le_self _ (Nat.cast_nonneg n')).trans ha.2.1
  · intro n m m' ha hb
    have hn : (0:ℝ) < n := (half_pos hu).trans_le ha.1
    apply le_of_mul_le_mul_right _ hn
    calc
      _ ≤ 2*((x:ℝ)/L x^80) := by
        linarith only [(abs_le.mp ha.2.2).2, (abs_le.mp hb.2.2).1]
      _ = 4*M x U/L x^80 * ((U:ℝ)/2) := by
        rw [M]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha.1 (by positivity)

theorem edge_bound : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y q : ℕ}, Scale x D Q U →
    Window x y → q ∈ qset x Q → edgeMass x y U q ≤ (x:ℝ) / (Q * (L x)^60) := by
  filter_upwards [l_big 384, tot_small] with x hl ht
  intro D Q U y q h _ hq
  obtain ⟨hqm,hc⟩ := mem_filter.mp hq
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp hqm
  have hqx := (widths h).2.2
  have hL : 1 ≤ L x := by linarith only [hl]
  have hL' := zero_lt_one.trans_le hL
  have ht' := ht q (mem_Icc.mpr ⟨h.hq.trans_le hq₁, by omega⟩)
  have hv := vertical_le h hq₁ hc hL ht'
  have hb := band_le h hq₁ hc hL ht'
  refine (split_bound x y U q).trans ((add_le_add (add_le_add (hv _) (hv _))
    (add_le_add (hb _) (hb _))).trans ?_)
  have hu := h.u_pos
  have hp := h.q_pos
  have hs : 384 ≤ L x ^ 19 := hl.trans (le_self_pow₀ hL (by decide))
  calc
    _ = 384 * ((x:ℝ) / (Q * L x ^ 79)) := by
      rw [M]
      field_simp
      ring
    _ ≤ L x ^ 19 * ((x:ℝ) / (Q * L x ^ 79)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

end Tri

end
