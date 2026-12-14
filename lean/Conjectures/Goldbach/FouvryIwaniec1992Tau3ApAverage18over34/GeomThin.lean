import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomGrid
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/-!
Short-arc bound for the inverse-pair sum. For the two lifts a, b of a unit
and its inverse, ab = 1 + kq. We count the short interval for k and use
the integer divisors of 1 + kq to recover a, including its sign.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Mean.Geom
namespace Trapezoid

variable {M ε : ℝ} {q : ℕ} [NeZero q]

def short (M : ℝ) (u : (ZMod q)ˣ) : ℝ :=
  g M (((u:ZMod q).val:ℝ)/q)

private def liftUnit (u : (ZMod q)ˣ) : ℤ :=
  rep q 0 (u:ZMod q).val

private lemma lift_cast (u : (ZMod q)ˣ) : (liftUnit u : ZMod q) = u := by
  rw [liftUnit, rep_cast, ZMod.natCast_zmod_val]

private lemma product_eq (u : (ZMod q)ˣ) :
    ∃ k : ℤ, liftUnit u * liftUnit u⁻¹ = 1 + q*k := by
  have h : ((1:ℤ) : ZMod q) = ((liftUnit u * liftUnit u⁻¹:ℤ) : ZMod q) := by
    rw [Int.cast_one, Int.cast_mul, lift_cast, lift_cast, Units.mul_inv]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  exact ⟨k, by linarith⟩

private lemma product_ne (hq : 2 ≤ q) (u : (ZMod q)ˣ) :
    liftUnit u * liftUnit u⁻¹ ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  intro he
  have ht := congrArg (fun a : ℤ => (a:ZMod q)) he
  rw [Int.cast_mul, lift_cast, lift_cast, Units.mul_inv, Int.cast_zero] at ht
  exact one_ne_zero ht

private lemma short_bound (hM : 16 ≤ M) {u : (ZMod q)ˣ} (hu : short M u ≠ 0) :
    |(liftUnit u:ℝ)| ≤ 5 * q / M := by
  simpa only [liftUnit, mul_zero, add_zero] using
    rep_bound hM (NeZero.pos q) (x := 0) (d := (u:ZMod q).val) (by rwa [add_zero])

private lemma product_bound (hM : 16 ≤ M) {u : (ZMod q)ˣ}
    (hu : short M u * short M u⁻¹ ≠ 0) :
    |((liftUnit u * liftUnit u⁻¹:ℤ):ℝ)| ≤ (5 * q / M)^2 := by
  have hp : 0 < M := by linarith
  rw [Int.cast_mul, abs_mul, sq]
  exact mul_le_mul (short_bound hM (left_ne_zero_of_mul hu))
    (short_bound hM (right_ne_zero_of_mul hu)) (abs_nonneg _) (by positivity)

private def shifts (q : ℕ) (M : ℝ) :=
  (Icc ⌈-(1 + 25*q/M^2)⌉ ⌊1 + 25*q/M^2⌋).filter fun k : ℤ =>
    (1+(q:ℤ)*k).natAbs ≤ q^2

private lemma lift_mem (hM : 16 ≤ M) (hq : 2 ≤ q) {u : (ZMod q)ˣ}
    (hu : short M u * short M u⁻¹ ≠ 0) :
    liftUnit u ∈ (shifts q M).biUnion (fun k => (1+(q:ℤ)*k).divisors) := by
  obtain ⟨k,hk⟩ := product_eq u
  have hs := product_bound hM hu
  rw [hk, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] at hs
  have hp : 0 < M := by linarith
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q:ℝ) := by linarith
  have hr : 5 * q / M ≤ q := by
    rw [div_le_iff₀ hp]
    nlinarith
  have hx : |(k:ℝ)| ≤ 1 + 25*q/M^2 := by
    apply le_of_mul_le_mul_left _ hq0
    rw [← abs_of_pos hq0 (a := (q:ℝ)), ← abs_mul]
    rw [abs_of_pos hq0]
    calc
      _ = |1 + (q:ℝ)*k - 1| := by ring_nf
      _ ≤ |1 + (q:ℝ)*k| + |(1:ℝ)| := abs_sub _ _
      _ ≤ (5 * q / M)^2 + 1 := by rw [abs_one]; exact add_le_add_left hs _
      _ ≤ _ := by
        convert add_le_add_right hq' ((5 * q / M)^2) using 1
        ring
  have hka : (1 + (q:ℤ)*k).natAbs ≤ q^2 := by
    suffices hh : ((1 + (q:ℤ)*k).natAbs:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast hh
    rw [cast_abs, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast]
    exact hs.trans (pow_le_pow_left₀ (by positivity) hr 2)
  rw [abs_le] at hx
  refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Int.ceil_le.mpr hx.1, Int.le_floor.mpr hx.2⟩, hka⟩, ?_⟩
  rw [← hk, Int.mem_divisors]
  exact ⟨dvd_mul_right _ _, product_ne hq u⟩

private lemma shifts_card (hM : 16 ≤ M) (q : ℕ) :
    ((shifts q M).card:ℝ) ≤ 3 + 50*q/M^2 := by
  have hp : 0 < M := by linarith
  have hh : 0 ≤ 1 + 25*q/M^2 := by positivity
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  simpa only [sub_neg_eq_add] using (card_interval (neg_le_self hh)).trans_eq
    (show 1 + 25*q/M^2 - -(1 + 25*q/M^2) + 1 = 3 + 50*q/M^2 by ring)

omit [NeZero q] in
private lemma divisor_card {D : ℝ} (hD : 1 ≤ D) (he : 0 < ε)
    (ht : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ D * (n:ℝ)^(ε/2))
    {n : ℤ} (hn : n.natAbs ≤ q^2) :
    (n.divisors.card:ℝ) ≤ 2*D*(q:ℝ)^ε := by
  have hp : 0 < D := by linarith
  by_cases hz : n = 0
  · rw [hz, Int.divisors_zero, card_empty, Nat.cast_zero]
    positivity
  have h := ht _ (Int.natAbs_pos.mpr hz)
  have hn' : (n.natAbs:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast hn
  have hh : (n.natAbs:ℝ)^(ε/2) ≤ (q:ℝ)^ε := by
    refine (Real.rpow_le_rpow (by positivity) hn' (by positivity : 0 ≤ ε/2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
    ring_nf
  unfold Int.divisors
  simp only [card_disjUnion, card_map, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

private lemma short_pair_bound {D : ℝ} (hD : 1 ≤ D) (he : 0 < ε)
    (ht : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ D * (n:ℝ)^(ε/2))
    (hM : 16 ≤ M) (hq : 2 ≤ q) :
    (∑ u : (ZMod q)ˣ, short M u * short M u⁻¹) ≤
      (3 + 50*q/M^2) * (2*D*(q:ℝ)^ε) := by
  have hp : 0 < D := by linarith
  let S := (univ : Finset (ZMod q)ˣ).filter fun u => short M u * short M u⁻¹ ≠ 0
  let T := (shifts q M).biUnion fun k => (1 + (q:ℤ) * k).divisors
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn liftUnit
    · exact fun _ hu => lift_mem hM hq (mem_filter.mp hu).2
    · intro u _ v _ huv
      apply Units.ext
      rw [← lift_cast u, ← lift_cast v, huv]
  calc
    _ = ∑ u ∈ S, short M u * short M u⁻¹ := by
      exact (sum_filter_of_ne fun _ _ h => h).symm
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      refine sum_le_sum fun u _ => ?_
      exact (mul_le_of_le_one_right (g_nonneg _ _) (g_le_one _ _)).trans (g_le_one _ _)
    _ = (S.card:ℝ) := by simp
    _ ≤ (T.card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ k ∈ shifts q M, ((1 + (q:ℤ) * k).divisors.card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ shifts q M, 2*D*(q:ℝ)^ε :=
      sum_le_sum fun _ hk => divisor_card hD he ht (mem_filter.mp hk).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (shifts_card hM q) (by positivity)

private lemma short_sum (hM : 16 ≤ M) (q : ℕ) [NeZero q] :
    (∑ u : (ZMod q)ˣ, short M u) ≤ 10 * q / M + 1 := by
  unfold short
  rw [← sum_units (q := q) (fun d : ℕ => g M ((d:ℝ)/q))]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => g_nonneg _ _)).trans
    (by simpa only [add_zero] using sum_g_grid hM (NeZero.pos q) 0)

def samp (M : ℝ) (x : ZMod q) : ℝ := f M ((x.val:ℝ)/q)

private lemma thin_one (hM : 16 ≤ M) (q : ℕ) [NeZero q] :
    |∑ u : (ZMod q)ˣ, samp M (u : ZMod q) * samp M (↑u⁻¹ : ZMod q)| ≤
      (∑ u : (ZMod q)ˣ, short M u * short M u⁻¹) +
        2 * (8/M) * (10*q/M + 1) + q * (8/M)^2 := by
  have hp : 0 < M := by linarith
  have hn : 0 < 8 / M := by positivity
  have hc : (Fintype.card (ZMod q)ˣ:ℝ) ≤ q := by
    have h := Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u:ZMod q)) Units.val_injective
    rw [ZMod.card] at h
    exact_mod_cast h
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, (short M u * short M u⁻¹ +
          8 / M * (short M u + short M u⁻¹) + (8/M)^2) := by
      apply sum_le_sum
      intro u _
      rw [abs_mul]
      refine (mul_le_mul (f_by_g hM _) (f_by_g hM _) (abs_nonneg _) (by
        exact add_nonneg (g_nonneg _ _) hn.le)).trans_eq ?_
      unfold short
      ring
    _ ≤ _ := by
      have he : (∑ u : (ZMod q)ˣ, short M u⁻¹) = ∑ u : (ZMod q)ˣ, short M u :=
        Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, he, sum_const,
        nsmul_eq_mul, card_univ]
      refine add_le_add (add_le_add_right ?_ _) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      rw [← two_mul, mul_left_comm, mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (short_sum hM q) hn.le) (by norm_num : (0:ℝ) ≤ 2)

private lemma thin_calc {T Q : ℝ} (hT : 1 ≤ T) (hM : 16 ≤ M) (hQ : 0 ≤ Q) :
    (3 + 50*Q/M^2) * (2*T) + 2*(8/M)*(10*Q/M + 1) + Q*(8/M)^2 ≤
      400*T*(1 + Q/M^2) := by
  have hp : 0 < M := by linarith
  have h1 : 1 / M ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hq : 0 ≤ Q/M^2 := by positivity
  have hqt : Q/M^2 ≤ T*(Q/M^2) := le_mul_of_one_le_left hq hT
  ring_nf at h1 hq hqt ⊢
  linarith

private lemma thin_small (hM : 16 ≤ M) (q : ℕ) [NeZero q] :
    |∑ u : (ZMod q)ˣ, samp M (u : ZMod q) * samp M (↑u⁻¹ : ZMod q)| ≤ 50*(1+(q:ℝ)/M) * 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht : (∑ u : (ZMod q)ˣ, |samp M (u : ZMod q)|) ≤ 50*(1+(q:ℝ)/M) := by
    simpa only [samp, add_zero] using unit_grid hM q 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_mul]
  apply sum_le_sum
  intro u _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (f_bound hM _) (abs_nonneg _)

end Trapezoid

open Trapezoid

theorem lam_thin (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 16 ≤ M →
    ∀ {c : ℤ}, c ≠ 0 → |lam M c| ≤ C * |(c:ℝ)| ^ ε * (1 + |(c:ℝ)| / M^2) := by
  obtain ⟨D,hD,ht⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/2) (by positivity)
  have hD0 : 0 < D := by linarith
  refine ⟨400 * D, by positivity, ?_⟩
  intro M hM c hc
  have hq : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have : NeZero c.natAbs := ⟨hq.ne'⟩
  rw [lam_units M c, ← cast_abs]
  have hQ : 1 ≤ (c.natAbs:ℝ) := by exact_mod_cast hq
  have hT := one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hQ hε.le)
  rw [mul_assoc (400:ℝ)]
  by_cases h2 : 2 ≤ c.natAbs
  · refine (thin_one hM c.natAbs).trans ?_
    refine le_trans ?_ (thin_calc hT hM (Nat.cast_nonneg c.natAbs))
    rw [← mul_assoc (2:ℝ) D]
    exact add_le_add_left (add_le_add_left (short_pair_bound hD hε ht hM h2) _) _
  · refine (thin_small hM c.natAbs).trans ?_
    have h1 : (c.natAbs:ℝ) ≤ 1 := by exact_mod_cast (show c.natAbs ≤ 1 by omega)
    have hl : (c.natAbs:ℝ) / M ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < M)]; linarith
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    linarith

end Dwork.Tau.Mean.Geom
