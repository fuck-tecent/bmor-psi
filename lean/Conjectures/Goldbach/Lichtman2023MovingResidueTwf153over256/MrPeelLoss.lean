import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeelMap
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTail

/-!
Exceptional representations are charged only after regrouping at the full modulus.
One part has a large smooth divisor. The other has a square of a large prime.
-/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
namespace MR.Peel

def exceptional (H : ℕ) (x : Shell) :=
  (mods H x).filter fun q =>
    q ∈ r3Rare H ∨ ∃ p : ℕ, ablRoughPrimeBound (H:ℝ) < p ∧ p^2 ∣ q

variable {H : ℕ} {x : Shell} {f g j P : ℕ → ℝ}

theorem mod_sub : mods H x ⊆ Ioc 0 ⌊x.D⌋₊ := by
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl,hu⟩

theorem exceptional_sub : exceptional H x ⊆ Ioc 0 ⌊x.D⌋₊ :=
  (filter_subset _ _).trans mod_sub

theorem mod_sub_H (h : x.D ≤ (H:ℝ)) : mods H x ⊆ Ioc 0 H := by
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mod_sub hq)
  exact mem_Ioc.mpr ⟨hl,hu.trans ((Nat.floor_mono h).trans_eq (Nat.floor_natCast H))⟩

private theorem smooth_mass (D : ℕ) :
    ∀ᶠ H : ℕ in atTop, (∑ q ∈ r3Rare H, 1/(q:ℝ)) ≤ 1/(Real.log H)^D := by
  obtain ⟨j,hj⟩ := recip_tau_moment 0
  filter_upwards [hj, eventually_gt_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_highSmoothReciprocalMass_le (η := 1/1000000) (by norm_num) (D+j))]
    with H hh hH h
  have hl := Real.log_pos (show (1:ℝ) < H by exact_mod_cast hH)
  have he : Ioc 0 H = Icc 1 H := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  simp only [pow_zero, one_div] at hh
  simp only [one_div]
  refine (abl_highSmoothModuli_harmonic_le (r3Primes H) H (r3Y H)).trans ?_
  rw [he]
  calc
    _ ≤ (Real.log H ^ (D+j))⁻¹ * Real.log H ^ j :=
      mul_le_mul (h H) hh (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem exceptional_mass (D : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ x : Shell, x.D ≤ (H:ℝ) →
      (∑ q ∈ exceptional H x, 1/(q:ℝ)) ≤ 1/(Real.log H)^D := by
  filter_upwards [smooth_mass (D+1), big_square (D+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with H hs hb hl x hd
  change 2 ≤ Real.log H at hl
  have hp : 0 < Real.log H := by linarith only [hl]
  let V := exceptional H x
  let U := V.filter fun q => q ∈ r3Rare H
  let W := V.filter fun q => ¬ q ∈ r3Rare H
  have hu : U ⊆ r3Rare H := fun _ hq => (mem_filter.mp hq).2
  have hw : W ⊆ Ioc 0 H :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (mod_sub_H hd))
  have hw' := hb W hw fun _ hq =>
    ((mem_filter.mp (mem_filter.mp hq).1).2).resolve_left (mem_filter.mp hq).2
  rw [← sum_filter_add_sum_filter_not V (fun q => q ∈ r3Rare H)]
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans hs)
    hw').trans ?_
  rw [pow_succ]
  field_simp
  linarith only [hl]

theorem exceptional_of_removed (hD : x.D ≤ (H:ℝ)) {q u v : ℕ}
    (h : (⟨q,u,v⟩ : Entry) ∈ src H x) (hn : ¬keep H ⟨q,u,v⟩) :
    q ∈ exceptional H x := by
  obtain ⟨hq,_,hv,hz,_⟩ := src_info h
  have he := lift_product h
  have hs := (r3_factors H hv).2.2.2.2.1
  have ht := (r3_factors H hz).2.2.2.2.1
  have hk := (r3_factors H hz).2.2.2.2.2
  refine mem_filter.mpr ⟨hq, ?_⟩
  by_cases hy : ((r3S H v * r3S H (q/u/v) : ℕ) : ℝ) ≤ r3Y H
  · right
    have hn' : ¬Squarefree (r3T H (q/u/v)) := fun hf => hn ⟨hy,hf⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hn'
    push Not at hn'
    obtain ⟨p,hp,hp'⟩ := hn'
    have hpd := (dvd_mul_right p p).trans hp'
    have hpr := (mask_iff.mp hk).2 p hp hpd
    refine ⟨p, lt_of_not_ge fun hle => hpr (Nat.mem_primesLE.mpr ⟨hle,hp⟩), ?_⟩
    rw [sq]
    exact hp'.trans ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans (dvd_of_eq he)))
  · left
    have hd : r3S H v * r3S H (q/u/v) ∣ q :=
      (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_of_eq he))
    exact abl_mem_highSmoothModuli_of_smoothFactor (mod_sub_H hD hq) hd (not_le.mp hy)
      ((mask_mul hs ht).trans_ne one_ne_zero)

def lost (H : ℕ) (f g j P : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ u ∈ q.divisors, ∑ v ∈ (q/u).divisors,
    if keep H ⟨q,u,v⟩ then 0 else term f g j P ⟨q,u,v⟩

theorem lost_eq_zero (hD : x.D ≤ (H:ℝ)) {q : ℕ} (hq : q ∈ mods H x)
    (hn : q ∉ exceptional H x) : lost H f g j P q = 0 := by
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ite_eq_left ?_
  by_contra h
  exact hn (exceptional_of_removed hD (mem_sigma.mpr ⟨hq,mem_sigma.mpr ⟨hu,hv⟩⟩) h)

theorem lost_le (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hj : ∀ n, |j n| ≤ 1)
    (q : ℕ) :
    |lost H f g j P q| ≤ (q.divisors.card:ℝ)^2 * |P q| := by
  have hp := abs_nonneg (P q)
  rw [sq, mul_assoc, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun u hu => ?_)
  have hc := card_le_card (Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hu).2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp)
  rw [← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun v _ => ?_)
  split
  · simp
  · simp only [term, abs_mul]
    exact mul_le_of_le_one_left hp
      ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hj _)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hg v)).trans (hf u)))
def Factors (x : Shell) (f g j : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → x.lam q = ∑ u ∈ q.divisors, ∑ v ∈ (q/u).divisors,
    f u * g v * j (q/(u*v))
theorem split_entries (hD : x.D ≤ (H:ℝ)) (he : Factors x f g j) :
    (∑ q ∈ mods H x, x.lam q * P q) =
      (∑ p ∈ kept H x, term f g j P p) + ∑ q ∈ exceptional H x, lost H f g j P q := by
  have hs : (∑ q ∈ exceptional H x, lost H f g j P q) = ∑ q ∈ mods H x, lost H f g j P q :=
    sum_subset (filter_subset _ _) fun _ hq hn => lost_eq_zero hD hq hn
  rw [hs]
  simp only [kept, sum_filter, src, sum_sigma, lost]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [he q (mem_Ioc.mp (mod_sub hq)).1, sum_mul]
  simp only [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [term, Nat.div_div_eq_div_mul]
  split <;> simp

open Wang2.Pack (Weight save)

theorem loss_bound (a : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ {ε : ℝ} {x : Shell}, Site ε H x →
    ∀ {M N : ℕ} {B α : Weight}, Rect H M N x B α →
    ∀ f g j : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |j n| ≤ 1) →
      |∑ q ∈ exceptional H x, lost H f g j (fun q => centered H x.J q (α*B)) q| ≤ save H a := by
  obtain ⟨D,hD⟩ := discard a 8 8
  filter_upwards [hD,exceptional_mass D] with H hd hm ε x hx M N B α h f g j hf hg hj
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => lost_le hf hg hj q).trans
    (hd hx h.tame _ exceptional_sub (hm x hx.le)))

end MR.Peel
end
