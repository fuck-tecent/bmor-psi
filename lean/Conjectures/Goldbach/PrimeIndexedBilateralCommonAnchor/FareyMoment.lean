import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FareySieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms

open Finset

namespace BilateralAnchor.Farey

theorem divisor_mul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have h : (a*b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd,hab⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,
      Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_product ..))

noncomputable def divisorMoment (Y r : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^r / (n : ℝ)

theorem divisorMoment_nonneg (Y r : ℕ) : 0 ≤ divisorMoment Y r :=
  sum_nonneg fun _ _ => by positivity

theorem divisorMoment_step (Y r : ℕ) :
    divisorMoment Y (r+1) ≤ divisorMoment Y r ^ 2 := by
  let f (n : ℕ) := (n.divisors.card : ℝ)^r / (n : ℝ)
  let g (p : ℕ × ℕ) := f (p.1 * p.2)
  have he (n : ℕ) : (n.divisors.card : ℝ)^(r+1) / n =
      ∑ p ∈ n.divisorsAntidiagonal, g p := by
    rw [sum_congr rfl (g := fun _ => f n) (by
      intro p hp
      exact congrArg f (Nat.mem_divisorsAntidiagonal.mp hp).1),
      Nat.sum_divisorsAntidiagonal (fun _ _ => f n), sum_const, nsmul_eq_mul]
    unfold f
    rw [pow_succ]
    ring
  have hd : (↑(Icc 1 Y) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ hne
    refine disjoint_left.mpr ?_
    intro p hp hp'
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp').1)
  have hsub : (Icc 1 Y).biUnion Nat.divisorsAntidiagonal ⊆ (Icc 1 Y ×ˢ Icc 1 Y) := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1] at h2
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)).trans h2⟩,
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb,
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)).trans h2⟩⟩
  have hg (p : ℕ × ℕ) : g p ≤ f p.1 * f p.2 := by
    unfold g f
    rw [div_mul_div_comm, Nat.cast_mul, ← mul_pow, ← Nat.cast_mul p.1.divisors.card p.2.divisors.card]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (divisor_mul p.1 p.2)) r) (by positivity)
  change (∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^(r+1) / n) ≤ (∑ n ∈ Icc 1 Y, f n) ^ 2
  simp_rw [he]
  rw [← sum_biUnion hd]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold g f; positivity)).trans ?_
  refine (sum_le_sum fun p _ => hg p).trans_eq ?_
  rw [sum_product, sq]
  simp_rw [← mul_sum, ← sum_mul]

theorem divisor_moment (Y r : ℕ) :
    divisorMoment Y r ≤ (1 + Real.log Y)^(2^r : ℕ) := by
  induction r with
  | zero =>
    have h := harmonic_le_one_add_log Y
    rw [harmonic_eq_sum_Icc] at h
    simpa only [divisorMoment, pow_zero, pow_one, one_div, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using h
  | succ r ih =>
    rw [pow_succ, pow_mul]
    exact (divisorMoment_step Y r).trans
      (pow_le_pow_left₀ (divisorMoment_nonneg Y r) ih 2)

theorem divisor_fourth (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^4 / n ≤ (1 + Real.log Y)^16 :=
  divisor_moment Y 4

theorem divisor_second (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ)^2 ≤ Y * (1 + Real.log Y)^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_moment Y 2) (Nat.cast_nonneg _))
  unfold divisorMoment
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  rw [← mul_div_assoc, le_div_iff₀ h, mul_comm _ (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hn).2) (by positivity)

end BilateralAnchor.Farey

open Finset

namespace BilateralAnchor.Farey

abbrev Pair := ℕ × ℕ

def pairs (D : ℕ) : Finset Pair := (Icc 1 D) ×ˢ (Icc 1 D)

def joint (p : Pair) := p.1.lcm p.2

theorem mem_pairs {D : ℕ} {p : Pair} :
    p ∈ pairs D ↔ (1 ≤ p.1 ∧ p.1 ≤ D) ∧ (1 ≤ p.2 ∧ p.2 ≤ D) := by
  simp only [pairs, mem_product, mem_Icc]

theorem lcm_positive {d e : ℕ} (hd : 0 < d) (he : 0 < e) : 0 < d.lcm e :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')

theorem lcm_bound {d e : ℕ} (hd : 0 < d) (he : 0 < e) : d.lcm e ≤ d * e :=
  Nat.le_of_dvd (Nat.mul_pos hd he) (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))

theorem joint_range {D : ℕ} {p : Pair} (hp : p ∈ pairs D) :
    joint p ∈ Icc 1 (D^2) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_pairs.mp hp
  rw [sq]
  exact mem_Icc.mpr ⟨lcm_positive h1 h3,(lcm_bound h1 h3).trans (Nat.mul_le_mul h2 h4)⟩

theorem joint_pos {D : ℕ} {p : Pair} (hp : p ∈ pairs D) : 0 < joint p :=
  (mem_Icc.mp (joint_range hp)).1

theorem joint_divisors {p : Pair} {n : ℕ} (hn : 0 < n) (hp : joint p ∣ n) :
    p ∈ n.divisors ×ˢ n.divisors := by
  rw [mem_product, Nat.mem_divisors, Nat.mem_divisors]
  exact ⟨⟨(Nat.dvd_lcm_left ..).trans hp, hn.ne'⟩,
    ⟨(Nat.dvd_lcm_right ..).trans hp, hn.ne'⟩⟩

theorem fourth_lcm (D : ℕ) :
    (∑ p ∈ pairs D, ∑ q ∈ pairs D, 1 / ((joint p).lcm (joint q) : ℝ)) ≤
      (1 + Real.log ((D^4 : ℕ) : ℝ))^16 := by
  let f (r : Pair × Pair) := (joint r.1).lcm (joint r.2)
  let S := pairs D ×ˢ pairs D
  have h (x : Pair × Pair) (hx : x ∈ S) : f x ∈ Icc 1 (D^4) := by
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp (joint_range hp)
    obtain ⟨h3,h4⟩ := mem_Icc.mp (joint_range hq)
    refine mem_Icc.mpr ⟨lcm_positive h1 h3, (lcm_bound h1 h3).trans ?_⟩
    rw [show (4 : ℕ) = 2+2 from rfl, pow_add]
    exact Nat.mul_le_mul h2 h4
  rw [← sum_product']
  change (∑ x ∈ S, 1 / (f x : ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (divisor_fourth _)
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Icc.mp hn).1
  let T := S.filter (fun x => f x = n)
  have hsub : T ⊆ (n.divisors ×ˢ n.divisors) ×ˢ (n.divisors ×ˢ n.divisors) := by
    intro x hx
    have he := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨joint_divisors hn' (by rw [← he]; exact Nat.dvd_lcm_left ..),
      joint_divisors hn' (by rw [← he]; exact Nat.dvd_lcm_right ..)⟩
  have hc : T.card ≤ n.divisors.card ^ 4 := by
    refine (card_le_card hsub).trans_eq ?_
    rw [card_product, card_product]
    ring
  have ht : ∑ x ∈ T, 1 / (f x : ℝ) = ∑ _x ∈ T, 1 / (n : ℝ) := by
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [ht, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

noncomputable def spectrum (D : ℕ) : Finset Arc := (Icc 1 (D^2)).biUnion grid

noncomputable def fiber (p : Pair) (h : Arc) : Finset Arc :=
  (grid p.1).filter fun x => x - h ∈ grid p.2

theorem gcd_positive {a b : ℕ} (ha : 0 < a) : 0 < a.gcd b :=
  Nat.gcd_pos_of_pos_left b ha

theorem grid_sub {d e : ℕ} {x y : Arc} (hd : 0 < d) (he : 0 < e)
    (hx : x ∈ grid d) (hy : y ∈ grid e) : x-y ∈ grid (d.lcm e) := by
  rw [mem_grid (lcm_positive hd he), smul_sub]
  have h (m : ℕ) (z : Arc) (hm : 0 < m) (h : z ∈ grid m) (h' : m ∣ d.lcm e) :
      d.lcm e • z = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((mem_grid hm).mp h)).trans h'
  rw [h d x hd hx (Nat.dvd_lcm_left ..), h e y he hy (Nat.dvd_lcm_right ..), sub_self]

theorem grid_gcd {d e : ℕ} {x : Arc} (hd : 0 < d) (he : 0 < e) :
    x ∈ grid (d.gcd e) ↔ x ∈ grid d ∧ x ∈ grid e := by
  simp only [mem_grid (gcd_positive hd), mem_grid hd, mem_grid he,
    ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact Nat.dvd_gcd_iff

theorem grid_diff {d : ℕ} {x y : Arc} (hd : 0 < d)
    (hx : x ∈ grid d) (hy : y ∈ grid d) : x-y ∈ grid d := by
  rw [mem_grid hd, smul_sub, (mem_grid hd).mp hx, (mem_grid hd).mp hy, sub_self]

variable {D : ℕ} {p : Pair}

theorem spectrum_mem (hp : p ∈ pairs D) {x y : Arc}
    (hx : x ∈ grid p.1) (hy : y ∈ grid p.2) : x-y ∈ spectrum D := by
  obtain ⟨⟨h1,_⟩,h2,_⟩ := mem_pairs.mp hp
  exact mem_biUnion.mpr ⟨joint p,joint_range hp,grid_sub h1 h2 hx hy⟩

theorem spectrum_sep (D : ℕ) : separated (D^4) (spectrum D) := by
  intro x hx y hy hne
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  obtain ⟨h3,h4⟩ := mem_Icc.mp he
  have h : d.lcm e ≤ D^4 := by
    rw [show (4 : ℕ) = 2+2 from rfl, pow_add]
    exact (lcm_bound h1 h3).trans (Nat.mul_le_mul h2 h4)
  have hl := lcm_positive h1 h3
  have ht := grid_separated hl (grid_sub h1 h3 hx hy)
    (show (0:Arc) ∈ grid (d.lcm e) by rw [mem_grid hl, smul_zero]) (sub_ne_zero.mpr hne)
  rw [sub_zero] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _))

theorem fiber_zero (hp : p ∈ pairs D) : fiber p 0 = grid (p.1.gcd p.2) := by
  obtain ⟨⟨h1,_⟩,h2,_⟩ := mem_pairs.mp hp
  ext x
  rw [fiber, mem_filter, sub_zero, grid_gcd h1 h2]

theorem fiber_support (hp : p ∈ pairs D) {h : Arc} (hf : (fiber p h).Nonempty) :
    h ∈ grid (joint p) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨⟨h1,_⟩,h2,_⟩ := mem_pairs.mp hp
  simpa only [joint, sub_sub_cancel] using grid_sub h1 h2 hx hx'

theorem fiber_card (hp : p ∈ pairs D) (h : Arc) :
    (fiber p h).card ≤ p.1.gcd p.2 := by
  obtain ⟨⟨h1,_⟩,h2,_⟩ := mem_pairs.mp hp
  rcases (fiber p h).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  refine le_trans ?_ (grid_card (gcd_positive h1 : 0 < p.1.gcd p.2)).le
  refine card_le_card_of_injOn (fun y => y-x) ?_
    (fun _ _ _ _ he => sub_left_inj.mp he)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact (grid_gcd h1 h2).mpr ⟨grid_diff h1 hy hx, by
    simpa only [sub_sub_sub_cancel_right] using grid_diff h2 hy' hx'⟩

end BilateralAnchor.Farey

open Finset
open scoped Classical ComplexConjugate

namespace BilateralAnchor.Farey

noncomputable def amplitude (a : ℕ → ℂ) (m : ℕ) (α : Arc) (d : ℕ) (x : Arc) : ℂ :=
  a d / (d : ℂ) * kernel m (x+α)

noncomputable def series (D : ℕ) (b : ℕ → Arc → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 D, wave (grid d) (b d) n

noncomputable def window (D : ℕ) (a : ℕ → ℂ) (α : Arc) (n m : ℕ) : ℂ :=
  ∑ r ∈ range m, divisorSum D a (n+r) * phase (n+r) α

noncomputable def cross (b : ℕ → Arc → ℂ) (p : Pair) (h : Arc) : ℂ :=
  ∑ x ∈ fiber p h, b p.1 x * conj (b p.2 (x-h))

noncomputable def correlation (D : ℕ) (b : ℕ → Arc → ℂ) (h : Arc) : ℂ :=
  ∑ p ∈ pairs D, cross b p h

theorem window_series (D : ℕ) (a : ℕ → ℂ) (α : Arc) (n m : ℕ) :
    window D a α n m = phase n α * series D (amplitude a m α) n := by
  unfold window divisorSum series
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd'.ne'
  have he (r : ℕ) : (if d ∣ n+r then a d else 0) =
      ∑ x ∈ grid d, (a d / (d : ℂ)) * phase (n+r) x := by
    rw [← mul_sum, short_grid_sum hd']
    split_ifs
    · rw [div_mul_cancel₀ _ hc]
    · rw [mul_zero]
  simp_rw [he, sum_mul]
  rw [sum_comm, wave, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [amplitude, kernel, phase_add_left, phase_add, mul_sum, sum_mul]
  exact sum_congr rfl fun r _ => by ring

theorem cross_wave {D : ℕ} {p : Pair} (hp : p ∈ pairs D)
    (b : ℕ → Arc → ℂ) (n : ℕ) :
    wave (spectrum D) (cross b p) n =
      wave (grid p.1) (b p.1) n * conj (wave (grid p.2) (b p.2) n) := by
  unfold wave cross fiber
  simp_rw [sum_filter, sum_mul]
  rw [sum_comm, map_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  simp only [ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun h _ => x-h) (fun y _ => x-y) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ hy => mem_filter.mpr ⟨spectrum_mem hp hx hy,by rwa [sub_sub_cancel]⟩
  · exact fun h _ => sub_sub_cancel _ _
  · exact fun y _ => sub_sub_cancel _ _
  · intro h _
    have he : phase n h = phase n x * conj (phase n (x-h)) := by
      rw [← phase_sub, sub_sub_cancel]
    rw [he, map_mul]
    ring

theorem series_energy (D : ℕ) (b : ℕ → Arc → ℂ) (n : ℕ) :
    ((‖series D b n‖ ^ 2 : ℝ) : ℂ) = wave (spectrum D) (correlation D b) n := by
  have he : wave (spectrum D) (correlation D b) n =
      ∑ p ∈ pairs D, wave (spectrum D) (cross b p) n := by
    unfold wave correlation
    simp_rw [sum_mul]
    rw [sum_comm]
  rw [he, norm_sq_complex, series, map_sum, sum_mul]
  rw [sum_congr rfl (fun p hp => cross_wave hp b n), pairs, sum_product]
  simp_rw [mul_sum]

theorem series_bound {D : ℕ} (hd : 0 < D) (b : ℕ → Arc → ℂ) (n : ℕ) :
    ‖series D b n‖^2 ≤ ‖correlation D b 0‖ +
      ‖wave ((spectrum D).erase 0) (correlation D b) n‖ := by
  have hz : (0 : Arc) ∈ spectrum D := by
    refine mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,one_le_pow₀ hd⟩,?_⟩
    rw [mem_grid Nat.one_pos, smul_zero]
  have he := congrArg norm (series_energy D b n)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    wave, ← add_sum_erase _ _ hz, phase_zero, mul_one] at he
  exact he.trans_le (norm_add_le _ _)

end BilateralAnchor.Farey

open Finset
open scoped Classical ComplexConjugate

namespace BilateralAnchor.Farey

variable {D H m : ℕ} {p : Pair} {a : ℕ → ℂ}

theorem amplitude_bound (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hm : m ≤ 1100 * H)
    {d : ℕ} (hd : d ∈ Icc 1 D) (α x : Arc) :
    ‖amplitude a m α d x‖ ≤ (1102 * H / (d : ℝ)) * decay H (x+α) := by
  rw [amplitude, norm_mul, norm_div, Complex.norm_natCast]
  exact (mul_le_mul (div_le_div_of_nonneg_right (ha _ hd) (Nat.cast_nonneg d))
    (kernel_bound hm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem pair_pointwise (hp : p ∈ pairs D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (α h x : Arc) :
    ‖amplitude a m α p.1 x * conj (amplitude a m α p.2 (x-h))‖ ≤
      ((1102 * (H:ℝ))^2 * decay H h / ((p.1 : ℝ) * p.2)) *
        (decay H (x+α) + decay H ((x-h)+α)) := by
  obtain ⟨hd,he⟩ := mem_product.mp hp
  rw [norm_mul, Complex.norm_conj]
  have h1 := amplitude_bound ha hm hd α x
  have h2 := amplitude_bound ha hm he α (x-h)
  refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans ?_
  have h3 := decay_product H (x+α) (x-h+α)
  rw [show x+α-(x-h+α) = h by abel] at h3
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ (1102 * (H:ℝ))^2 / ((p.1 : ℝ)*p.2))).trans_eq (by ring))
  exact le_of_eq (by ring)

theorem grid_decay (hh : 0 < H) (x : Arc) :
    ∑ α ∈ grid H, decay H (x+α)^2 ≤ 4 := by
  refine (pack hh (grid_sep hh) hh x).trans_eq ?_
  rw [div_self (by positivity : (H : ℝ) ≠ 0)]
  norm_num

theorem point_sum (hp : p ∈ pairs D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) (h x : Arc) :
    ∑ α ∈ grid H, ‖amplitude a m α p.1 x * conj (amplitude a m α p.2 (x-h))‖^2 ≤
      ((1102 * (H:ℝ))^2 * decay H h / ((p.1 : ℝ) * p.2))^2 * 16 := by
  let B := (1102 * (H:ℝ))^2 * decay H h / ((p.1 : ℝ) * p.2)
  have hx (α : Arc) : ‖amplitude a m α p.1 x * conj (amplitude a m α p.2 (x-h))‖^2 ≤
      B^2 * (2 * decay H (x+α)^2 + 2 * decay H (x-h+α)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (pair_pointwise hp ha hm α h x) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (decay H (x+α) -
      decay H (x-h+α))]) (sq_nonneg _)
  refine (sum_le_sum fun α _ => hx α).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith [grid_decay hh x,grid_decay hh (x-h)])
    (sq_nonneg B)

theorem cross_power (hp : p ∈ pairs D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) (h : Arc) :
    ∑ α ∈ grid H, ‖cross (amplitude a m α) p h‖^2 ≤
      (4 * (1102 * (H:ℝ))^2 * decay H h / (joint p : ℝ))^2 := by
  let B := (1102 * (H:ℝ))^2 * decay H h / ((p.1 : ℝ) * p.2)
  let f (x α : Arc) := ‖amplitude a m α p.1 x * conj (amplitude a m α p.2 (x-h))‖^2
  have hi (α : Arc) : ‖cross (amplitude a m α) p h‖^2 ≤
      ((fiber p h).card : ℝ) * ∑ x ∈ fiber p h, f x α := by
    unfold cross
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      sq_sum_le_card_mul_sum_sq
  have hs : ∑ x ∈ fiber p h, ∑ α ∈ grid H, f x α ≤
      ((fiber p h).card : ℝ) * (B^2*16) := by
    simpa only [nsmul_eq_mul] using
      (sum_le_card_nsmul (fiber p h) (fun x => ∑ α ∈ grid H, f x α)
        (B^2*16) (fun x _ => point_sum hp ha hm hh h x))
  refine (sum_le_sum fun α _ => hi α).trans ?_
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (fiber_card hp h)) 2) (by positivity : 0 ≤ B^2*16)).trans_eq ?_
  have he : (p.1 : ℝ) * p.2 = (p.1.gcd p.2 : ℝ) * joint p := by
    unfold joint
    exact_mod_cast (Nat.gcd_mul_lcm p.1 p.2).symm
  have hg : (0 : ℝ) < p.1.gcd p.2 := Nat.cast_pos.mpr (gcd_positive (mem_pairs.mp hp).1.1)
  have hj : (0 : ℝ) < joint p := Nat.cast_pos.mpr (joint_pos hp)
  unfold B
  rw [he]
  field_simp
  ring

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

noncomputable def off (D : ℕ) := (spectrum D).erase 0

variable {D H m : ℕ} {p q : Pair} {a : ℕ → ℂ}

theorem cross_absent {h : Arc} (hp : p ∈ pairs D) (hn : h ∉ grid (joint p))
    (b : ℕ → Arc → ℂ) : cross b p h = 0 := by
  have he : fiber p h = ∅ := not_nonempty_iff_eq_empty.mp fun hf => hn (fiber_support hp hf)
  unfold cross
  rw [he, sum_empty]

theorem cross_cauchy (hp : p ∈ pairs D) (hq : q ∈ pairs D)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hm : m ≤ 1100 * H) (hh : 0 < H) (h : Arc) :
    (∑ α ∈ grid H,
      ‖cross (amplitude a m α) p h‖ * ‖cross (amplitude a m α) q h‖) ≤
      (4 * (1102 * (H:ℝ))^2)^2 / ((joint p : ℝ) * joint q) * decay H h ^ 2 := by
  let f (p : Pair) (α : Arc) := ‖cross (amplitude a m α) p h‖
  have hx (r : Pair) (hr : r ∈ pairs D) :
      Real.sqrt (∑ α ∈ grid H, f r α ^ 2) ≤ 4 * (1102 * (H:ℝ))^2 * decay H h / joint r := by
    have hd := decay_nonneg H h
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, cross_power hr ha hm hh h⟩)
  refine (Real.sum_mul_le_sqrt_mul_sqrt (grid H) (f p) (f q)).trans ?_
  exact (mul_le_mul (hx p hp) (hx q hq) (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans (hx p hp))).trans_eq (by ring)

theorem grid_decay_away {d : ℕ} (hd : 0 < d) (hh : 0 < H) :
    ∑ x ∈ (grid d).erase 0, decay H x^2 ≤ 2 * ((d : ℝ) / H) := by
  have hs : separated d ((grid d).erase 0) := fun _ h _ h' he =>
    grid_separated hd (mem_of_mem_erase h) (mem_of_mem_erase h') he
  have ht : ∀ x ∈ (grid d).erase 0, 1 ≤ (d : ℝ)*‖(0 : Arc)+x‖ := by
    intro x hx
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have h0 : (0 : Arc) ∈ grid d := by rw [mem_grid hd, smul_zero]
    simpa only [sub_zero, zero_add] using grid_separated hd hx h0 hn
  simpa only [zero_add] using pack_away hd hs hh 0 ht

noncomputable def offCost (H : ℕ) : ℝ := (4 * (1102 * (H:ℝ))^2)^2 * 2 / H

theorem cross_sum (hp : p ∈ pairs D) (hq : q ∈ pairs D)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hm : m ≤ 1100 * H) (hh : 0 < H) :
    (∑ h ∈ off D, ∑ α ∈ grid H,
      ‖cross (amplitude a m α) p h‖ * ‖cross (amplitude a m α) q h‖) ≤
      offCost H * (1 / ((joint p).lcm (joint q) : ℝ)) := by
  let B := (4 * (1102 * (H:ℝ))^2)^2 / ((joint p : ℝ) * joint q)
  let g := (joint p).gcd (joint q)
  have hg : 0 < g := gcd_positive (joint_pos hp)
  have hsu : (off D).filter (fun h => h ∈ grid g) ⊆ (grid g).erase 0 := by
    intro h hh
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩
  rw [← sum_filter_of_ne (p := fun h => h ∈ grid g) (by
    intro h _ hz
    by_contra hx
    rw [grid_gcd (joint_pos hp) (joint_pos hq)] at hx
    exact hz (sum_eq_zero fun α _ => by
      rcases not_and_or.mp hx with h₁ | h₂
      · simp [cross_absent hp h₁]
      · simp [cross_absent hq h₂]))]
  refine (sum_le_sum fun h _ => cross_cauchy hp hq ha hm hh h).trans ?_
  rw [← mul_sum]
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun h => decay H h^2) hsu
    (fun _ _ _ => sq_nonneg _)).trans (grid_decay_away hg hh)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ B)).trans_eq ?_
  have h' : (joint p : ℝ) * joint q = (g : ℝ) * (joint p).lcm (joint q) := by
    unfold g
    exact_mod_cast (Nat.gcd_mul_lcm (joint p) (joint q)).symm
  have hL : (0 : ℝ) < (joint p).lcm (joint q) :=
    Nat.cast_pos.mpr (lcm_positive (joint_pos hp) (joint_pos hq))
  unfold B offCost
  rw [h']
  field_simp

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

variable {N D H m : ℕ} {a : ℕ → ℂ}

noncomputable def residual (D : ℕ) (a : ℕ → ℂ) (m : ℕ) (α : Arc) (n : ℕ) : ℂ :=
  wave (off D) (correlation D (amplitude a m α)) n

theorem off_energy (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) :
    (∑ α ∈ grid H, ∑ h ∈ off D, ‖correlation D (amplitude a m α) h‖^2) ≤
      offCost H * (1 + Real.log ((D^4 : ℕ) : ℝ))^16 := by
  let R := pairs D ×ˢ pairs D
  let T := off D ×ˢ grid H
  let f (v : Arc × Arc) (u : Pair × Pair) :=
    ‖cross (amplitude a m v.2) u.1 v.1‖ * ‖cross (amplitude a m v.2) u.2 v.1‖
  have hf (v : Arc × Arc) :
      ‖correlation D (amplitude a m v.2) v.1‖^2 ≤ ∑ u ∈ R, f v u := by
    unfold correlation
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans_eq ?_
    rw [sq, sum_mul, sum_product]
    simp only [mul_sum, f]
  rw [sum_comm, ← sum_product']
  refine (sum_le_sum (fun v _ => hf v)).trans ?_
  rw [sum_comm, sum_product]
  have hc : 0 ≤ offCost H := by unfold offCost; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_lcm D) hc)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [sum_product]
  exact cross_sum hp hq ha hm hh

theorem residual_energy (hn : 0 < N) (hd : 0 < D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) :
    (∑ n ∈ Icc 1 N, ∑ α ∈ grid H, ‖residual D a m α n‖^2) ≤
      32 * ((N:ℝ) + ((D^4:ℕ):ℝ)) * (offCost H * (1 + Real.log ((D^4 : ℕ) : ℝ))^16) := by
  have hsep : separated (D^4) (off D) := by
    intro x hx y hy he
    exact spectrum_sep D _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy) he
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (off_energy ha hm hh) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun α _ => large_sieve (pow_pos hd _) hsep hn _

end BilateralAnchor.Farey

open Finset
open scoped Classical ComplexConjugate

namespace BilateralAnchor.Farey

theorem second_lcm (D : ℕ) :
    ∑ p ∈ pairs D, 1 / (joint p : ℝ) ≤ (1 + Real.log ((D^2:ℕ):ℝ))^4 := by
  have h (p : Pair) (hp : p ∈ pairs D) : joint p ∈ Icc 1 (D^2) := joint_range hp
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (divisor_moment _ 2)
  refine sum_le_sum fun n hn => ?_
  let T := (pairs D).filter (fun x => joint x = n)
  have hs : T ⊆ n.divisors ×ˢ n.divisors := by
    intro x hx
    exact joint_divisors (mem_Icc.mp hn).1 (dvd_of_eq (mem_filter.mp hx).2)
  have hc : T.card ≤ n.divisors.card ^ 2 :=
    (card_le_card hs).trans_eq (by rw [card_product, sq])
  have ht : ∑ x ∈ T, 1 / (joint x : ℝ) = ∑ _x ∈ T, 1 / (n : ℝ) := by
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [ht, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

variable {N D H m E g : ℕ} {p : Pair} {a : ℕ → ℂ} {α : Arc}

theorem far_decay (hh : 0 < H) (hg : 0 < g) (hl : 1 ≤ Real.log N)
    (hα : far N H (2*E) α) (hs : (g : ℝ) ≤ Real.log N ^ E)
    {x : Arc} (hx : x ∈ grid g) : decay H (x+α) ≤ 1 / (Real.log N ^ E) := by
  have hy : 1 ≤ Real.log N ^ E := one_le_pow₀ hl
  have hy' : 0 < Real.log N ^ E := zero_lt_one.trans_le hy
  have hg' : g ∈ Icc 1 ⌊(Real.log N)^(2*E)⌋₊ := by
    refine mem_Icc.mpr ⟨hg,Nat.le_floor (hs.trans ?_)⟩
    exact pow_le_pow_right₀ hl (by omega)
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr hh : 0 < (H:ℝ))).mp (hα g hg')
  rw [mul_comm 2 E, pow_mul] at h
  have hn : ‖g • α‖ ≤ (g : ℝ) * ‖x + α‖ := by
    have hu := norm_sum_le (range g) (fun _ => x+α)
    rwa [sum_const, card_range, smul_add, (mem_grid hg).mp hx, zero_add, sum_const,
      card_range, nsmul_eq_mul] at hu
  have hu : Real.log N ^ E < (H:ℝ) * ‖x+α‖ := by
    apply lt_of_mul_lt_mul_left _ hy'.le
    rw [← sq]
    refine h.trans_le ?_
    exact (mul_le_mul_of_nonneg_right (hn.trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (Nat.cast_nonneg _)).trans_eq (by ring)
  exact one_div_le_one_div_of_le hy' (by linarith)

theorem far_grid (hh : 0 < H) (hg : 0 < g) (hl : 1 ≤ Real.log N)
    (hα : far N H (2*E) α) (hy : Real.log N ^ E ≤ (H : ℝ)) :
    ∑ x ∈ grid g, decay H (x+α)^2 ≤ 4 * (g : ℝ) / (Real.log N ^ E) := by
  have ht : 1 ≤ Real.log N ^ E := one_le_pow₀ hl
  have ht' : 0 < Real.log N ^ E := zero_lt_one.trans_le ht
  rcases le_or_gt (g : ℝ) (Real.log N ^ E) with hs | hs
  · have hb (x : Arc) (hx : x ∈ grid g) :
        decay H (x+α)^2 ≤ 1 / (Real.log N ^ E) := by
      rw [sq]
      exact (mul_le_of_le_one_right (decay_nonneg _ _) (decay_le_one _ _)).trans
        (far_decay hh hg hl hα hs hx)
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, grid_card hg, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) g]) ht'.le
  · simp_rw [add_comm _ α]
    refine (pack hg (grid_sep hg) hh α).trans ?_
    have h1 := (one_le_div ht').mpr hs.le
    have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg g) ht' hy
    rw [mul_div_assoc]
    linarith

end BilateralAnchor.Farey

open Finset
open scoped Classical ComplexConjugate

namespace BilateralAnchor.Farey

variable {N D H m E : ℕ} {p : Pair} {a : ℕ → ℂ} {α : Arc}

theorem zero_cross (hp : p ∈ pairs D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) (hl : 1 ≤ Real.log N)
    (hα : far N H (2*E) α) (hy : Real.log N ^ E ≤ (H : ℝ)) :
    ‖cross (amplitude a m α) p 0‖ ≤
      (4 * (1102 * (H:ℝ))^2 / (Real.log N ^ E)) * (1 / (joint p : ℝ)) := by
  obtain ⟨hd,he⟩ := mem_product.mp hp
  have hg : 0 < p.1.gcd p.2 := gcd_positive (mem_Icc.mp hd).1
  have h1 : 0 < (p.1.gcd p.2 : ℝ) := Nat.cast_pos.mpr hg
  have h2 : 0 < (joint p : ℝ) := Nat.cast_pos.mpr (joint_pos hp)
  let B := (1102 * (H:ℝ))^2 / ((p.1:ℝ)*p.2)
  have ht (x : Arc) : ‖amplitude a m α p.1 x * conj (amplitude a m α p.2 x)‖ ≤
      B * decay H (x+α)^2 := by
    rw [norm_mul, Complex.norm_conj]
    have h := amplitude_bound ha hm hd α x
    exact (mul_le_mul h (amplitude_bound ha hm he α x)
      (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by unfold B; ring)
  rw [cross, fiber_zero hp]
  simp_rw [sub_zero]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ht x)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (far_grid hh hg hl hα hy)
    (by unfold B; positivity : 0 ≤ B)).trans_eq ?_
  have heq : (p.1 : ℝ) * p.2 = (p.1.gcd p.2 : ℝ) * joint p := by
    unfold joint
    exact_mod_cast (Nat.gcd_mul_lcm p.1 p.2).symm
  unfold B
  rw [heq]
  have hl' := zero_lt_one.trans_le hl
  field_simp

theorem diagonal (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hm : m ≤ 1100 * H) (hh : 0 < H) (hl : 1 ≤ Real.log N)
    (hα : far N H (2*E) α) (hy : Real.log N ^ E ≤ (H : ℝ)) :
    ‖correlation D (amplitude a m α) 0‖ ≤
      (4 * (1102 * (H:ℝ))^2 / (Real.log N ^ E)) *
        (1 + Real.log ((D^2:ℕ):ℝ))^4 := by
  have hl' := zero_lt_one.trans_le hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (second_lcm D) (by positivity))
  rw [mul_sum, correlation]
  exact (norm_sum_le _ _).trans (sum_le_sum fun p hp => zero_cross hp ha hm hh hl hα hy)

end BilateralAnchor.Farey

open Filter

namespace BilateralAnchor.Farey

theorem power_four {D N : ℕ} (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) :
    ((D^4:ℕ):ℝ) ≤ (N:ℝ)^(549/500:ℝ) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 4).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem large_scale (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 10^40 ≤ Real.log N ∧
      0 < H N ∧ 10000 * H N ≤ N ∧ 2 * (Real.log N)^K ≤ (H N:ℝ) ∧
      ∀ D : ℕ, (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) →
        ((N:ℝ) + ((D^4:ℕ):ℝ)) * Real.log N ^ K ≤ (N:ℝ) * H N := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (K : ℝ)
    (show (0 : ℝ) < 1/500 by norm_num)).bound (by norm_num : (0 : ℝ) < 1/4)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 9/10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^40)), hp.eventually (eventually_ge_atTop 10000),
    tendsto_natCast_atTop_atTop.eventually hlog] with N hn hl hh h
  change 10^40 ≤ Real.log N at hl
  change 10000 ≤ (N : ℝ)^(9/10 : ℝ) at hh
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  have hl' : 1 ≤ Real.log N := by linarith
  have h₁ : 1 ≤ Real.log N ^ K := one_le_pow₀ hl'
  have h₂ : 0 ≤ Real.log N ^ K := zero_le_one.trans h₁
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg h₂,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/500))] at h
  have hh₁ : (H N : ℝ) ≤ (N : ℝ)^(1/10:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/10))
  have hh₂ : (N : ℝ)^(1/10:ℝ) < (H N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hh₃ : 4 * Real.log N ^ K ≤ (N : ℝ)^(1/10:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn'
      (show (1/500:ℝ) ≤ 1/10 by norm_num))
    linarith only [h]
  refine ⟨hn,hl, Nat.cast_pos.mp (show 0 < (H N:ℝ) by linarith), ?_, by linarith, ?_⟩
  · have h' : 10000 * (H N:ℝ) ≤ N := by
      refine (mul_le_mul hh hh₁ (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hn₀, show (9/10:ℝ)+1/10 = 1 by norm_num, Real.rpow_one]
    exact_mod_cast h'
  · intro D hD
    have hd := power_four hD
    have he : (N:ℝ) ≤ (N:ℝ)^(549/500:ℝ) := by
      exact Real.self_le_rpow_of_one_le hn' (by norm_num)
    have hu := mul_le_mul (add_le_add he hd) h h₂ (by positivity)
    refine hu.trans ?_
    rw [show (N:ℝ)^(549/500:ℝ) + (N:ℝ)^(549/500:ℝ) =
      2 * (N:ℝ)^(549/500:ℝ) by ring]
    calc
      _ = (N:ℝ) * ((N:ℝ)^(1/10:ℝ) / 2) := by
        have hpow : (N:ℝ)^(549/500:ℝ) * (N:ℝ)^(1/500:ℝ) =
            (N:ℝ) * (N:ℝ)^(1/10:ℝ) := by
          rw [← Real.rpow_add hn₀, show (549/500:ℝ) + 1/500 = 1 + 1/10 by norm_num,
            Real.rpow_add hn₀, Real.rpow_one]
        linear_combination hpow / 2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hn₀.le

end BilateralAnchor.Farey

open Finset Filter
open scoped Classical

namespace BilateralAnchor.Farey

variable {N D W m : ℕ} {a : ℕ → ℂ} {α : Arc}

theorem log_power_bound (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 1 ≤ Real.log N)
    (j : ℕ) (hj : j ≤ 4) :
    1 + Real.log ((D^j:ℕ):ℝ) ≤ 5 * Real.log N := by
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have h2 : (D : ℝ) ≤ (N : ℝ) := by
    refine hD.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1
      (show (549/2000:ℝ) ≤ 1 by norm_num)
  rw [Nat.cast_pow, Real.log_pow]
  have ht := Real.log_le_log (Nat.cast_pos.mpr hd : 0 < (D:ℝ)) h2
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j)
  have hv : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  nlinarith

theorem diagonal_rate (A : ℕ) (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 10^40 ≤ Real.log N)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hm : m ≤ 1100 * W) (hh : 0 < W)
    (hα : far N W (2*(2*A+5)) α) (hy : Real.log N ^ (2*A+5) ≤ (W : ℝ)) :
    ‖correlation D (amplitude a m α) 0‖ ≤ ((W:ℝ) / (Real.log N ^ A) / 8)^2 := by
  have hl' : 1 ≤ Real.log N := by linarith
  have hl₀ : 0 < Real.log N := zero_lt_one.trans_le hl'
  have hp : 0 ≤ 1 + Real.log ((D^2:ℕ):ℝ) := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast one_le_pow₀ (n:=2) hd))
  refine (diagonal ha hm hh hl' hα hy).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (log_power_bound hn hd hD hl' 2 (by norm_num)) 4)
    (by positivity)).trans ?_
  rw [pow_add, mul_comm 2 A, pow_mul]
  field_simp
  linarith

theorem energy_rate (T : ℕ) (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 10^40 ≤ Real.log N)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hm : m ≤ 1100 * W) (hh : 0 < W)
    (hsize : ((N:ℝ) + ((D^4:ℕ):ℝ)) * Real.log N ^ (T+17) ≤ (N:ℝ) * W) :
    (∑ n ∈ Icc 1 N, ∑ α ∈ grid W, ‖residual D a m α n‖^2) ≤
      N * (W:ℝ)^4 / Real.log N ^ T := by
  have hl' : 1 ≤ Real.log N := by linarith
  have hl₀ : 0 < Real.log N := zero_lt_one.trans_le hl'
  have hp : 0 ≤ 1 + Real.log ((D^4:ℕ):ℝ) := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast one_le_pow₀ (n:=4) hd))
  refine (residual_energy hn hd ha hm hh).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (log_power_bound hn hd hD hl' 4 le_rfl) 16)
    (by unfold offCost; positivity)) (by positivity)).trans ?_
  have h' : (32 * (4 * (1102:ℝ)^2)^2 * 2 * 5^16) ≤ Real.log N := by linarith
  have ht := (mul_le_mul_of_nonneg_left h'
    (show 0 ≤ ((N:ℝ) + ((D^4:ℕ):ℝ)) * Real.log N ^ (T+16) by positivity)).trans
      (by rwa [mul_assoc, ← pow_succ] : _ ≤ (N:ℝ) * W)
  unfold offCost
  rw [pow_add] at ht
  field_simp
  linarith only [ht]

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

variable {D N W m n k : ℕ} {a : ℕ → ℂ}

noncomputable def localDivisors (W n : ℕ) : ℝ :=
  ∑ i ∈ range (1100*W), ((n+i).divisors.card : ℝ)^2

theorem localDivisors_nonneg (W n : ℕ) : 0 ≤ localDivisors W n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem divisorSum_bound (hn : 0 < n) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) :
    ‖divisorSum D a n‖ ≤ (n.divisors.card:ℝ) := by
  rw [divisorSum, ← sum_filter]
  let S := (Icc 1 D).filter fun d => d ∣ n
  have hs : S ⊆ n.divisors := fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  have ht (d : ℕ) (hd : d ∈ S) : ‖a d‖ ≤ 1 := ha d (mem_filter.mp hd).1
  refine ((norm_sum_le _ _).trans (sum_le_sum ht)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_le_card hs)

theorem window_change (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (α : Arc)
    (hn : 0 < n) (hk : k ≤ m) (hm : m ≤ 1100*W) :
    ‖window D a α n m - window D a α n k‖^2 ≤ ((m-k:ℕ):ℝ) * localDivisors W n := by
  let f (i : ℕ) := divisorSum D a (n+i) * phase (n+i) α
  have ht (i : ℕ) : ‖f i‖^2 ≤ ((n+i).divisors.card:ℝ)^2 := by
    unfold f
    rw [norm_mul, phase_norm, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (divisorSum_bound (by omega) ha) 2
  have hs : Ico k m ⊆ range (1100*W) := fun _ h =>
    mem_range.mpr ((mem_Ico.mp h).2.trans_le hm)
  have hsum : ∑ i ∈ Ico k m, ‖f i‖^2 ≤ localDivisors W n :=
    (sum_le_sum fun i _ => ht i).trans (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sq_nonneg _))
  change ‖(∑ i ∈ range m, f i) - ∑ i ∈ range k, f i‖^2 ≤ _
  rw [← sum_Ico_eq_sub _ hk]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [Nat.card_Ico]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

theorem shifted_start_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hw : 0 < W) (hN : 10000 * W ≤ N) {r : ℕ} (hr : r ≤ 1100 * W) :
    ∑ x ∈ Icc (N/5) (4*N/5), f (x+1+r) ≤ ∑ n ∈ Icc 1 N, f n := by
  have hs : (Icc (N/5) (4*N/5)).image (fun x => x+1+r) ⊆ Icc 1 N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [mem_Icc] at hx ⊢
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hf n))
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel (Nat.add_right_cancel h))]

theorem localDivisors_sum (hw : 0 < W) (hN : 10000 * W ≤ N) :
    ∑ x ∈ Icc (N/5) (4*N/5), localDivisors W (x+1) ≤
      1100 * (W:ℝ) * (N * (1 + Real.log N)^4) := by
  unfold localDivisors
  rw [sum_comm]
  refine (sum_le_sum fun r hr =>
    (shifted_start_sum (fun n => (n.divisors.card:ℝ)^2) (fun _ => sq_nonneg _) hw hN
      (mem_range.mp hr).le).trans (divisor_second N)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

variable {D N W J n m : ℕ} {a : ℕ → ℂ} {α : Arc}

noncomputable def localEnergy (D W : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (1100*W+1), ∑ β ∈ grid W, ‖residual D a k β n‖^2

theorem localEnergy_nonneg (D W : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ localEnergy D W a n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem near_length (hα : α ∈ grid W) (hm : m ≤ 1100*W) (hj : J ≤ m)
    {c : ℝ} (he : localEnergy D W a n < (J:ℝ) * c^4) :
    ∃ k ∈ Ioc (m-J) m, ‖residual D a k α n‖ ≤ c^2 := by
  by_contra! h
  have hs : Ioc (m-J) m ⊆ range (1100*W+1) := fun _ hk =>
    mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hk).2.trans hm))
  have hh (k : ℕ) (hk : k ∈ Ioc (m-J) m) :
      c^4 ≤ ∑ β ∈ grid W, ‖residual D a k β n‖^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg c) (h k hk).le 2).trans
      (single_le_sum (f := fun β => ‖residual D a k β n‖^2) (fun _ _ => sq_nonneg _) hα)
  apply he.not_ge
  have ht := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  rwa [sum_const, Nat.card_Ioc, Nat.sub_sub_self hj, nsmul_eq_mul] at ht

theorem window_near (hd : 0 < D) (hα : α ∈ grid W) (hm : m ≤ 1100*W)
    {c : ℝ} (hc : 0 ≤ c) (he : localEnergy D W a n < (J:ℝ) * c^4)
    (hz : ∀ k ≤ 1100*W, ‖correlation D (amplitude a k α) 0‖ ≤ c^2) :
    ∃ k ≤ m, m-k ≤ J ∧ ‖window D a α n k‖ ≤ 2*c := by
  rcases le_or_gt J m with hj | hj
  · obtain ⟨k,hk,hr⟩ := near_length hα hm hj he
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    refine ⟨k,hk₂,by omega,?_⟩
    rw [window_series, norm_mul, phase_norm, one_mul]
    have hb := (series_bound hd (amplitude a k α) n).trans
      (add_le_add (hz k (hk₂.trans hm)) hr)
    nlinarith
  · exact ⟨0,Nat.zero_le _,by omega, by simp [window]; positivity⟩

theorem window_bound (hd : 0 < D) (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1)
    (hα : α ∈ grid W) (hm : m ≤ 1100*W) (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (he : localEnergy D W a n < (J:ℝ) * c^4)
    (hz : ∀ k ≤ 1100*W, ‖correlation D (amplitude a k α) 0‖ ≤ c^2)
    (hv : (J:ℝ) * localDivisors W n ≤ c^2) :
    ‖window D a α n m‖ ≤ 4*c := by
  obtain ⟨k,hk,hj,hh⟩ := window_near hd hα hm hc he hz
  have ht := (window_change ha α hn hk hm).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (localDivisors_nonneg W n)).trans hv)
  have hu : ‖window D a α n m - window D a α n k‖ ≤ c := by nlinarith
  have hx := norm_sub_norm_le (window D a α n m) (window D a α n k)
  linarith

end BilateralAnchor.Farey
