import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand

/- TwoMassSquareLocal -/
section

/-! Uniform row bounds. A single choice of the counting error covers every
difference, because the reciprocal totient ratio is always at least one. -/

namespace Lin2.Source.Square
open Finset Filter
open scoped Classical
noncomputable section

variable {F : Source} {e c δ : ℝ} {H N : ℕ} [NeZero H]

def target (H N : ℕ) (e c : ℝ) (Δ : ℤ) : ℝ :=
  let B := H * Δ.natAbs
  if Δ = 0 then e * (Real.log N / 2) * (1 / (H.totient:ℝ))
  else c * (((B:ℝ)/B.totient) / (2 * H.totient))

omit [NeZero H] in
theorem target_nonneg (he : 0 ≤ e) (hc : 0 ≤ c) (Δ : ℤ) :
    0 ≤ target H N e c Δ := by
  have := Real.log_natCast_nonneg N
  unfold target
  dsimp only
  split <;> positivity

def survivors (F : Source) (N : ℕ) (a : ZMod H) (Δ : ℤ) : Finset ℕ :=
  (F.S N).filter (fun n : ℕ => (n : ZMod H) = a ∧
    (Δ = 0 ∨ ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^F.α → ¬ (q : ℤ) ∣ (n : ℤ) + Δ))

structure Local (F : Source) (N H : ℕ) [NeZero H] (e c : ℝ) : Prop where
  support : ∀ n ∈ F.S N, 1 ≤ n ∧ IsUnit (n : ZMod H) ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) < (N : ℝ)^F.α → ¬p ∣ n
  bound : ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ,
    Real.log N / N * (Real.log N / 2) *
      (∑ n ∈ survivors F N a Δ, F.u N n ^ 2) ≤ target H N e c Δ

private lemma absorb {t δ ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hd : ε*(2*t+2) = δ) (c : ℝ) {B : ℕ} (hB : 0 < B) :
    (c+ε) * ((B:ℝ)/B.totient) / (2*t) + ε ≤
      (c+δ) * (((B:ℝ)/B.totient) / (2*t)) := by
  have htB : 0 < B.totient := Nat.totient_pos.mpr hB
  have hratio : 1 ≤ (B:ℝ)/B.totient := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.totient_le B
  have hd' : 2*t*ε ≤ δ-ε := by linarith only [hd,hε]
  have hd'' := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ δ-ε from le_trans (by positivity) hd')
  rw [← mul_div_assoc (c+δ)]
  apply (mul_le_mul_iff_left₀ (show 0 < 2*t by positivity)).mp
  rw [add_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  linarith only [hd',hd'']

theorem local_eventually (hF : F.Good e c) (hh : 2 ∣ H) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Local F N H (e+δ) (c+δ) := by
  have ht : 0 < (H.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos H)
  let ε := δ / (2*(H.totient:ℝ)+2)
  have hε : 0 < ε := by unfold ε; positivity
  have hd : ε*(2*(H.totient:ℝ)+2) = δ :=
    div_mul_cancel₀ _ (by positivity)
  have hbig : Tendsto (fun n : ℕ => (n:ℝ)^F.α) atTop atTop :=
    (tendsto_rpow_atTop hF.1).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbig.eventually (eventually_gt_atTop (H:ℝ)), hF.2.1,
    hF.2.2 H hh ε hε] with N hH hS hN
  constructor
  · intro n hn
    obtain ⟨hm,hs⟩ := hS n hn
    refine ⟨(mem_Icc.mp hm).1, (ZMod.isUnit_iff_coprime _ _).mpr ?_, hs⟩
    exact Nat.coprime_of_dvd fun p hp hpn hpH =>
      hs p hp (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (NeZero.pos H) hpH) hH) hpn
  · intro a ha Δ
    obtain ⟨h1,h2⟩ := hN a ha
    by_cases hz : Δ = 0
    · subst Δ
      have he' : e/(H.totient:ℝ) + ε ≤ (e+δ)/H.totient := by
        rw [add_div]
        exact add_le_add le_rfl ((le_div_iff₀ ht).mpr
          (by linarith only [hd,hε,mul_pos hε ht]))
      simp only [survivors, true_or, and_true, target, ite_true]
      have hl := Real.log_natCast_nonneg N
      convert mul_le_mul_of_nonneg_right (h1.trans he')
        (show 0 ≤ Real.log N / 2 by positivity) using 1 <;> ring
    · simp only [survivors, hz, false_or, target, ite_false]
      exact (h2 Δ hz).trans (absorb ht hε hd c
        (Nat.mul_pos (NeZero.pos H) (Int.natAbs_pos.mpr hz)))

end
end Lin2.Source.Square

end

/- TwoMassRatio -/
section

/-! The off-diagonal totient ratio and the two finite residue averages.
The real Euler product follows the conversion used in TwoRosserProd.
Only primes outside the wheel occur in the additional factor. -/
namespace Lin2.Source
open Finset LinnikK3Outside.SteppedVariance
open scoped Classical

theorem diff_ne_zero {i j : ℕ} (hne : i ≠ j) :
    (jump i:ℤ) - jump j ≠ 0 := by
  intro he
  have h : jump i = jump j := by exact_mod_cast sub_eq_zero.mp he
  exact hne (Nat.succ.inj ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h))

private theorem ratio_prod {n : ℕ} (hn : n ≠ 0) :
    (n:ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p:ℝ) / ((p:ℝ)-1) := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  rw [← inv_div, h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn), ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp, inv_div]

theorem ratio_extra {H : ℕ} [NeZero H] {i j : ℕ} (hne : i ≠ j) :
    let B := H * ((jump i:ℤ)-jump j).natAbs
    (B:ℝ)/B.totient = ((H:ℝ)/H.totient) * (1 + Wheel.extra H i j) := by
  have hH := NeZero.ne H
  have hd : Wheel.diff i j ≠ 0 := Int.natAbs_ne_zero.mpr (diff_ne_zero hne)
  have he : (H * Wheel.diff i j).primeFactors =
      H.primeFactors ∪ (Wheel.diff i j).primeFactors.filter (fun p => ¬p ∣ H) := by
    rw [Nat.primeFactors_mul hH hd]
    ext p
    rw [mem_union, mem_union, mem_filter]
    refine ⟨fun hp => ?_, fun hp => hp.imp_right And.left⟩
    rcases hp with hp | hp
    · exact Or.inl hp
    by_cases hu : p ∣ H
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hu, hH⟩)
    · exact Or.inr ⟨hp,hu⟩
  have hu : Disjoint H.primeFactors
      ((Wheel.diff i j).primeFactors.filter (fun p => ¬p ∣ H)) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (Nat.dvd_of_mem_primeFactors h)
  change ((H * Wheel.diff i j : ℕ):ℝ) / (H * Wheel.diff i j).totient = _
  rw [ratio_prod (mul_ne_zero hH hd), he, prod_union hu, ratio_prod hH,
    Wheel.extra, add_sub_cancel]

private theorem model_unit {H : ℕ} [NeZero H] (x : ZMod H) :
    model H x.val = if IsUnit x then (H:ℝ)/H.totient else 0 := by
  simp only [model, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

theorem one_sum {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i : ℕ) :
    (∑ x : ZMod H, if IsUnit (x - jump i) then W x.val ^ 2 * (1 / (H.totient:ℝ))
      else 0) = Wheel.one H (fun n => W n ^ 2) i := by
  have hh : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  rw [Wheel.one, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [model_unit]
  by_cases h : IsUnit (x - jump i)
  · rw [ite_eq_left h, ite_eq_left h]
    field_simp
  · simp [h]

theorem pair_sum {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i j : ℕ) (hne : i ≠ j) :
    let B := H * ((jump i:ℤ)-jump j).natAbs
    (∑ x : ZMod H, if IsUnit (x - jump i) ∧ IsUnit (x - jump j) then
      W x.val ^ 2 * (((B:ℝ)/B.totient)/(2 * H.totient)) else 0) =
      Wheel.pair H W i j * (1+Wheel.extra H i j) := by
  have hh : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  dsimp only
  have he := ratio_extra (H := H) hne
  dsimp only at he
  rw [Wheel.pair, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [model_unit, model_unit, he]
  by_cases hi : IsUnit (x - jump i)
  · by_cases hj : IsUnit (x - jump j)
    · rw [ite_eq_left (And.intro hi hj), ite_eq_left hi, ite_eq_left hj]
      field_simp
    · simp [hj]
  · simp [hi]

end Lin2.Source

end

/- TwoMassSquareRows -/
section

/-! Group by the output residue. Both source arguments are nonzero on the
restricted sum, so subtraction in the natural numbers agrees with the
integral shift in the local pair estimate. -/

namespace Lin2.Source.Square
open Finset
open scoped Classical
noncomputable section

variable {F : Source} {e c : ℝ} {H N : ℕ} [NeZero H] {W : ℕ → ℝ}

private theorem row_le (hf : Local F N H e c) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hw : Function.Periodic W H) (i j : ℕ) (x : ZMod H) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m - jump i ∈ F.S N ∧ m - jump j ∈ F.S N ∧ (m : ZMod H) = x) :
    (2/(N:ℝ)) * (∑ m ∈ S, W m ^ 2 * (F.base N (m - jump i)) ^ 2) ≤
      if IsUnit (x - jump i) ∧ IsUnit (x - jump j) then
        W x.val ^ 2 * target H N e c ((jump i:ℤ)-jump j) else 0 := by
  by_cases h : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero]
    split
    · exact mul_nonneg (sq_nonneg _) (target_nonneg he hc _)
    · exact le_rfl
  have hmin (m : ℕ) (hm : m ∈ S) : jump i ≤ m ∧ jump j ≤ m := by
    obtain ⟨hi,hj,-⟩ := hS m hm
    have hi' := (hf.support _ hi).1
    have hj' := (hf.support _ hj).1
    omega
  obtain ⟨m,hm⟩ := h
  obtain ⟨hi,hj,hx⟩ := hS m hm
  have ui := (hf.support _ hi).2.1
  have uj := (hf.support _ hj).2.1
  rw [Nat.cast_sub (hmin m hm).1, hx] at ui
  rw [Nat.cast_sub (hmin m hm).2, hx] at uj
  rw [ite_eq_left (And.intro ui uj)]
  let t (a : ℕ) := a - jump i
  have hinj : Set.InjOn t ↑S := by
    intro a ha b hb heq
    have ha' := (hmin a ha).1
    have hb' := (hmin b hb).1
    unfold t at heq
    omega
  have hsub : S.image t ⊆ survivors (H := H) F N (x - (jump i:ZMod H)) ((jump i:ℤ)-jump j) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨hai,haj,hax⟩ := hS a ha
    refine mem_filter.mpr ⟨hai, ?_, Or.inr ?_⟩
    · rw [show t a = a - jump i from rfl, Nat.cast_sub (hmin a ha).1, hax]
    · intro p hp hl
      have hu := (hf.support _ haj).2.2 p hp hl
      have hshift : (t a : ℤ) + ((jump i:ℤ) - jump j) = ((a - jump j:ℕ) : ℤ) := by
        unfold t
        rw [Nat.cast_sub (hmin a ha).1, Nat.cast_sub (hmin a ha).2]
        ring
      rwa [hshift, Int.natCast_dvd_natCast]
  have ha : (∑ a ∈ S, F.u N (t a)^2) ≤
      ∑ n ∈ survivors (H := H) F N (x - (jump i:ZMod H)) ((jump i:ℤ)-jump j), F.u N n ^ 2 := by
    rw [← sum_image (f := fun n => F.u N n ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hl := Real.log_natCast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.bound _ ui _) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (by positivity)) (sq_nonneg _))
  simp only [mul_sum]
  refine sum_le_sum fun a ha' => le_of_eq ?_
  obtain ⟨hai,-,hax⟩ := hS a ha'
  have hw' : W x.val = W a := by rw [← hax, ZMod.val_natCast, hw.map_mod_nat]
  rw [hw', base, ite_eq_left hai]
  unfold t
  ring

private theorem pair_diag (W : ℕ → ℝ) (i : ℕ) : 0 ≤ Wheel.pair H W i i := by
  unfold Wheel.pair
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  exact sum_nonneg fun x _ => by rw [mul_assoc, ← sq]; positivity

theorem shifts (hf : Local F N H e c) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hw : Function.Periodic W H) (i j L : ℕ) :
    (2/(N:ℝ)) * (∑ m ∈ (Icc 1 (pad N L)).filter
        (fun m => m - jump i ∈ F.S N ∧ m - jump j ∈ F.S N),
      W m ^ 2 * (F.base N (m - jump i)) ^ 2) ≤
    (if i = j then e * (Real.log N / 2) * Wheel.one H (fun n => W n ^ 2) i else 0) +
      c * (Wheel.pair H W i j +
        if i = j then 0 else Wheel.pair H W i j * Wheel.extra H i j) := by
  let S := (Icc 1 (pad N L)).filter (fun m => m - jump i ∈ F.S N ∧ m - jump j ∈ F.S N)
  let V (x : ZMod H) := if IsUnit (x - jump i) ∧ IsUnit (x - jump j) then
    W x.val ^ 2 * target H N e c ((jump i:ℤ)-jump j) else 0
  refine le_trans (b := ∑ x, V x) ?_ ?_
  · rw [← sum_fiberwise S (fun m => (m : ZMod H)), mul_sum]
    refine sum_le_sum fun x _ => row_le hf he hc hw i j x _ ?_
    intro m hm
    obtain ⟨hm, hmx⟩ := mem_filter.mp hm
    exact ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2,hmx⟩
  by_cases h : i = j
  · subst j
    rw [ite_eq_left (rfl : i = i), ite_eq_left (rfl : i = i), add_zero]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (mul_nonneg hc (pair_diag W i))
    rw [← one_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [V, and_self, target, sub_self, ite_true]
    split <;> ring
  · rw [ite_eq_right h, ite_eq_right h, zero_add]
    have hpair := pair_sum (H := H) W i j h
    dsimp only at hpair
    rw [show Wheel.pair H W i j + Wheel.pair H W i j * Wheel.extra H i j =
        Wheel.pair H W i j * (1 + Wheel.extra H i j) by ring, ← hpair, mul_sum]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    simp only [V, target, ite_eq_right (diff_ne_zero h)]
    split <;> ring

end
end Lin2.Source.Square

end

/- TwoMassExpand -/
section

/-! At each output integer apply Cauchy--Schwarz only to the shifts
whose input belongs to the source. Then interchange the three finite sums. -/
namespace Lin2.Source
open Finset

private theorem shift_square (F : Source) (W : ℕ → ℝ) (N L m : ℕ) :
    weighted W L (F.base N) m ^ 2 ≤ (L:ℝ)⁻¹ ^ 2 *
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        if m - jump i ∈ F.S N ∧ m - jump j ∈ F.S N then
          W m ^ 2 * F.base N (m - jump i) ^ 2 else 0 := by
  let T := (Icc 1 L).filter fun i => m - jump i ∈ F.S N
  let u (i : ℕ) := W m * F.base N (m - jump i)
  have hs : (∑ i ∈ Icc 1 L, u i) = ∑ i ∈ T, u i := by
    symm
    refine sum_subset (filter_subset _ _) fun i hi ht => ?_
    have hn : m - jump i ∉ F.S N := fun h => ht (mem_filter.mpr ⟨hi,h⟩)
    simp [u, base, hn]
  have he : weighted W L (F.base N) m = (L:ℝ)⁻¹ * ∑ i ∈ T, u i := by
    rw [← hs, weighted, P, mul_left_comm, mul_sum]
  rw [he, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := sum_mul_sq_le_sq_mul_sq T u (fun _ => (1:ℝ))
  simp only [mul_one, one_pow] at h
  refine h.trans_eq ?_
  rw [sum_mul_sum]
  simp only [T, sum_filter, u, mul_pow, mul_one, ite_and]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : m - jump i ∈ F.S N <;> simp [hi]

theorem mass_expand (F : Source) (W : ℕ → ℝ) (N L : ℕ) :
    mass N (pad N L) (weighted W L (F.base N)) ≤ (L:ℝ)⁻¹ ^ 2 *
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, (2 / (N:ℝ)) *
        ∑ m ∈ (Icc 1 (pad N L)).filter
          (fun m => m - jump i ∈ F.S N ∧ m - jump j ∈ F.S N),
          W m ^ 2 * (F.base N (m - jump i)) ^ 2 := by
  unfold mass mean
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => shift_square F W N L m)
    (by positivity : (0:ℝ) ≤ 2 / N)).trans_eq ?_
  rw [← mul_sum, mul_left_comm, sum_comm]
  simp only [sum_filter, ← mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => sum_comm

end Lin2.Source

end

/- TwoMassSquare -/
section

/-! A simultaneous square estimate at every shift length for a fixed wheel. -/

namespace Lin2.Source
open Finset Filter

private theorem sum_cost {H : ℕ} [NeZero H] (N L : ℕ) (W : ℕ → ℝ) (e c : ℝ) :
    (L:ℝ)⁻¹ ^ 2 * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
      ((if i = j then e * (Real.log N / 2) * Wheel.one H (fun n => W n ^ 2) i else 0) +
      c * (Wheel.pair H W i j +
        if i = j then 0 else Wheel.pair H W i j * Wheel.extra H i j))) =
      budget H W N L e c := by
  have hd : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
      if i = j then e * (Real.log N / 2) * Wheel.one H (fun n => W n ^ 2) i else 0) =
      e * (Real.log N / 2) * ∑ i ∈ Icc 1 L, Wheel.one H (fun n => W n ^ 2) i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  simp only [sum_add_distrib, ← mul_sum, hd, budget, Wheel.joint, Wheel.diag]
  rw [div_mul_eq_div_div, div_eq_mul_inv (Real.log N / 2)]
  ring

theorem square {F : Source} {e c : ℝ} (hF : F.Good e c) (he : 0 ≤ e) (hc : 0 ≤ c)
    {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hw : Wheel.Fits H W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, mass N (pad N L) (weighted W L (F.base N)) ≤
      budget H W N L (e+δ) (c+δ) := by
  filter_upwards [Square.local_eventually hF hw.2.2.1 hδ] with N hN L
  refine (mass_expand F W N L).trans (le_trans ?_ (sum_cost N L W (e+δ) (c+δ)).le)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    Square.shifts hN (add_nonneg he hδ.le) (add_nonneg hc hδ.le) hw.1 i j L

end Lin2.Source

end
