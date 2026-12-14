import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Residues
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.LinearSums

section

namespace GaussianFive
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section

theorem grid_total (W : GaussianInt) [NeZero W] (x : GaussianInt) :
    ∑ a : Residue W, phase (center W a) x =
      if W ∣ x then (W.norm.natAbs : ℂ) else 0 := by
  simp only [← resPhase_center, mul_comm _ (proj W x), sum_resPhase_mul, proj_zero_iff]

theorem grid_small (W : GaussianInt) [NeZero W] (x : GaussianInt)
    (hx : ‖(x:ℂ)‖ < ‖(W:ℂ)‖) :
    ∑ a : Residue W, phase (center W a) x =
      if x = 0 then (W.norm.natAbs : ℂ) else 0 := by
  have hi : W ∣ x ↔ x = 0 :=
    ⟨fun h => by_contra fun h' => (not_le.mpr hx) (dvd_norm_le h' h),
     fun h => by rw [h]; exact dvd_zero _⟩
  rw [grid_total, if_congr hi rfl rfl]

theorem grid_dot (W : GaussianInt) [NeZero W] (x y : GaussianInt) (v w : ℂ)
    (hx : ‖((x-y:GaussianInt):ℂ)‖ < ‖(W:ℂ)‖) :
    ∑ a : Residue W, (v * phase (center W a) x) * conj (w * phase (center W a) y) =
      if x = y then (W.norm.natAbs : ℂ) * (v * conj w) else 0 := by
  have h (a : Residue W) :
      (v * phase (center W a) x) * conj (w * phase (center W a) y) =
        (v * conj w) * phase (center W a) (x-y) := by
    rw [map_mul, Minor.phase_conj, phase_sub, div_eq_mul_inv]
    ring
  simp only [h, ← mul_sum, grid_small W _ hx, sub_eq_zero]
  split_ifs <;> ring

theorem parseval_small (W : GaussianInt) [NeZero W] (s : Finset GaussianInt)
    (f : GaussianInt → ℂ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ‖((x-y:GaussianInt):ℂ)‖ < ‖(W:ℂ)‖) :
    (∑ a : Residue W, ‖∑ x ∈ s, f x * phase (center W a) x‖^2) =
      (W.norm.natAbs : ℝ) * ∑ x ∈ s, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  trans ∑ y ∈ s, if x = y then (W.norm.natAbs : ℂ) * (f x * conj (f y)) else 0
  · exact sum_congr rfl fun y hy => grid_dot W x y _ _ (hs x hx y hy)
  · simp [hx]

theorem center_mem_phase {W : GaussianInt} [NeZero W] {a : Residue W} {u : GaussianInt}
    (hu : proj W u = a) (x : GaussianInt) :
    phase (center W a) x = phase ((u:ℂ) / W) x := by
  rw [← resPhase_center, ← hu, resPhase_mul_proj]

theorem grid_card_real (W : GaussianInt) [NeZero W] :
    (Fintype.card (Residue W) : ℝ) = ‖(W:ℂ)‖^2 := by
  rw [card_residue, absCast, Complex.sq_norm, ← GaussianInt.intCast_real_norm,
    abs_of_nonneg (by exact_mod_cast (GaussianInt.norm_pos.mpr (NeZero.ne W)).le)]

theorem grid_N (W : GaussianInt) [NeZero W] :
    (W.norm.natAbs : ℝ) = ‖(W:ℂ)‖^2 := by
  rw [← card_residue, grid_card_real]

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def denomSet (Q : ℝ) : Finset (Associates GaussianInt) :=
  (nonzeroDisc Q).image Associates.mk

theorem denRep_abs_mk (q : GaussianInt) : ‖(denRep (Associates.mk q) : ℂ)‖ = ‖(q:ℂ)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm, ← GaussianInt.intCast_real_norm,
    ← GaussianInt.intCast_real_norm, denRep_norm_mk]

theorem mem_denomSet {Q : ℝ} {d : Associates GaussianInt} :
    d ∈ denomSet Q ↔ d ≠ 0 ∧ ‖(denRep d:ℂ)‖ ≤ Q := by
  rw [denomSet, mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [denRep_abs_mk, Ne, Associates.mk_eq_zero]
    exact mem_nonzeroDisc.mp hq
  · rintro ⟨h,h'⟩
    exact ⟨denRep d, mem_nonzeroDisc.mpr ⟨denRep_ne_zero h,h'⟩, mk_denRep d⟩

abbrev DIndex (Q : ℝ) := ↥(denomSet Q)

instance d_pos {Q : ℝ} (d : DIndex Q) : NeZero d.val := ⟨(mem_denomSet.mp d.property).1⟩

abbrev Frac (Q : ℝ) := (d : DIndex Q) × (Residue (denRep d.val))ˣ

namespace Frac
variable {Q : ℝ}

abbrev q (r : Frac Q) := denRep r.fst.val
def a (r : Frac Q) := liftRep r.q r.snd.val
def point (r : Frac Q) : ℂ := (r.a:ℂ) / r.q

theorem reduced (r : Frac Q) : IsCoprime r.a r.q := coprime_liftRep r.q r.snd

theorem bound (r : Frac Q) : ‖(r.q:ℂ)‖ ≤ Q := (mem_denomSet.mp r.fst.property).2

theorem point_eq (r : Frac Q) : r.point = center r.q r.snd.val := rfl

theorem mk_q (r : Frac Q) : Associates.mk r.q = r.fst.val := mk_denRep _

theorem q_ne (r : Frac Q) : (r.q : ℂ) ≠ 0 := gaussian_cast_ne_zero (NeZero.ne _)

theorem represent {b q : GaussianInt} (hq : q ≠ 0) (hc : IsCoprime b q)
    (hR : ‖(q:ℂ)‖ ≤ Q) : ∃ r : Frac Q, ∃ k : GaussianInt, (b:ℂ) / q = r.point + k := by
  let d : DIndex Q := ⟨Associates.mk q, mem_image.mpr ⟨q,mem_nonzeroDisc.mpr ⟨hq,hR⟩,rfl⟩⟩
  obtain ⟨u,hu⟩ := (denRep_mk q).symm
  let b' := b * u.val
  have hu' : q * u.val = denRep d.val := hu
  have hcop : IsCoprime b' (denRep d.val) := by
    rw [← hu', isCoprime_mul_unit_right_right u.isUnit]
    exact (isCoprime_mul_unit_right_left u.isUnit _ _).mpr hc
  have hv := isUnit_proj_iff.mpr hcop
  let r : Frac Q := ⟨d,hv.unit⟩
  have hp : proj r.q b' = proj r.q r.a := by
    rw [a, proj_liftRep]
    exact hv.unit_spec.symm
  obtain ⟨k,hk⟩ := proj_eq_iff.mp hp
  refine ⟨r,k,?_⟩
  have h1 : (b:ℂ) / q = (b':ℂ) / r.q := by
    apply (div_eq_div_iff (gaussian_cast_ne_zero hq) r.q_ne).mpr
    change (b:ℂ) * denRep d.val = (b':ℂ) * q
    rw [← hu', GaussianInt.toComplex_mul]
    unfold b'
    rw [GaussianInt.toComplex_mul]
    ring
  rw [h1, point]
  apply (div_eq_iff r.q_ne).mpr
  rw [add_mul, div_mul_cancel₀ _ r.q_ne]
  have he := congrArg GaussianInt.toComplex hk
  rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul r.q k] at he
  linear_combination he

theorem unique_mod (r s : Frac Q) (k : GaussianInt)
    (hk : r.point - s.point = (k:ℂ)) : r = s := by
  have hcross : r.a * s.q - s.a * r.q = k * r.q * s.q := by
    apply GaussianInt.toComplex_injective
    simp only [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
    rw [point, point, div_sub_div _ _ r.q_ne s.q_ne, div_eq_iff (mul_ne_zero r.q_ne s.q_ne)] at hk
    linear_combination hk
  have hr : r.q ∣ s.q := r.reduced.symm.dvd_of_dvd_mul_left
    ⟨s.a + k * s.q, by linear_combination hcross⟩
  have hs : s.q ∣ r.q := s.reduced.symm.dvd_of_dvd_mul_left
    ⟨r.a - k * r.q, by linear_combination -hcross⟩
  have hd : r.fst = s.fst := by
    apply Subtype.ext
    rw [← r.mk_q, ← s.mk_q]
    exact Associates.mk_eq_mk_iff_associated.mpr (associated_of_dvd_dvd hr hs)
  obtain ⟨d,v⟩ := r
  obtain ⟨d',w⟩ := s
  change d = d' at hd
  subst d'
  have he : liftRep (denRep d.val) v.val - liftRep (denRep d.val) w.val =
      denRep d.val * k := by
    apply mul_right_cancel₀ (NeZero.ne (denRep d.val))
    change liftRep (denRep d.val) v.val * denRep d.val -
      liftRep (denRep d.val) w.val * denRep d.val = k * denRep d.val * denRep d.val at hcross
    linear_combination hcross
  have hv : v = w := by
    apply Units.ext
    simpa only [proj_liftRep] using
      (proj_eq_iff (q := denRep d.val)).mpr (show denRep d.val ∣ _ from ⟨k,he⟩)
  rw [hv]

theorem separated {r s : Frac Q} {k : GaussianInt} (hQ : 0 ≤ Q)
    (h : ‖r.point - s.point - (k:ℂ)‖ * Q^2 < 1) : r = s ∧ k = 0 := by
  let t := r.a * s.q - s.a * r.q - k * r.q * s.q
  have he : (t:ℂ) = (r.point - s.point - (k:ℂ)) * ((r.q:ℂ) * s.q) := by
    simp only [t, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, point]
    field_simp [r.q_ne, s.q_ne]
  have hlt : ‖(t:ℂ)‖ < 1 := by
    rw [he, norm_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul r.bound s.bound (norm_nonneg _) hQ) (by positivity)) h
  have ht : t = 0 := by_contra fun hn => (not_le.mpr hlt) (norm_one_le hn)
  rw [ht, GaussianInt.toComplex_zero] at he
  have hk := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (mul_ne_zero r.q_ne s.q_ne))
  have h' := unique_mod r s k hk
  refine ⟨h',GaussianInt.toComplex_injective ?_⟩
  rw [← hk, h', sub_self, GaussianInt.toComplex_zero]

end Frac
end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def disc (R : ℝ) : Finset GaussianInt := (box ⌊R⌋₊).filter fun (x : GaussianInt) => ‖(x:ℂ)‖ ≤ R

@[simp] theorem mem_disc {R : ℝ} {x : GaussianInt} :
    x ∈ disc R ↔ ‖(x:ℂ)‖ ≤ R := by
  rw [disc, mem_filter]
  exact ⟨And.right,fun h => ⟨box_of_norm h,h⟩⟩

theorem normSet_upper {R : ℝ} (hR : 1 ≤ R) {s : Finset GaussianInt}
    (hs : ∀ z ∈ s, ‖(z:ℂ)‖ ≤ R) : (s.card : ℝ) ≤ 9 * R^2 := by
  have h : s ⊆ box ⌊R⌋₊ := fun z hz => box_of_norm (hs z hz)
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card h)).trans
  rw [box_card]
  push_cast
  have ht := Nat.floor_le (show 0 ≤ R by linarith)
  apply (pow_le_pow_left₀ (by positivity) (show 2 * (⌊R⌋₊:ℝ) + 1 ≤ 3 * R by linarith) 2).trans_eq
  ring

theorem disc_upper {R : ℝ} (hR : 1 ≤ R) : ((disc R).card:ℝ) ≤ 9 * R^2 :=
  normSet_upper hR fun _ h => mem_disc.mp h

theorem disc_lower {R : ℝ} (hR : 0 ≤ R) : R^2 / 4 ≤ ((disc R).card:ℝ) := by
  have hh := Nat.floor_le (by linarith : 0 ≤ R / 2)
  have h : box ⌊R/2⌋₊ ⊆ disc R := by
    intro z hz
    exact mem_disc.mpr ((box_norm hz).trans (by linarith))
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr (card_le_card h))
  rw [box_card]
  push_cast
  rw [show R^2 / 4 = (R / 2)^2 by ring]
  have := Nat.lt_floor_add_one (R / 2)
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ⌊R/2⌋₊]) _

theorem denom_card {Q : ℝ} (hQ : 1 ≤ Q) : ((denomSet Q).card:ℝ) ≤ 9 * Q^2 := by
  apply le_trans _ (normSet_upper hQ (s := nonzeroDisc Q) (fun _ h => (mem_nonzeroDisc.mp h).2))
  exact Nat.cast_le.mpr card_image_le

theorem unitCount_bound (q : GaussianInt) [NeZero q] : (unitCount q:ℝ) ≤ ‖(q:ℂ)‖^2 := by
  rw [← grid_card_real, ← card_units]
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective (fun v : (Residue q)ˣ => v.val)
    (fun _ _ h => Units.ext h))

theorem frac_card {Q : ℝ} (hQ : 1 ≤ Q) : (Fintype.card (Frac Q):ℝ) ≤ 9 * Q^4 := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _d : DIndex Q, Q^2 := by
      apply sum_le_sum
      intro d _
      rw [card_units]
      exact (unitCount_bound _).trans (pow_le_pow_left₀ (by positivity)
        (mem_denomSet.mp d.property).2 2)
    _ = ((denomSet Q).card:ℝ) * Q^2 := by
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (denom_card hQ) (by positivity : 0 ≤ Q^2)).trans_eq
      (by ring)

def Covers (Q : ℝ) (W : GaussianInt) : Prop :=
  ∀ q : GaussianInt, q ≠ 0 → ‖(q:ℂ)‖ ≤ Q → q ∣ W

theorem cover_above (Q R : ℝ) : ∃ W : GaussianInt, W ≠ 0 ∧ R < ‖(W:ℂ)‖ ∧ Covers Q W := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max R 0)
  have hn1 : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hn2 : (n:GaussianInt) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from (Nat.cast_pos (α := ℝ) |>.mp hn1).ne')
  let P := ∏ q ∈ nonzeroDisc Q, q
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_nonzeroDisc.mp h).1
  refine ⟨(n:GaussianInt)*P, mul_ne_zero hn2 hp, ?_, ?_⟩
  · rw [GaussianInt.toComplex_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact ((le_max_left _ _).trans_lt hn).trans_le (le_mul_of_one_le_right hn1.le (norm_one_le hp))
  · intro q hq hr
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => t) (mem_nonzeroDisc.mpr ⟨hq,hr⟩)) _

def addr {Q : ℝ} (W : GaussianInt) (r : Frac Q) : GaussianInt := r.a * (W / r.q)

theorem addr_eq {Q : ℝ} {W : GaussianInt} [NeZero W] (hc : Covers Q W) (r : Frac Q) :
    (addr W r:ℂ) / W = r.point := by
  have h := EuclideanDomain.mul_div_cancel' (NeZero.ne r.q) (hc r.q (NeZero.ne _) r.bound)
  have ht := congrArg GaussianInt.toComplex h
  rw [GaussianInt.toComplex_mul] at ht
  rw [addr, GaussianInt.toComplex_mul, Frac.point]
  apply (div_eq_div_iff (gaussian_cast_ne_zero (NeZero.ne W)) r.q_ne).mpr
  linear_combination (r.a:ℂ) * ht

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section

def squareWave (s : Finset GaussianInt) (f : GaussianInt → ℂ) (α : ℂ) :=
  ∑ x ∈ s, f x * phase α (x^2)

def correlation (s : Finset GaussianInt) (f : GaussianInt → ℂ) (r : GaussianInt) :=
  ∑ p ∈ pairsAt s r, f p.1 * conj (f p.2)

theorem wave_identity (s : Finset GaussianInt) (f : GaussianInt → ℂ) (α : ℂ) :
    ∑ r ∈ gapSet s, correlation s f r * phase α r =
      squareWave s f α * conj (squareWave s f α) := by
  let F := fun p : GaussianInt × GaussianInt =>
    (f p.1 * phase α (p.1^2)) * conj (f p.2 * phase α (p.2^2))
  have h (r : GaussianInt) : correlation s f r * phase α r = ∑ p ∈ pairsAt s r, F p := by
    rw [correlation, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← ((mem_pairsAt _ _ _).mp hp).2, gapSq, phase_sub]
    unfold F
    rw [map_mul, Minor.phase_conj, div_eq_mul_inv]
    ring
  have hm : ∀ p ∈ s ×ˢ s, gapSq p ∈ gapSet s := fun p hp => mem_image_of_mem _ hp
  simp only [h, pairsAt]
  rw [sum_fiberwise_of_maps_to hm, sum_product, squareWave, map_sum, sum_mul_sum]

theorem correlation_le {s : Finset GaussianInt} {f : GaussianInt → ℂ} {M : ℝ}
    (hf : ∀ z ∈ s, ‖f z‖ ≤ M) (r : GaussianInt) :
    ‖correlation s f r‖ ≤ ((pairsAt s r).card : ℝ) * M^2 := by
  rw [correlation]
  refine (norm_sum_le_of_le _ (n := fun _ => M^2) ?_).trans_eq ?_
  · intro p hp
    obtain ⟨⟨h1,h2⟩,_⟩ := (mem_pairsAt _ _ _).mp hp
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hf _ h1) (hf _ h2) (norm_nonneg _) ((norm_nonneg _).trans (hf _ h1))
  · rw [sum_const, nsmul_eq_mul]

theorem wave_fourth {X : ℕ} {s : Finset GaussianInt} (hs : s ⊆ box X)
    {f : GaussianInt → ℂ} {M : ℝ} (hf : ∀ z ∈ s, ‖f z‖ ≤ M)
    (W : GaussianInt) [NeZero W] (hW : 16 * (X:ℝ)^2 < ‖(W:ℂ)‖) :
    (∑ a : Residue W, ‖squareWave s f (center W a)‖^4) ≤
      ‖(W:ℂ)‖^2 * ((∑ r ∈ gapSet s, ((pairsAt s r).card:ℝ)^2) * M^4) := by
  have hd (x : GaussianInt) (hx : x ∈ gapSet s) (y : GaussianInt) (hy : y ∈ gapSet s) :
      ‖((x-y:GaussianInt):ℂ)‖ < ‖(W:ℂ)‖ := by
    rw [GaussianInt.toComplex_sub]
    exact (norm_sub_le _ _).trans_lt (by linarith [gapSet_le hs hx, gapSet_le hs hy])
  have h := parseval_small W (gapSet s) (correlation s f) hd
  simp only [wave_identity, norm_mul, Complex.norm_conj, ← sq, ← pow_mul, grid_N] at h
  apply le_trans h.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  apply (pow_le_pow_left₀ (norm_nonneg _) (correlation_le hf r) 2).trans_eq
  ring

theorem primeBox_le {X Y : ℕ} (h : Y ≤ X) : primeBox Y ⊆ box X :=
  (filter_subset _ _).trans (box_mono h)

theorem log_weight {X Y : ℕ} (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ log X) (hY : Y ≤ X)
    {z : GaussianInt} (hz : z ∈ primeBox Y) :
    ‖(log (‖(z:ℂ)‖^2):ℂ)‖ ≤ 4 * log X := by
  have h1 := norm_one_le (mem_filter.mp hz).2.1.ne_zero
  have h2 := box_norm (primeBox_le hY hz)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (one_le_pow₀ h1))]
  apply (log_le_log (by positivity : 0 < ‖(z:ℂ)‖^2)
    (pow_le_pow_left₀ (by positivity) h2 2)).trans
  rw [log_pow, log_mul (by norm_num) (by linarith)]
  push_cast
  linarith [log_two_lt_d9]

theorem prime_fourth :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ (X:ℝ) → 1 ≤ log X → ∀ Y : ℕ, Y ≤ X →
      ∀ W : GaussianInt, ∀ [NeZero W], 16 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
        (∑ a : Residue W, ‖primeSum Y (center W a)‖^4) ≤
          ‖(W:ℂ)‖^2 * (C * (X:ℝ)^4 * log X^7) := by
  obtain ⟨C,hC,h⟩ := gap_energy
  refine ⟨C * 4^4, by positivity, ?_⟩
  intro X hX hL Y hY W inst hW
  have hs := primeBox_le hY
  apply (wave_fourth hs (f := fun z => (log (‖(z:ℂ)‖^2):ℂ))
    (fun _ hz => log_weight hX hL hY hz) W hW).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (h X hL _ hs) (by positivity : 0 ≤ (4 * log X)^4)).trans_eq
  ring

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def Represents (z : GaussianInt) : Prop :=
  ∃ p₁ p₂ p₃ p₄ p₅ : GaussianInt,
    Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ Prime p₄ ∧ Prime p₅ ∧
    Odd (p₁.re + p₁.im) ∧ Odd (p₂.re + p₂.im) ∧ Odd (p₃.re + p₃.im) ∧
    Odd (p₄.re + p₄.im) ∧ Odd (p₅.re + p₅.im) ∧
    p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = z

def integrand (X Y : ℕ) (z : GaussianInt) (α : ℂ) :=
  primeSum X α ^ 4 * primeSum Y α * phase α (-z)

def gridSum (W : GaussianInt) [NeZero W] (X Y k : ℕ) (t : GaussianInt) : ℂ :=
  ∑ a : Residue W, primeSum X (center W a) ^ k * primeSum Y (center W a) *
    phase (center W a) t

theorem grid_step {W : GaussianInt} [NeZero W] {X Y k : ℕ} {t : GaussianInt}
    (h : ∀ p ∈ primeBox X, gridSum W X Y k (t+p^2) = 0) :
    gridSum W X Y (k+1) t = 0 := by
  let L (p : GaussianInt) : ℂ := log (‖(p:ℂ)‖^2)
  have hs : gridSum W X Y (k+1) t = ∑ p ∈ primeBox X, L p * gridSum W X Y k (t+p^2) := by
    unfold gridSum
    simp_rw [mul_sum]
    rw [sum_comm (s := primeBox X)]
    apply sum_congr rfl
    intro a _
    rw [pow_succ]
    conv_lhs =>
      enter [1,1,2]
      unfold primeSum
    rw [mul_sum, sum_mul, sum_mul]
    apply sum_congr rfl
    intro p _
    unfold L
    rw [phase_add]
    ring
  rw [hs]
  exact sum_eq_zero fun p hp => by rw [h p hp, mul_zero]

theorem grid_last {W : GaussianInt} [NeZero W] {X Y : ℕ} {t : GaussianInt}
    (h : ∀ p ∈ primeBox Y, t+p^2 ≠ 0 ∧ ‖((t+p^2:GaussianInt):ℂ)‖ < ‖(W:ℂ)‖) :
    gridSum W X Y 0 t = 0 := by
  simp only [gridSum, pow_zero, one_mul, primeSum, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro p hp
  simp_rw [mul_assoc, mul_comm (phase _ (p^2)) (phase _ t), ← phase_add]
  rw [← mul_sum, grid_small W _ (h p hp).2, if_neg (h p hp).1, mul_zero]

theorem square_bound {X Y : ℕ} (hY : Y ≤ X) {p : GaussianInt} (hp : p ∈ primeBox Y) :
    ‖((p^2 : GaussianInt):ℂ)‖ ≤ 4 * (X:ℝ)^2 := by
  rw [map_pow, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (box_norm (primeBox_le hY hp)) 2).trans_eq (by ring)

theorem extract {W : GaussianInt} [NeZero W] {X Y : ℕ} {z : GaussianInt}
    (hY : Y ≤ X) (hW : ‖(z:ℂ)‖ + 20 * (X:ℝ)^2 < ‖(W:ℂ)‖)
    (h : (∑ a : Residue W, integrand X Y z (center W a)) ≠ 0) :
    Represents z := by
  by_contra hn
  apply h
  change gridSum W X Y 4 (-z) = 0
  apply grid_step
  intro p₁ h₁
  apply grid_step
  intro p₂ h₂
  apply grid_step
  intro p₃ h₃
  apply grid_step
  intro p₄ h₄
  apply grid_last
  intro p₅ h₅
  constructor
  · intro he
    apply hn
    obtain ⟨a₁,b₁⟩ := (mem_filter.mp h₁).2
    obtain ⟨a₂,b₂⟩ := (mem_filter.mp h₂).2
    obtain ⟨a₃,b₃⟩ := (mem_filter.mp h₃).2
    obtain ⟨a₄,b₄⟩ := (mem_filter.mp h₄).2
    obtain ⟨a₅,b₅⟩ := (mem_filter.mp h₅).2
    refine ⟨p₁,p₂,p₃,p₄,p₅,a₁,a₂,a₃,a₄,a₅,b₁,b₂,b₃,b₄,b₅,?_⟩
    linear_combination he
  · have ha (a b : GaussianInt) :
        ‖((a+b:GaussianInt):ℂ)‖ ≤ ‖(a:ℂ)‖ + ‖(b:ℂ)‖ := by
      rw [GaussianInt.toComplex_add]
      exact norm_add_le _ _
    apply lt_of_le_of_lt _ hW
    have h₀ : ‖((-z:GaussianInt):ℂ)‖ = ‖(z:ℂ)‖ := by rw [GaussianInt.toComplex_neg, norm_neg]
    have h₆ {a b : GaussianInt} {s : ℝ} (h1 : ‖(a:ℂ)‖ ≤ s) (h2 : ‖(b:ℂ)‖ ≤ 4 * (X:ℝ)^2) :
        ‖((a+b:GaussianInt):ℂ)‖ ≤ s + 4 * (X:ℝ)^2 := (ha a b).trans (add_le_add h1 h2)
    apply (h₆ (h₆ (h₆ (h₆ (h₆ h₀.le (square_bound le_rfl h₁)) (square_bound le_rfl h₂))
      (square_bound le_rfl h₃)) (square_bound le_rfl h₄)) (square_bound hY h₅)).trans_eq
    ring

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

abbrev Offsets (W : GaussianInt) (δ : ℝ) := ↥(disc (δ * ‖(W:ℂ)‖))
abbrev ArcIndex (W : GaussianInt) (Q δ : ℝ) := Frac Q × Offsets W δ

variable {W : GaussianInt} [NeZero W] {Q δ : ℝ}

def offset (W h : GaussianInt) : ℂ := (h:ℂ) / W

def arcPoint (W : GaussianInt) (r : Frac Q) (h : GaussianInt) : ℂ :=
  r.point + offset W h

def addrMap (p : ArcIndex W Q δ) : Residue W :=
  proj W (addr W p.1 + p.2.val)

theorem offset_small (h : Offsets W δ) : ‖offset W h.val‖ ≤ δ := by
  rw [offset, norm_div, div_le_iff₀ (norm_pos_iff.mpr (gaussian_cast_ne_zero (NeZero.ne W)))]
  exact mem_disc.mp h.property

theorem addr_point (hc : Covers Q W) (r : Frac Q) (h : GaussianInt) :
    ((addr W r + h : GaussianInt):ℂ) / W = arcPoint W r h := by
  rw [GaussianInt.toComplex_add, add_div, addr_eq hc, arcPoint, offset]

theorem point_on_grid (hc : Covers Q W) (p : ArcIndex W Q δ) (x : GaussianInt) :
    phase (center W (addrMap p)) x = phase (arcPoint W p.1 p.2.val) x := by
  rw [center_mem_phase (show proj W (addr W p.1 + p.2.val) = addrMap p from rfl), addr_point hc]

theorem value_on_grid (hc : Covers Q W) (p : ArcIndex W Q δ) (X Y : ℕ) (z : GaussianInt) :
    integrand X Y z (center W (addrMap p)) = integrand X Y z (arcPoint W p.1 p.2.val) := by
  simp only [integrand, primeSum, point_on_grid hc p]

theorem proj_diff {x y : GaussianInt} (h : proj W x = proj W y) :
    ∃ k : GaussianInt, (x:ℂ) / W - (y:ℂ) / W = k := by
  obtain ⟨k,hk⟩ := proj_eq_iff.mp h
  refine ⟨k,?_⟩
  rw [← sub_div, ← GaussianInt.toComplex_sub, hk, GaussianInt.toComplex_mul, mul_div_cancel_left₀]
  exact gaussian_cast_ne_zero (NeZero.ne W)

theorem addrMap_inj (hc : Covers Q W) (hQ : 0 ≤ Q) (hδ : 2 * δ * Q^2 < 1) :
    Function.Injective (addrMap (W := W) (Q := Q) (δ := δ)) := by
  rintro ⟨r,h⟩ ⟨s,j⟩ he
  obtain ⟨k,hk⟩ := proj_diff (W := W) (x := addr W r + h.val) (y := addr W s + j.val) he
  rw [addr_point hc, addr_point hc, arcPoint, arcPoint] at hk
  have hd : r.point - s.point - (k:ℂ) = offset W j.val - offset W h.val := by
    linear_combination hk
  have hn : ‖r.point - s.point - (k:ℂ)‖ ≤ 2 * δ := by
    rw [hd, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (offset_small j) (offset_small h))
  obtain ⟨rfl,rfl⟩ := Frac.separated hQ ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_lt hδ)
  have huv : offset W h.val = offset W j.val := by
    rw [GaussianInt.toComplex_zero] at hk
    exact add_left_cancel (sub_eq_zero.mp hk)
  have ht : h = j := Subtype.ext (GaussianInt.toComplex_injective
    (div_left_inj' (gaussian_cast_ne_zero (NeZero.ne W)) |>.mp huv))
  rw [ht]

theorem addrMap_mem (hc : Covers Q W) {a : Residue W} {r : Frac Q} {k : GaussianInt}
    (h : ‖center W a - (r.point + k)‖ ≤ δ) :
    ∃ p : ArcIndex W Q δ, addrMap p = a := by
  let v := liftRep W a - addr W r - W*k
  have hW := gaussian_cast_ne_zero (NeZero.ne W)
  have hv : (v:ℂ) / W = center W a - (r.point + k) := by
    rw [show v = _ from rfl, GaussianInt.toComplex_sub, GaussianInt.toComplex_sub,
        GaussianInt.toComplex_mul W k, sub_div, sub_div, addr_eq hc, mul_div_cancel_left₀ _ hW,
        center, sub_add_eq_sub_sub]
  have hm : v ∈ disc (δ * ‖(W:ℂ)‖) := by
    rw [← hv, norm_div, div_le_iff₀ (norm_pos_iff.mpr hW)] at h
    exact mem_disc.mpr h
  refine ⟨⟨r,⟨v,hm⟩⟩,?_⟩
  change proj W (addr W r + v) = a
  have ht : proj W (addr W r + v) = proj W (liftRep W a) := by
    apply proj_eq_iff.mpr
    exact ⟨-k,by unfold v; ring⟩
  exact ht.trans (proj_liftRep W a)

theorem near_included {X A : ℕ} (hc : Covers (log X ^ A) W) {a : Residue W}
    (hn : NearRational X A (center W a)) :
    ∃ p : ArcIndex W (log X ^ A) (log X^A / (X:ℝ)^2), addrMap p = a := by
  obtain ⟨b,q,hq,hcop,hR,h⟩ := hn
  obtain ⟨r,k,he⟩ := Frac.represent hq hcop hR
  rw [he] at h
  exact addrMap_mem hc h

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

theorem cubic_mixed {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^3 * y ≤ x^4 + y^4 := by
  rcases le_total x y with h|h
  · have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) hy
    rw [← pow_succ] at ht
    exact ht.trans (le_add_of_nonneg_left (by positivity))
  · have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ x^3 by positivity)
    rw [← pow_succ] at ht
    exact ht.trans (le_add_of_nonneg_right (by positivity))

theorem reduce_fifth {ι : Type} {s t : Finset ι} (hs : s ⊆ t)
    (F G H : ι → ℂ) (hH : ∀ i ∈ s, ‖H i‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ i ∈ s, ‖F i‖ ≤ M) :
    ‖∑ i ∈ s, F i ^ 4 * G i * H i‖ ≤ M * ((∑ i ∈ t, ‖F i‖^4) + ∑ i ∈ t, ‖G i‖^4) := by
  calc
    _ ≤ ∑ i ∈ s, M * (‖F i‖^4 + ‖G i‖^4) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul, norm_mul, norm_pow]
      apply (mul_le_of_le_one_right (by positivity) (hH i hi)).trans
      rw [show ‖F i‖ ^ 4 * ‖G i‖ = ‖F i‖ * (‖F i‖^3 * ‖G i‖) by ring]
      exact mul_le_mul (hF i hi) (cubic_mixed (norm_nonneg _) (norm_nonneg _)) (by positivity) hM
    _ ≤ ∑ i ∈ t, M * (‖F i‖^4 + ‖G i‖^4) :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = _ := by rw [← mul_sum, sum_add_distrib]

def MinorEstimate (A : ℕ) (K : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ α : ℂ, ¬ NearRational X A α →
    ‖primeSum X α‖ ≤ K * (X:ℝ)^2 / log X^40

theorem integrated_minor {A : ℕ} {K : ℝ} (hK : 0 < K) (hm : MinorEstimate A K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, 1 ≤ (X:ℝ) → 1 ≤ log X → ∀ Y : ℕ, Y ≤ X →
      ∀ W : GaussianInt, ∀ [NeZero W], 16 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
      ∀ z : GaussianInt, ∀ s : Finset (Residue W), (∀ a ∈ s, ¬ NearRational X A (center W a)) →
        ‖∑ a ∈ s, integrand X Y z (center W a)‖ ≤
          C * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / log X^33 := by
  obtain ⟨C,hC,h⟩ := prime_fourth
  refine ⟨2*K*C, by positivity, ?_⟩
  unfold MinorEstimate at hm
  filter_upwards [hm] with X hX'
  intro hX hL Y hY W inst hW z s hs
  have hM : 0 ≤ K * (X:ℝ)^2 / log X^40 := by positivity
  have ht := reduce_fifth (subset_univ s) (fun a => primeSum X (center W a))
    (fun a => primeSum Y (center W a)) (fun a => phase (center W a) (-z))
    (fun a _ => (phase_norm _ _).le) hM (fun a ha => hX' _ (hs a ha))
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (h X hX hL X le_rfl W hW)
    (h X hX hL Y hY W hW)) hM).trans_eq
  have h0 : 0 < log X := by linarith
  field_simp
  <;> ring

end
end GaussianFive

end
