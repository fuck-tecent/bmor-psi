import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitHead
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.JointCubic

/- AliasRestrictHarris -/
section

/-! The divisor form of the four functions inequality for an antitone
weight and a spectrum with increasing totient-weighted masses. -/

namespace GBLin.Alias

open Finset

private def pprod (s : Finset ℕ) := ∏ p ∈ s, p

private theorem pprod_dvd {s t : Finset ℕ} (h : s ⊆ t) : pprod s ∣ pprod t :=
  prod_dvd_prod_of_subset _ _ _ h

private theorem pprod_dvd_of_subset {s : Finset ℕ} {Q : ℕ} (h : s ⊆ Q.primeFactors) :
    pprod s ∣ Q :=
  (pprod_dvd h).trans (Nat.prod_primeFactors_dvd _)

private theorem pprod_phi {s : Finset ℕ} {Q : ℕ} (h : s ⊆ Q.primeFactors) :
    (pprod s).totient = ∏ p ∈ s, (p-1) := by
  have hp : 0 < pprod s :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (h hp)).pos
  rw [Nat.totient_eq_div_primeFactors_mul, show (pprod s).primeFactors = s from
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (h hp))]
  change pprod s / pprod s * _ = _
  rw [Nat.div_self hp, one_mul]

private theorem pprod_sum {Q : ℕ} (hs : Squarefree Q) (f : ℕ → ℝ) :
    ∑ q ∈ Q.divisors, f q = ∑ s ∈ Q.primeFactors.powerset, f (pprod s) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hs,
    Nat.sum_divisors_filter_squarefree hs.ne_zero, Nat.factors_eq]
  simp only [Finset.prod_val, pprod, id_eq]
  rfl

private theorem harris_entry {a b x y u v m n : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hx : 0 ≤ x)
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (huv : u*v = m*n) (hxy : u*x ≤ n*y) :
    a * x * (1/v) ≤ b/m*y := by
  have h1 := mul_le_mul hb hxy (mul_nonneg hu.le hx) (ha.trans hb)
  have h2 := mul_le_mul_of_nonneg_right h1 hv.le
  rw [show a * (u*x)*v = m*n*(a*x) by rw [← huv]; ring] at h2
  have h3 : m * (a*x) ≤ b * y * v := by
    exact le_of_mul_le_mul_left (by linarith only [h2]) hn
  field_simp
  linarith only [h3]

theorem divisor_harris {Q : ℕ} (hs : Squarefree Q) (b A : ℕ → ℝ)
    (hb : ∀ q, 0 ≤ b q) (ha : ∀ q, 0 ≤ A q)
    (hdiv : ∀ d q, d ∣ q → q ∣ Q → b q ≤ b d)
    (hA : ∀ d q, d ∣ q → q ∣ Q → (d.totient:ℝ)*A d ≤ (q.totient:ℝ)*A q) :
    (∑ q ∈ Q.divisors, b q * A q) * (∑ q ∈ Q.divisors, 1 / (q.totient:ℝ)) ≤
      (∑ q ∈ Q.divisors, b q / (q.totient:ℝ)) * ∑ q ∈ Q.divisors, A q := by
  rw [pprod_sum hs, pprod_sum hs, pprod_sum hs, pprod_sum hs]
  have hφ (s : Finset ℕ) (h : s ⊆ Q.primeFactors) :
      0 < ((pprod s).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr
      (Nat.pos_of_dvd_of_pos (pprod_dvd_of_subset h) (Nat.pos_of_ne_zero hs.ne_zero))
  have hh := Finset.four_functions_theorem Q.primeFactors
    (f₁ := fun s => b (pprod s) * A (pprod s))
    (f₂ := fun s => 1 / ((pprod s).totient : ℝ))
    (f₃ := fun s => b (pprod s) / ((pprod s).totient : ℝ))
    (f₄ := fun s => A (pprod s))
    (fun _ => mul_nonneg (hb _) (ha _)) (fun _ => by dsimp; positivity)
    (fun _ => div_nonneg (hb _) (Nat.cast_nonneg _)) (fun _ => ha _)
    (by
      intro s h t k
      have hi : s ∩ t ⊆ Q.primeFactors := inter_subset_left.trans h
      have hu : s ∪ t ⊆ Q.primeFactors := union_subset h k
      refine harris_entry (hb _) (hdiv _ _ (pprod_dvd inter_subset_left)
        (pprod_dvd_of_subset h)) (ha _) (hφ _ h) (hφ _ k) (hφ _ hi) (hφ _ hu) ?_
        (hA _ _ (pprod_dvd subset_union_left) (pprod_dvd_of_subset hu))
      rw [pprod_phi h, pprod_phi k, pprod_phi hi, pprod_phi hu, mul_comm _ (↑(∏ p ∈ s ∪ t, (p-1)):ℝ)]
      exact_mod_cast (prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p => p-1)).symm)
    Subset.rfl Subset.rfl
  simpa using hh

theorem divisor_inverse_phi {Q : ℕ} (hs : Squarefree Q) :
    (∑ q ∈ Q.divisors, 1 / (q.totient : ℝ)) = (Q : ℝ) / Q.totient := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  calc
    _ = (∑ q ∈ Q.divisors, ((Q/q).totient:ℝ)) / Q.totient := by
      rw [sum_div]
      refine sum_congr rfl fun q hq => ?_
      have hd := Nat.dvd_of_mem_divisors hq
      have he : Squarefree (q * (Q/q)) := by rwa [Nat.mul_div_cancel' hd]
      have hc := (Nat.squarefree_mul_iff.mp he).1
      have hφ : Q.totient = q.totient * (Q/q).totient := by
        rw [← Nat.totient_mul hc, Nat.mul_div_cancel' hd]
      have hq1 := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hd hp)
      have hq2 := Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hp hd)
        (Nat.pos_of_dvd_of_pos hd hp))
      rw [hφ, Nat.cast_mul]
      field_simp
    _ = _ := by
      rw [Nat.sum_div_divisors Q (fun q => (q.totient:ℝ)), ← Nat.cast_sum, Nat.sum_totient]

end GBLin.Alias

end

/- AliasTailDefs -/
section

/-! Positive arithmetic weights for the tail of the binary orbit spectrum. -/

noncomputable section
namespace GBLin.Alias
open Finset

def tailOrder (q : ℕ) : ℕ := orderOf (2 : ZMod q)

def tailWeight (q : ℕ) : ℝ := (q : ℝ) / (q.totient : ℝ)^2

def tailMoment (q j : ℕ) : ℝ := AliasPack.prim q j / (q.totient : ℝ)^2

def tailLambda (q : ℕ) : ℝ :=
  if tailOrder q ≤ 150000 then 1 else (150000 / (tailOrder q : ℝ)) ^ (1/4 : ℝ) / 2

def tailKnown (q : ℕ) : Prop := ∀ p ∈ q.primeFactors, p ≤ 30000000

theorem tailWeight_nonneg (q : ℕ) : 0 ≤ tailWeight q := by
  unfold tailWeight
  positivity

theorem tailMoment_nonneg (q j : ℕ) : 0 ≤ tailMoment q j :=
  div_nonneg (AliasPack.prim_nonneg _ _) (sq_nonneg _)

theorem tailLambda_pos (q : ℕ) : 0 < tailLambda q := by
  unfold tailLambda
  split_ifs with h
  · exact zero_lt_one
  have ht : 0 < tailOrder q := by omega
  positivity

theorem tailOrder_dvd {d q : ℕ} (hdq : d ∣ q) : tailOrder d ∣ tailOrder q := by
  apply orderOf_dvd_of_pow_eq_one
  have h := congrArg (ZMod.castHom hdq (ZMod d)) (pow_orderOf_eq_one (2 : ZMod q))
  simpa only [tailOrder, map_pow, map_ofNat, map_one] using h

theorem tailOrder_pos {q : ℕ} (ho : Odd q) : 0 < tailOrder q := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hp := orderOf_pos (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho))
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hp
  exact hp

end GBLin.Alias

end

end

/- AliasRestrictGram -/
section

/-! Dual Fourier coefficients on units. The complete and primitive
exponential sums are those of GoldbachLiLiuCanonicalPrefix in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

namespace GBLin.Alias

open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate

noncomputable section

def centerPhase (q a r : ℕ) : ℂ := phase ((r:ℝ)*((a:ℝ)/q))

def dualCoeff (Q : ℕ) (f : ℕ → ℂ) (q a : ℕ) : ℂ :=
  ∑ r ∈ openNumerators Q, f r * centerPhase q a r

def dualMass (Q : ℕ) (f : ℕ → ℂ) (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q, ‖dualCoeff Q f q a‖^2

theorem dualMass_nonneg (Q : ℕ) (f : ℕ → ℂ) (q : ℕ) :
    0 ≤ dualMass Q f q := sum_nonneg fun _ _ => sq_nonneg _

private theorem gram {ι : Type*} (U : Finset ℕ) (S : Finset ι) (f : ℕ → ℂ)
    (x : ι → ℕ → ℂ) :
    ((∑ u ∈ S, ‖∑ r ∈ U, f r * x u r‖^2 : ℝ) : ℂ) =
      ∑ r ∈ U, ∑ s ∈ U, (f r * conj (f s)) * ∑ u ∈ S, x u r * conj (x u s) := by
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul]
  ring

private theorem center_gram (q r s : ℕ) :
    ∑ a ∈ openNumerators q, centerPhase q a r * conj (centerPhase q a s) =
      reducedTwist q ((r:ℤ)-s) := by
  unfold reducedTwist
  refine sum_congr rfl fun a _ => ?_
  unfold centerPhase phase crossPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem twist_mul {d v : ℕ} (hs : Squarefree (d*v)) (k : ℤ) :
    reducedTwist (d*v) k = reducedTwist d k * reducedTwist v k := by
  obtain ⟨hc,hd,hv⟩ := Nat.squarefree_mul_iff.mp hs
  rw [reducedTwist_squarefree hs, reducedTwist_squarefree hd, reducedTwist_squarefree hv,
    Nat.primeFactors_mul hd.ne_zero hv.ne_zero, prod_union hc.disjoint_primeFactors]

private theorem twist_const {v r : ℕ} (hv : Squarefree v) (hr : r.Coprime v) :
    (∑ b ∈ openNumerators v, centerPhase v b r) = (-1:ℂ) ^ v.primeFactors.card := by
  have he : (∑ b ∈ openNumerators v, centerPhase v b r) = reducedTwist v (r:ℤ) := by
    unfold reducedTwist
    simp only [Int.cast_natCast]
    rfl
  rw [he, reducedTwist_squarefree hv, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hpp,hpv,_⟩ := Nat.mem_primeFactors.mp hp
  have hpr : ¬ p ∣ r :=
    fun h => hpp.ne_one ((hr.of_dvd_left h).eq_one_of_dvd hpv)
  simp [hpr]

private theorem twist_sum {Q : ℕ} (hs : Squarefree Q) (r s : ℕ) (hr : r < Q) (ht : s < Q) :
    (∑ q ∈ Q.divisors, reducedTwist q ((r:ℤ)-s)) = if r = s then (Q:ℂ) else 0 := by
  let h := ((r:ℤ)-s).natAbs
  let z : ℕ → ℂ := fun p => (if p ∣ h then (p:ℂ) else 0) - 1
  have h1 :
      (∑ q ∈ Q.divisors, reducedTwist q ((r:ℤ)-s)) = ∏ p ∈ Q.primeFactors, (1 + z p) := by
    rw [prod_one_add, ← Nat.divisors_filter_squarefree_of_squarefree hs,
      Nat.sum_divisors_filter_squarefree hs.ne_zero, Nat.factors_eq]
    refine sum_congr (by rfl) fun t ht => ?_
    have ht' : t ⊆ Q.primeFactors := mem_powerset.mp ht
    have hd : (∏ p ∈ t, p) ∣ Q :=
      (prod_dvd_prod_of_subset t _ (fun p => p) ht').trans (Nat.prod_primeFactors_dvd _)
    rw [Finset.prod_val, Function.id_def, reducedTwist_squarefree (hs.squarefree_of_dvd hd),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))]
  rw [h1]
  split_ifs with he
  · subst s
    have h0 : h = 0 := by simp [h]
    simp [z, h0]
    exact (Nat.cast_prod (R:=ℂ) (fun x => x) Q.primeFactors).symm.trans
      (congrArg (fun n : ℕ => (n:ℂ)) (Nat.prod_primeFactors_of_squarefree hs))
  have hh : h ≠ 0 := by omega
  have hh' : ¬ Q ∣ h := fun hq => (show h < Q by omega).not_ge (Nat.le_of_dvd (by omega) hq)
  have hsub : ¬ Q.primeFactors ⊆ h.primeFactors := by
    rwa [← Nat.prod_primeFactors_dvd_iff hh, Nat.prod_primeFactors_of_squarefree hs]
  obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hsub
  have hnd : ¬ p ∣ h := fun hph => hp' (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, hph, hh⟩)
  exact prod_eq_zero hp (by simp [z,hnd])

theorem dualMass_sum {Q : ℕ} (hs : Squarefree Q) (f : ℕ → ℂ) :
    ∑ q ∈ Q.divisors, dualMass Q f q =
      (Q:ℝ) * ∑ r ∈ openNumerators Q, ‖f r‖^2 := by
  apply Complex.ofReal_injective
  unfold dualMass dualCoeff
  rw [sum_sigma', gram (x := fun x : Σ _ : ℕ, ℕ => centerPhase x.1 x.2),
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  simp_rw [sum_sigma, center_gram]
  rw [sum_eq_single_of_mem r hr]
  · rw [twist_sum hs r r (mem_range.mp (mem_filter.mp hr).1)
      (mem_range.mp (mem_filter.mp hr).1), ite_eq_left rfl, Complex.sq_norm, Complex.mul_conj, mul_comm]
  · intro s h hsr
    rw [twist_sum hs r s (mem_range.mp (mem_filter.mp hr).1)
      (mem_range.mp (mem_filter.mp h).1), ite_eq_right hsr.symm, mul_zero]

private theorem pair_phase {d v : ℕ} (hs : Squarefree (d*v)) (r s : ℕ) :
    (∑ x ∈ (openNumerators d) ×ˢ (openNumerators v),
       (centerPhase d x.1 r * centerPhase v x.2 r) *
       conj (centerPhase d x.1 s * centerPhase v x.2 s)) =
    ∑ a ∈ openNumerators (d*v), centerPhase (d*v) a r * conj (centerPhase (d*v) a s) := by
  rw [center_gram (d*v), twist_mul hs, ← center_gram d, ← center_gram v,
    sum_product, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [map_mul]
  ring

private theorem pair_dual {d v : ℕ} (hs : Squarefree (d*v)) (Q : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ openNumerators d, ∑ b ∈ openNumerators v,
      ‖∑ r ∈ openNumerators Q, f r * (centerPhase d a r * centerPhase v b r)‖^2) =
      dualMass Q f (d*v) := by
  apply Complex.ofReal_injective
  unfold dualMass dualCoeff
  rw [← sum_product' (openNumerators d) (openNumerators v),
    gram (x := fun x : ℕ × ℕ => fun r => centerPhase d x.1 r * centerPhase v x.2 r),
    gram (x := centerPhase (d*v))]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  exact congrArg (fun t => f r * conj (f s) * t) (pair_phase hs r s)

theorem dualMass_mono {Q : ℕ} (hs : Squarefree Q) (f : ℕ → ℂ)
    (d q : ℕ) (hd : d ∣ q) (hq : q ∣ Q) :
    (d.totient:ℝ)*dualMass Q f d ≤ (q.totient:ℝ)*dualMass Q f q := by
  obtain ⟨v,rfl⟩ := hd
  have hdv := hs.squarefree_of_dvd hq
  obtain ⟨hc,_,hv⟩ := Nat.squarefree_mul_iff.mp hdv
  have hcard : (openNumerators v).card = v.totient := by
    unfold openNumerators
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime v).symm
  rw [Nat.totient_mul hc, Nat.cast_mul, mul_assoc, ← pair_dual hdv, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun a _ => ?_
  let u (b : ℕ) := ∑ r ∈ openNumerators Q, f r * (centerPhase d a r * centerPhase v b r)
  have hu : (∑ b ∈ openNumerators v, u b) =
      dualCoeff Q f d a * (-1:ℂ)^v.primeFactors.card := by
    unfold u dualCoeff
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    have hrv := ((mem_filter.mp hr).2 : r.Coprime Q).of_dvd_right
      ((dvd_mul_left v d).trans hq)
    rw [← mul_sum, ← mul_sum, twist_const hv hrv, mul_assoc]
  have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (openNumerators v) u) 2)
  rw [hu, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one] at hh
  refine hh.trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard] using
    sum_mul_sq_le_sq_mul_sq (openNumerators v) (fun _ => (1:ℝ)) (fun b => ‖u b‖)

end
end GBLin.Alias

end

/- AliasRestrict -/
section

/-!
Unit restriction for coefficients with positive antitone weights.
The Fourier input is the monotonicity of the primitive dual energies.
-/

namespace GBLin.Alias

open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate

theorem dual_bessel {Q : ℕ} (hs : Squarefree Q) (b : ℕ → ℝ)
    (hb : ∀ q ∈ Q.divisors, 0 < b q)
    (hdiv : ∀ d q, d ∣ q → q ∣ Q → b q ≤ b d) (f : ℕ → ℂ) :
    (∑ q ∈ Q.divisors, b q * dualMass Q f q) ≤
      (∑ q ∈ Q.divisors, b q / (q.totient:ℝ)) *
        ((Q.totient:ℝ) * ∑ r ∈ openNumerators Q, ‖f r‖^2) := by
  have hh := divisor_harris hs (fun q => max 0 (b q)) (dualMass Q f)
    (fun _ => le_max_left _ _) (dualMass_nonneg _ _)
    (fun d q hd hq => max_le_max le_rfl (hdiv d q hd hq)) (dualMass_mono hs f)
  have h1 (g : ℕ → ℝ → ℝ) :
      (∑ q ∈ Q.divisors, g q (max 0 (b q))) = ∑ q ∈ Q.divisors, g q (b q) :=
    sum_congr rfl fun q hq => by rw [max_eq_right (hb q hq).le]
  rw [h1 (fun q x => x * dualMass Q f q), h1 (fun q x => x / (q.totient:ℝ)),
    divisor_inverse_phi hs, dualMass_sum hs, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)))] at hh
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero) :
    (0:ℝ) < Q)
  exact hh.trans_eq (by ring)

private theorem cs_weighted {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ s, 0 < w x) (u v : ι → ℂ) :
    ‖∑ x ∈ s, u x * v x‖^2 ≤ (∑ x ∈ s, w x * ‖u x‖^2) * ∑ x ∈ s, ‖v x‖^2 / w x := by
  let X (x : ι) := Real.sqrt (w x) * ‖u x‖
  let Y (x : ι) := ‖v x‖ / Real.sqrt (w x)
  have h : (∑ x ∈ s, ‖u x * v x‖) = ∑ x ∈ s, X x * Y x := by
    refine sum_congr rfl fun x hx => ?_
    rw [norm_mul]
    dsimp only [X,Y]
    have hpos := Real.sqrt_pos.mpr (hw x hx)
    field_simp
  have hX : (∑ x ∈ s, X x^2) = ∑ x ∈ s, w x * ‖u x‖^2 := by
    refine sum_congr rfl fun x hx => ?_
    unfold X
    rw [mul_pow, Real.sq_sqrt (hw x hx).le]
  have hY : (∑ x ∈ s, Y x^2) = ∑ x ∈ s, ‖v x‖^2 / w x := by
    refine sum_congr rfl fun x hx => ?_
    unfold Y
    rw [div_pow, Real.sq_sqrt (hw x hx).le]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  rw [h, ← hX, ← hY]
  exact sum_mul_sq_le_sq_mul_sq s X Y

private theorem cs_coeffs (Q : ℕ) (b : ℕ → ℝ)
    (hb : ∀ q ∈ Q.divisors, 0 < b q) (f : ℕ → ℂ) (c : ℕ → ℕ → ℂ) :
    ‖∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, dualCoeff Q f q a * c q a‖^2 ≤
      (∑ q ∈ Q.divisors, b q * dualMass Q f q) *
        ∑ q ∈ Q.divisors, (∑ a ∈ openNumerators q, ‖c q a‖^2) / b q := by
  have hh := cs_weighted (Q.divisors.sigma openNumerators)
    (fun x => b x.1) (fun _ hx => hb _ (mem_sigma.mp hx).1)
    (fun x => dualCoeff Q f x.1 x.2) (fun x => c x.1 x.2)
  simpa only [sum_sigma, ← mul_sum, ← sum_div, dualMass] using hh

private theorem dual_pair (Q : ℕ) (f : ℕ → ℂ) (c : ℕ → ℕ → ℂ) :
    (∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, dualCoeff Q f q a * c q a) =
      ∑ r ∈ openNumerators Q, f r * ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
        c q a * centerPhase q a r := by
  simp_rw [dualCoeff, sum_mul, mul_sum]
  rw [sum_comm (s := openNumerators Q)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  ring

theorem restriction {Q : ℕ} (hs : Squarefree Q) (b : ℕ → ℝ)
    (hb : ∀ q ∈ Q.divisors, 0 < b q)
    (hdiv : ∀ d q, d ∣ q → q ∣ Q → b q ≤ b d) (c : ℕ → ℕ → ℂ) :
    (∑ r ∈ openNumerators Q, ‖∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q,
      c q a * phase ((r:ℝ)*((a:ℝ)/q))‖^2) / (Q.totient:ℝ) ≤
      (∑ q ∈ Q.divisors, b q / (q.totient:ℝ)) *
        ∑ q ∈ Q.divisors, (∑ a ∈ openNumerators q, ‖c q a‖^2) / b q := by
  let G (r : ℕ) := ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, c q a * centerPhase q a r
  let T := ∑ r ∈ openNumerators Q, ‖G r‖^2
  let H := ∑ q ∈ Q.divisors, b q / (q.totient:ℝ)
  let C := ∑ q ∈ Q.divisors, (∑ a ∈ openNumerators q, ‖c q a‖^2) / b q
  have hc : 0 ≤ C :=
    sum_nonneg fun q hq => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hb q hq).le
  have hh : 0 ≤ H :=
    sum_nonneg fun q hq => div_nonneg (hb q hq).le (Nat.cast_nonneg _)
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  change T / (Q.totient:ℝ) ≤ H*C
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    exact mul_nonneg hh hc
  let f (r : ℕ) := conj (G r)
  have he : (∑ r ∈ openNumerators Q, f r * G r) = (T:ℂ) := by
    simp only [T, f, Complex.ofReal_sum, Complex.sq_norm, mul_comm (conj _), Complex.mul_conj]
  have hsum : (∑ r ∈ openNumerators Q, ‖f r‖^2) = T := by
    simp only [T, f, Complex.norm_conj]
  have hcs := (cs_coeffs Q b hb f c).trans (mul_le_mul_of_nonneg_right (dual_bessel hs b hb hdiv f) hc)
  rw [dual_pair, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hsum] at hcs
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)))]
  apply le_of_mul_le_mul_left _ hpos
  rw [← sq]
  exact hcs.trans_eq (by change H * ((Q.totient:ℝ) * T) * C = _; ring)

end GBLin.Alias

end

/- AliasInterpData -/
section

/-!
Integer Bernstein certificates for the two interpolation ranges and the
three-moment envelope. Generated from torus' cert_small coefficients.
The kernel checks every identity with exact integer polynomial operations.
-/
namespace GBLin.Alias.Cert
open GBLin.Neutral

def hiScale : ℕ := 1081952404177725000
def hiPoly : List ℤ := [865561923342180, -120962278787069655, 5750990475442029342, -1415410135145299845, -19144357008001985676, -3340376574562141056, -246183943909312035640, -2738291700685320648, -3245625611633841356504, -692362982481409782, -51301135985814019987404, 692362982481409782, -3245625611633841356504, 2738291700685320648, -246183943909312035640, 3340376574562141056, -19144357008001985676, 1415410135145299845, 5750990475442029342, 120962278787069655, 865561923342180]

private def hiData0 : List ℤ := [4585912086392402648925781250000000000000000000000000000000000000000, 49420081599007727146148681640625000000000000000000000000000000000000, 200384894196480287147903442382812500000000000000000000000000000000000, 381877955677572765314832687377929687500000000000000000000000000000000, 1500426829252019166715039562988281250000000000000000000000000000000000, 15133223506162462484212561923046875000000000000000000000000000000000000, 90353015258424029420855367672737915039062500000000000000000000000000000, 338855259728546478705515484672298984716796875000000000000000000000000000, 893441187785835871598007648785830230694628906250000000000000000000000000, 1762004332988137121058429834217253650437043603515625000000000000000000000, 2690191223903078446940162802384676783570321433398437500000000000000000000, 3241242306709693869232456798670314429716391005250585937500000000000000000, 3110909257241943512024157976959434745915475596809606250000000000000000000, 2383608286483598710805951205833015910738041572835251303125000000000000000, 1451518450894829304123052903925720324170715823799551922781250000000000000, 694423492568563528063460122490198698498667767653534693956700000000000000, 255639216673675783156287455320226542281573523865326644163977862500000000, 69951357416822511581542620807438126921060954178315732171796224781250000, 13408777009545557207301821807948852933464910609658128506676503955525000, 1607766106695958630666104952431408303705308643341837073975931825690375, 90797142629824728357869303100029527878435075097506716875930471880876]
private theorem hiPos0 {x : ℝ} (l : 0 ≤ 500 * x) (r : 500 * x ≤ 33) :
    0 ≤ pe hiPoly x :=
  pe_nonneg_of_bern (n := 20) (S := 12428146935058589972805782284212112426757812500000000000000000000000000000000000000) (q := hiPoly)
    (cs := hiData0) (A := 0) (B := 33) (N := 500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def hiData1 : List ℤ := [90797142629824728357869303100029527878435075097506716875930471880876, 2024119598497030503648667171569772811432094360558431601061287049544665, 21319493353765922793970503971577778580273839236773424521298253208756510, 141122538730783367129475221087906593200572600612821593377506452399022620, 658656231900533037630936079398040053058760793286166091169633308172520520, 2304771230344125073188662369226053803797278495369866959947908191968152128, 6275662373147308760472485969780872697067066705329543248059632006994464640, 13619742227413584713958393890374343942694077844964902445167529049927074560, 23932758040911747828848890274246720969757463502332926928200545615434744320, 34394295836385141724976587129507081162313870093502024277991969797182123520, 40653911131823786060633687829122839092425304845240942598912915719560070144, 39598290948491381115241703157053903004017438226541290546385122677021870080, 31733320988863060336934099236422273829949767748894380075845131463836037120, 20811879478149444792147404196398787660518605554224382091312973417265315840, 11062556160816221516548322275188961873918901333649009664169390651826339840, 4693127176676845382143814031895338782949361585434801174637557020631171072, 1551935934149067155073541540941599585363035616551997259619680560576593920, 385564904318941970827978168155229408022677297685971548319766028216238080, 67708248614346760790403300866054324495198477715281114843992141496975360, 7494154117449262517588794352225519253274176392722747016994234149109760, 393213503727228180560745991679294298850714508247352040600644551704576]
private theorem hiPos1 {x : ℝ} (l : 33 ≤ 500 * x) (r : 500 * x ≤ 66) :
    0 ≤ pe hiPoly x :=
  pe_nonneg_of_bern (n := 20) (S := 12428146935058589972805782284212112426757812500000000000000000000000000000000000000) (q := hiPoly)
    (cs := hiData1) (A := 33) (B := 66) (N := 500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def hiData2 : List ℤ := [393213503727228180560745991679294298850714508247352040600644551704576, 8234386031639864704841045314946252700754403937171334607031547919073280, 81772654983968202348196069157748259997322801059804279054701103126282240, 512037783454566862309808770215635110083447562657640236717773219229532160, 2267405429753303271369799410215715099179449139929002212893488721613291520, 7547729150493324363997256667640800178142955105064100742022356417338474496, 19597137314946709562967130121486144435976617956189910904913754098528911360, 40640134037186044403285576295390595383573360405614353520251663360704430080, 68364503255083098563715136187923443391865973637557538832131400038376632320, 94204332750099745312161939913988229060268032065006169469177805606942832640, 106912819827843085491687670918046812310352073354846411390701129726504621056, 100103396030426794044427664878868219080445729047080646526755954799349629440, 77186755065151008929222850799075617347563967627925982665292451308670277120, 48743050331066978519135657497392352726559057903697945084996274590254234880, 24960851149581054968537145164110764885617461423402435977406609782981068160, 10204800023456938457544586832782632112720027753448006897914006114793436096, 3252325956598158157058805542572814860726577004476128496435885985247870920, 778636021883291972473861217599436880550753509624164630026755331802433060, 131711962259772049908297689885141047868584673558764211710390116563054390, 14033434638374619796680744664565798405371559558887101733738842262527055, 708119033811994842281215402811528866525024965882669964256444753355026]
private theorem hiPos2 {x : ℝ} (l : 66 ≤ 500 * x) (r : 500 * x ≤ 99) :
    0 ≤ pe hiPoly x :=
  pe_nonneg_of_bern (n := 20) (S := 12428146935058589972805782284212112426757812500000000000000000000000000000000000000) (q := hiPoly)
    (cs := hiData2) (A := 66) (B := 99) (N := 500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def hiData3 : List ℤ := [708119033811994842281215402811528866525024965882669964256444753355026, 14291326714105173894567871447895356255629439076419696836518947871673985, 136611911698652577768153098768402647023484384391883518663212123136846060, 822170915185654844899910741343777996152375689062519479688696907496856480, 3492624299972513146596395740133930712154383549949991631501048101526318720, 11127521788602187144265781974020180480846224815350103205979506675878403072, 27574527641064407573631883775267652114082221793675538740181663625407754240, 54388397989755941426630019842702042243678869274366076865436291555650928640, 86653056386439006429133164154202758768713919742727656224481177659802910720, 112504244382016887735135106873635764075703880812583406659683476123319009280, 119528025459536896250544993336170426405799778455591922121818835141047353344, 103922125416740471108661221848151607300362581470394679467632261415535902720, 73641287595122846054816920338828042369193313649682719676761336667931934720, 42163585037279473704387542351569356953790433249135922931839707672593039360, 19223936822395668377133306706504222955942094697371982554205233780872970240, 6822309776719983734038711850937300748331464427816509339257495914626940928, 1818115409735011928154665435686599755740822064094392785146513369826590720, 342819644064582163051087338898333122813375334166246431690335876305387520, 40929751602109464576610514170649632654433944779457059432758891836866560, 2365144667825139247024037704958758703353215424628990977617873747312640, 8025146188377012600415287000025331124462876109535207181297203019776]
private theorem hiPos3 {x : ℝ} (l : 99 ≤ 500 * x) (r : 500 * x ≤ 132) :
    0 ≤ pe hiPoly x :=
  pe_nonneg_of_bern (n := 20) (S := 12428146935058589972805782284212112426757812500000000000000000000000000000000000000) (q := hiPoly)
    (cs := hiData3) (A := 99) (B := 132) (N := 500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

theorem hiPoly_nonneg {x : ℝ} (hl : 0/500 ≤ x) (hr : x ≤ 132/500) :
    0 ≤ pe hiPoly x := by
  by_cases h0 : 500 * x ≤ 33
  · exact hiPos0 (by linarith) h0
  by_cases h1 : 500 * x ≤ 66
  · exact hiPos1 (by linarith) h1
  by_cases h2 : 500 * x ≤ 99
  · exact hiPos2 (by linarith) h2
  exact hiPos3 (by linarith) (by linarith)

def loScale : ℕ := 37337889225000
def loPoly : List ℤ := [-4593023472856, -6946340911419, 106693632891597, -6946340911419, -185696845471094, 6946340911419, 106693632891597, 6946340911419, -4593023472856]

private def loData0 : List ℤ := [371995467763192278400039301, 389804495118889672204915156000, 2982439690186893559259770812500, 8790393311960550341038843750000, 12561068199940119913665527343750, 8950530292398191070312500000000, 3089884685107703140258789062500, 784666187376121520996093750000, 275736650323688983917236328125]
private theorem loPos0 {x : ℝ} (l : 33 ≤ 125 * x) (r : 125 * x ≤ 125) :
    0 ≤ pe loPoly x :=
  pe_nonneg_of_bern (n := 8) (S := 76475571563476562500000000000000) (q := loPoly)
    (cs := loData0) (A := 33) (B := 125) (N := 125)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

theorem loPoly_nonneg {x : ℝ} (hl : 33/125 ≤ x) (hr : x ≤ 125/125) :
    0 ≤ pe loPoly x := by
  exact loPos0 (by linarith) (by linarith)

def envScale : ℕ := 2000000
def envPoly : List ℤ := [113, -1425, 470, -175290, 3376375, -4732875, -9176500, -992420, 36517190, -2311750, -22418900]

private def envData0 : List ℤ := [30333206528, 255516999680, 936630026240, 1842510561280, 1986661908480, 1088585506816, 382538567680, 517378977280, 644114988640, 342431958580, 66139701343]
private theorem envPos0 {x : ℝ} (l : 0 ≤ 8 * x) (r : 8 * x ≤ 1) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData0) (A := 0) (B := 1) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData1 : List ℤ := [66139701343, 980362068280, 6385485975940, 23972372094720, 57395231960160, 91613281257216, 98827723594880, 71226970931200, 32862149405440, 8774626744320, 1030876853248]
private theorem envPos1 {x : ℝ} (l : 1 ≤ 8 * x) (r : 8 * x ≤ 2) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData1) (A := 1) (B := 2) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData2 : List ℤ := [1030876853248, 11842910320640, 60476701592320, 180662947491840, 349407918697600, 456840205340416, 408671182992480, 246837109980160, 96296563017860, 21908452773080, 2208377147903]
private theorem envPos2 {x : ℝ} (l : 2 ≤ 8 * x) (r : 8 * x ≤ 3) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData2) (A := 2) (B := 3) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData3 : List ℤ := [2208377147903, 22259090184980, 99452299724960, 259132760968960, 435833654714880, 494669514397696, 384743917158400, 203871690096640, 71413943173120, 15283699056640, 1564557180928]
private theorem envPos3 {x : ℝ} (l : 3 ≤ 8 * x) (r : 8 * x ≤ 4) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData3) (A := 3) (B := 4) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData4 : List ℤ := [1564557180928, 16007444561920, 77927652720640, 239873630208000, 515168253050880, 795133873760256, 877090582376960, 671854528856320, 338066305851040, 100155656393580, 13207776994903]
private theorem envPos4 {x : ℝ} (l : 4 ≤ 8 * x) (r : 8 * x ≤ 5) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData4) (A := 4) (B := 5) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData5 : List ℤ := [13207776994903, 163999883504480, 912664349849140, 2994257759191680, 6408083040093280, 9341588109538816, 9389175164042880, 6421540419450880, 2858656827626240, 747539763937280, 87138771411968]
private theorem envPos5 {x : ℝ} (l : 5 ≤ 8 * x) (r : 8 * x ≤ 6) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData5) (A := 5) (B := 6) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData6 : List ℤ := [87138771411968, 995235664302080, 5087919930909440, 15324463371089920, 30096724564229760, 40244265970210816, 37071800864157280, 23203066601603200, 9429389042239540, 2242181514763120, 236239943416423]
private theorem envPos6 {x : ℝ} (l : 6 ≤ 8 * x) (r : 8 * x ≤ 7) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData6) (A := 6) (B := 7) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

private def envData7 : List ℤ := [236239943416423, 2482617353565340, 11593311591459520, 31583365628106240, 55340673130905600, 64727010735906816, 50608167562772480, 25592406904668160, 7669594571407360, 1085399975854080, 22813792534528]
private theorem envPos7 {x : ℝ} (l : 7 ≤ 8 * x) (r : 8 * x ≤ 8) :
    0 ≤ pe envPoly x :=
  pe_nonneg_of_bern (n := 10) (S := 268435456) (q := envPoly)
    (cs := envData7) (A := 7) (B := 8) (N := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num; linarith) (by norm_num; linarith)

theorem envPoly_nonneg {x : ℝ} (hl : 0/8 ≤ x) (hr : x ≤ 8/8) :
    0 ≤ pe envPoly x := by
  by_cases h0 : 8 * x ≤ 1
  · exact envPos0 (by linarith) h0
  by_cases h1 : 8 * x ≤ 2
  · exact envPos1 (by linarith) h1
  by_cases h2 : 8 * x ≤ 3
  · exact envPos2 (by linarith) h2
  by_cases h3 : 8 * x ≤ 4
  · exact envPos3 (by linarith) h3
  by_cases h4 : 8 * x ≤ 5
  · exact envPos4 (by linarith) h4
  by_cases h5 : 8 * x ≤ 6
  · exact envPos5 (by linarith) h5
  by_cases h6 : 8 * x ≤ 7
  · exact envPos6 (by linarith) h6
  exact envPos7 (by linarith) (by linarith)

end GBLin.Alias.Cert

end

/- AliasInterpDefs -/
section

/-!
The common weighted diagonal for both ranges of the six-label estimate.
Coefficients follow the `cert_small` refinement of the signed zeroth-order
change of variables in the rational alias calculation.
-/
noncomputable section
namespace GBLin.Alias
open Finset

def wt : Fin 9 → ℝ := ![282/100, 1117/100, 921/100, 369/100, 383/1000, 475/100000,
  697/100, 364/100, 334/1000]

theorem wt_pos (i : Fin 9) : 0 < wt i := by
  fin_cases i <;> norm_num [wt]

def penalty (R : Fin 9 → ℝ) : ℝ :=
  282/100 * R 0 + 1117/100 * R 1 + 921/100 * R 2 + 369/100 * R 3 +
  383/1000 * R 4 + 475/100000 * R 5 + 697/100 * R 6 + 364/100 * R 7 + 334/1000 * R 8

theorem penalty_eq (R : Fin 9 → ℝ) : penalty R = ∑ i, wt i * R i := by
  simp [Fin.sum_univ_succ, penalty, wt, add_assoc]

def high (m t : ℝ) (R : Fin 9 → ℝ) : ℝ :=
  -(100264/100000) * (1-m^4) + (1-m^4) * R 0 +
    (5*m^4*t/m) * (1118/100000 + R 1) +
    (10*m^3*t^2/m) * (1181/100000 + R 2) +
    (10*m^2*t^3/m) * (1775/100000 + R 3) +
    (5*m*t^4/m) * (3184/100000 + R 4) +
    (t^5/m) * (6608/100000 + R 5)

def low (m t : ℝ) (R : Fin 9 → ℝ) : ℝ :=
  -(100264/100000) + (1-7/5*m^2) * R 0 +
    m^2 * (107640/100000 + R 6) +
    (2*m*t) * (4651/100000 + R 7) +
    t^2 * (13531/100000 + R 8)

end GBLin.Alias

end

end

/- AliasInterp -/
section

/-!
Pass from the two exact Bernstein certificates to a common diagonal.
The variable u = t/(1+m) rationalizes the first quadrant of the unit
circle. Completing a square in each residual coordinate accounts for
the same zeroth coordinate in both ranges.
-/
noncomputable section
namespace GBLin.Alias
open GBLin.Neutral Cert

private def quad (x w : ℝ) : ℝ := x^2 / (4*w)

private lemma schur (w : ℝ) (hw : 0 < w) (x y : ℝ) :
    x*y ≤ quad x w + w*y^2 := by
  unfold quad
  field_simp
  nlinarith only [sq_nonneg (x-2*w*y)]

private def highGap (m t : ℝ) : ℝ :=
  1/1250 + 100264/100000*(1-m^4) -
    ((5*m^4*t/m) * (1118/100000) + (10*m^3*t^2/m) * (1181/100000) +
     (10*m^2*t^3/m) * (1775/100000) + (5*m*t^4/m) * (3184/100000) +
     (t^5/m) * (6608/100000)) -
    (quad (1-m^4) (282/100) + quad (5*m^4*t/m) (1117/100) +
      quad (10*m^3*t^2/m) (921/100) + quad (10*m^2*t^3/m) (369/100) +
      quad (5*m*t^4/m) (383/1000) + quad (t^5/m) (475/100000))

private def lowGap (m t : ℝ) : ℝ :=
  1/1250 + 100264/100000 -
    (m^2 * (107640/100000) + (2*m*t) * (4651/100000) + t^2 * (13531/100000)) -
    (quad (1-7/5*m^2) (282/100) + quad (m^2) (697/100) +
      quad (2*m*t) (364/100) + quad (t^2) (334/1000))

private lemma parameter {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (he : m^2+t^2=1) :
    let u := t/(1+m)
    0 ≤ u ∧ u ≤ 1 ∧ m = (1-u^2)/(1+u^2) ∧ t = 2*u/(1+u^2) := by
  intro u
  have hp : 0 < 1+m := by positivity
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg m]
  have hd : (1+u^2)*(1+m) = 2 := by
    dsimp only [u]
    field_simp
    nlinarith
  refine ⟨div_nonneg ht hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linarith
  · rw [eq_div_iff (by positivity)]
    have hu : u*(1+m) = t := div_mul_cancel₀ _ hp.ne'
    linear_combination u * hd - (1+u^2) * hu

private lemma high_equation (u : ℝ) (hu : 0 < 1-u^2) :
    pe hiPoly u = (hiScale:ℝ) * ((1-u^2)*(1+u^2)^4)^2 *
      highGap ((1-u^2)/(1+u^2)) (2*u/(1+u^2)) := by
  unfold highGap quad hiScale hiPoly
  simp only [pe_cons, pe_nil]
  push_cast
  field_simp
  ring

private lemma low_equation (u : ℝ) :
    pe loPoly u = (loScale:ℝ) * ((1+u^2)^2)^2 *
      lowGap ((1-u^2)/(1+u^2)) (2*u/(1+u^2)) := by
  unfold lowGap quad loScale loPoly
  simp only [pe_cons, pe_nil]
  push_cast
  field_simp
  ring

theorem high_bound {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (he : m^2+t^2=1)
    (hu : t/(1+m) ≤ 33/125) (R : Fin 9 → ℝ) :
    high m t R ≤ 1/1250 + penalty (fun i => R i ^ 2) := by
  obtain ⟨h0, -, hmp, htp⟩ := parameter hm.le ht he
  have hp := hiPoly_nonneg (x := t/(1+m)) (by linarith) (by linarith)
  have hpos : 0 < 1 - (t/(1+m))^2 := by nlinarith
  rw [high_equation _ hpos, ← hmp, ← htp] at hp
  have hg : 0 ≤ highGap m t := nonneg_of_mul_nonneg_right hp (by unfold hiScale; positivity)
  unfold highGap at hg
  unfold high penalty
  linarith only [hg, schur (282/100) (by norm_num) (1-m^4) (R 0),
    schur (1117/100) (by norm_num) (5*m^4*t/m) (R 1),
    schur (921/100) (by norm_num) (10*m^3*t^2/m) (R 2),
    schur (369/100) (by norm_num) (10*m^2*t^3/m) (R 3),
    schur (383/1000) (by norm_num) (5*m*t^4/m) (R 4),
    schur (475/100000) (by norm_num) (t^5/m) (R 5),
    sq_nonneg (R 6), sq_nonneg (R 7), sq_nonneg (R 8)]

theorem low_bound {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (he : m^2+t^2=1)
    (hu : 33/125 ≤ t/(1+m)) (R : Fin 9 → ℝ) :
    low m t R ≤ 1/1250 + penalty (fun i => R i ^ 2) := by
  obtain ⟨-, h1, hmp, htp⟩ := parameter hm ht he
  have hp := loPoly_nonneg (x := t/(1+m)) hu (by linarith)
  rw [low_equation, ← hmp, ← htp] at hp
  have hg : 0 ≤ lowGap m t := nonneg_of_mul_nonneg_right hp (by unfold loScale; positivity)
  unfold lowGap at hg
  unfold low penalty
  linarith only [hg, schur (282/100) (by norm_num) (1-7/5*m^2) (R 0),
    schur (697/100) (by norm_num) (m^2) (R 6),
    schur (364/100) (by norm_num) (2*m*t) (R 7),
    schur (334/1000) (by norm_num) (t^2) (R 8),
    sq_nonneg (R 1), sq_nonneg (R 2), sq_nonneg (R 3), sq_nonneg (R 4), sq_nonneg (R 5)]

theorem interp_bound {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (he : m^2+t^2=1)
    (R : Fin 9 → ℝ) :
    (if t/(1+m) ≤ 33/125 then high m t R else low m t R) ≤
      1/1250 + penalty (fun i => R i ^ 2) := by
  split_ifs with h
  · have hp : 0 < m := by
      by_contra! hn
      have heq : m = 0 := le_antisymm hn hm
      subst m
      norm_num at h
      nlinarith
    exact high_bound hp ht he h R
  · exact low_bound hm ht he (le_of_not_ge h) R

end GBLin.Alias

end

end

/- AliasInterpMoment -/
section

/-!
Three-moment majorant for the nine signed contractions.
The constants are the rational values of the cert_small weight choice.
The off-diagonal monomials are bounded only after the common weighted sum.
-/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open GBLin.Neutral Cert
open scoped ComplexConjugate

def pairRe (z : ℂ) (i j : ℕ) : ℝ := (z^i * (conj z)^j).re

theorem pairRe_le (z : ℂ) (i j : ℕ) : pairRe z i j ≤ ‖z‖^(i+j) := by
  unfold pairRe
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, norm_pow, RCLike.norm_conj, pow_add]

theorem pairRe_diag (z : ℂ) (i : ℕ) : pairRe z i i = ‖z‖^(i+i) := by
  unfold pairRe
  rw [← map_pow, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    norm_pow, ← pow_mul, mul_two]

/-- High contraction degrees zero through five, followed by the adjusted
low zeroth contraction and low degrees one and two. -/
def mixed (z : ℂ) : Fin 9 → ℝ :=
  ![pairRe z 6 6,
   1/2 * pairRe z 5 5 + 1/2 * pairRe z 6 5 + (-pairRe z 6 6),
   13/50 * pairRe z 4 4 + 12/25 * pairRe z 5 4 + (-41/50 * pairRe z 5 5) +
    2/25 * pairRe z 6 4 + (-pairRe z 6 5) + pairRe z 6 6,
   7/50 * pairRe z 3 3 + 9/25 * pairRe z 4 3 + (-51/100 * pairRe z 4 4) +
    9/100 * pairRe z 5 3 + (-261/200 * pairRe z 5 4) + 24/25 * pairRe z 5 5 +
    1/200 * pairRe z 6 3 + (-6/25 * pairRe z 6 4) + 3/2 * pairRe z 6 5 + (-pairRe z 6 6),
   2/25 * pairRe z 2 2 + 6/25 * pairRe z 3 2 + (-13/50 * pairRe z 3 3) + 3/50 * pairRe z 4 2 +
    (-6/5 * pairRe z 4 3) + 27/50 * pairRe z 4 4 + (-17/50 * pairRe z 5 3) +
    117/50 * pairRe z 5 4 + (-23/25 * pairRe z 5 5) + (-1/50 * pairRe z 6 3) +
    12/25 * pairRe z 6 4 + (-2 * pairRe z 6 5) + pairRe z 6 6,
   1/20 * pairRe z 1 1 + 3/20 * pairRe z 2 1 + (-1/10 * pairRe z 2 2) +
    (-9/10 * pairRe z 3 2) + 1/20 * pairRe z 3 3 + (-3/10 * pairRe z 4 2) +
    49/20 * pairRe z 4 3 + (-1/5 * pairRe z 4 4) + 4/5 * pairRe z 5 3 +
    (-69/20 * pairRe z 5 4) + 7/10 * pairRe z 5 5 + 1/20 * pairRe z 6 3 +
    (-4/5 * pairRe z 6 4) + 5/2 * pairRe z 6 5 + (-pairRe z 6 6),
   pairRe z 4 4 + (-14/5 * pairRe z 5 5) + 49/25 * pairRe z 6 6,
   1/2 * pairRe z 3 3 + 1/2 * pairRe z 4 3 + (-pairRe z 4 4),
   1/2 * pairRe z 2 2 + (-1/2 * pairRe z 3 3) + (-pairRe z 4 3) + pairRe z 4 4]

theorem penalty_mixed (z : ℂ) : penalty (mixed z) =
    19/80000 * pairRe z 1 1 + 57/80000 * pairRe z 2 1 + 39433/200000 * pairRe z 2 2 +
    17529/200000 * pairRe z 3 2 + 828103/400000 * pairRe z 3 3 +
    4311/200000 * pairRe z 4 2 + 37863/16000 * pairRe z 4 3 + 438257/100000 * pairRe z 4 4 +
    2571/12500 * pairRe z 5 3 + 194073/400000 * pairRe z 5 4 +
    (-3657967/200000 * pairRe z 5 5) + 4411/400000 * pairRe z 6 3 +
    781/25000 * pairRe z 6 4 + 9247/8000 * pairRe z 6 5 + 224189/20000 * pairRe z 6 6 := by
  norm_num [penalty, mixed]
  ring

private def radial (r : ℝ) : ℝ :=
  19/80000 * r^2 + 57/80000 * r^3 + 39433/200000 * r^4 + 17529/200000 * r^5 +
  33469/16000 * r^6 + 37863/16000 * r^7 + 18353/4000 * r^8 + 49621/100000 * r^9 +
  (-3651719/200000 * r^10) + 9247/8000 * r^11 + 224189/20000 * r^12

private lemma mixed_radial (z : ℂ) : penalty (mixed z) ≤ radial ‖z‖ := by
  rw [penalty_mixed]
  unfold radial
  simp only [pairRe_diag]
  linear_combination
    (57/80000) * pairRe_le z 2 1 +
    (17529/200000) * pairRe_le z 3 2 +
    (4311/200000) * pairRe_le z 4 2 +
    (37863/16000) * pairRe_le z 4 3 +
    (2571/12500) * pairRe_le z 5 3 +
    (194073/400000) * pairRe_le z 5 4 +
    (4411/400000) * pairRe_le z 6 3 +
    (781/25000) * pairRe_le z 6 4 +
    (9247/8000) * pairRe_le z 6 5

private lemma radial_bound {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) :
    radial r ≤ 84/100 * (7*r^2 + 4700*r^4 + 90000*r^6) / 20000 := by
  have hp := envPoly_nonneg (x := r) (by linarith) (by linarith)
  have e : r^2 * pe envPoly r = (envScale:ℝ) *
      (84/100 * (7*r^2 + 4700*r^4 + 90000*r^6) / 20000 - radial r) := by
    unfold envPoly envScale radial
    simp only [pe_cons, pe_nil]
    push_cast
    ring
  have hq := mul_nonneg (sq_nonneg r) hp
  rw [e] at hq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq (by unfold envScale; positivity))

theorem mixed_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    penalty (mixed z) ≤ 84/100 * (7*‖z‖^2 + 4700*‖z‖^4 + 90000*‖z‖^6) / 20000 :=
  (mixed_radial z).trans (radial_bound (norm_nonneg _) hz)

theorem moment_budget (q : ℕ) :
    (∑ a ∈ openNumerators q, penalty (mixed (oddOrbitLimit q a)) / (q.totient:ℝ)^2)
      ≤ 84/100 * AliasPack.g q := by
  calc
    _ ≤ ∑ a ∈ openNumerators q, 84/100 * (7*‖oddOrbitLimit q a‖^2 +
        4700*‖oddOrbitLimit q a‖^4 + 90000*‖oddOrbitLimit q a‖^6) / 20000 /
          (q.totient:ℝ)^2 := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mixed_bound (oddOrbitLimit_stationary q i).1
    _ = _ := by
      unfold AliasPack.g AliasPack.prim
      simp only [← sum_div, ← mul_sum, sum_add_distrib]
      norm_num
      ring

end GBLin.Alias

end

end

/- AliasInterpGram -/
section

/-! Weighted conductor budget in coordinate-first order. -/
noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate

theorem moment_budget_wt (q : ℕ) :
    (∑ i, wt i * ((∑ a ∈ openNumerators q, mixed (oddOrbitLimit q a) i) / (q.totient:ℝ)^2))
      ≤ 84/100 * AliasPack.g q := by
  refine le_trans (le_of_eq ?_) (moment_budget q)
  simp only [penalty_eq, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

/-- Counts of the four ordered sign pairs on the shared, marked slots. -/
abbrev FourCounts := ℕ × ℕ × ℕ × ℕ

def fourCounts (A i : ℕ) : Finset FourCounts :=
  ((range (i+1)) ×ˢ (range (i+1)) ×ˢ (range (i+1)) ×ˢ (range (i+1))).filter
    fun s => s.1 + s.2.1 + s.2.2.1 + s.2.2.2 = i ∧
     s.1 + s.2.1 ≤ A ∧ s.1 + s.2.2.1 ≤ A ∧ s.2.1 + s.2.2.2 ≤ A ∧ s.2.2.1 + s.2.2.2 ≤ A

theorem mem_fourCounts {A i a b c d : ℕ} :
    (a,b,c,d) ∈ fourCounts A i ↔
      a + b + c + d = i ∧ a + b ≤ A ∧ a + c ≤ A ∧ b + d ≤ A ∧ c + d ≤ A := by
  simp only [fourCounts, mem_filter, mem_product, mem_range]
  omega

def signWeight (A i n : ℕ) : ℝ :=
  (Nat.choose A n : ℝ) * Nat.choose A (i-n) /
    ((Nat.choose (A+A) i : ℝ) * Nat.choose i n)

def countWeight (A i : ℕ) (s : FourCounts) : ℝ :=
  signWeight A i (s.1 + s.2.1) * signWeight A i (s.1 + s.2.2.1) *
    ((Nat.factorial i : ℝ) / ((Nat.factorial s.1 : ℝ) * Nat.factorial s.2.1 *
      Nat.factorial s.2.2.1 * Nat.factorial s.2.2.2))

def crossTerm (z : ℂ) (j : ℕ) (s : FourCounts) : ℂ :=
  z^(2*j-s.1-s.2.2.2-2*s.2.1) * (conj z)^(2*j-s.1-s.2.2.2-2*s.2.2.1) *
    (1-z*conj z)^(s.1+s.2.2.2) * (z-z^2)^s.2.1 * (conj z-(conj z)^2)^s.2.2.1

def contraction (z : ℂ) (j A i : ℕ) : ℂ :=
  ∑ s ∈ fourCounts A i, (countWeight A i s : ℂ) * crossTerm z j s

end GBLin.Alias

end

end

/- AliasInterpContractions -/
section

/-!
The nine equalities for the signed zeroth contraction and all higher contractions.
Each list is checked against the full set of admissible joint sign counts.
-/
noncomputable section
namespace GBLin.Alias
open Finset
open scoped ComplexConjugate

theorem ofReal_pairRe (z : ℂ) (i j : ℕ) :
    (pairRe z i j : ℂ) = (z^i * (conj z)^j + (conj z)^i * z^j) / 2 := by
  rw [pairRe, Complex.re_eq_add_conj, map_mul, map_pow, map_pow, starRingEnd_self_apply]

private lemma contraction0 (z : ℂ) :
    contraction z 3 3 0 = (mixed z 0 : ℂ) := by
  let t : List FourCounts :=
    [(0,0,0,0)]
  have hs : fourCounts 3 0 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction1 (z : ℂ) :
    contraction z 3 3 1 = (mixed z 1 : ℂ) := by
  let t : List FourCounts :=
    [(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0)]
  have hs : fourCounts 3 1 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction2 (z : ℂ) :
    contraction z 3 3 2 = (mixed z 2 : ℂ) := by
  let t : List FourCounts :=
    [(0,0,0,2), (0,0,1,1), (0,0,2,0), (0,1,0,1), (0,1,1,0), (0,2,0,0),
    (1,0,0,1), (1,0,1,0), (1,1,0,0), (2,0,0,0)]
  have hs : fourCounts 3 2 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction3 (z : ℂ) :
    contraction z 3 3 3 = (mixed z 3 : ℂ) := by
  let t : List FourCounts :=
    [(0,0,0,3), (0,0,1,2), (0,0,2,1), (0,0,3,0), (0,1,0,2), (0,1,1,1),
    (0,1,2,0), (0,2,0,1), (0,2,1,0), (0,3,0,0), (1,0,0,2), (1,0,1,1),
    (1,0,2,0), (1,1,0,1), (1,1,1,0), (1,2,0,0), (2,0,0,1), (2,0,1,0),
    (2,1,0,0), (3,0,0,0)]
  have hs : fourCounts 3 3 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction4 (z : ℂ) :
    contraction z 3 3 4 = (mixed z 4 : ℂ) := by
  let t : List FourCounts :=
    [(0,1,1,2), (0,1,2,1), (0,1,3,0), (0,2,1,1), (0,2,2,0), (0,3,1,0),
    (1,0,0,3), (1,0,1,2), (1,0,2,1), (1,1,0,2), (1,1,1,1), (1,1,2,0),
    (1,2,0,1), (1,2,1,0), (2,0,0,2), (2,0,1,1), (2,1,0,1), (2,1,1,0),
    (3,0,0,1)]
  have hs : fourCounts 3 4 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction5 (z : ℂ) :
    contraction z 3 3 5 = (mixed z 5 : ℂ) := by
  let t : List FourCounts :=
    [(0,2,2,1), (0,2,3,0), (0,3,2,0), (1,1,1,2), (1,1,2,1), (1,2,1,1),
    (1,2,2,0), (2,0,0,3), (2,0,1,2), (2,1,0,2), (2,1,1,1), (3,0,0,2)]
  have hs : fourCounts 3 5 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

theorem contraction_low_zero (z : ℂ) :
    ((z*conj z)^2 - 7/5 * (z*conj z)^3)^2 = (mixed z 6 : ℂ) := by
  norm_num [mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction7 (z : ℂ) :
    contraction z 2 1 1 = (mixed z 7 : ℂ) := by
  let t : List FourCounts :=
    [(0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0)]
  have hs : fourCounts 1 1 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

private lemma contraction8 (z : ℂ) :
    contraction z 2 1 2 = (mixed z 8 : ℂ) := by
  let t : List FourCounts :=
    [(0,1,1,0), (1,0,0,1)]
  have hs : fourCounts 1 2 = t.toFinset := by unfold t; decide +kernel
  have hn : t.Nodup := by unfold t; decide +kernel
  rw [contraction, hs, List.sum_toFinset _ hn]
  simp only [t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [countWeight, signWeight, Nat.choose, Nat.factorial, crossTerm, mixed]
  simp only [ofReal_pairRe]
  ring

theorem contraction_high (z : ℂ) {i : ℕ} (hi : i < 6) :
    contraction z 3 3 i = (mixed z ⟨i, by omega⟩ : ℂ) := by
  interval_cases i
  · exact contraction0 z
  · exact contraction1 z
  · exact contraction2 z
  · exact contraction3 z
  · exact contraction4 z
  · exact contraction5 z

theorem contraction_low (z : ℂ) {i : ℕ} (hi : 1 ≤ i) (hi' : i < 3) :
    contraction z 2 1 i = (mixed z ⟨i + 6, by omega⟩ : ℂ) := by
  interval_cases i
  · exact contraction7 z
  · exact contraction8 z

theorem mixed_low_zero (z : ℂ) :
    mixed z 6 = (‖z‖^4 - 7/5 * ‖z‖^6)^2 := by
  norm_num [mixed, pairRe_diag]
  ring

/-- Squared contractions, including the correlated low coordinate. -/
def signedContraction (z : ℂ) (i : Fin 9) : ℂ :=
  if i.val < 6 then contraction z 3 3 i.val
  else if i.val = 6 then ((z*conj z)^2 - 7/5 * (z*conj z)^3)^2
  else contraction z 2 1 (i.val - 6)

theorem signedContraction_eq (z : ℂ) (i : Fin 9) :
    signedContraction z i = (mixed z i : ℂ) := by
  unfold signedContraction
  split_ifs with hi hj
  · exact contraction_high z hi
  · have he : i = 6 := Fin.ext hj
    rw [he]
    exact contraction_low_zero z
  · have h := contraction_low z (i := i.val-6) (by omega) (by omega)
    have he : (⟨i.val-6+6, by omega⟩ : Fin 9) = i := by
      apply Fin.ext
      dsimp only
      omega
    rw [he] at h
    exact h

end GBLin.Alias

end

end

/- AliasInterpDiagonal -/
section

/-! Pointwise diagonal majorants before the common scalar interpolation. -/
noncomputable section
namespace GBLin.Alias

/-- Constant term and five centered norms in the high branch. -/
def highC : Fin 6 → ℝ :=
  ![100264/100000, 1118/100000, 1181/100000, 1775/100000, 3184/100000, 6608/100000]

/-- Three upper bounds in the low branch. -/
def lowC : Fin 3 → ℝ := ![107640/100000, 4651/100000, 13531/100000]

def diagonal (D : ℝ) (R : Fin 9 → ℝ) : ℝ :=
  D + 1/1250 + penalty (fun i => R i ^ 2)

theorem high_diagonal {m t D a₁ a₂ a₃ a₄ a₅ : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (he : m^2+t^2=1) (hu : t/(1+m) ≤ 33/125) (R : Fin 9 → ℝ)
    (h0 : highC 0 ≤ D + R 0)
    (h1 : a₁ ≤ highC 1 + R 1) (h2 : a₂ ≤ highC 2 + R 2)
    (h3 : a₃ ≤ highC 3 + R 3) (h4 : a₄ ≤ highC 4 + R 4)
    (h5 : a₅ ≤ highC 5 + R 5) :
    m^4 * D + (5*m^4*t/m)*a₁ + (10*m^3*t^2/m)*a₂ + (10*m^2*t^3/m)*a₃ +
      (5*m*t^4/m)*a₄ + (t^5/m)*a₅ ≤ diagonal D R := by
  have hm1 : m ≤ 1 := by nlinarith [sq_nonneg t]
  have hp : 0 ≤ 1-m^4 := sub_nonneg.mpr (pow_le_one₀ hm.le hm1)
  apply le_trans _ (show D + high m t R ≤ diagonal D R from
    (add_le_add_right (high_bound hm ht he hu R) D).trans_eq (add_assoc _ _ _).symm)
  have h0' := mul_le_mul_of_nonneg_left h0 hp
  norm_num [highC] at h0' h1 h2 h3 h4 h5
  unfold high
  linear_combination h0' + (5*m^4*t/m)*h1 + (10*m^3*t^2/m)*h2 + (10*m^2*t^3/m)*h3 +
    (5*m*t^4/m)*h4 + (t^5/m)*h5

theorem low_diagonal {m t D b₀ b₁ b₂ : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (he : m^2+t^2=1) (hu : 33/125 ≤ t/(1+m)) (R : Fin 9 → ℝ)
    (h0 : highC 0 ≤ D + R 0)
    (h6 : b₀ ≤ lowC 0 + R 6 - 7/5 * R 0)
    (h7 : b₁ ≤ lowC 1 + R 7) (h8 : b₂ ≤ lowC 2 + R 8) :
    m^2 * b₀ + 2*m*t*b₁ + t^2*b₂ ≤ diagonal D R := by
  apply le_trans _ (show D + low m t R ≤ diagonal D R from
    (add_le_add_right (low_bound hm ht he hu R) D).trans_eq (add_assoc _ _ _).symm)
  norm_num [highC, lowC] at h0 h6 h7 h8
  unfold low
  linear_combination h0 + m^2 * h6 + (2*m*t) * h7 + t^2 * h8

end GBLin.Alias

end

end
