import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRowLinkTerm
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriReady
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRowCrude
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime

/- TriRowLink -/
section

/-! Sum the first Poisson errors over the distinct primes s in a row. -/
namespace Tri
open Finset Filter

namespace RowLink

variable {x D Q U f t q n p : ℕ} {S : Finset ℕ} {R : ℝ}

theorem error_sum (h : Scale x D Q U) (t : ℕ) (hS : S ⊆ sset x D) :
    (∑ _s ∈ S.erase t, (x:ℝ)^(-15:ℝ)) ≤ (x:ℝ)^(-10:ℝ) := by
  have hsub : S ⊆ Ico D (2*D) := fun _ hs => (mem_filter.mp (hS hs)).1
  have hcnt : (S.erase t).card ≤ D :=
    card_erase_le.trans ((card_le_card hsub).trans_eq (by rw [Nat.card_Ico]; omega))
  have hc : ((S.erase t).card:ℝ) ≤ D := by exact_mod_cast hcnt
  have hx : (1:ℝ) ≤ x := Nat.one_le_cast.mpr ((by decide : 1 ≤ (2:ℕ)).trans h.hx)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hc.trans h.dhi) (by positivity : 0 ≤ (x:ℝ)^(-15:ℝ))).trans ?_
  rw [← Real.rpow_add h.x_pos]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem scalar_le (r : Ready x D Q U f t q n p) (hr : ValidR x U R) :
    ‖((R/((q:ℝ)*D*t):ℝ):ℂ)‖ ≤ M x U / ((Q:ℝ)*D^2) := by
  have hq : Q ≤ q := (mem_Ico.mp (mem_filter.mp (facts r).1).1).1
  have ht : D ≤ t := (mem_Ico.mp (mem_filter.mp r.cl.ht).1).1
  have hm := r.cl.toScale.m_pos
  have hrp : 0 < R := (half_pos hm).trans_le hr.1
  have hdp := r.cl.toScale.d_pos
  have hqp := r.cl.toScale.q_pos
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply div_le_div₀ hm.le hr.2 (by positivity)
  rw [sq, ← mul_assoc]
  gcongr

end RowLink

theorem ring_link :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U f t q n p : ℕ} {R : ℝ} {S : Finset ℕ} {a : ℕ → ℂ},
      Ready x D Q U f t q n p → ValidR x U R → S ⊆ sset x D → (∀ s ∈ S, ‖a s‖ ≤ 1) →
      ‖ringRow x q t n (n-q*f) R S a‖ ≤ M x U / ((Q:ℝ)*D^2) *
        ‖front x D Q U (badPart x f p) p t (shiftPart x f p) q (n/p) R S a‖ +
        (x:ℝ)^(-10:ℝ) := by
  filter_upwards [RowLink.term_bound] with x hx
  intro D Q U f t q n p R S a r hr hS ha
  let z := front x D Q U (badPart x f p) p t (shiftPart x f p) q (n/p) R S a
  let c : ℂ := ((R/((q:ℝ)*D*t):ℝ):ℂ)
  have herr : ‖ringRow x q t n (n-q*f) R S a - c*z‖ ≤ (x:ℝ)^(-10:ℝ) := by
    rw [ringRow, show z = _ from RowLink.front_eq x D Q U f t q n p R S a,
      Finset.mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le_of_le _ ?_).trans (RowLink.error_sum r.cl.toScale t hS)
    intro s hs
    obtain ⟨hne,hmem⟩ := mem_erase.mp hs
    exact hx r hr (hS hmem) hne (ha s hmem)
  refine (norm_le_norm_sub_add _ (c*z)).trans ?_
  rw [add_comm, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (RowLink.scalar_le r hr) (norm_nonneg z)) herr

end Tri

end

/- TriRowSum -/
section

/-! Summing the shifted rows. Each divisor of the shift gives a family that
maps injectively to a stripe and a possible family with a square factor.
The covering need not be disjoint. -/

namespace Tri
open Filter Finset
namespace RowSum

/-- Each row has at least one witness, and multiple witnesses can only increase
the sum since every contribution is nonnegative. -/
private theorem cover {ι : Type} (Z : Finset ι) (P : Finset ℕ)
    (G B : ℕ → ι → Prop) [∀ p, DecidablePred (G p)] [∀ p, DecidablePred (B p)]
    (y : ι → ℝ) (hy : ∀ z, 0 ≤ y z) {c : ℝ}
    (hz : ∀ z ∈ Z, ∃ p ∈ P, G p z ∨ B p z)
    (hg : ∀ p ∈ P, (∑ z ∈ Z.filter (G p), y z) ≤ 2*c)
    (hb : ∀ p ∈ P, (∑ z ∈ Z.filter (B p), y z) ≤ c) :
    (∑ z ∈ Z, y z) ≤ (P.card:ℝ) * (3*c) := by
  let w (z : ι) (p : ℕ) := (if G p z then y z else 0) + (if B p z then y z else 0)
  have hw (z : ι) (p : ℕ) : 0 ≤ w z p := add_nonneg
    (ite_nonneg (hy z) le_rfl) (ite_nonneg (hy z) le_rfl)
  calc
    _ ≤ ∑ z ∈ Z, ∑ p ∈ P, w z p := by
      refine sum_le_sum fun z h => ?_
      obtain ⟨p,hp,hq⟩ := hz z h
      refine le_trans ?_ (single_le_sum (f := w z) (fun i _ => hw z i) hp)
      rcases hq with hq | hq
      · unfold w
        rw [ite_eq_left hq]
        exact le_add_of_nonneg_right (ite_nonneg (hy z) le_rfl)
      · unfold w
        rw [ite_eq_left hq]
        exact le_add_of_nonneg_left (ite_nonneg (hy z) le_rfl)
    _ = ∑ p ∈ P, ∑ z ∈ Z, w z p := sum_comm
    _ ≤ ∑ _p ∈ P, 3*c := by
      refine sum_le_sum fun p hp => ?_
      simp only [w, sum_add_distrib, ← sum_filter]
      linarith only [hg p hp, hb p hp]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {x D Q U f t p : ℕ}

private theorem x_one (h : Scale x D Q U) : (1:ℝ) ≤ x := by
  exact_mod_cast (show 1 ≤ x by have := h.hx; omega)

private theorem error_le (h : Scale x D Q U) (Z : Finset (ℕ × ℕ))
    (hz : Z ⊆ rowSet x Q U f t) : (Z.card:ℝ) * (x:ℝ)^(-10:ℝ) ≤ 1 := by
  classical
  have hcard : Z.card ≤ Q*U := by
    refine (card_le_card (hz.trans (filter_subset _ _))).trans ?_
    rw [card_product]
    refine Nat.mul_le_mul ((card_filter_le _ _).trans ?_) ?_ <;> rw [Nat.card_Ico] <;> omega
  have hu : (Z.card:ℝ) ≤ (x:ℝ)^(10:ℝ) := by
    calc
      _ ≤ (Q:ℝ)*U := by exact_mod_cast hcard
      _ ≤ (x:ℝ)^(0.39832:ℝ) * (x:ℝ)^(0.435:ℝ) :=
        mul_le_mul h.q_upper h.uhi h.u_pos.le (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add h.x_pos]
        exact Real.rpow_le_rpow_of_exponent_le (x_one h) (by norm_num)
  rw [Real.rpow_neg h.x_pos.le, ← div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos h.x_pos _)).mpr hu

private noncomputable def cap (x D U f : ℕ) :=
  (M x U * U / D) * ((extra x f : ℝ) + 1) / (L x)^170

private theorem cap_one (h : Scale x D Q U) (hL : 0 < L x) :
    1 ≤ cap x D U f := by
  have hdu : (D:ℝ) * L x ^ 170 ≤ x := by
    rw [l_pow]
    refine (mul_le_mul_of_nonneg_right h.dhi (by positivity)).trans ?_
    rw [← Real.rpow_add h.x_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (x_one h)
      (by norm_num : (0.151:ℝ) + 0.000001 * (170:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)
  rw [cap,le_div_iff₀ (pow_pos hL _),one_mul,M,div_mul_cancel₀ _ h.u_pos.ne']
  exact ((le_div_iff₀ h.d_pos).mpr ((mul_comm _ _).le.trans hdu)).trans
    (le_mul_of_one_le_right (by positivity) (by simp))

private theorem front_price (h : Scale x D Q U) (hL : 0 < L x) :
    M x U / ((Q:ℝ)*D^2) * ((badPart x f p:ℝ)*Q*U*D / (L x)^170) ≤ cap x D U f := by
  have he : (badPart x f p:ℝ) ≤ (extra x f:ℝ)+1 := by
    unfold badPart
    split <;> simp
  have hq := h.q_pos
  have hd := h.d_pos
  have hm := h.m_pos
  calc
    _ = (M x U*U/D) * (badPart x f p:ℝ) / (L x)^170 := by field_simp
    _ ≤ _ := by unfold cap; gcongr

private theorem total_price (h : Scale x D Q U) (hL : 3 ≤ L x)
    (htau : (f.divisors.card:ℝ) ≤ L x) :
    (f.divisors.card:ℝ) * (3*cap x D U f) ≤
      (M x U * U / D) * ((extra x f:ℝ)+1) / (L x)^145 := by
  have hl : 0 < L x := by linarith
  have hc := cap_one (f := f) h hl
  have h3 : (f.divisors.card:ℝ) * 3 ≤ L x ^ 25 := by
    refine (mul_le_mul htau hL (by norm_num) hl.le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hc)).trans_eq ?_
  unfold cap
  field_simp

/-- On a fixed family, the relation n = p * (n / p) recovers the
original index from its image in the stripe. -/
private theorem sum_ready (h : Scale x D Q U) (hl : 0 < L x) (hfront : FrontAll x D Q U)
    {R : ℝ} (hr : ValidR x U R) {S : Finset ℕ} (hs : S ⊆ sset x D)
    {a : ℕ → ℂ} (ha : ∀ s ∈ S, ‖a s‖ ≤ 1)
    (Z : Finset (ℕ × ℕ)) (hz : ∀ z ∈ Z, Ready x D Q U f t z.1 z.2 p)
    (link : ∀ z ∈ Z, ‖ringRow x z.1 t z.2 (z.2-z.1*f) R S a‖ ≤
      M x U / ((Q:ℝ)*D^2) *
      ‖front x D Q U (badPart x f p) p t (shiftPart x f p) z.1 (z.2/p) R S a‖ +
        (x:ℝ)^(-10:ℝ)) :
    ∑ z ∈ Z, ‖ringRow x z.1 t z.2 (z.2-z.1*f) R S a‖ ≤ 2*cap x D U f := by
  have ho := cap_one (f := f) h hl
  obtain he | ⟨z,hz₀⟩ := Z.eq_empty_or_nonempty
  · rw [he,sum_empty]
    linarith
  let φ (z : ℕ × ℕ) := (z.1,z.2/p)
  let A (z : ℕ × ℕ) := ‖front x D Q U (badPart x f p) p t (shiftPart x f p) z.1 z.2 R S a‖
  have hinj : Set.InjOn φ ↑Z := by
    intro u hu v hv huv
    have h₁ := congr_arg Prod.fst huv
    have h₂ := congr_arg Prod.snd huv
    exact Prod.ext h₁
      ((hz u hu).dn.trans ((congr_arg (p * ·) h₂).trans (hz v hv).dn.symm))
  have hsub : Z.image φ ⊆ stripe Q U p t (shiftPart x f p) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (hz u hu).stripe_mem
  have hh : ∑ u ∈ Z, A (φ u) ≤ (badPart x f p:ℝ)*Q*U*D / (L x)^170 := by
    rw [← sum_image hinj]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans
      (hfront (hz z hz₀).cl hr hs a ha)
  have herr := error_le (f := f) (t := t) h Z (fun u hu => (hz u hu).mem)
  refine (sum_le_sum link).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hh
    (by have := h.m_pos; positivity)).trans (front_price h hl)) (herr.trans ho)

private theorem sum_bad (h : Scale x D Q U) (hl : 1 ≤ L x) :
    (M x U * U / D) / (L x)^200 ≤ cap x D U f := by
  have hm := h.m_pos
  have h₀ : 0 < L x := zero_lt_one.trans_le hl
  have hp : L x ^ 170 ≤ L x ^ 200 := pow_le_pow_right₀ hl (by decide)
  unfold cap
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity))

end RowSum

open RowSum in
theorem row_all :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U →
      FrontAll x D Q U → RowAll x D Q U := by
  classical
  filter_upwards [l_big 3, tau_ten, ring_link, ring_bad] with x hL hτ hl hb
  intro D Q U h hg f t hf hf' ht R hr S hs a ha
  have h₁ : 1 ≤ L x := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hfτ : (f.divisors.card:ℝ) ≤ L x := by
    apply hτ f hf
    refine (hf'.trans h.f_upper).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (x_one h) (by norm_num)
  let G (p : ℕ) (z : ℕ × ℕ) := Ready x D Q U f t z.1 z.2 p
  let B (p : ℕ) (z : ℕ × ℕ) := (x:ℝ)^(0.0676:ℝ) ≤ p ∧ p^2 ∣ z.2
  refine (cover _ f.divisors G B _ (fun _ => norm_nonneg _) ?_ ?_ ?_).trans
    (total_price h hL hfτ)
  · intro z hz
    exact ready_of_mem h hf hf' ht hz
  · intro p _
    exact sum_ready (p := p) h h₀ hg hr hs ha _ (fun _ hz => (mem_filter.mp hz).2)
      (fun _ hz => hl (mem_filter.mp hz).2 hr hs ha)
  · intro p _
    by_cases hp : (x:ℝ)^(0.0676:ℝ) ≤ p
    · have hv := hb (f := f) h ht hp hr hs ha
      simpa only [B, hp, true_and] using hv.trans (sum_bad (f := f) h h₁)
    · simp only [B,hp,false_and,filter_false,sum_empty]
      exact zero_le_one.trans (cap_one h h₀)

end Tri

end
