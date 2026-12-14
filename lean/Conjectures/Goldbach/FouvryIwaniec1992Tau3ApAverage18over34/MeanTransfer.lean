import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer

/-!
A common product grid for all moduli. We reuse the endpoint and fringe
estimates of FriedlanderIwaniec1985Tau3Ap58over115.TauBoxes and TauTransfer,
which use the partition in D. R. Heath-Brown, Acta Arith. 47 (1986), §2.
Here only the discrepancy averaged over the moduli is controlled for each
box. We therefore keep the actual boxes until after summation in q.
-/

open private Dwork.Tau.Partition.inside Dwork.Tau.Partition.outside
    Dwork.Tau.Partition.hits_nonneg from
    Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBoxes
open private Dwork.Tau.pay_fringe from
    Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer

noncomputable section
open Finset Dwork.Tau.Partition
namespace Dwork.Tau.Mean

private abbrev Index := ℕ × ℕ × ℕ

private def grid (L : ℕ) := range L ×ˢ (range L ×ˢ range L)

private def full (X : ℕ) (r : ℝ) (t : Index) : Prop :=
  edge r (t.1 + 1) * edge r (t.2.1 + 1) * edge r (t.2.2 + 1) ≤ X

private instance (X : ℕ) (r : ℝ) (t : Index) : Decidable (full X r t) := by
  unfold full
  infer_instance

private def interior (X L : ℕ) (r : ℝ) := (grid L).filter (full X r)

private def core (X L : ℕ) (r : ℝ) (q b : ℕ) : ℝ :=
  ∑ t ∈ interior X L r, N q b (cell r t.1) (cell r t.2.1) (cell r t.2.2)

private def piece (S : Finset ℕ) (r : ℝ) (t : Index) : ℝ :=
  hits S r t.1 t.2.1 t.2.2

private lemma grid_hits {r : ℝ} (hr : 1 ≤ r) {X L : ℕ} (hL : X ≤ edge r L)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ Icc 1 X) :
    (∑ t ∈ grid L, piece S r t) = ∑ n ∈ S, (tau3 n : ℝ) := by
  have hh (n : ℕ) (hn : n ∈ S) : 0 < n ∧ n ≤ edge r L :=
    ⟨(mem_Icc.mp (hS n hn)).1, (mem_Icc.mp (hS n hn)).2.trans hL⟩
  simp only [grid, sum_product, piece]
  exact sum_hits hr L S hh

private lemma core_eq (X L : ℕ) (r : ℝ) (q b : ℕ) :
    core X L r q b = ∑ t ∈ interior X L r, piece (progression X q b) r t := by
  unfold core
  refine sum_congr rfl fun t ht => ?_
  exact (Dwork.Tau.Partition.inside (i := t.1) (j := t.2.1) (k := t.2.2) (r := r) (X := X)
    (mem_filter.mp ht).2 q b).symm

private lemma residual_bounds {r : ℝ} (hr : 1 ≤ r) {X L : ℕ} (hL : X ≤ edge r L)
    (q b : ℕ) :
    0 ≤ APCount X q b - core X L r q b ∧
    APCount X q b - core X L r q b ≤ ∑ n ∈ fringe X q b r, (tau3 n : ℝ) := by
  have hAP : (∑ t ∈ grid L, piece (progression X q b) r t) = APCount X q b :=
    grid_hits hr hL _ (fun _ hn => (mem_filter.mp hn).1)
  have hF := grid_hits hr hL (fringe X q b r)
    (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1)
  have hi : interior X L r ⊆ grid L := filter_subset _ _
  rw [← hAP, core_eq, ← sum_sdiff_eq_sub hi, ← hF]
  have hEq : (∑ t ∈ grid L \ interior X L r, piece (progression X q b) r t) =
      ∑ t ∈ grid L \ interior X L r, piece (fringe X q b r) r t := by
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht
    have h : ¬ full X r t := fun hc => ht2 (mem_filter.mpr ⟨ht1, hc⟩)
    exact Dwork.Tau.Partition.outside hr (i := t.1) (j := t.2.1) (k := t.2.2) (X := X) (lt_of_not_ge h) q b
  rw [hEq]
  exact ⟨sum_nonneg fun _ _ => Dwork.Tau.Partition.hits_nonneg _ _ _ _ _,
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Dwork.Tau.Partition.hits_nonneg _ _ _ _ _)⟩

private lemma dev_error (a : ℤ) {q : ℕ} (hq : 0 < q) {f g : ℕ → ℝ} {B : ℝ}
    (h : ∀ b : ℕ, 0 ≤ f b - g b ∧ f b - g b ≤ B) :
    |dev a q f| ≤ |dev a q g| + B := by
  let U := (range q).filter (fun b : ℕ => q.Coprime b)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hc : U.card = q.totient := (Nat.totient_eq_card_coprime q).symm
  have hu : 0 ≤ (1 / (q.totient : ℝ)) * ∑ b ∈ U, (f b - g b) :=
    mul_nonneg (by positivity) (sum_nonneg fun b _ => (h b).1)
  have hv : (1 / (q.totient : ℝ)) * ∑ b ∈ U, (f b - g b) ≤ B := by
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := U) (fun b _ => (h b).2)) (by positivity : (0:ℝ) ≤ 1 / q.totient)).trans ?_
    rw [sum_const, nsmul_eq_mul, hc, one_div, inv_mul_cancel_left₀ hφ.ne']
  have he : dev a q f - dev a q g = (f (res a q) - g (res a q)) -
      (1 / (q.totient : ℝ)) * ∑ b ∈ U, (f b - g b) := by
    rw [sum_sub_distrib, mul_sub]
    unfold dev U
    ring
  have hdiff : |dev a q f - dev a q g| ≤ B := by
    rw [he, abs_sub_le_iff]
    obtain ⟨h₁,h₂⟩ := h (res a q)
    constructor <;> linarith only [hu,hv,h₁,h₂]
  linarith only [hdiff, abs_sub_abs_le_abs_sub (dev a q f) (dev a q g)]

private lemma dev_sum {ι : Type*} (a : ℤ) (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    dev a q (fun b => ∑ i ∈ s, F i b) = ∑ i ∈ s, dev a q (F i) := by
  unfold dev
  rw [sum_sub_distrib, ← mul_sum, sum_comm (s := (range q).filter (fun b => q.Coprime b))]

private lemma sum_core {a : ℤ} {Q X : ℕ} (L : ℕ) (r : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u U v V w W : ℕ, U * V * W ≤ X →
      (∑ q ∈ mods a Q, err a q u U v V w W) ≤ B) :
    (∑ q ∈ mods a Q, |dev a q (core X L r q)|) ≤ (L : ℝ) ^ 3 * B := by
  let F (q : ℕ) (t : Index) (b : ℕ) := N q b (cell r t.1) (cell r t.2.1) (cell r t.2.2)
  calc
    _ ≤ ∑ q ∈ mods a Q, ∑ t ∈ interior X L r, |dev a q (F q t)| := by
      refine sum_le_sum fun q _ => ?_
      change |dev a q (fun b => ∑ t ∈ interior X L r, F q t b)| ≤ _
      rw [dev_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ interior X L r, B := by
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      exact h (edge r t.1) (edge r (t.1 + 1)) (edge r t.2.1) (edge r (t.2.1 + 1))
        (edge r t.2.2) (edge r (t.2.2 + 1)) (mem_filter.mp ht).2
    _ ≤ ∑ _ ∈ grid L, B := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hB)
    _ = _ := by
      simp only [grid, sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul]
      ring

private lemma harmonic_bound {X Q : ℕ} (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    (a : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ q ∈ mods a Q, (q : ℝ)⁻¹) ≤ (1 + ρ⁻¹) * (X : ℝ) ^ ρ := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log Q := by
      have h := harmonic_le_one_add_log Q
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      exact h
    _ ≤ (X : ℝ) ^ ρ + (X : ℝ) ^ ρ / ρ :=
      (add_le_add (Real.one_le_rpow hx hρ.le)
        ((Real.log_le_log hq (by exact_mod_cast hQX : (Q : ℝ) ≤ X)).trans
          (Real.log_le_rpow_div (by positivity) hρ)))
    _ = _ := by ring

private lemma sum_boundary {X Q : ℕ} (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    (a : ℤ) {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D) :
    (∑ q ∈ mods a Q, 8 * D * ((X : ℝ) / q) * (X : ℝ) ^ (-(η / 2))) ≤
      8 * D * (1 + (η / 4)⁻¹) * (X : ℝ) ^ (1 - η / 4) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ = (8 * D * X * (X : ℝ) ^ (-(η / 2))) * ∑ q ∈ mods a Q, (q : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ (8 * D * X * (X : ℝ) ^ (-(η / 2))) * ((1 + (η / 4)⁻¹) * (X : ℝ) ^ (η / 4)) :=
      mul_le_mul_of_nonneg_left (harmonic_bound hX hQ hQX a (by positivity)) (by positivity)
    _ = _ := by
      rw [show 1 - η / 4 = 1 + -(η / 2) + η / 4 by ring,
          Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
      ring

private lemma pay_core {X L : ℕ} {C σ η : ℝ}
    (hX : 1 ≤ X) (hC : 0 < C) (hη : 0 < η) (hs : 8 * η = σ)
    (hL : (L : ℝ) ≤ (2 / η + 2) * (X : ℝ) ^ (2 * η)) :
    (L : ℝ) ^ 3 * (C * (X : ℝ) ^ (1 - σ)) ≤
      (2 / η + 2) ^ 3 * C * (X : ℝ) ^ (1 - η / 4) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  calc
    _ ≤ ((2 / η + 2) * (X : ℝ) ^ (2 * η)) ^ 3 * (C * (X : ℝ) ^ (1 - σ)) := by gcongr
    _ = (2 / η + 2) ^ 3 * C * (X : ℝ) ^ (2 * η * (3 : ℕ) + (1 - σ)) := by
      rw [Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith

/-- A saving averaged over moduli on all full boxes suffices for the
hyperbolic region. The grid ratio is independent of the modulus. -/
theorem meanAP_of_box {a : ℤ} {θ σ : ℝ} (hθ : θ ≤ 3 / 4) (hs : 0 < σ)
    (hs' : σ ≤ 1 / 8) (h : MeanBox a θ σ) : MeanAP a θ (σ / 32) := by
  obtain ⟨C,hC,hbox⟩ := h
  let η := σ / 8
  have he : 8 * η = σ := by unfold η; ring
  have he0 : 0 < η := by unfold η; positivity
  have he1 : η ≤ 1 / 4 := by linarith
  obtain ⟨D,hD,hd⟩ := tau3_le_rpow (η / 2) (by positivity)
  refine ⟨(2 / η + 2) ^ 3 * C + 8 * D * (1 + (η / 4)⁻¹), by positivity, ?_⟩
  intro X Q hX hQ hQX
  have hx : 1 ≤ X := by omega
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hQ3 := hQX.trans (Real.rpow_le_rpow_of_exponent_le hx' hθ)
  have hQN : Q ≤ X := by
    have ht := hQ3.trans (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (3:ℝ) / 4 ≤ 1))
    rw [Real.rpow_one] at ht
    exact_mod_cast ht
  let r := 1 + (X : ℝ) ^ (-η)
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  obtain ⟨L,hL,hcost⟩ := cover hx he0
  have hi := sum_core (a := a) (X := X) (Q := Q) L r (B := C * (X : ℝ) ^ (1 - σ))
    (by positivity) (fun u U v V w W hprod => hbox X Q u U v V w W hX hQ hQX hprod)
  calc
    _ ≤ ∑ q ∈ mods a Q, (|dev a q (core X L r q)| +
        8 * D * ((X : ℝ) / q) * (X : ℝ) ^ (-(η / 2))) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
      have hqX := (show (q : ℝ) ≤ Q by exact_mod_cast h2).trans hQ3
      refine dev_error a h1 fun b => ?_
      have hh := residual_bounds hr hL q b
      exact ⟨hh.1, hh.2.trans (Dwork.Tau.pay_fringe hx h1 hqX he0 he1 hD hd b)⟩
    _ ≤ _ := by
      rw [sum_add_distrib, show σ / 32 = η / 4 by unfold η; ring]
      refine (add_le_add (hi.trans (pay_core hx hC he0 he hcost))
        (sum_boundary hx hQ hQN a he0 hD)).trans_eq ?_
      ring

end Dwork.Tau.Mean
