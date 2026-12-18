import Conjectures.BenGreen.PyjamaDouble.Part001

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)















namespace OMA.Port25

open Complex ComplexConjugate


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussianInt_eq_zero_of_norm_lt_one {x : GaussianInt} (hx : ‖(x : ℂ)‖ < 1) : x = 0 := by
  have h1 : Complex.normSq (x : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have h0 : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _
    nlinarith
  rw [← GaussianInt.intCast_real_norm] at h1
  have h2 : x.norm < 1 := by exact_mod_cast h1
  have h3 : x.norm = 0 := le_antisymm (by omega) (GaussianInt.norm_nonneg x)
  exact GaussianInt.norm_eq_zero.mp h3



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma center_eq {D a b k k' : GaussianInt} {L : ℕ} (hL : 0 < L) {H Q : ℝ} {w : ℂ}
    (hb : (b : ℂ) ≠ 0) (hab : ‖(a : ℂ)‖ = ‖(b : ℂ)‖) (hbQ : ‖(b : ℂ)‖ ≤ Q)
    (hD : 2 * L * H * Q < ‖(D : ℂ)‖)
    (hk : ‖w - (D : ℂ) / L * k‖ ≤ H)
    (hk' : ‖((a : ℂ) / b) * w - (D : ℂ) / L * k'‖ ≤ H) :
    b * k' = a * k := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set X : GaussianInt := a * k - b * k' with hX
  have hXc : (X : ℂ) = (a : ℂ) * k - (b : ℂ) * k' := by
    rw [hX, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
  have hkey : (D : ℂ) / L * X
      = (b : ℂ) * (((a : ℂ) / b) * w - (D : ℂ) / L * k') - (a : ℂ) * (w - (D : ℂ) / L * k) := by
    rw [hXc]
    field_simp
    ring
  have hH : 0 ≤ H := le_trans (norm_nonneg _) hk
  have hbound : ‖(D : ℂ) / L * X‖ ≤ 2 * Q * H := by
    rw [hkey]
    calc ‖(b : ℂ) * (((a : ℂ) / b) * w - (D : ℂ) / L * k') - (a : ℂ) * (w - (D : ℂ) / L * k)‖
        ≤ ‖(b : ℂ) * (((a : ℂ) / b) * w - (D : ℂ) / L * k')‖ + ‖(a : ℂ) * (w - (D : ℂ) / L * k)‖ :=
          norm_sub_le _ _
      _ = ‖(b : ℂ)‖ * ‖((a : ℂ) / b) * w - (D : ℂ) / L * k'‖ + ‖(a : ℂ)‖ * ‖w - (D : ℂ) / L * k‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Q * H + Q * H := by
          rw [hab]
          have hb0 : 0 ≤ ‖(b : ℂ)‖ := norm_nonneg _
          have hQ : 0 ≤ Q := le_trans hb0 hbQ
          gcongr
      _ = 2 * Q * H := by ring
  have hX0 : X = 0 := by
    by_contra hne
    have h1 : 1 ≤ ‖(X : ℂ)‖ := by
      by_contra hlt
      exact hne (gaussianInt_eq_zero_of_norm_lt_one (lt_of_not_ge hlt))
    have hnorm : ‖(D : ℂ) / L * X‖ = ‖(D : ℂ)‖ / L * ‖(X : ℂ)‖ := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
    have hDpos : 0 ≤ ‖(D : ℂ)‖ / L := div_nonneg (norm_nonneg _) hLr.le
    have h2 : ‖(D : ℂ)‖ / L ≤ 2 * Q * H := by
      calc ‖(D : ℂ)‖ / L = ‖(D : ℂ)‖ / L * 1 := by ring
        _ ≤ ‖(D : ℂ)‖ / L * ‖(X : ℂ)‖ := by gcongr
        _ = ‖(D : ℂ) / L * X‖ := hnorm.symm
        _ ≤ 2 * Q * H := hbound
    have h3 : ‖(D : ℂ)‖ ≤ 2 * L * H * Q := by
      rw [div_le_iff₀ hLr] at h2
      linarith
    linarith
  have : a * k - b * k' = 0 := hX0
  exact (sub_eq_zero.mp this).symm


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def nu (L : ℕ) : ℂ :=
  ((1 / (2 * (L : ℝ)) : ℝ) : ℂ) + ((Real.sqrt (1 - 1 / (4 * (L : ℝ) ^ 2)) : ℝ) : ℂ) * I

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma nu_re (L : ℕ) : (nu L).re = 1 / (2 * (L : ℝ)) := by
  simp [nu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma nu_add_conj {L : ℕ} (hL : 0 < L) : nu L + conj (nu L) = 1 / (L : ℂ) := by
  rw [Complex.add_conj, nu_re]
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_nu {L : ℕ} (hL : 0 < L) : ‖nu L‖ = 1 := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs : 0 ≤ 1 - 1 / (4 * (L : ℝ) ^ 2) := by
    have : 1 / (4 * (L : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hre : (nu L).re = 1 / (2 * (L : ℝ)) := by simp [nu]
  have him : (nu L).im = Real.sqrt (1 - 1 / (4 * (L : ℝ) ^ 2)) := by simp [nu]
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hn : Complex.normSq (nu L) = 1 := by
    rw [Complex.normSq_apply, hre, him, Real.mul_self_sqrt hs]
    field_simp
    ring
  rw [Complex.norm_def, hn, Real.sqrt_one]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def endgameSet (Θ : Finset ℂ) (U : Finset (GaussianInt × GaussianInt)) (L : ℕ) :
    Finset ℂ := by
  classical
  exact ((Θ ×ˢ U).image fun x => x.1 * ((x.2.1 : ℂ) / x.2.2) * nu L) ∪
    ((Θ ×ˢ U).image fun x => x.1 * ((x.2.1 : ℂ) / x.2.2) * conj (nu L)) ∪
    (U.image fun p => (p.1 : ℂ) / p.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_endgameSet_le (Θ : Finset ℂ) (U : Finset (GaussianInt × GaussianInt)) (L : ℕ) :
    (endgameSet Θ U L).card ≤ 2 * Θ.card * U.card + U.card := by
  classical
  unfold endgameSet
  calc _ ≤ ((Θ ×ˢ U).image fun x => x.1 * ((x.2.1 : ℂ) / x.2.2) * nu L).card +
          ((Θ ×ˢ U).image fun x => x.1 * ((x.2.1 : ℂ) / x.2.2) * conj (nu L)).card +
          (U.image fun p => (p.1 : ℂ) / p.2).card := by
        refine (Finset.card_union_le _ _).trans ?_
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ (Θ ×ˢ U).card + (Θ ×ˢ U).card + U.card := by
        gcongr <;> exact Finset.card_image_le
    _ = 2 * Θ.card * U.card + U.card := by
        rw [Finset.card_product]
        ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_of_mem_endgameSet {Θ : Finset ℂ} {U : Finset (GaussianInt × GaussianInt)} {L : ℕ}
    (hL : 0 < L) (hΘ : ∀ θ ∈ Θ, ‖θ‖ = 1)
    (hU : ∀ p ∈ U, (p.2 : ℂ) ≠ 0 ∧ ‖(p.1 : ℂ)‖ = ‖(p.2 : ℂ)‖) :
    ∀ v ∈ endgameSet Θ U L, ‖v‖ = 1 := by
  classical
  have hq : ∀ p ∈ U, ‖(p.1 : ℂ) / p.2‖ = 1 := by
    intro p hp
    obtain ⟨hb, hab⟩ := hU p hp
    rw [norm_div, hab, div_self (norm_ne_zero_iff.mpr hb)]
  intro v hv
  unfold endgameSet at hv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hv
  rcases hv with (⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | ⟨p, hp, rfl⟩
  · rw [norm_mul, norm_mul, hΘ _ hx1, hq _ hx2, norm_nu hL]; ring
  · rw [norm_mul, norm_mul, hΘ _ hx1, hq _ hx2, Complex.norm_conj, norm_nu hL]; ring
  · exact hq p hp


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem endgame_cover {ε H Q : ℝ} {L : ℕ} (hL : 0 < L) {D : GaussianInt}
    (Θ : Finset ℂ) (U : Finset (GaussianInt × GaussianInt))
    (hconf : ∀ w : ℂ, (∀ θ ∈ Θ, ¬ InStripe ε θ w) →
      ∃ k : GaussianInt, ‖w - (D : ℂ) / L * k‖ ≤ H)
    (hU : ∀ p ∈ U, (p.2 : ℂ) ≠ 0 ∧ ‖(p.1 : ℂ)‖ = ‖(p.2 : ℂ)‖ ∧ ‖(p.2 : ℂ)‖ ≤ Q)
    (h1 : ((1 : GaussianInt), (1 : GaussianInt)) ∈ U)
    (hcover : ∀ e : ℂ, ‖e‖ ≤ 2 * L * H → ∃ p ∈ U, InStripe ε ((p.1 : ℂ) / p.2) e)
    (hD : 2 * L * H * Q < ‖(D : ℂ)‖) :
    ∀ z : ℂ, ∃ v ∈ endgameSet Θ U L, InStripe ε v z := by
  classical
  intro z
  by_contra hz
  push Not at hz
  have memν : ∀ θ ∈ Θ, ∀ p ∈ U, θ * ((p.1 : ℂ) / p.2) * nu L ∈ endgameSet Θ U L := by
    intro θ hθ p hp
    unfold endgameSet
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(θ, p), Finset.mem_product.mpr ⟨hθ, hp⟩, rfl⟩))
  have memν' : ∀ θ ∈ Θ, ∀ p ∈ U, θ * ((p.1 : ℂ) / p.2) * conj (nu L) ∈ endgameSet Θ U L := by
    intro θ hθ p hp
    unfold endgameSet
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(θ, p), Finset.mem_product.mpr ⟨hθ, hp⟩, rfl⟩))
  have memU : ∀ p ∈ U, ((p.1 : ℂ) / p.2) ∈ endgameSet Θ U L := by
    intro p hp
    unfold endgameSet
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have tr : ∀ θ u v : ℂ, InStripe ε θ (u * v * z) ↔ InStripe ε (θ * u * v) z := by
    intro θ u v
    unfold InStripe
    rw [show θ * (u * v * z) = θ * u * v * z by ring]
  
  have rep : ∀ v : ℂ, (v = nu L ∨ v = conj (nu L)) → ∀ p ∈ U, ∃ k : GaussianInt,
      ‖((p.1 : ℂ) / p.2) * v * z - (D : ℂ) / L * k‖ ≤ H := by
    intro v hv p hp
    apply hconf
    intro θ hθ hs
    rw [tr] at hs
    rcases hv with rfl | rfl
    · exact hz _ (memν θ hθ p hp) hs
    · exact hz _ (memν' θ hθ p hp) hs
  choose! kf hkf using rep
  have one_div_one : ((1 : GaussianInt) : ℂ) / ((1 : GaussianInt) : ℂ) = 1 := by
    rw [GaussianInt.toComplex_one, div_one]
  
  have base : ∀ v : ℂ, (v = nu L ∨ v = conj (nu L)) →
      ‖v * z - (D : ℂ) / L * kf v (1, 1)‖ ≤ H := by
    intro v hv
    have := hkf v hv (1, 1) h1
    simpa [one_div_one] using this
  
  have centre : ∀ v : ℂ, (v = nu L ∨ v = conj (nu L)) → ∀ p ∈ U,
      ((kf v p : GaussianInt) : ℂ) = ((p.1 : ℂ) / p.2) * kf v (1, 1) := by
    intro v hv p hp
    obtain ⟨hb, hab, hbQ⟩ := hU p hp
    have h := center_eq (D := D) (a := p.1) (b := p.2) (k := kf v (1, 1)) (k' := kf v p)
      (w := v * z) hL hb hab hbQ hD (base v hv) (by rw [← mul_assoc]; exact hkf v hv p hp)
    have hc : (p.2 : ℂ) * (kf v p : ℂ) = (p.1 : ℂ) * (kf v (1, 1) : ℂ) := by
      rw [← GaussianInt.toComplex_mul, ← GaussianInt.toComplex_mul, h]
    field_simp
    linear_combination hc
  set kν := kf (nu L) (1, 1)
  set kν' := kf (conj (nu L)) (1, 1)
  set k₀ : GaussianInt := kν + kν'
  
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set e : ℂ := z - (D : ℂ) * k₀ with he
  have he_eq : e = (L : ℂ) * ((nu L * z - (D : ℂ) / L * kν) +
      (conj (nu L) * z - (D : ℂ) / L * kν')) := by
    have h2 : (L : ℂ) * ((nu L * z - (D : ℂ) / L * kν) + (conj (nu L) * z - (D : ℂ) / L * kν'))
        = (L : ℂ) * (nu L + conj (nu L)) * z - (L : ℂ) * ((D : ℂ) / L) * ((kν : ℂ) + kν') := by
      ring
    have hL1 : (L : ℂ) * (1 / (L : ℂ)) = 1 := by field_simp
    have hLD : (L : ℂ) * ((D : ℂ) / L) = D := by field_simp
    rw [h2, nu_add_conj hL, hL1, hLD, he, GaussianInt.toComplex_add]
    ring
  have he_norm : ‖e‖ ≤ 2 * L * H := by
    rw [he_eq, norm_mul, Complex.norm_natCast]
    have h1' := base (nu L) (Or.inl rfl)
    have h2' := base (conj (nu L)) (Or.inr rfl)
    calc (L : ℝ) * ‖(nu L * z - (D : ℂ) / L * kν) + (conj (nu L) * z - (D : ℂ) / L * kν')‖
        ≤ (L : ℝ) * (H + H) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1' h2')
      _ = 2 * L * H := by ring
  obtain ⟨p, hp, m, hm⟩ := hcover e he_norm
  
  set g : GaussianInt := kf (nu L) p + kf (conj (nu L)) p
  have hg : ((p.1 : ℂ) / p.2) * (k₀ : ℂ) = (g : ℂ) := by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_add, centre _ (Or.inl rfl) p hp,
      centre _ (Or.inr rfl) p hp]
    ring
  apply hz _ (memU p hp)
  refine ⟨m + (D * g).re, ?_⟩
  have hz_eq : ((p.1 : ℂ) / p.2) * z = ((p.1 : ℂ) / p.2) * e + ((D * g : GaussianInt) : ℂ) := by
    rw [GaussianInt.toComplex_mul, ← hg, he]
    ring
  rw [hz_eq, Complex.add_re, ← GaussianInt.intCast_re]
  push_cast
  convert hm using 2
  ring

end OMA.Port25
