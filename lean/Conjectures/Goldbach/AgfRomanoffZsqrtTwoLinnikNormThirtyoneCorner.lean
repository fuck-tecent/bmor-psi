import Mathlib

theorem Conjectures.Goldbach.AgfRomanoffZsqrtTwoLinnikNormThirtyoneCorner : (by
  classical
  exact
    let isTPPrime2 : Zsqrtd 2 → Prop := fun p => 0 < p.re ∧ 0 < p.norm ∧ Prime p
    let isTPUnit2 : Zsqrtd 2 → Prop := fun u => 0 < u.re ∧ 0 < u.norm ∧ IsUnit u
    (7 : Zsqrtd 2).re = 7 ∧ (⟨7, 3⟩ : Zsqrtd 2).norm = 31 ∧
    ¬ ∃ p₁ p₂ u : Zsqrtd 2,
      isTPPrime2 p₁ ∧ isTPPrime2 p₂ ∧ isTPUnit2 u ∧
      p₁ + p₂ + u = ⟨7, 3⟩) := by
  intro P U
  refine ⟨by rfl, by rfl, ?_⟩
  rintro ⟨p,q,u,hp,hq,hu,he⟩
  letI : Zsqrtd.Nonsquare 2 := ⟨by
    intro n h
    by_cases hn : n ≤ 1
    · interval_cases n <;> norm_num at h
    · have hm : 2 ≤ n := by omega
      nlinarith⟩
  letI : IsDomain (Zsqrtd 2) := inferInstanceAs (IsDomain (Zsqrtd ((2 : ℕ) : ℤ)))
  have hnunit (u : Zsqrtd 2) (hu : u.re % 2 = 0) : ¬ IsUnit u := by
    intro h
    obtain ⟨v,hv⟩ := h.exists_right_inv
    have he := congrArg Zsqrtd.re hv
    rw [Zsqrtd.re_mul, Zsqrtd.re_one] at he
    have hu' : u.re = 2*(u.re/2) := by omega
    rw [hu'] at he
    ring_nf at he
    omega
  have hpar (x : Zsqrtd 2) (hx : P x) (hr : x.re % 2 = 0) : x.im % 2 = 1 := by
    by_contra! him
    have hfac : x = (⟨0,1⟩ : Zsqrtd 2) * ⟨x.im,x.re/2⟩ := by
      ext <;> simp <;> omega
    rcases hx.2.2.irreducible.isUnit_or_isUnit hfac with hv | hv
    · exact hnunit _ (by change (0 : ℤ) % 2 = 0; decide) hv
    · exact hnunit _ (by change x.im % 2 = 0; omega) hv
  have hmin (x : Zsqrtd 2) (hx : P x) : 2 ≤ x.re ∧ 2 ≤ x.re*x.re-2*x.im*x.im := by
    have h0 := hx.1
    have h1 := hx.2.1
    have h2 : x.norm.natAbs ≠ 1 := fun h => hx.2.2.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
    have h3 : 2 ≤ x.norm := by omega
    rw [Zsqrtd.norm_def] at h3
    refine ⟨?_, h3⟩
    by_contra! hlt
    have heq : x.re = 1 := by omega
    rw [heq] at h3
    nlinarith [sq_nonneg x.im]
  have hmax (x : Zsqrtd 2) (hx : P x) (hr : x.re ≤ 4) : x.im ≤ 1 := by
    obtain ⟨ha,hn⟩ := hmin x hx
    by_contra! hi
    have h2 : 2 ≤ x.im := by omega
    have hb : x.im = 2 := by
      by_contra! hne
      have h3 : 3 ≤ x.im := by omega
      nlinarith
    rw [hb] at hn
    have h4 : x.re = 4 := by
      by_contra! hne
      have h3 : x.re ≤ 3 := by omega
      nlinarith
    have := hpar x hx (by omega)
    omega
  have hre := congrArg Zsqrtd.re he
  have him := congrArg Zsqrtd.im he
  simp only [Zsqrtd.re_add, Zsqrtd.im_add] at hre him
  have hp2 := (hmin p hp).1
  have hq2 := (hmin q hq).1
  have hu0 := hu.1
  have hu1 := hu.2.1
  have hu2 := Zsqrtd.norm_eq_one_iff.mpr hu.2.2
  have hu3 : u.norm = 1 := by omega
  rw [Zsqrtd.norm_def] at hu3
  have hunit (a b : ℤ) (ha : 0 < a) (hb : a ≤ 3) (hn : a*a-2*b*b=1) :
      (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b % 2 = 0) := by
    have hbl : -2 ≤ b := by nlinarith
    have hbu : b ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> norm_num at *
  have hp' := hmax p hp (by omega)
  have hq' := hmax q hq (by omega)
  rcases hunit _ _ hu0 (by omega) hu3 with h|h
  · omega
  · have h1 := hpar p hp (by omega)
    have h2 := hpar q hq (by omega)
    omega
