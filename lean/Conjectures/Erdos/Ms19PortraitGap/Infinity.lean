import Conjectures.Erdos.Ms19PortraitGap.Finite

/-! At a pole of c every bounded orbit has the same radius.
The two partials of a cycle have sizes R^n and R^(n-1) at this radius. -/

namespace Portrait
open IsLocalRing
variable {K : Type} [Field K] {c z p : K} {t n : ℕ}

lemma pole_exists [CharZero K] (ht : Transcendental ℚ c) :
    ∃ O : ValuationSubring K, CharZero (ResidueField O) ∧ 1 < O.valuation c := by
  have hu : Transcendental ℚ c⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨O,hO,h⟩ := origin hu
  refine ⟨O,hO,?_⟩
  rw [map_inv₀,inv_lt_one₀ (O.valuation.pos_iff.mpr ht.ne_zero)] at h
  exact h

lemma val_two (O : ValuationSubring K) [CharZero (ResidueField O)] : O.valuation 2 = 1 := by
  have h : IsUnit (2:O) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat];exact two_ne_zero)
  have e := (O.valuation_eq_one_iff _).mp h
  change O.valuation (O.subtype 2) = 1 at e
  rwa [map_ofNat] at e

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {R : Γ} {x : ℕ → K}

lemma polar_pos (h : Bounded c z) (hc : 1 < v c) : 1 < v z := by
  by_contra! he
  exact hc.not_ge (by rw [← polar_orbit v h hc]; exact pow_le_one₀ zero_le he)

lemma polar_scale (h : Bounded c z) (hc : 1 < v c) (hr : R^2 = v c) (i : ℕ) :
    v (it c z i) = R :=
  (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    ((polar_orbit v (bounded_it h i) hc).trans hr.symm)

lemma polar_mult (h2 : v 2 = 1) (hx : ∀ i, v (x i) = R) (i : ℕ) :
    v (mult x i) = R^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [mult_succ,map_mul,map_mul,h2,hx,one_mul,ih,pow_succ']

lemma polar_drive (h2 : v 2 = 1) (hR : 1 < R) (hx : ∀ i, v (x i) = R)
    (i : ℕ) : v (drive x (i+1)) = R^i := by
  induction i with
  | zero => simp [drive]
  | succ i ih =>
    have he : v (2*x (i+1)*drive x (i+1)) = R^(i+1) := by
      rw [map_mul,map_mul,h2,hx,ih,one_mul,pow_succ']
    rw [drive,v.map_add_eq_of_lt_left (by rw [map_one,he];exact one_lt_pow₀ hR (by omega)),he]

lemma polar_c (h : Marked c z p t n) (hc : 1 < v c) (h2 : v 2 = 1) :
    v (jacC c z p t n) = (v p)^(n+t) := by
  have hr := polar_orbit v h.cycleBound hc
  have hR := polar_pos v h.cycleBound hc
  have x := polar_mult v h2 (polar_scale v h.cycleBound hc hr) n
  have y := polar_mult v h2 (polar_scale v h.bounded hc hr) t
  rw [jacC,map_mul,v.map_sub_eq_of_lt_left (by
    rw [map_one,x];exact one_lt_pow₀ hR h.pos.ne'),x,y,pow_add]

def jacInf (c z p : K) (t n : ℕ) : K :=
  mult (it c z) t * drive (it c p) n / (p*(p+1))

lemma polar_inf (h : Marked c z p t n) (hc : 1 < v c) (h2 : v 2 = 1)
    (hl : 3 ≤ n+t) : v (jacInf c z p t n) = (v p)^(n+t-3) := by
  have hr := polar_orbit v h.cycleBound hc
  have hR := polar_pos v h.cycleBound hc
  have x := polar_drive v h2 hR (polar_scale v h.cycleBound hc hr) (n-1)
  rw [Nat.sub_add_cancel h.pos] at x
  have y := polar_mult v h2 (polar_scale v h.bounded hc hr) t
  rw [jacInf,map_div₀,map_mul,map_mul,v.map_add_eq_of_lt_left (by rwa [map_one]),
    x,y,div_eq_iff (mul_ne_zero (zero_lt_one.trans hR).ne' (zero_lt_one.trans hR).ne'),
    ← pow_two,← pow_add,← pow_add]
  congr 1
  have := h.pos
  omega

lemma polar_unit (h : Bounded c p) (hc : 1 < v c) : v ((p+1)/p) = 1 := by
  have hr := polar_pos v h hc
  rw [map_div₀,v.map_add_eq_of_lt_left (by rwa [map_one]),div_self (zero_lt_one.trans hr).ne']

end

theorem jacC_ne [CharZero K] (ht : Transcendental ℚ c) (h : Marked c z p t n) :
    jacC c z p t n ≠ 0 := by
  obtain ⟨O,hO,hc⟩ := pole_exists ht
  rw [← O.valuation.ne_zero_iff,polar_c O.valuation h hc (val_two O)]
  exact pow_ne_zero _ (zero_lt_one.trans (polar_pos _ h.cycleBound hc)).ne'

end Portrait
