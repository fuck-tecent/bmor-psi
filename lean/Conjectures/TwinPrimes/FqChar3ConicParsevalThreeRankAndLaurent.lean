import Mathlib

/- Characteristic three, conic rank and the ray variance estimate.
   Mathematical source: nap, 429349613/fq-char3-two-point-chowla at 8d2c9e4,
   section 4, Proposition 4.2 and Corollary 4.3.
   Adapted from the following verified Conjectures.TwinPrimes modules in
   CGandGameEngineLearner/goldbach-proofs at fe82f9f0f9298162868fbf12a70162b802813309:
   F3ConicParsevalThreeRankAndLaurent by kamyururi, ab53bfaad,
   FqChar3ConicDerivativeSurjectivityAndPellet by caot0115, 70ae1abb9,
   F3ConicL2ReductionAndMainTheorem by irosphis, 8e1e2b51a.
   The rank argument uses two blocks of four-corner polarizations. To treat
   extension fields, the Fourier support argument separates a ray difference
   from the image of the largest linear subspace killed by a character. -/

namespace ConicRankFqR02

namespace Rank
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [DecidableEq K] in
lemma q_lower : 3 ≤ Fintype.card K := by
  simpa only [ZMod.card] using Fintype.card_le_of_injective _ (ZMod.castHom_injective (n := 3) K)

def poly (n : ℕ) (c : Fin n → K) : (Polynomial K) := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
def mono (n : ℕ) (c : Fin n → K) : (Polynomial K) := X ^ n + poly n c
def box (n : ℕ) : Finset (Polynomial K) := univ.image (poly n)
def mons (n : ℕ) : Finset (Polynomial K) := univ.image (mono n)

omit [Fintype K] [DecidableEq K] in
theorem three : (3 : (Polynomial K)) = 0 := by
  simpa using (CharP.cast_eq_zero (Polynomial K) 3)

theorem two : (2 : (Polynomial K)) ≠ 0 := by
  intro h
  have he : (1 : (Polynomial K)) = 0 := by linear_combination (three (K := K)) - h
  exact one_ne_zero he

omit [Fintype K] [DecidableEq K] in
theorem dcube (u : (Polynomial K)) : derivative (u ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K 3, map_zero, zero_mul, zero_mul]

omit [Fintype K] [DecidableEq K] in
theorem cube_inj : Function.Injective (fun u : (Polynomial K) => u ^ 3) :=
  frobenius_inj (Polynomial K) 3

omit [Fintype K] [DecidableEq K] in
theorem cube_sub (u v : (Polynomial K)) : (u - v) ^ 3 = u ^ 3 - v ^ 3 :=
  sub_pow_char u v

omit [Fintype K] [CharP K 3] in
theorem poly_ofFn (n : ℕ) (c : Fin n → K) : poly n c = ofFn n c := by
  simp only [poly, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

theorem poly_inj (n : ℕ) : Function.Injective (poly (K := K) n) := by
  intro c d h
  rw [poly_ofFn, poly_ofFn] at h
  exact injective_ofFn n h

theorem mono_inj (n : ℕ) : Function.Injective (mono (K := K) n) :=
  fun _ _ h => poly_inj n (add_left_cancel h)

omit [Field K] [DecidableEq K] [CharP K 3] in
theorem card_vec (n : ℕ) : Fintype.card (Fin n → K) = (Fintype.card K) ^ n := by
  simp

theorem card_box (n : ℕ) : (box (K := K) n).card = (Fintype.card K) ^ n := by
  rw [box, card_image_of_injective _ (poly_inj n), card_univ, card_vec]

theorem card_mons (n : ℕ) : (mons (K := K) n).card = (Fintype.card K) ^ n := by
  rw [mons, card_image_of_injective _ (mono_inj n), card_univ, card_vec]

theorem deg_poly {n : ℕ} (c : Fin n → K) : (poly n c).degree < n := by
  rw [poly_ofFn]
  exact ofFn_degree_lt _

theorem mem_box {n : ℕ} {u : (Polynomial K)} : u ∈ box (K := K) n ↔ u.degree < n := by
  rw [box, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact deg_poly c
  · intro h
    refine ⟨toFn n u, mem_univ _, ?_⟩
    rw [poly_ofFn]
    by_cases hu : u = 0
    · simp [hu]
    exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hu).mpr h)

theorem deg_box {n : ℕ} {u : (Polynomial K)} (hn : 0 < n) (h : u ∈ box (K := K) n) : u.natDegree < n := by
  by_cases hu : u = 0
  · simpa [hu] using hn
  exact (natDegree_lt_iff_degree_lt hu).mpr (mem_box.mp h)

theorem box_of_deg {n : ℕ} {u : (Polynomial K)} (h : u.natDegree < n) : u ∈ box (K := K) n := by
  apply mem_box.mpr
  by_cases hu : u = 0
  · simp [hu]
  exact (natDegree_lt_iff_degree_lt hu).mp h

theorem box_add {n : ℕ} {u v : (Polynomial K)} (hu : u ∈ box (K := K) n) (hv : v ∈ box (K := K) n) :
    u + v ∈ box (K := K) n :=
  mem_box.mpr <| (degree_add_le _ _).trans_lt (max_lt (mem_box.mp hu) (mem_box.mp hv))

theorem box_sub {n : ℕ} {u v : (Polynomial K)} (hu : u ∈ box (K := K) n) (hv : v ∈ box (K := K) n) :
    u - v ∈ box (K := K) n :=
  mem_box.mpr <| (degree_sub_le _ _).trans_lt (max_lt (mem_box.mp hu) (mem_box.mp hv))

theorem box_mono {a b : ℕ} (h : a ≤ b) : box (K := K) a ⊆ box (K := K) b := by
  intro u hu
  exact mem_box.mpr ((mem_box.mp hu).trans_le (by exact_mod_cast h))

theorem monic_mono {n : ℕ} (c : Fin n → K) : (mono n c).Monic :=
  monic_X_pow_add (deg_poly c)

theorem deg_mono {n : ℕ} (c : Fin n → K) : (mono n c).natDegree = n := by
  have hd : (poly n c).degree < (X ^ n : (Polynomial K)).degree := by
    rw [degree_X_pow]
    exact deg_poly c
  exact (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hd)).trans
    (natDegree_X_pow n)

theorem mem_mons {n : ℕ} {u : (Polynomial K)} : u ∈ mons (K := K) n ↔ u.Monic ∧ u.natDegree = n := by
  rw [mons, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact ⟨monic_mono c, deg_mono c⟩
  · rintro ⟨hm, rfl⟩
    have hv : u - X ^ u.natDegree ∈ box (K := K) u.natDegree := by
      apply mem_box.mpr
      rw [← degree_eq_natDegree hm.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hm.ne_zero]) hm.ne_zero
        (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
    obtain ⟨c, _, hc⟩ := mem_image.mp hv
    refine ⟨c, mem_univ _, ?_⟩
    rw [mono, hc, add_sub_cancel]

theorem mons_add {n : ℕ} {u v : (Polynomial K)} (hu : u ∈ mons (K := K) n) (hv : v ∈ box (K := K) n) :
    u + v ∈ mons (K := K) n := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hu
  have h : poly n c + v ∈ box (K := K) n := box_add (mem_box.mpr (deg_poly c)) hv
  obtain ⟨d, _, hd⟩ := mem_image.mp h
  exact mem_image.mpr ⟨d, mem_univ d, by rw [mono, hd, mono, add_assoc]⟩

theorem det_zero_aux (a b c : (Polynomial K)) (h : X ^ 2 * a ^ 3 + X * b ^ 3 + c ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd := congrArg derivative h
  simp only [map_add, derivative_mul, derivative_X_pow, derivative_X, dcube, map_zero,
    mul_zero, add_zero, one_mul] at hd
  norm_num [C_ofNat] at hd
  have hd' := congrArg derivative hd
  simp only [map_add, derivative_mul, derivative_X, derivative_ofNat, dcube, map_zero,
    mul_zero, zero_mul, zero_add, add_zero, mul_one] at hd'
  have ha := pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp ((mul_eq_zero.mp hd').resolve_left (two (K := K)))
  subst a
  simp at hd
  subst b
  simp at h
  exact ⟨rfl, rfl, h⟩

theorem rank_det (w₀ w₁ w₂ u₀ u₁ u₂ : (Polynomial K)) :
    let S : (Polynomial K) := X;
    let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
      ![![w₀, w₁, w₂], ![w₁, w₂, S * w₀], ![w₂, S * w₀, S * w₁]];
    (Matrix.det M = -(S ^ 2 * w₀ ^ 3 + S * w₁ ^ 3 + w₂ ^ 3)) ∧
    (Matrix.det M = 0 ↔ w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0) ∧
    (let tau : (Polynomial K) := u₀.comp (X ^ 3) + X * u₁.comp (X ^ 3) + X ^ 2 * u₂.comp (X ^ 3);
     let A₀ : (Polynomial K) := u₀ ^ 2 + 2 * S * u₁ * u₂;
     let A₁ : (Polynomial K) := 2 * u₀ * u₁ + S * u₂ ^ 2;
     let A₂ : (Polynomial K) := u₁ ^ 2 + 2 * u₀ * u₂;
     tau ^ 2 = A₀.comp (X ^ 3) + X * A₁.comp (X ^ 3) + X ^ 2 * A₂.comp (X ^ 3)) := by
  dsimp only
  have hd : Matrix.det ![![w₀,w₁,w₂], ![w₁,w₂,X*w₀], ![w₂,X*w₀,X*w₁]] =
      -(X ^ 2 * w₀ ^ 3 + X * w₁ ^ 3 + w₂ ^ 3) := by
    refine Eq.trans (Matrix.det_fin_three (R := Polynomial K) ![![w₀,w₁,w₂], ![w₁,w₂,X*w₀], ![w₂,X*w₀,X*w₁]]) ?_
    change w₀*w₂*(X*w₁) - w₀*(X*w₀)*(X*w₀) - w₁*w₁*(X*w₁) +
      w₁*(X*w₀)*w₂ + w₂*w₁*(X*w₀) - w₂*w₂*w₂ = _
    linear_combination X * w₀ * w₁ * w₂ * (three (K := K))
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, neg_eq_zero]
    refine ⟨det_zero_aux _ _ _, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    simp
  · simp only [add_comp, pow_comp, mul_comp, X_comp, ofNat_comp]
    ring

-- For the local bound slide the conic along a direction with unit quadratic term. A prime-power root pair gives two possible congruence classes; there cannot be three distinct roots in a short box.

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem split_pow_aux {p : (Polynomial K)} (hp : Prime p) (l k : ℕ) {a b : (Polynomial K)}
    (h : p ^ (l + k) ∣ a * b) : p ^ (k + 1) ∣ a ∨ p ^ l ∣ b := by
  induction k generalizing a with
  | zero =>
    by_cases hpa : p ∣ a
    · exact Or.inl (by simpa)
    exact Or.inr (hp.pow_dvd_of_dvd_mul_left l hpa (by simpa using h))
  | succ k ih =>
    by_cases hpa : p ∣ a
    · obtain ⟨a, rfl⟩ := hpa
      rw [← Nat.add_assoc, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      rcases ih h with h'|h'
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left p h')
      exact Or.inr h'
    exact Or.inr (hp.pow_dvd_of_dvd_mul_left l hpa
      ((pow_dvd_pow p (Nat.le_add_right _ _)).trans h))

theorem split_pow {p a b : (Polynomial K)} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (h : p ^ e ∣ a * b) : p ^ ((e+1)/2) ∣ a ∨ p ^ ((e+1)/2) ∣ b := by
  let l := (e + 1) / 2
  have ht := split_pow_aux hp l (l - 1) ((pow_dvd_pow p
    (show l + (l-1) ≤ e from by dsimp [l]; omega)).trans h)
  rw [Nat.sub_add_cancel (by dsimp [l]; omega : 1 ≤ l)] at ht
  exact ht

theorem nondiv_box {p x y : (Polynomial K)} {k : ℕ} (hx : x ∈ box (K := K) (k * p.natDegree))
    (hy : y ∈ box (K := K) (k * p.natDegree)) (hxy : x ≠ y) : ¬p ^ k ∣ x - y := by
  intro hd
  have he := natDegree_le_of_dvd hd (sub_ne_zero.mpr hxy)
  rw [natDegree_pow] at he
  exact (not_lt.mpr he)
    ((natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hxy)).mpr (mem_box.mp (box_sub hx hy)))

theorem quad_separate {p A B D x y : (Polynomial K)} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (hx : x ∈ box (K := K) (((e+1)/2) * p.natDegree))
    (hy : y ∈ box (K := K) (((e+1)/2) * p.natDegree))
    (hxy : x ≠ y) (hxq : p ^ e ∣ A*x^2+B*x+D) (hyq : p ^ e ∣ A*y^2+B*y+D) :
    p ^ ((e+1)/2) ∣ A*(x+y)+B := by
  have hd : p ^ e ∣ (x-y)*(A*(x+y)+B) := by
    rw [show (x-y)*(A*(x+y)+B) = A*x^2+B*x+D - (A*y^2+B*y+D) by ring]
    exact dvd_sub hxq hyq
  exact (split_pow hp he hd).resolve_left (nondiv_box hx hy hxy)

theorem quad_three {p A B D x y z : (Polynomial K)} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (ha : ¬p ∣ A)
    (hx : x ∈ box (K := K) (((e+1)/2) * p.natDegree))
    (hy : y ∈ box (K := K) (((e+1)/2) * p.natDegree))
    (hz : z ∈ box (K := K) (((e+1)/2) * p.natDegree))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxq : p ^ e ∣ A*x^2+B*x+D) (hyq : p ^ e ∣ A*y^2+B*y+D)
    (hzq : p ^ e ∣ A*z^2+B*z+D) : False := by
  have hd := dvd_sub (quad_separate hp he hx hy hxy hxq hyq)
    (quad_separate hp he hx hz hxz hxq hzq)
  rw [show A*(x+y)+B - (A*(x+z)+B) = A*(y-z) by ring] at hd
  exact nondiv_box hy hz hyz (hp.pow_dvd_of_dvd_mul_left _ ha hd)

def Q (P : (Polynomial K × Polynomial K × Polynomial K)) (u : (Polynomial K × Polynomial K × Polynomial K)) : (Polynomial K) :=
  P.1 * (u.1 ^ 2 + 2 * X * u.2.1 * u.2.2) +
  P.2.1 * (2 * u.1 * u.2.1 + X * u.2.2 ^ 2) +
  P.2.2 * (u.2.1 ^ 2 + 2 * u.1 * u.2.2)

theorem dir_exists {p : (Polynomial K)} {P : (Polynomial K × Polynomial K × Polynomial K)} (hp : Prime p)
    (h : ¬p ∣ P.1 ∨ ¬p ∣ P.2.1 ∨ ¬p ∣ P.2.2) :
    ∃ a b : (Polynomial K), (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ ¬p ∣ Q P (a, b, 0) := by
  by_cases h1 : p ∣ P.1
  · by_cases h2 : p ∣ P.2.2
    · have hn : ¬p ∣ P.2.1 := (h.resolve_left (not_not.mpr h1)).resolve_right
        (not_not.mpr h2)
      refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
      intro hd
      have hd' : p ∣ 2 * P.2.1 := by
        rw [show 2 * P.2.1 = Q P (1,1,0) - P.1 - P.2.2 by dsimp [Q]; ring]
        exact dvd_sub (dvd_sub hd h1) h2
      have ht := (hp.dvd_or_dvd hd').resolve_right hn
      have hunit : p ∣ (1 : (Polynomial K)) := by
        rw [show (1 : (Polynomial K)) = -2 by linear_combination (three (K := K))]
        exact dvd_neg.mpr ht
      exact hp.not_isUnit (isUnit_of_dvd_one hunit)
    exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa [Q]⟩
  exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa [Q]⟩

def shift (a b : (Polynomial K)) (s : (Polynomial K × Polynomial K × Polynomial K) × (Polynomial K)) : (Polynomial K × Polynomial K × Polynomial K) :=
  (s.1.1 + a*s.2, s.1.2.1 + b*s.2, s.1.2.2)

def B (P v : (Polynomial K × Polynomial K × Polynomial K)) (a b : (Polynomial K)) : (Polynomial K) :=
  -2 * (P.1 * (v.1*a + X*b*v.2.2) + P.2.1 * (v.1*b + v.2.1*a) +
      P.2.2 * (v.2.1*b + a*v.2.2))

set_option maxHeartbeats 800000 in
omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem Q_shift (P : (Polynomial K × Polynomial K × Polynomial K)) (a b : (Polynomial K)) (s : (Polynomial K × Polynomial K × Polynomial K) × (Polynomial K)) {v : (Polynomial K × Polynomial K × Polynomial K)} (hs : shift a b s = v) :
    Q P s.1 = Q P (a,b,0) * s.2^2 + B P v a b * s.2 + Q P v := by
  subst v
  dsimp [Q, shift, B]
  ring

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem shift_inj {a b : (Polynomial K)} {s t : (Polynomial K × Polynomial K × Polynomial K) × (Polynomial K)} (h : shift a b s = shift a b t)
    (hne : s ≠ t) : s.2 ≠ t.2 := by
  intro hst
  simp only [shift, hst, Prod.mk.injEq, add_left_inj] at h
  exact hne (Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) hst)

def cubeBox (d : ℕ) : Finset (Polynomial K × Polynomial K × Polynomial K) := box d ×ˢ box d ×ˢ box d

theorem card_cubeBox (d : ℕ) : (cubeBox (K := K) d).card = (Fintype.card K) ^ (3*d) := by
  rw [cubeBox, card_product, card_product, card_box, ← pow_add, ← pow_add]
  congr 1
  omega

theorem shift_mem {a b : (Polynomial K)} {s : (Polynomial K × Polynomial K × Polynomial K) × (Polynomial K)} {d k : ℕ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hk : k ≤ d)
    (hs : s.1 ∈ cubeBox (K := K) d) (hx : s.2 ∈ box (K := K) k) :
    shift a b s ∈ cubeBox (K := K) d := by
  have h1 := box_mono hk hx
  simp only [cubeBox, mem_product, shift] at hs ⊢
  refine ⟨?_, ?_, hs.2.2⟩
  · rcases ha with rfl|rfl
    · simpa using hs.1
    simpa using box_add hs.1 h1
  · rcases hb with rfl|rfl
    · simpa using hs.2.1
    simpa using box_add hs.2.1 h1

set_option maxHeartbeats 600000 in
theorem conic_count {p : (Polynomial K)} {P : (Polynomial K × Polynomial K × Polynomial K)} {e : ℕ} (hp : Prime p) (he : 1 ≤ e)
    (hP : ¬p ∣ P.1 ∨ ¬p ∣ P.2.1 ∨ ¬p ∣ P.2.2) :
    let d := e * p.natDegree
    let k := ((e+1)/2) * p.natDegree
    (@Finset.filter (Polynomial K × Polynomial K × Polynomial K) (fun u => p ^ e ∣ Q P u) (Classical.decPred _) (cubeBox (K := K) d)).card ≤ 2 * (Fintype.card K) ^ (3*d-k) := by
  classical
  intro d k
  obtain ⟨a, b, ha, hb, hab⟩ := dir_exists hp hP
  have hk : k ≤ d := Nat.mul_le_mul_right _ (show (e+1)/2 ≤ e by omega)
  let S := (cubeBox (K := K) d).filter (fun u => p ^ e ∣ Q P u)
  have maps : ∀ s ∈ S ×ˢ box (K := K) k, shift a b s ∈ cubeBox (K := K) d := by
    intro s hs
    obtain ⟨hu, hx⟩ := mem_product.mp hs
    exact shift_mem ha hb hk (mem_filter.mp hu).1 hx
  have hbd : (S ×ˢ box (K := K) k).card ≤ (cubeBox (K := K) d).card * 2 := by
    by_contra! hi
    obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps hi
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hv
    simp only [S, mem_filter, mem_product] at hx hy hz
    have h1 := hx.1.1.2
    have h2 := hy.1.1.2
    have h3 := hz.1.1.2
    rw [Q_shift P a b x hx.2] at h1
    rw [Q_shift P a b y hy.2] at h2
    rw [Q_shift P a b z hz.2] at h3
    exact quad_three hp he hab hx.1.2 hy.1.2 hz.1.2
      (shift_inj (hx.2.trans hy.2.symm) hxy)
      (shift_inj (hx.2.trans hz.2.symm) hxz)
      (shift_inj (hy.2.trans hz.2.symm) hyz) h1 h2 h3
  rw [card_product, card_box, card_cubeBox] at hbd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (Fintype.card K) ^ k by positivity)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : k ≤ 3*d), mul_comm 2]
  exact hbd

theorem conic_final (p P₀ P₁ P₂ : (Polynomial K)) (e : ℕ)
    (_hm : p.Monic) (hp : Irreducible p) (he : 1 ≤ e)
    (hP : ¬p ∣ P₀ ∨ ¬p ∣ P₁ ∨ ¬p ∣ P₂) :
    let d := e * p.natDegree
    let k := ((e+1)/2) * p.natDegree
    (@Finset.filter ((Fin d → K) × (Fin d → K) × (Fin d → K))
      (fun u => p ^ e ∣ Q (P₀,P₁,P₂) (poly d u.1, poly d u.2.1, poly d u.2.2))
      (Classical.decPred _) univ).card ≤ 2 * (Fintype.card K) ^ (3*d-k) := by
  classical
  intro d k
  refine le_trans ?_ (conic_count (P := (P₀,P₁,P₂)) hp.prime he hP)
  apply card_le_card_of_injOn
    (fun u => (poly d u.1, poly d u.2.1, poly d u.2.2))
  · intro u hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_box.mpr (deg_poly _),
      mem_product.mpr ⟨mem_box.mpr (deg_poly _), mem_box.mpr (deg_poly _)⟩⟩,
      (mem_filter.mp hu).2⟩
  · intro u _ v _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (poly_inj _ h.1) (Prod.ext (poly_inj _ h.2.1) (poly_inj _ h.2.2))

-- The squarefree denominator costs at most a factor of two, by a union bound over nonconstant monic square divisors.

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem norm_dvd (u : (Polynomial K)) (hu : u ≠ 0) : u * C u.leadingCoeff⁻¹ ∣ u :=
  (dvd_mul_leadingCoeff_inv hu).mp (dvd_refl _)

def star (c : ℕ) : (Polynomial K) :=
  (range (c+1)).lcm (fun d => (univ : Finset (Fin d → K)).lcm
    (fun v => (mono d v)^3))

theorem cube_dvd_star {c : ℕ} {u : (Polynomial K)} (h : u.natDegree ≤ c) (hu : u ≠ 0) :
    u ^ 3 ∣ star (K := K) c := by
  let d := u.natDegree
  have hm : u * C u.leadingCoeff⁻¹ ∈ mons (K := K) d :=
    mem_mons.mpr ⟨monic_mul_leadingCoeff_inv hu, natDegree_mul_leadingCoeff_self_inv _⟩
  obtain ⟨v, hv, he⟩ := mem_image.mp hm
  have hd : u ^ 3 ∣ mono d v ^ 3 := by
    rw [he]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  apply hd.trans
  apply dvd_trans (dvd_lcm (f := fun x => mono d x ^ 3) hv)
  exact dvd_lcm (f := fun n => (univ : Finset (Fin n → K)).lcm
    (fun x => mono n x ^ 3)) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem sq_decomp {r : ℕ} {u : (Polynomial K)} (hu : u ∈ mons (K := K) r) (hs : ¬Squarefree u) :
    ∃ i ∈ range (r/2), ∃ v ∈ mons (K := K) (i+1), ∃ w ∈ mons (K := K) (r-2*(i+1)), v ^ 2 * w = u := by
  obtain ⟨hm, hd⟩ := mem_mons.mp hu
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨p, hdv, hp⟩ := hs
  have hp0 : p ≠ 0 := by
    intro he
    simp [he, hm.ne_zero] at hdv
  have hpos : 0 < p.natDegree := by
    by_contra! hn
    exact hp (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hp0, Nat.eq_zero_of_le_zero hn, Nat.cast_zero]))
  let q := p * C p.leadingCoeff⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp0
  have hqdeg : q.natDegree = p.natDegree := natDegree_mul_leadingCoeff_self_inv _
  have hqdiv : q ^ 2 ∣ u :=
    (pow_dvd_pow_of_dvd (norm_dvd p hp0) 2).trans (by simpa only [pow_two] using hdv)
  obtain ⟨w, hw⟩ := hqdiv
  have hwmon : w.Monic := (hq.pow 2).of_mul_monic_left (show (q^2 * w).Monic by rwa [← hw])
  rw [hw, (hq.pow 2).natDegree_mul hwmon, hq.natDegree_pow, hqdeg] at hd
  exact ⟨p.natDegree-1, mem_range.mpr (by omega), q, mem_mons.mpr ⟨hq, by omega⟩,
    w, mem_mons.mpr ⟨hwmon, by omega⟩, hw.symm⟩

theorem sq_sum (q n a : ℕ) (hq : 3 ≤ q) (ha : a ≤ n) :
    2 * (∑ i ∈ range a, q ^ (n-(i+1))) + q ^ (n-a) ≤ q ^ n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have ht := ih (by omega)
    rw [show n-a = n-(a+1)+1 by omega, pow_succ] at ht
    have hmul := Nat.mul_le_mul_left (q ^ (n-(a+1))) hq
    omega

def good (r : ℕ) : Finset (Polynomial K) :=
  @Finset.filter (Polynomial K) Squarefree (Classical.decPred _) (mons (K := K) r)

theorem good_card (r : ℕ) : (Fintype.card K) ^ r ≤ 2 * (good (K := K) r).card := by
  classical
  let bad := (mons (K := K) r).filter (fun u => ¬Squarefree u)
  let D := fun i => (mons (K := K) (i+1) ×ˢ mons (K := K) (r-2*(i+1))).image
    (fun p => p.1 ^ 2 * p.2)
  have hinc : bad ⊆ (range (r/2)).biUnion D := by
    intro u hu
    obtain ⟨hm, hs⟩ := mem_filter.mp hu
    obtain ⟨i, hi, v, hv, w, hw, h⟩ := sq_decomp hm hs
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr
      ⟨(v,w), mem_product.mpr ⟨hv,hw⟩, h⟩⟩
  have hbound : bad.card ≤ ∑ i ∈ range (r/2), (Fintype.card K) ^ (r-(i+1)) := by
    apply (card_le_card hinc).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hi
    apply card_image_le.trans
    rw [card_product, card_mons, card_mons, ← pow_add]
    rw [show i+1+(r-2*(i+1)) = r-(i+1) by have := mem_range.mp hi; omega]
  have ht : (good (K := K) r).card + bad.card = (Fintype.card K) ^ r := by
    rw [← card_mons (K := K) r]
    exact card_filter_add_card_filter_not Squarefree
  have ht' := sq_sum _ r (r/2) (q_lower (K := K)) (by omega)
  have H : 2 * bad.card ≤ (Fintype.card K) ^ r :=
    (Nat.mul_le_mul_left 2 hbound).trans ((Nat.le_add_right _ _).trans ht')
  omega

def omegaSet (r : ℕ) : Finset (Fin r → K) :=
  @Finset.filter (Fin r → K) (fun c => Squarefree (mono r c)) (Classical.decPred _) univ

theorem omega_card (r : ℕ) : (Fintype.card K) ^ r ≤ 2 * (omegaSet (K := K) r).card := by
  classical
  apply (good_card (K := K) r).trans
  apply Nat.mul_le_mul_left
  have hinc : good (K := K) r ⊆ (omegaSet (K := K) r).image (mono r) := by
    intro u hu
    obtain ⟨hm,hs⟩ := mem_filter.mp hu
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨c, mem_filter.mpr ⟨hc,hs⟩, rfl⟩
  exact (card_le_card hinc).trans card_image_le

-- An antiderivative is X U + X^2 U′. The squarefree modulus has bijective Frobenius, so we can correct the antiderivative by a cube.

theorem cube_mod {r : ℕ} {π : (Polynomial K)} (hπ : π ∈ mons (K := K) r) (hs : Squarefree π) (w : (Polynomial K)) :
    ∃ t ∈ box (K := K) r, π ∣ w - t^3 := by
  obtain ⟨hm, hd⟩ := mem_mons.mp hπ
  have hlow (u : (Polynomial K)) : u %ₘ π ∈ box (K := K) r := by
    rw [mem_box, ←hd, ← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm
  let f : (Polynomial K) → (Polynomial K) := fun t => t^3 %ₘ π
  have hi : Set.InjOn f (box (K := K) r) := by
    intro x hx y hy he
    have hdv : π ∣ (x-y)^3 := by
      rw [cube_sub, ← modByMonic_eq_zero_iff_dvd hm, sub_modByMonic]
      exact sub_eq_zero.mpr he
    have hdiv := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hdv
    by_contra hne
    have hle := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hne)
    rw [hd] at hle
    exact (not_lt.mpr hle)
      ((natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr (mem_box.mp (box_sub hx hy)))
  have heq : (box (K := K) r).image f = box (K := K) r := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun x _ => hlow (x^3))
    exact (card_image_iff.mpr hi).symm.le
  have hw : w %ₘ π ∈ (box (K := K) r).image f := heq.symm ▸ hlow w
  obtain ⟨t,ht,hwt⟩ := mem_image.mp hw
  refine ⟨t,ht,?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hm, sub_modByMonic]
  exact sub_eq_zero.mpr hwt.symm

def primitive (U : (Polynomial K)) : (Polynomial K) := X * U + X^2 * derivative U

omit [Fintype K] [DecidableEq K] in
theorem dd_zero {U : (Polynomial K)} (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) :
    derivative (derivative U) = 0 := by
  ext i
  rw [coeff_derivative, coeff_derivative, coeff_zero, ← Nat.cast_succ, ← Nat.cast_succ]
  rcases (show (i+1+1) % 3 = 2 ∨ 3 ∣ i+1+1 ∨ 3 ∣ i+1 by omega) with ht|ht|ht
  · rw [hU _ ht, zero_mul, zero_mul]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr ht, mul_zero, zero_mul]
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr ht, mul_zero]

theorem primitive_eq {U : (Polynomial K)} (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) :
    derivative (primitive U) = U := by
  rw [primitive, map_add, derivative_mul, derivative_mul, derivative_X, derivative_X_sq,
    C_ofNat, dd_zero hU]
  linear_combination X * derivative U * (three (K := K))

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem primitive_deg (U : (Polynomial K)) : (primitive U).natDegree ≤ U.natDegree + 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := natDegree_derivative_le U
    omega

theorem primitive_dvd {d U : (Polynomial K)} (hd : d^3 ∣ U) : d^3 ∣ primitive U := by
  obtain ⟨w,rfl⟩ := hd
  refine ⟨primitive w, ?_⟩
  rw [primitive, primitive, derivative_mul, dcube]
  ring

theorem derivative_lift {n r c : ℕ} {π d U : (Polynomial K)}
    (hπ : π ∈ mons (K := K) r) (hs : Squarefree π) (hc : 1 ≤ c) (hr : 10*c ≤ r)
    (hn : 100*r ≤ n) (hU : ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0) (hUn : U ≠ 0)
    (hd : d^3 ∣ U) (hdeg : U.natDegree + 60*c ≤ n+r-1) :
    ∃ g : (Polynomial K), g.natDegree + 30*c ≤ n ∧ derivative (π * (d^3 * g)) = U := by
  obtain ⟨w,hw⟩ := primitive_dvd hd
  obtain ⟨t,ht,g,hg⟩ := cube_mod hπ hs w
  have kw : w.natDegree ≤ U.natDegree+2 := by
    apply le_trans _ (primitive_deg U)
    apply natDegree_le_of_dvd (hw.symm ▸ dvd_mul_left w (d^3))
    intro h
    have he := primitive_eq hU
    rw [h, map_zero] at he
    exact hUn he.symm
  refine ⟨g, ?_, ?_⟩
  · by_cases hgn : g = 0
    · rw [hgn, natDegree_zero]
      omega
    have ht' := deg_box (by omega : 0 < r) ht
    have hh := natDegree_sub_le w (t^3)
    obtain ⟨hmon, hdp⟩ := mem_mons.mp hπ
    rw [hg, natDegree_mul hmon.ne_zero hgn, hdp, natDegree_pow] at hh
    omega
  · have he : π * (d^3 * g) = primitive U - (d*t)^3 := by
      rw [hw, mul_pow, mul_left_comm, ← hg]
      ring
    rw [he, map_sub, dcube, sub_zero, primitive_eq hU]

-- A density bound via two pigeonhole arguments. Short increments of the shape X^b y^3 give a four-point configuration; the larger increment pays for selecting the smaller one.

def inc (b : ℕ) (u : (Polynomial K)) : (Polynomial K) := X ^ b * u ^ 3

theorem inc_mem {b h r : ℕ} {u : (Polynomial K)} (hu : u ∈ box (K := K) (h+1)) (hb : b + 3*h < r) :
    inc b u ∈ box (K := K) r := by
  apply box_of_deg
  have hd := deg_box (by omega) hu
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X_pow, natDegree_pow]
  omega

theorem increment {r b h : ℕ} {S : Finset (Polynomial K)} (hs : S ⊆ mons (K := K) r)
    (hb : b + 3*h < r) (hn : (Fintype.card K) ^ (r-(h+1)) < S.card) :
    ∃ y ∈ box (K := K) (h+1), y ≠ 0 ∧ ∃ t ∈ S, t + inc b y ∈ S := by
  let f : (Polynomial K) × (Polynomial K) → (Polynomial K) := fun p => p.1 + inc b p.2
  have hm : Set.MapsTo f (S ×ˢ box (K := K) (h+1) : Finset ((Polynomial K) × (Polynomial K))) (mons (K := K) r) := by
    intro p hp
    obtain ⟨hs',hu⟩ := mem_product.mp hp
    exact mons_add (hs hs') (inc_mem hu hb)
  have hc : (mons (K := K) r).card < (S ×ˢ box (K := K) (h+1)).card := by
    rw [card_mons, card_product, card_box]
    have ht := Nat.mul_lt_mul_of_pos_right hn (show 0 < (Fintype.card K) ^ (h+1) by positivity)
    rw [← pow_add, Nat.sub_add_cancel (by omega : h+1 ≤ r)] at ht
    exact ht
  obtain ⟨p, hp, q, hq, hpq, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
  have hnz : p.2 ≠ q.2 := by
    intro h
    dsimp only [f] at he
    rw [h] at he
    exact hpq (Prod.ext (add_right_cancel he) h)
  refine ⟨p.2-q.2, box_sub hp₂ hq₂, sub_ne_zero.mpr hnz, p.1, hp₁, ?_⟩
  have hfix : p.1 + inc b (p.2-q.2) = q.1 := by
    dsimp only [f, inc] at he ⊢
    rw [cube_sub, mul_sub, ← add_sub_assoc, he, add_sub_cancel_right]
  rwa [hfix]

def paired (S : Finset (Polynomial K)) (b : ℕ) (y : (Polynomial K)) : Finset (Polynomial K) :=
  S.filter (fun t => y ≠ 0 ∧ t + inc b y ∈ S)

theorem direction {r b h : ℕ} {S : Finset (Polynomial K)} (hs : S ⊆ mons (K := K) r)
    (hb : b + 6*h + 2 < r) (hn : 2 * (Fintype.card K) ^ (r-h) < S.card) :
    ∃ y ∈ box (K := K) (h+1), (Fintype.card K) ^ (r-(2*h+1)) < (paired S b y).card := by
  let D := (box (K := K) (h+1)).biUnion (paired S b)
  have he : (S \ D).card ≤ (Fintype.card K) ^ (r-(h+1)) := by
    by_contra! hbig
    obtain ⟨y,hy,hy0,t,ht,ht'⟩ :=
      increment (h := h) (b := b) (sdiff_subset.trans hs) (by omega) hbig
    have htD : t ∈ D := mem_biUnion.mpr ⟨y, hy,
      mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hy0, (mem_sdiff.mp ht').1⟩⟩
    exact (mem_sdiff.mp ht).2 htD
  by_contra! hsmall
  have hD : D.card ≤ (Fintype.card K) ^ (r-h) := by
    have ht := card_biUnion_le_card_mul (box (K := K) (h+1)) (paired S b)
      ((Fintype.card K) ^ (r-(2*h+1))) hsmall
    rw [card_box, ← pow_add, show h+1+(r-(2*h+1)) = r-h by omega] at ht
    exact ht
  have he' : (S \ D).card ≤ (Fintype.card K) ^ (r-h) :=
    he.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := K)) (by omega))
  have ht : S.card ≤ (S \ D).card + D.card :=
    (card_le_card (show S ⊆ S \ D ∪ D by
      intro x hx
      by_cases hd : x ∈ D
      · exact mem_union.mpr (Or.inr hd)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, hd⟩)))).trans (card_union_le _ _)
  omega

theorem corners {r b h : ℕ} {S : Finset (Polynomial K)} (hs : S ⊆ mons (K := K) r)
    (hb : b + 6*h + 2 < r) (hn : 2 * (Fintype.card K) ^ (r-h) < S.card) (a : ℕ) (ha : a < 3) :
    ∃ y z t : (Polynomial K), y ≠ 0 ∧ z ≠ 0 ∧ y.natDegree ≤ h ∧ z.natDegree ≤ 2*h ∧
      t ∈ S ∧ t + inc b y ∈ S ∧ t + inc (b+a) z ∈ S ∧
      t + inc (b+a) z + inc b y ∈ S := by
  obtain ⟨y,hy,hlarge⟩ := direction hs hb hn
  have hi : paired S b y ⊆ mons (K := K) r := (filter_subset _ _).trans hs
  obtain ⟨z,hz,hz0,t,ht,ht'⟩ := increment (h := 2*h) (b := b+a) hi (by omega) hlarge
  obtain ⟨ht,hy0,hty⟩ := mem_filter.mp ht
  obtain ⟨ht',_,htz⟩ := mem_filter.mp ht'
  exact ⟨y,z,t,hy0,hz0, Nat.le_of_lt_succ (deg_box (by omega) hy),
    Nat.le_of_lt_succ (deg_box (by omega) hz), ht, hty, ht', htz⟩

-- Polarize the four corners. Use separate low and high intervals, three residue classes per interval. The product of the six annihilators has degree at most 18h and its cube annihilates all required coefficients.

def survives (φ : (Polynomial K →ₗ[K] K)) (m : ℕ) (u : (Polynomial K)) : Prop :=
  ∀ j : ℕ, j < m → φ (u^2 * X^(3*j)) = 0

def annul (φ : (Polynomial K →ₗ[K] K)) (m s : ℕ) (d : (Polynomial K)) : Prop :=
  ∀ j : ℕ, j < m → φ (d^3 * X^(s+3*j)) = 0

theorem polar {φ : (Polynomial K →ₗ[K] K)} {m : ℕ} {t y z : (Polynomial K)}
    (ht : survives φ m t) (hy : survives φ m (t+y)) (hz : survives φ m (t+z))
    (hw : survives φ m (t+z+y)) {j : ℕ} (hj : j < m) :
    φ (y*z*X^(3*j)) = 0 := by
  have he : y*z*X^(3*j) =
      (t+y)^2 * X^(3*j) + (t+z)^2 * X^(3*j) - t^2 * X^(3*j) -
        (t+z+y)^2 * X^(3*j) := by
    linear_combination y*z*X^(3*j)*(three (K := K))
  rw [he, map_sub, map_sub, map_add, ht j hj, hy j hj, hz j hj, hw j hj]
  simp

theorem make_ann {φ : (Polynomial K →ₗ[K] K)} {m r h b : ℕ} {S : Finset (Polynomial K)}
    (hs : S ⊆ mons (K := K) r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hb : b + 6*h + 2 < r) (hn : 2 * (Fintype.card K) ^ (r-h) < S.card) (a : ℕ) (ha : a < 3) :
    ∃ d : (Polynomial K), d ≠ 0 ∧ d.natDegree ≤ 3*h ∧ annul φ m (2*b+a) d := by
  obtain ⟨y,z,t,hy,hz,dy,dz,ht,hty,htz,htyz⟩ := corners hs hb hn a ha
  refine ⟨y*z, mul_ne_zero hy hz, natDegree_mul_le.trans (by omega), ?_⟩
  intro j hj
  have he : (y*z)^3 * X^(2*b+a+3*j) = inc b y * inc (b+a) z * X^(3*j) := by
    rw [show 2*b+a+3*j = b+(b+a)+3*j by omega, pow_add, pow_add, pow_add, mul_pow]
    dsimp only [inc]
    ring
  rw [he]
  exact polar (hvalid _ ht) (hvalid _ hty) (hvalid _ htz) (hvalid _ htyz) hj

omit [Fintype K] [DecidableEq K] in
theorem ann_mul {φ : (Polynomial K →ₗ[K] K)} {m s j : ℕ} {d : (Polynomial K)}
    (hd : annul φ m s d) (w : (Polynomial K)) (hj : j+w.natDegree < m) :
    φ ((d*w)^3 * X^(s+3*j)) = 0 := by
  have hw : w^3 = ∑ i ∈ range (w.natDegree + 1), (C (w.coeff i) * X ^ i)^3 := by
    rw [← sum_pow_char, ← w.as_sum_range_C_mul_X_pow]
  rw [mul_pow, hw, mul_sum, sum_mul, map_sum]
  apply sum_eq_zero
  intro i hi
  have ht : j+i < m := by have := mem_range.mp hi; omega
  have he : d^3 * (C (w.coeff i) * X ^ i)^3 * X^(s+3*j) =
      (w.coeff i)^3 • (d^3 * X^(s+3*(j+i))) := by
    rw [smul_eq_C_mul, map_pow, mul_pow, ← pow_mul,
      show s+3*(j+i) = i*3 + (s+3*j) by omega, pow_add]
    ring
  rw [he, map_smul, hd _ ht, smul_zero]

theorem ann_extend {φ : (Polynomial K →ₗ[K] K)} {m s j : ℕ} {d D : (Polynomial K)}
    (hd : annul φ m s d) (hD : D ≠ 0) (hdiv : d ∣ D)
    (hj : j+D.natDegree < m) : φ (D^3 * X^(s+3*j)) = 0 := by
  obtain ⟨w,rfl⟩ := hdiv
  apply ann_mul hd
  have := natDegree_le_of_dvd (dvd_mul_left w d) hD
  omega

theorem make_block {φ : (Polynomial K →ₗ[K] K)} {m r h b : ℕ} {S : Finset (Polynomial K)}
    (hs : S ⊆ mons (K := K) r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hb : b + 6*h + 2 < r) (hn : 2 * (Fintype.card K) ^ (r-h) < S.card) :
    ∃ d : (Polynomial K), d ≠ 0 ∧ d.natDegree ≤ 9*h ∧
      ∀ D : (Polynomial K), D ≠ 0 → d ∣ D → ∀ k : ℕ,
        2*b ≤ k → k+3*D.natDegree < 2*b+3*m → φ (D^3 * X^k) = 0 := by
  obtain ⟨u,hu,du,au⟩ := make_ann hs hvalid hb hn 0 (by decide)
  obtain ⟨v,hv,dv,av⟩ := make_ann hs hvalid hb hn 1 (by decide)
  obtain ⟨w,hw,dw,aw⟩ := make_ann hs hvalid hb hn 2 (by decide)
  have hd : (u*v*w).natDegree ≤ 9*h := by
    rw [natDegree_mul (mul_ne_zero hu hv) hw, natDegree_mul hu hv]
    omega
  refine ⟨u*v*w, mul_ne_zero (mul_ne_zero hu hv) hw, hd, ?_⟩
  intro D hD hdiv k hk hk'
  let j := (k-2*b)/3
  have hj : j+D.natDegree < m := by unfold j; omega
  have cases : k = 2*b+0+3*j ∨ k = 2*b+1+3*j ∨ k = 2*b+2+3*j := by
    unfold j; omega
  rcases cases with hk0|hk1|hk2
  · rw [hk0]
    exact ann_extend au hD (dvd_trans ((dvd_mul_right u v).mul_right w) hdiv) hj
  · rw [hk1]
    exact ann_extend av hD (dvd_trans ((dvd_mul_left v u).mul_right w) hdiv) hj
  · rw [hk2]
    exact ann_extend aw hD (dvd_trans (dvd_mul_left w (u*v)) hdiv) hj

theorem make_total {φ : (Polynomial K →ₗ[K] K)} {n m r c h : ℕ} {S : Finset (Polynomial K)}
    (hs : S ⊆ mons (K := K) r) (hvalid : ∀ t ∈ S, survives φ m t)
    (hm : m = (n-2*r+2)/3) (hc : 1 ≤ c) (hr : 10*c ≤ r)
    (hnr : 100*r ≤ n) (hh : h = c / 18)
    (hn : 2 * (Fintype.card K) ^ (r-h) < S.card) :
    ∃ D : (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ c ∧
      ∀ k : ℕ, k + 30*c ≤ n → φ (D^3 * X^k) = 0 := by
  let b := r - (6*h+3)
  have hb : b + 6*h + 2 < r := by unfold b; omega
  obtain ⟨u,hu,du,au⟩ := make_block (b := 0) hs hvalid (by omega) hn
  obtain ⟨v,hv,dv,av⟩ := make_block hs hvalid hb hn
  have hd : (u*v).natDegree ≤ c := by
    rw [natDegree_mul hu hv]
    omega
  refine ⟨u*v, mul_ne_zero hu hv, hd, ?_⟩
  intro k hk
  by_cases hkt : 2*b ≤ k
  · exact av _ (mul_ne_zero hu hv) (dvd_mul_left _ _) k hkt (by unfold b; omega)
  exact au _ (mul_ne_zero hu hv) (dvd_mul_right _ _) k (by omega) (by unfold b at hkt; omega)

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem total_poly {φ : (Polynomial K →ₗ[K] K)} {n c : ℕ} {d : (Polynomial K)}
    (hd : ∀ k : ℕ, k + 30*c ≤ n → φ (d^3 * X^k) = 0)
    (u : (Polynomial K)) (hu : u.natDegree + 30*c ≤ n) : φ (d^3 * u) = 0 := by
  rw [u.as_sum_range_C_mul_X_pow]
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro i hi
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hd i (by have := mem_range.mp hi; omega),
    smul_zero]

-- Transfer the coefficient estimate to the collision ratio with explicit constants.

def pull (π : (Polynomial K)) (ξ : (Polynomial K →ₗ[K] K)) : (Polynomial K →ₗ[K] K) := ξ.comp (derivative.comp (LinearMap.mulLeft K π))

def pool (r m : ℕ) (π : (Polynomial K)) (ξ : (Polynomial K →ₗ[K] K)) : Finset (Fin r → K) :=
  @Finset.filter (Fin r → K) (fun τc => ∀ x : Fin m → K,
    ξ (derivative (π * mono r τc ^ 2 * poly m x ^ 3)) = 0)
    (Classical.decPred _) (omegaSet (K := K) r)

theorem pool_survive {r m : ℕ} {π : (Polynomial K)} {ξ : (Polynomial K →ₗ[K] K)} {t : (Polynomial K)}
    (ht : t ∈ (pool r m π ξ).image (mono r)) : survives (pull π ξ) m t := by
  classical
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  intro j hj
  have hm : X^j ∈ box (K := K) m := box_of_deg (by rwa [natDegree_X_pow])
  obtain ⟨u,_,hu⟩ := mem_image.mp hm
  simp only [pool, mem_filter] at hv
  have hf := hv.2 u
  rw [hu, ← pow_mul, Nat.mul_comm j 3, mul_assoc] at hf
  exact hf

set_option maxHeartbeats 500000 in
theorem pool_card {n r c m : ℕ} {π : (Polynomial K)} {ξ : (Polynomial K →ₗ[K] K)}
    (hm : m = (n-2*r+2)/3) (hc : 1 ≤ c) (hr : 10*c ≤ r) (hnr : 100*r ≤ n)
    (hπ : π ∈ mons (K := K) r) (hs : Squarefree π)
    (hξ : ∃ U : (Polynomial K), ((U = 0 ∨ U.natDegree < n+r-1) ∧ ∀ i : ℕ, i % 3 = 2 → U.coeff i = 0)
      ∧ star (K := K) c ∣ U ∧ (U = 0 ∨ U.natDegree + 60*c ≤ n+r-1) ∧ ξ U ≠ 0) :
    (pool r m π ξ).card ≤ 2 * (Fintype.card K) ^(r-c/18) := by
  classical
  by_contra! hlarge
  let S := (pool r m π ξ).image (mono r)
  have hS : S ⊆ mons (K := K) r := image_mono (mono r) (subset_univ _)
  have hn : 2 * (Fintype.card K) ^(r-c/18) < S.card := by
    unfold S
    rw [card_image_of_injective _ (mono_inj _)]
    exact hlarge
  obtain ⟨D,hD,hdeg,ha⟩ := make_total hS (φ := pull π ξ)
    (fun _ ht => pool_survive ht) hm hc hr hnr rfl hn
  obtain ⟨U,hu,hsu,hdu,hne⟩ := hξ
  have hun : U ≠ 0 := by intro h; exact hne (by rw [h,map_zero])
  have hd : D^3 ∣ U := (cube_dvd_star hdeg hD).trans hsu
  obtain ⟨g,hg,hgg⟩ := derivative_lift hπ hs hc hr hnr hu.2 hun hd (hdu.resolve_left hun)
  exact hne (hgg ▸ (show ξ (derivative (π*(D^3*g))) = 0 from total_poly ha g hg))

theorem ratio_estimate {s t r c : ℕ} (q : ℕ) (hq : 3 ≤ q) (hc : c/18 ≤ r)
    (hs : s ≤ 2 * q^(r-c/18)) (ht : q^r ≤ 2*t) :
    (s:ℝ) / (t:ℝ) ≤ (4 * (q:ℝ)) * (q:ℝ) ^ (-((c:ℝ)/120)) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q:ℝ) := by linarith
  have hqp : 0 < q := by omega
  let h := c/18
  have hn : s * q^h ≤ 4*t := by
    have he := Nat.mul_le_mul_right (q^h) hs
    rw [mul_assoc, ←pow_add, Nat.sub_add_cancel hc] at he
    exact he.trans ((Nat.mul_le_mul_left 2 ht).trans (by omega))
  have hreal : (s:ℝ) * (q:ℝ)^h ≤ 4*t := by exact_mod_cast hn
  have htpos : 0 < (t:ℝ) := by
    have : 0 < t := by
      have : 0 < q^r := by positivity
      omega
    exact_mod_cast this
  have hfloor : (c:ℝ) ≤ 18 * (h:ℝ) + 18 := by
    exact_mod_cast (by unfold h; omega : c ≤ 18*h+18)
  calc
    (s:ℝ) / (t:ℝ) ≤ 4 * (q:ℝ) ^ (-(h:ℝ)) := by
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast, ←div_eq_mul_inv]
      exact (div_le_div_iff₀ htpos (by positivity : (0:ℝ) < (q:ℝ)^h)).mpr hreal
    _ ≤ 4 * (q:ℝ) ^ (1 + -((c:ℝ)/120)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
      exact Real.rpow_le_rpow_of_exponent_le hq' (by linarith [Nat.cast_nonneg (α := ℝ) h])
    _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring

end
end Rank

namespace Fibre
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

noncomputable def pol (n : ℕ) (c : Fin n → K) : Polynomial K := ∑ i : Fin n, C (c i) * X ^ i.val

def Low (n : ℕ) (f : Polynomial K) := f = 0 ∨ f.natDegree < n

omit [Fintype K] [CharP K 3] in
lemma low_iff {n : ℕ} {f : Polynomial K} : Low n f ↔ ∀ i, n ≤ i → f.coeff i = 0 := by
  constructor
  · rintro (rfl|h) i hi
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    by_cases he : f = 0
    · exact .inl he
    right
    by_contra! ge
    exact leadingCoeff_ne_zero.mpr he (h _ ge)

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma coef (n : ℕ) (c : Fin n → K) (i : Fin n) : (pol n c).coeff i.val = c i := by
  rw [pol, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    simp [Fin.val_ne_of_ne hj.symm]
  · simp

lemma low_pol (n : ℕ) (c : Fin n → K) : Low n (pol n c) := by
  apply low_iff.mpr
  intro i hi
  rw [pol, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow]
  split <;> first | omega | rfl

lemma repr_low {n : ℕ} {f : Polynomial K} (h : Low n f) : ∃ c, f = pol n c := by
  refine ⟨fun i => f.coeff i.val, ?_⟩
  ext i
  by_cases hi : i < n
  · exact (coef n (fun i => f.coeff i.val) ⟨i,hi⟩).symm
  rw [low_iff.mp h i (by omega), low_iff.mp (low_pol _ _) i (by omega)]

lemma inj_pol (n : ℕ) : Function.Injective (pol (K := K) n) := by
  intro x y h
  funext i
  rw [← coef n x i, h, coef]

lemma low_sub {f g : Polynomial K} {n : ℕ} (hf : Low n f) (hg : Low n g) : Low n (f-g) := by
  apply low_iff.mpr
  intro i hi
  rw [coeff_sub, low_iff.mp hf _ hi, low_iff.mp hg _ hi, sub_zero]

omit [Fintype K] [DecidableEq K] in
lemma cube_inj : Function.Injective (fun f : Polynomial K => f ^ 3) := by
  intro f g h
  exact frobenius_inj (Polynomial K) 3 (by simpa [frobenius_def] using h)

-- A polynomial killed by the derivative is a cube, because the ground field is perfect.
omit [DecidableEq K] in
lemma is_cube {g : Polynomial K} (hg : derivative g = 0) : ∃ z : Polynomial K, z ^ 3 = g := by
  have h := expand_contract (R := K) 3 hg (by norm_num)
  rw [polynomial_expand_eq] at h
  exact ⟨_, h⟩

lemma ker {π : Polynomial K} {r n : ℕ} (hp : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (f g : Polynomial K) (hf : Low n f) (hg : Low n g) :
    derivative (π * f) = derivative (π * g) ↔
    ∃ x : Fin ((n - 2 * r + 2) / 3) → K, f - g = π ^ 2 * pol _ x ^ 3 := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  constructor
  · intro he
    obtain ⟨z, hz⟩ := is_cube he
    obtain ⟨u, rfl⟩ := (hs.dvd_pow_iff_dvd (n := 3) (by decide)).mp
      (show π ∣ z ^ 3 by rw [hz]; exact dvd_mul_right _ _)
    have hu : f - g = π ^ 2 * u ^ 3 := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [← hz]
      ring
    have hlow : Low ((n - 2 * r + 2) / 3) u := by
      by_cases h : u = 0
      · exact .inl h
      have hfg := low_sub hf hg
      rw [hu] at hfg
      have hn := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 3 h)
      have hd := hfg.resolve_left hn
      rw [natDegree_mul (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 3 h),
        natDegree_pow, natDegree_pow, hr] at hd
      exact .inr (by omega)
    obtain ⟨x, rfl⟩ := repr_low hlow
    exact ⟨x, hu⟩
  · rintro ⟨x, hx⟩
    rw [hx, show π * (π ^ 2 * pol _ x ^ 3) = (π * pol _ x) ^ 3 by ring, derivative_pow]
    rw [(CharP.cast_eq_zero_iff K 3 3).mpr (dvd_refl _), map_zero, zero_mul, zero_mul]

def Good (k : ℕ) (u : Polynomial K) : Prop :=
  Low (k - 1) (u - derivative (X ^ k)) ∧
  ∀ i : ℕ, i % 3 = 2 → (u - derivative (X ^ k)).coeff i = 0

noncomputable def out (p : Polynomial K) (n : ℕ) (c : Fin n → K) :=
  derivative (p * (X ^ n + pol n c))

lemma good_out {n r : ℕ} {p : Polynomial K} (hp : p.Monic) (hr : p.natDegree = r)
    (c : Fin n → K) : Good (n+r) (out p n c) := by
  have hdeg : (pol n c).natDegree ≤ n := by
    rcases low_pol n c with he|he
    · simp [he]
    exact he.le
  have hle : (X ^ n + pol n c).natDegree ≤ n :=
    natDegree_add_le_of_degree_le (by simp) hdeg
  constructor
  · apply low_iff.mpr
    intro i hi
    rw [coeff_sub, out, coeff_derivative, coeff_derivative]
    have h : (p * (X ^ n + pol n c)).coeff (i+1) = (X ^ (n+r) : Polynomial K).coeff (i+1) := by
      by_cases he : i+1 = n+r
      · rw [he, add_comm n r, coeff_mul_add_eq_of_natDegree_le hr.le hle,
          ← hr, coeff_natDegree, hp.leadingCoeff, coeff_add,
          low_iff.mp (low_pol n c) n le_rfl]
        simp
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)),
        coeff_X_pow, ite_eq_right he]
    rw [h, sub_self]
  · intro i hi
    have h : (i : K) + 1 = 0 := by
      rw [← Nat.cast_add_one, CharP.cast_eq_zero_iff K 3]
      omega
    rw [coeff_sub, out, coeff_derivative, coeff_derivative, h, mul_zero, mul_zero, sub_self]

noncomputable def readCoeffs (d : ℕ) (u : Polynomial K) : Fin d → K :=
  fun i => u.coeff (i.val + i.val / 2)

lemma recover {n r : ℕ} {u v : Polynomial K} (hn : 2 * r < n) (hu : Good (n+r) u)
    (hv : Good (n+r) v)
    (he : readCoeffs (n - (n - 2*r + 2)/3) u = readCoeffs (n - (n - 2*r + 2)/3) v) :
    u = v := by
  ext j
  by_cases h₁ : n+r-1 ≤ j
  · have ha := low_iff.mp hu.1 j h₁
    have hb := low_iff.mp hv.1 j h₁
    rw [coeff_sub, sub_eq_zero] at ha hb
    exact ha.trans hb.symm
  by_cases h₂ : j % 3 = 2
  · have ha := hu.2 j h₂
    have hb := hv.2 j h₂
    rw [coeff_sub, sub_eq_zero] at ha hb
    exact ha.trans hb.symm
  have hi : j - j/3 < n - (n - 2*r + 2)/3 := by omega
  have h := congrFun he ⟨_, hi⟩
  change u.coeff (j - j/3 + (j - j/3)/2) = v.coeff (j - j/3 + (j - j/3)/2) at h
  rwa [show j - j/3 + (j - j/3)/2 = j by omega] at h

omit [Fintype K] [DecidableEq K] [CharP K 3] in
lemma out_eq {n : ℕ} {p : Polynomial K} {a b : Fin n → K} (h : out p n a = out p n b) :
    derivative (p * pol n a) = derivative (p * pol n b) := by
  unfold out at h
  rw [mul_add, mul_add, map_add, map_add] at h
  exact add_left_cancel h

set_option maxHeartbeats 1000000 in
lemma onto {n r : ℕ} {p : Polynomial K} (hn : 2*r < n) (hp : p.Monic)
    (hr : p.natDegree = r) (hs : Squarefree p) (u : Polynomial K) (hu : Good (n+r) u) :
    ∃ c, out p n c = u := by
  classical
  let m := (n - 2*r + 2)/3
  let d := n - m
  let T := out p n
  let rep := Function.invFun T
  -- Give each input a coordinate relative to a fixed member of its fiber.
  have coords (c : Fin n → K) :
      ∃ x : Fin m → K, pol n c - pol n (rep (T c)) = p ^ 2 * pol m x ^ 3 := by
    apply (ker hp hr hs _ _ (low_pol _ c) (low_pol _ _)).mp
    have h : T (rep (T c)) = T c := Function.invFun_eq ⟨c, rfl⟩
    exact out_eq (a := c) (b := rep (T c)) (p := p) h.symm
  choose x hx using coords
  let enc := fun c => (readCoeffs d (T c), x c)
  have hb : Function.Bijective enc := by
    apply (Fintype.bijective_iff_injective_and_card enc).mpr
    constructor
    · intro a b hab
      have ht : T a = T b :=
        recover hn (good_out hp hr a) (good_out hp hr b) (congrArg Prod.fst hab)
      have he : x a = x b := congrArg Prod.snd hab
      have ha := hx a
      rw [ht, he, ← hx b] at ha
      exact inj_pol n (sub_left_inj.mp ha)
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add]
      rw [show d + m = n by unfold d m; omega]
  obtain ⟨c,hc⟩ := hb.2 (readCoeffs d u, 0)
  exact ⟨c, recover hn (good_out hp hr c) hu (congrArg Prod.fst hc)⟩

end Fibre

namespace CH
open Finset
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]

noncomputable def hat (f : A → ℝ) (ψ : AddChar A ℂ) : ℂ :=
  𝔼 x, (f x : ℂ) * conj (ψ x)

omit [AddCommGroup A] in
lemma conjAvg (f : A → ℂ) :
    conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

lemma conjHat (f : A → ℝ) (ψ : AddChar A ℂ) :
    conj (hat f ψ) = 𝔼 x, (f x : ℂ) * ψ x := by
  simp only [hat, conjAvg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

lemma synthHat (f : A → ℝ) (x : A) :
    ∑ ψ : AddChar A ℂ, hat f ψ * ψ x = (f x : ℂ) := by
  classical
  have h (y : A) : ∑ ψ : AddChar A ℂ, conj (ψ y) * ψ x =
      if x = y then (Fintype.card A : ℂ) else 0 := by
    simp_rw [mul_comm (conj _), ← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv,
      ← AddChar.map_sub_eq_div, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [hat, expect_mul, mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← mul_sum, h, mul_comm (↑(f _) : ℂ)]
  exact expect_boole_mul (fun y => (f y : ℂ)) x

lemma parsevalHat (f : A → ℝ) :
    ∑ ψ : AddChar A ℂ, ‖hat f ψ‖ ^ 2 = 𝔼 x, (f x) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow,
    ← Complex.mul_conj', conjHat, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (hat f _) (↑(f x) : ℂ), ← mul_sum, synthHat, pow_two]

theorem hat_shift (f : A → ℝ) (y : A) (ψ : AddChar A ℂ) :
    hat (fun x => f (x + y)) ψ = ψ y * hat f ψ := by
  simp_rw [add_comm _ y]
  rw [hat, hat, mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  have hu : ψ y * conj (ψ y) = 1 := by
    rw [Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow]
  change (f (y+x) : ℂ) * conj (ψ x) = ψ y * ((f (y+x) : ℂ) * conj (ψ (y+x)))
  rw [AddChar.map_add_eq_mul, map_mul, mul_left_comm (ψ y), ← mul_assoc (ψ y), hu, one_mul]

end CH

namespace CH
open Finset
open scoped Classical BigOperators

variable {G : Type} [Fintype G]

noncomputable def prob (R : G → G → Prop) (S : G → Prop) (y : G) : ℝ :=
  ((univ.filter (fun z => R y z ∧ S z)).card : ℝ) / ((univ.filter (fun z => R y z)).card : ℝ)

noncomputable def goodWt (a p : ℝ) (s : Prop) : ℝ :=
  @ite ℝ (a ≤ p ∧ s) (Classical.propDecidable _) p⁻¹ 0
lemma wt_eq (a p : ℝ) (s : Prop) :
    goodWt a p s = if a ≤ p ∧ s then p⁻¹ else 0 := by
  unfold goodWt
  split <;> simp_all
noncomputable def miss (a p : ℝ) : ℝ := if p < a then 1 else 0

omit [Fintype G] in
lemma eq_row {R : G → G → Prop} (hr : Equivalence R) {y z : G} (h : R y z) :
    R y = R z := by
  funext t
  exact propext ⟨hr.trans (hr.symm h), hr.trans h⟩

lemma ray_avg {K : Type} [Field K] [CharZero K] (R : G → G → Prop)
    (hr : Equivalence R) (f : G → K) :
    (𝔼 y : G, 𝔼 z ∈ univ.filter (R y), f z) = 𝔼 y, f y := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  congr 1
  simp_rw [expect_eq_sum_div_card, sum_div, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  have hz : (univ.filter (R z)).Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hr.refl z⟩⟩
  refine Eq.trans ?_ (expect_const hz (f z))
  rw [expect_eq_sum_div_card, sum_div, sum_filter]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases h : R y z
  · rw [ite_eq_left h, ite_eq_left (hr.symm h), eq_row hr h]
  · rw [ite_eq_right h, ite_eq_right (mt hr.symm h)]

theorem weights [Nonempty G] (R : G → G → Prop) (hr : Equivalence R) (S : G → Prop)
    (a : ℝ) (ha : 0 < a) :
    let g := fun y => goodWt a (prob R S y) (S y)
    let f := fun y => g y - (1-miss a (prob R S y))
    (𝔼 y, g y) ≤ 1 ∧ (𝔼 y, (f y)^2) ≤ a⁻¹ ∧
      ∀ b : G → ℂ, (∀ y z, R y z → b y = b z) → (𝔼 y, (f y : ℂ) * b y) = 0 := by
  intro g f
  let m := fun y => 1 - miss a (prob R S y)
  have hm (y : G) : m y ≤ 1 := by unfold m miss; split <;> norm_num
  have hp {y z : G} (h : R y z) : prob R S z = prob R S y := by
    unfold prob
    rw [eq_row hr h]
  have hne (y : G) : (univ.filter (R y)).Nonempty :=
    ⟨y,mem_filter.mpr ⟨mem_univ _,hr.refl y⟩⟩
  have hg (y : G) : (𝔼 z ∈ univ.filter (R y), g z) = m y := by
    refine Eq.trans (expect_congr rfl (g := fun z => goodWt a (prob R S y) (S z))
      (fun z hz => by unfold g; rw [hp (mem_filter.mp hz).2])) ?_
    by_cases h : a ≤ prob R S y
    · have hpos := ha.trans_le h
      have hmean : (𝔼 z ∈ univ.filter (R y), if S z then (1:ℝ) else 0) = prob R S y := by
        rw [expect_eq_sum_div_card, sum_boole, filter_filter]
        rfl
      rw [show m y = 1 by simp [m,miss,not_lt.mpr h]]
      refine Eq.trans ?_ (mul_inv_cancel₀ hpos.ne')
      rw [← hmean, expect_mul]
      simp [wt_eq, h, hmean, ite_mul]
    · simp [m,miss,wt_eq,h,not_le.mp h]
  have hf (y : G) : (𝔼 z ∈ univ.filter (R y), f z) = 0 := by
    refine Eq.trans (expect_congr rfl (g := fun z => g z - m y)
      (fun z hz => by unfold f m; rw [hp (mem_filter.mp hz).2])) ?_
    rw [expect_sub_distrib, hg, expect_const (hne y), sub_self]
  refine ⟨?_,?_,?_⟩
  · rw [← ray_avg R hr g]
    exact expect_le univ_nonempty fun y _ => (hg y).le.trans (hm y)
  · rw [← ray_avg R hr (fun y => (f y)^2)]
    refine expect_le univ_nonempty (fun y _ => ?_)
    calc
      _ ≤ (𝔼 z ∈ univ.filter (R y), (a⁻¹ * g z - (2 * m y) * f z)) := by
        refine expect_le_expect (fun z hz => ?_)
        have hsq : (g z)^2 ≤ a⁻¹ * g z := by
          unfold g goodWt
          split
          · next h =>
              have hpos := ha.trans_le h.1
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hpos ha).mpr h.1) (by positivity)
          · simp
        have he : f z = g z - m y := by unfold f m; rw [hp (mem_filter.mp hz).2]
        rw [he]
        nlinarith [sq_nonneg (m y)]
      _ = a⁻¹ * m y := by rw [expect_sub_distrib, ← mul_expect, ← mul_expect, hg, hf, mul_zero, sub_zero]
      _ ≤ a⁻¹ := mul_le_of_le_one_right (by positivity) (hm y)
  · intro b hb
    rw [← ray_avg R hr (fun y => (f y : ℂ) * b y)]
    refine expect_eq_zero (fun y _ => ?_)
    refine Eq.trans (expect_congr rfl (g := fun z => (f z : ℂ) * b y)
      (fun z hz => by rw [hb y z (mem_filter.mp hz).2])) ?_
    rw [← expect_mul, ← Complex.ofReal_expect, hf, Complex.ofReal_zero, zero_mul]

end CH

namespace CH
open Finset
open scoped BigOperators Classical

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]

theorem schur (f : I → G → ℝ) (ε d : ℝ) (he : 0 ≤ ε)
    (h : ∀ χ : AddChar G ℂ, (𝔼 i, if hat (f i) χ ≠ 0 then (1:ℝ) else 0) ≤ ε)
    (hf : ∀ i, (𝔼 y, (f i y)^2) ≤ d) :
    (𝔼 y, (𝔼 i, f i y)^2) ≤ ε*d := by
  have hm (χ : AddChar G ℂ) :
      hat (fun y => 𝔼 i, f i y) χ = 𝔼 i, hat (f i) χ := by
    simp only [hat, Complex.ofReal_expect, expect_mul]
    rw [expect_comm]
  rw [← parsevalHat (fun y => 𝔼 i, f i y)]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ε * (𝔼 i, ‖hat (f i) χ‖^2) := by
      refine sum_le_sum fun χ _ => ?_
      rw [hm]
      let a (i : I) : ℝ := if hat (f i) χ ≠ 0 then 1 else 0
      have ha (i : I) : a i ^ 2 = a i := by unfold a; split <;> norm_num
      have hm' (i : I) : a i * ‖hat (f i) χ‖ = ‖hat (f i) χ‖ := by
        unfold a
        by_cases hi : hat (f i) χ = 0 <;> simp [hi]
      have hcs := expect_mul_sq_le_sq_mul_sq univ a (fun i => ‖hat (f i) χ‖)
      simp only [ha, hm'] at hcs
      refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
      exact hcs.trans (mul_le_mul_of_nonneg_right (h χ) (expect_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, ← expect_sum_comm]
      refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => ?_) he
      rw [parsevalHat]
      exact hf i

omit [AddCommGroup G] in
theorem mix (g f b : I → G → ℝ) (d q : ℝ)
    (hb : ∀ i y, b i y = 0 ∨ b i y = 1)
    (hg : ∀ i y, f i y = g i y - (1 - b i y))
    (hd : (𝔼 y, (𝔼 i, f i y)^2) ≤ d)
    (hq : (𝔼 i, 𝔼 y, b i y) ≤ q) :
    (𝔼 y, (1 - (𝔼 i, g i y))^2) ≤ 2*(d + q) := by
  rw [expect_comm] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hd hq) (by norm_num : (0:ℝ) ≤ 2))
  rw [← expect_add_distrib, mul_expect]
  refine expect_le_expect fun y _ => ?_
  have h₀ : 0 ≤ 𝔼 i, b i y := expect_nonneg fun i _ => by rcases hb i y with h|h <;> simp [h]
  have h₁ : (𝔼 i, b i y) ≤ 1 := expect_le univ_nonempty fun i _ => by
    rcases hb i y with h|h <;> simp [h]
  have hf : (𝔼 i, f i y) = (𝔼 i, g i y) - (1 - 𝔼 i, b i y) := by
    simp only [hg, expect_sub_distrib, Fintype.expect_const]
  have he : 1 - (𝔼 i, g i y) = (𝔼 i, b i y) - (𝔼 i, f i y) := by rw [hf]; ring
  rw [he]
  nlinarith [sq_nonneg ((𝔼 i, b i y) + (𝔼 i, f i y)), mul_le_of_le_one_right h₀ h₁]

end CH

namespace CH
open Finset Polynomial
open scoped Classical BigOperators ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem pol_add (n : ℕ) (y z : (Fin n → K)) :
    Rank.poly n (y+z) = Rank.poly n y + Rank.poly n z := by
  simp only [Rank.poly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

noncomputable def T (n r : ℕ) (π : (Fin r → K)) : (Fin n → K) →ₗ[K] (Polynomial K) where
  toFun y := derivative (Rank.mono r π * Rank.poly n y)
  map_add' y z := by rw [pol_add, mul_add, map_add]
  map_smul' c y := by
    have h : Rank.poly n (c • y) = c • Rank.poly n y := by
      simp only [Rank.poly, Pi.smul_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul,
        Finset.mul_sum, mul_assoc]
    rw [h, mul_smul_comm, map_smul]
    rfl

noncomputable def origin (n r : ℕ) (π : (Fin r → K)) (y : (Fin n → K)) :=
  derivative (Rank.mono r π * Rank.mono n y)

theorem affine (n r : ℕ) (π : (Fin r → K)) (y z : (Fin n → K)) :
    origin n r π (y + z) = origin n r π y + T n r π z := by
  have h : Rank.mono n (y + z) = Rank.mono n y + Rank.poly n z := by
    rw [Rank.mono, pol_add, ← add_assoc]
    rfl
  rw [origin, h, mul_add, map_add]
  rfl

theorem exists_ker_vec (n r : ℕ) (π : (Fin r → K)) (hπ : π ∈ Rank.omegaSet (K := K) r)
    (x : (Fin ((n-2*r+2)/3) → K)) :
    ∃ v : (Fin n → K), Rank.poly n v = Rank.mono r π ^ 2 * Rank.poly _ x ^ 3 ∧ T n r π v = 0 := by
  have low : Fibre.Low n (Rank.mono r π ^ 2 * Rank.poly _ x ^ 3) := by
    have hl : Fibre.Low ((n-2*r+2)/3) (Rank.poly _ x) := Fibre.low_pol _ x
    rcases hl with h|h
    · left
      rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero]
    right
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow, natDegree_pow, Rank.deg_mono]
    omega
  obtain ⟨v,hv⟩ := Fibre.repr_low low
  refine ⟨v,hv.symm,?_⟩
  have eq := (Fibre.ker (Rank.monic_mono π) (Rank.deg_mono π)
    ((mem_filter.mp hπ).2) _ 0 (Fibre.low_pol n v) (Or.inl rfl)).mpr
      ⟨x, by rw [sub_zero]; exact hv.symm⟩
  rw [mul_zero, map_zero] at eq
  exact eq

theorem origin_adm (n r : ℕ) (π : (Fin r → K)) (y : (Fin n → K)) : Fibre.Good (n+r) (origin n r π y) :=
  Fibre.good_out (Rank.monic_mono π) (Rank.deg_mono π) y

def Common (n r : ℕ) (π : (Fin r → K)) (ξ : (Polynomial K) →ₗ[K] K) (τ : (Fin r → K)) : Prop :=
  ∀ x : (Fin ((n-2*r+2)/3) → K),
    ξ (derivative (Rank.mono r π * Rank.mono r τ ^ 2 * Rank.poly _ x ^ 3)) = 0

noncomputable def aset (N : ℕ) := @Finset.filter (Fin N → K)
  (fun c => ∀ i : Fin N, i.val % 3 = 2 → c i = 0) (Classical.decPred _) Finset.univ

noncomputable def toA (n r : ℕ) (c : (Fin (n+r-1) → K)) : (Polynomial K) := derivative (X^(n+r)) + Rank.poly (n+r-1) c

theorem aset_iff (n r : ℕ) (w : (Polynomial K)) :
    Fibre.Good (n+r) w ↔ ∃ c ∈ aset (K := K) (n+r-1), toA n r c = w := by
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨c,e⟩ := Fibre.repr_low (n := n+r-1) (f := w - derivative (X^(n+r))) h
    refine ⟨c,(@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i hi
      rw [← Fibre.coef _ c i,← e]
      exact hc _ hi
    change derivative (X^(n+r)) + Fibre.pol _ c = w
    rw [← e,add_sub_cancel]
  rintro ⟨c,hc,rfl⟩
  simp only [Fibre.Good,toA,add_sub_cancel_left]
  refine ⟨Fibre.low_pol _ _,?_⟩
  intro i hi
  by_cases h : i < n+r-1
  · exact (Fibre.coef _ c ⟨i,h⟩).trans (((@mem_filter _ _ (Classical.decPred _) _ _).mp hc).2 _ hi)
  exact Fibre.low_iff.mp (Fibre.low_pol _ c) i (not_lt.mp h)

theorem cnt {n r : ℕ} (hn : 2*r < n) (π : (Fin r → K)) (hπ : π ∈ Rank.omegaSet (K := K) r) (S : (Polynomial K) → Prop) :
    ((univ.filter (fun y : (Fin n → K) => S (origin n r π y))).card:ℝ) =
      ((@Finset.filter ((Fin (n+r-1) → K)) (fun c => S (toA n r c)) (Classical.decPred _)
        (aset (K := K) (n+r-1))).card:ℝ) * (Fintype.card K:ℝ)^((n-2*r+2)/3) := by
  let A := @Finset.filter ((Fin (n+r-1) → K)) (fun c => S (toA n r c)) (Classical.decPred _)
    (aset (K := K) (n+r-1))
  let B := A.image (toA n r)
  have hB (w : (Polynomial K)) : w ∈ B ↔ Fibre.Good (n+r) w ∧ S w := by
    rw [aset_iff]
    constructor
    · intro hw
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
      exact ⟨⟨c,(mem_filter.mp hc).1,rfl⟩,(mem_filter.mp hc).2⟩
    rintro ⟨⟨c,hc,rfl⟩,h⟩
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,h⟩,rfl⟩
  have hA : B.card = A.card := card_image_of_injective _ (fun _ _ e =>
    Fibre.inj_pol _ (add_left_cancel e))
  have e : univ.filter (fun y : (Fin n → K) => S (origin n r π y)) =
      univ.filter (fun y : (Fin n → K) => origin n r π y ∈ B) := by
    apply filter_congr
    intro y _
    have hy : Fibre.Good (n+r) (origin n r π y) :=
      Fibre.good_out (Rank.monic_mono π) (Rank.deg_mono π) y
    rw [hB,and_iff_right hy]
  rw [e,← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ B, (Fintype.card K:ℝ)^((n-2*r+2)/3) := by
      apply sum_congr rfl
      intro w hw
      obtain ⟨c,hc⟩ := Fibre.onto hn (Rank.monic_mono π) (Rank.deg_mono π)
        (mem_filter.mp hπ).2 w ((hB w).mp hw).1
      change origin n r π c = w at hc
      let m := (n-2*r+2)/3
      choose v hv hz using exists_ker_vec n r π hπ
      have hcnt : (univ.filter (fun y : Fin n → K => origin n r π y = w)).card =
          (univ : Finset (Fin m → K)).card := by
        symm
        refine card_bij (fun x _ => c + v x) ?_ ?_ ?_
        · intro x _
          exact mem_filter.mpr ⟨mem_univ _,by rw [affine, hz, add_zero, hc]⟩
        · intro x _ y _ hxy
          have eq := congrArg (Rank.poly n) (add_left_cancel hxy)
          rw [hv,hv] at eq
          exact Fibre.inj_pol _ (Fibre.cube_inj
            (mul_left_cancel₀ (pow_ne_zero 2 (Rank.monic_mono π).ne_zero) eq))
        · intro y hy
          have ey : origin n r π y = origin n r π c := (mem_filter.mp hy).2.trans hc.symm
          have ht := Fibre.out_eq (n := n) (p := Rank.mono r π) (a := y) (b := c) ey
          obtain ⟨x,hx⟩ := (Fibre.ker (Rank.monic_mono π) (Rank.deg_mono π)
            (mem_filter.mp hπ).2 _ _ (Fibre.low_pol _ y) (Fibre.low_pol _ c)).mp ht
          refine ⟨x,mem_univ _,?_⟩
          apply Rank.poly_inj n
          rw [pol_add,hv]
          change Rank.poly n y - Rank.poly n c = Rank.mono r π ^ 2 * Rank.poly m x ^ 3 at hx
          rw [← hx,add_sub_cancel]
      rw [hcnt,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hA]

theorem ratio {n r : ℕ} (hn : 2*r < n) (π : (Fin r → K)) (hπ : π ∈ Rank.omegaSet (K := K) r) (S R : (Polynomial K) → Prop) :
    ((univ.filter (fun y : (Fin n → K) => S (origin n r π y))).card:ℝ) /
    ((univ.filter (fun y : (Fin n → K) => R (origin n r π y))).card:ℝ) =
    ((@Finset.filter ((Fin (n+r-1) → K)) (fun c => S (toA n r c)) (Classical.decPred _) (aset (K := K) (n+r-1))).card:ℝ) /
    ((@Finset.filter ((Fin (n+r-1) → K)) (fun c => R (toA n r c)) (Classical.decPred _) (aset (K := K) (n+r-1))).card:ℝ) := by
  rw [cnt hn π hπ S,cnt hn π hπ R,mul_div_mul_right _ _ (by positivity)]

theorem dist {n r : ℕ} (hn : 2*r < n) (π : (Fin r → K)) (hπ : π ∈ Rank.omegaSet (K := K) r) (S : (Polynomial K) → Prop) :
    ((univ.filter (fun y : (Fin n → K) => S (origin n r π y))).card:ℝ) / (Fintype.card K:ℝ)^n =
    ((@Finset.filter ((Fin (n+r-1) → K)) (fun c => S (toA n r c)) (Classical.decPred _) (aset (K := K) (n+r-1))).card:ℝ) /
    ((aset (K := K) (n+r-1)).card:ℝ) := by
  simpa only [filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] using ratio hn π hπ S (fun _ => True)

def ray (N L : ℕ) (Q u v : (Polynomial K)) : Prop :=
  Q ∣ (u-v) ∧ (u-v = 0 ∨ (u-v).natDegree + L ≤ N)

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem rayEq {G : Type} (N L : ℕ) (Q : (Polynomial K)) (a : G → (Polynomial K)) :
    Equivalence (fun y z => ray N L Q (a y) (a z)) := by
  constructor
  · intro x
    simp [ray]
  · intro x y h
    unfold ray at *
    rw [← neg_sub, natDegree_neg, neg_eq_zero, dvd_neg]
    exact h
  · intro x y z h k
    unfold ray at *
    rw [← sub_add_sub_cancel (a x) (a y) (a z)]
    refine ⟨dvd_add h.1 k.1,?_⟩
    rcases h.2 with hx|hx
    · rw [hx,zero_add]
      exact k.2
    rcases k.2 with hy|hy
    · rw [hy,add_zero]
      exact Or.inr hx
    right
    have he := natDegree_add_le (a x - a y) (a y - a z)
    omega

def rnk (n r L : ℕ) (Q : (Polynomial K)) (ε : ℝ) : Prop :=
  ∀ π : (Fin r → K), π ∈ Rank.omegaSet (K := K) r → ∀ ξ : (Polynomial K) →ₗ[K] K,
    (∃ u : (Polynomial K), ((u = 0 ∨ u.natDegree < n+r-1) ∧ (∀ i : ℕ, i % 3 = 2 → u.coeff i = 0)) ∧
     Q ∣ u ∧ (u = 0 ∨ u.natDegree+L ≤ n+r-1) ∧ ξ u ≠ 0) →
      (((Rank.omegaSet (K := K) r).filter (Common n r π ξ)).card : ℝ) / ((Rank.omegaSet (K := K) r).card:ℝ) ≤ ε

theorem support {n r L : ℕ} {Q : (Polynomial K)} {ε : ℝ} (hε : 0 ≤ ε) (hr : rnk n r L Q ε)
    (f : ↥(Rank.omegaSet (K := K) r) → (Fin n → K) → ℝ)
    (hinv : ∀ π y z, origin n r π.val y = origin n r π.val z → f π y = f π z)
    (hmean : ∀ π (b : (Fin n → K) → ℂ),
      (∀ y z, ray (n+r-1) L Q (origin n r π.val y) (origin n r π.val z) → b y = b z) →
        (𝔼 y, (f π y : ℂ) * b y) = 0)
    (χ : AddChar ((Fin n → K)) ℂ) :
    (𝔼 π : ↥(Rank.omegaSet (K := K) r), if hat (f π) χ ≠ 0 then (1:ℝ) else 0) ≤ ε := by
  have hf (π : ↥(Rank.omegaSet (K := K) r)) (hp : hat (f π) χ ≠ 0) (z : (Fin n → K)) (hz : T n r π.val z = 0) :
      χ z = 1 := by
    have h : (fun y => f π (y+z)) = f π := by
      funext y
      apply hinv
      rw [affine,hz,add_zero]
    apply mul_right_cancel₀ hp
    rw [← hat_shift, h, one_mul]
  by_cases h : ∃ π, hat (f π) χ ≠ 0
  · obtain ⟨π,hπ⟩ := h
    -- The annihilator of all scalar multiples is a linear subspace, even
    -- though the kernel of the additive character need not be one.
    let D : Submodule K (Fin n → K) := {
      carrier := {x | ∀ a : K, χ (a • x) = 1}
      zero_mem' := fun a => by rw [smul_zero, χ.map_zero_eq_one], add_mem' := by
        intro x y hx hy a
        rw [smul_add, χ.map_add_eq_mul, hx a, hy a, one_mul]
      smul_mem' := by
        intro a x hx b
        rw [smul_smul]
        exact hx (b*a) }
    have hker (τ : ↥(Rank.omegaSet (K := K) r)) (ht : hat (f τ) χ ≠ 0)
        (x : Fin n → K) (hx : T n r τ.val x = 0) : x ∈ D := by
      intro a
      exact hf τ ht _ (by rw [map_smul,hx,smul_zero])
    let E := D.map (T n r π.val)
    have hex : ∃ y z : Fin n → K, ray (n+r-1) L Q (origin n r π.val y) (origin n r π.val z) ∧
        T n r π.val (y-z) ∉ E := by
      by_contra! hall
      apply hπ
      apply hmean
      intro y z hh
      obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp (hall y z hh)
      have hv := hker π hπ (y-z-u) (by rw [map_sub,he,sub_self])
      have hw : y-z ∈ D := by simpa only [sub_add_cancel] using D.add_mem hv hu
      have hz : χ (y-z) = 1 := by simpa only [one_smul] using hw (1:K)
      have hz0 : χ z ≠ 0 := fun h0 => by simpa [h0] using AddChar.norm_apply χ z
      rw [AddChar.map_sub_eq_div, div_eq_one_iff_eq hz0] at hz
      rw [hz]
    obtain ⟨y,z,hh,hout⟩ := hex
    obtain ⟨ξ,hξ,hE⟩ := Submodule.exists_le_ker_of_notMem hout
    have hv : (((Rank.omegaSet (K := K) r).filter (Common n r π.val ξ)).card:ℝ) /
        ((Rank.omegaSet (K := K) r).card:ℝ) ≤ ε := by
      apply hr π.val π.property ξ
      have lo : ∀ a, Fibre.Low (n+r-1)
          (origin n r π.val a - derivative (X^(n+r))) := fun a => (origin_adm _ _ π.val a).1
      have eq : origin n r π.val y - origin n r π.val z = T n r π.val (y-z) := by
        have h' := affine n r π.val z (y-z)
        rw [add_sub_cancel] at h'
        rw [h', add_sub_cancel_left]
      have ht := Fibre.low_sub (lo y) (lo z)
      rw [sub_sub_sub_cancel_right] at ht
      have hi (i : ℕ) (hi : i % 3 = 2) :
          (origin n r π.val y - origin n r π.val z).coeff i = 0 := by
        rw [← sub_sub_sub_cancel_right _ _ (derivative (X^(n+r))),coeff_sub,
          (origin_adm _ _ π.val y).2 i hi, (origin_adm _ _ π.val z).2 i hi, sub_zero]
      refine ⟨_,⟨ht,hi⟩,hh.1,hh.2,?_⟩
      rwa [eq]
    have hk (τ : ↥(Rank.omegaSet (K := K) r)) (he : hat (f τ) χ ≠ 0) : Common n r π.val ξ τ.val := by
      intro a
      obtain ⟨v,hv,h0⟩ := exists_ker_vec n r τ.val τ.property a
      rw [mul_assoc, ← hv]
      exact hE (Submodule.mem_map.mpr ⟨v,hker τ he v h0,rfl⟩)
    calc
      _ ≤ 𝔼 τ : ↥(Rank.omegaSet (K := K) r), if Common n r π.val ξ τ.val then (1:ℝ) else 0 := by
        apply expect_le_expect
        intro τ _
        split
        · next he => rw [ite_eq_left (hk τ he)]
        · split <;> norm_num
      _ ≤ ε := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.sum_coe_sort
          (Rank.omegaSet (K := K) r) (fun τ => if Common n r π.val ξ τ then (1:ℝ) else 0)]
        simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hv
  have he (π : ↥(Rank.omegaSet (K := K) r)) : hat (f π) χ = 0 := not_ne_iff.mp (not_exists.mp h π)
  simp [he,hε]

noncomputable def pRay (n r L : ℕ) (Q : (Polynomial K)) (S : (Fin r → K) → (Polynomial K) → Prop) (π : (Fin r → K)) (u : (Polynomial K)) : ℝ :=
  ((@Finset.filter ((Fin (n+r-1) → K))
    (fun z => ray (n+r-1) L Q u (toA n r z) ∧ S π (toA n r z)) (Classical.decPred _)
    (aset (K := K) (n+r-1))).card:ℝ) /
  ((@Finset.filter ((Fin (n+r-1) → K)) (fun z => ray (n+r-1) L Q u (toA n r z)) (Classical.decPred _)
    (aset (K := K) (n+r-1))).card:ℝ)

noncomputable def wtRay (n r L : ℕ) (Q : (Polynomial K)) (S : (Fin r → K) → (Polynomial K) → Prop) (a : ℝ) (y : (Fin n → K)) : ℝ :=
  (∑ π ∈ Rank.omegaSet (K := K) r, goodWt a (pRay n r L Q S π (origin n r π y)) (S π (origin n r π y))) /
  ((Rank.omegaSet (K := K) r).card:ℝ)

noncomputable def missRay (n r L : ℕ) (Q : (Polynomial K)) (S : (Fin r → K) → (Polynomial K) → Prop) (a : ℝ) (π : (Fin r → K)) : ℝ :=
  ((@Finset.filter ((Fin (n+r-1) → K))
    (fun z => pRay n r L Q S π (toA n r z) < a) (Classical.decPred _) (aset (K := K) (n+r-1))).card:ℝ) /
    ((aset (K := K) (n+r-1)).card:ℝ)

omit [Field K] [DecidableEq K] [CharP K 3] in
lemma vec_mean (n : ℕ) (f : (Fin n → K) → ℝ) :
    (𝔼 y, f y) = (∑ y, f y) / (Fintype.card K:ℝ)^n := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

omit [DecidableEq K] [CharP K 3] in
lemma idx_mean (r : ℕ) (f : (Fin r → K) → ℝ) :
    (𝔼 π : ↥(Rank.omegaSet (K := K) r), f π.val) = (∑ π ∈ Rank.omegaSet (K := K) r, f π) / ((Rank.omegaSet (K := K) r).card:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.sum_coe_sort _ f]

set_option maxHeartbeats 1100000 in
theorem assembly (n r L : ℕ) (Q : (Polynomial K)) (a ε : ℝ)
    (hn : 2*r < n) (ha : 0 < a) (he : 0 ≤ ε) (hs : 1 ≤ (Rank.omegaSet (K := K) r).card)
    (hr : rnk n r L Q ε) (S : (Fin r → K) → (Polynomial K) → Prop) :
    ((∑ y, wtRay n r L Q S a y) / (Fintype.card K:ℝ)^n ≤ 1) ∧
    ((∑ y, (1-wtRay n r L Q S a y)^2) / (Fintype.card K:ℝ)^n ≤
      2*((ε + ((Rank.omegaSet (K := K) r).card:ℝ)⁻¹)/a + (∑ π ∈ Rank.omegaSet (K := K) r, missRay n r L Q S a π) /
      ((Rank.omegaSet (K := K) r).card:ℝ))) := by
  have : Nonempty (↥(Rank.omegaSet (K := K) r)) := (card_pos.mp hs).to_subtype
  let u (π : ↥(Rank.omegaSet (K := K) r)) := origin n r π.val
  let p := pRay n r L Q S
  let g (π : ↥(Rank.omegaSet (K := K) r)) (y : (Fin n → K)) := goodWt a (p π.val (u π y)) (S π.val (u π y))
  let b (π : ↥(Rank.omegaSet (K := K) r)) (y : (Fin n → K)) := miss a (p π.val (u π y))
  let f (π : ↥(Rank.omegaSet (K := K) r)) (y : (Fin n → K)) := g π y - (1 - b π y)
  have hw (π : ↥(Rank.omegaSet (K := K) r)) :
      (𝔼 y, g π y) ≤ 1 ∧ (𝔼 y, (f π y)^2) ≤ a⁻¹ ∧
        ∀ l : (Fin n → K) → ℂ, (∀ y z, ray (n+r-1) L Q (u π y) (u π z) → l y = l z) →
          (𝔼 y, (f π y : ℂ) * l y) = 0 := by
    let R (y z : (Fin n → K)) := ray (n+r-1) L Q (u π y) (u π z)
    let S' (y : (Fin n → K)) := S π.val (u π y)
    have hp (y : (Fin n → K)) : prob R S' y = p π.val (u π y) := by
      refine Eq.trans ?_ (ratio hn π.val π.property (fun v => ray (n+r-1) L Q (u π y) v ∧ S π.val v)
        (ray (n+r-1) L Q (u π y)))
      unfold prob
      congr 3
      ext z
      simp only [R, S', u, mem_filter, mem_univ, true_and]
    have ht := weights R (rayEq _ _ _ (u π)) S' a ha
    dsimp only at ht
    simp only [hp] at ht
    exact ht
  have heq (y : (Fin n → K)) : wtRay n r L Q S a y = 𝔼 π, g π y :=
    (idx_mean r (fun π => goodWt a (p π (origin n r π y)) (S π (origin n r π y)))).symm
  rw [← vec_mean, ← vec_mean, ← idx_mean]
  simp only [heq]
  constructor
  · rw [expect_comm]
    exact expect_le univ_nonempty fun π _ => (hw π).1
  have hb (π : ↥(Rank.omegaSet (K := K) r)) : (𝔼 y, b π y) = missRay n r L Q S a π.val := by
    refine Eq.trans ?_ (CH.dist hn π.val π.property (fun w => p π.val w < a))
    rw [vec_mean, Finset.card_filter]
    simp [b,miss,u]
  refine mix g f b _ _ (fun π y => by unfold b miss; split <;> simp) (fun _ _ => rfl) ?_
    (expect_le_expect fun π _ => le_of_eq (hb π))
  have hinv (π : ↥(Rank.omegaSet (K := K) r)) (y z : (Fin n → K)) (h : origin n r π.val y = origin n r π.val z) :
      f π y = f π z := by simp only [f,g,b,u,h]
  have ht := schur f ε a⁻¹ he (support he hr f hinv (fun π => (hw π).2.2))
    (fun π => (hw π).2.1)
  rw [div_eq_mul_inv]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

end CH

end ConicRankFqR02

open ConicRankFqR02

set_option maxHeartbeats 2300000 in
theorem Conjectures.TwinPrimes.FqChar3ConicParsevalThreeRankAndLaurent : ((
  ∃ (cTop : ℕ), 1 ≤ cTop ∧
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  (∀ (w₀ w₁ w₂ u₀ u₁ u₂ : Polynomial K),
    let S : Polynomial K := Polynomial.X;
    let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
      ![![w₀, w₁, w₂], ![w₁, w₂, S * w₀], ![w₂, S * w₀, S * w₁]];
    (Matrix.det M = -(S ^ 2 * w₀ ^ 3 + S * w₁ ^ 3 + w₂ ^ 3)) ∧
    (Matrix.det M = 0 ↔ w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0) ∧
    (let tau : Polynomial K :=
      u₀.comp (Polynomial.X ^ 3) + Polynomial.X * u₁.comp (Polynomial.X ^ 3) +
        Polynomial.X ^ 2 * u₂.comp (Polynomial.X ^ 3);
     let A₀ : Polynomial K := u₀ ^ 2 + 2 * S * u₁ * u₂;
     let A₁ : Polynomial K := 2 * u₀ * u₁ + S * u₂ ^ 2;
     let A₂ : Polynomial K := u₁ ^ 2 + 2 * u₀ * u₂;
     tau ^ 2 = A₀.comp (Polynomial.X ^ 3) + Polynomial.X * A₁.comp (Polynomial.X ^ 3) +
       Polynomial.X ^ 2 * A₂.comp (Polynomial.X ^ 3))) ∧
  (∀ (p P₀ P₁ P₂ : Polynomial K) (e : ℕ),
    p.Monic → Irreducible p → 1 ≤ e → (¬(p ∣ P₀) ∨ ¬(p ∣ P₁) ∨ ¬(p ∣ P₂)) →
    let dp : ℕ := p.natDegree;
    let Qp : Polynomial K → Polynomial K → Polynomial K → Polynomial K :=
      fun u₀ u₁ u₂ =>
        P₀ * (u₀ ^ 2 + 2 * Polynomial.X * u₁ * u₂) +
        P₁ * (2 * u₀ * u₁ + Polynomial.X * u₂ ^ 2) +
        P₂ * (u₁ ^ 2 + 2 * u₀ * u₂);
    (@Finset.filter ((Fin (e * dp) → K) × (Fin (e * dp) → K) × (Fin (e * dp) → K))
      (fun u => p ^ e ∣ Qp (poly (e * dp) u.1) (poly (e * dp) u.2.1) (poly (e * dp) u.2.2))
      (Classical.decPred _) Finset.univ).card
      ≤ 2 * q ^ (3 * e * dp - ((e + 1) / 2) * dp)) ∧
  (∃ (A₁ : ℝ), 0 < A₁ ∧
    ∀ (C : ℕ), 1 ≤ C → ∃ (n₀ : ℕ), ∀ (n r : ℕ), n₀ ≤ n →
      100 * r ≤ n → 10 * C ≤ r → ¬(3 ∣ n + r) →
      let N : ℕ := n + r - 1;
      let m : ℕ := (n - 2 * r + 2) / 3;
      let Qstar : Polynomial K := QstarOf C;
      let isV : Polynomial K → Prop :=
        fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
      let Omega : Finset (Fin r → K) :=
        @Finset.filter (Fin r → K) (fun c => Squarefree (monicPoly r c))
          (Classical.decPred _) Finset.univ;
      ∀ (πc : Fin r → K), πc ∈ Omega →
        ∀ (ξ : Polynomial K →ₗ[K] K),
          (∃ U : Polynomial K, isV U ∧ Qstar ∣ U ∧
            (U = 0 ∨ U.natDegree + cTop * C ≤ N) ∧ ξ U ≠ 0) →
          (((@Finset.filter (Fin r → K)
              (fun τc => ∀ x : Fin m → K,
                ξ (Polynomial.derivative (monicPoly r πc * monicPoly r τc ^ 2 * poly m x ^ 3)) = 0)
              (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ))
            ≤ A₁ * (q : ℝ) ^ (-((C : ℝ) / 120))) ∧
  (∀ (n r cTopArg : ℕ) (S : Polynomial K) (c₀ ε : ℝ),
    2 * r < n → ¬(3 ∣ n + r) → S ≠ 0 → 0 < c₀ → 0 ≤ ε →
    let N : ℕ := n + r - 1;
    let m : ℕ := (n - 2 * r + 2) / 3;
    let isV : Polynomial K → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let Aset : Finset (Fin N → K) :=
      @Finset.filter (Fin N → K)
        (fun c => ∀ i : Fin N, (i : ℕ) % 3 = 2 → c i = 0)
        (Classical.decPred _) Finset.univ;
    let toA : (Fin N → K) → Polynomial K := fun c =>
      Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + r)) + poly N c;
    let Omega : Finset (Fin r → K) :=
      @Finset.filter (Fin r → K) (fun c => Squarefree (monicPoly r c))
        (Classical.decPred _) Finset.univ;
    let sameRay : Polynomial K → Polynomial K → Prop := fun U₁ U₂ =>
      S ∣ (U₁ - U₂) ∧ (U₁ - U₂ = 0 ∨ (U₁ - U₂).natDegree + cTopArg ≤ N);
    1 ≤ Omega.card →
    (∀ (πc : Fin r → K), πc ∈ Omega →
      ∀ (ξ : Polynomial K →ₗ[K] K),
        (∃ U : Polynomial K, isV U ∧ S ∣ U ∧
          (U = 0 ∨ U.natDegree + cTopArg ≤ N) ∧ ξ U ≠ 0) →
        (((@Finset.filter (Fin r → K)
            (fun τc => ∀ x : Fin m → K,
              ξ (Polynomial.derivative (monicPoly r πc * monicPoly r τc ^ 2 * poly m x ^ 3)) = 0)
            (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ)) ≤ ε) →
    ∀ (Good : (Fin r → K) → Polynomial K → Prop),
      let pπ : (Fin r → K) → Polynomial K → ℝ := fun πc U =>
        ((@Finset.filter (Fin N → K) (fun uc => sameRay U (toA uc) ∧ Good πc (toA uc))
            (Classical.decPred _) Aset).card : ℝ) /
          ((@Finset.filter (Fin N → K) (fun uc => sameRay U (toA uc))
            (Classical.decPred _) Aset).card : ℝ);
      let gπ : (Fin r → K) → Polynomial K → ℝ := fun πc U =>
        @ite ℝ (c₀ ≤ pπ πc U ∧ Good πc U) (Classical.propDecidable _) (pπ πc U)⁻¹ 0;
      let W : (Fin n → K) → ℝ := fun fc =>
        (∑ πc ∈ Omega, gπ πc (Polynomial.derivative (monicPoly r πc * monicPoly n fc))) /
          (Omega.card : ℝ);
      ((∑ fc : Fin n → K, W fc) / ((q : ℝ) ^ n) ≤ 1) ∧
      ((∑ fc : Fin n → K, (1 - W fc) ^ 2) / ((q : ℝ) ^ n) ≤
        2 * ((ε + (Omega.card : ℝ)⁻¹) / c₀ +
          (∑ πc ∈ Omega,
            ((@Finset.filter (Fin N → K) (fun uc => pπ πc (toA uc) < c₀)
                (Classical.decPred _) Aset).card : ℝ) / (Aset.card : ℝ)) / (Omega.card : ℝ))))
)) := by
  classical
  refine ⟨60,by decide,?_⟩
  intro K _ _ _ _ q poly monicPoly QstarOf
  refine ⟨Rank.rank_det,?_,⟨4 * (q:ℝ),by unfold q; positivity,?_⟩,?_⟩
  · intro p p₀ p₁ p₂ e h1 h2 h3 h4 dp Qp
    rw [Nat.mul_assoc 3 e dp]
    exact Rank.conic_final p p₀ p₁ p₂ e h1 h2 h3 h4
  · intro c hc
    refine ⟨0,?_⟩
    intro n r _ hn hr _ N m Qstar isV Omega πc hπ ξ hξ
    have hπ' : Rank.mono r πc ∈ Rank.mons r := Finset.mem_image.mpr ⟨πc,Finset.mem_univ _,rfl⟩
    have hsq : Squarefree (Rank.mono r πc) :=
      (Finset.mem_filter.mp (show πc ∈ Rank.omegaSet r from hπ)).2
    exact Rank.ratio_estimate q (Rank.q_lower (K := K)) (by omega : c/18 ≤ r)
      (Rank.pool_card (π := Rank.mono r πc) (ξ := ξ) (m := m) rfl hc hr hn hπ' hsq hξ)
      (Rank.omega_card (K := K) r)
  · intro n r L S a ε hn _ _ ha he N m isV Aset toA Omega sameRay hs hr Good
    exact CH.assembly n r L S a ε hn ha he hs hr Good
