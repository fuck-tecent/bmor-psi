import Mathlib

namespace EDKL

open scoped Classical
open Polynomial

section Basic
variable {K : Type} [Field K] [Fintype K]

noncomputable def lowP (d : ℕ) : Finset (Polynomial K) :=
  @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _)
    (fun c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ

noncomputable def unitsP (u : Polynomial K) : Finset (Polynomial K) :=
  @Finset.filter (Polynomial K) (fun x => IsCoprime x u) (Classical.decPred _) (lowP u.natDegree)

noncomputable def tauP (u : Polynomial K) : ℕ :=
  ((lowP (u.natDegree + 1)).filter (fun e => e.Monic ∧ e ∣ u)).card

noncomputable def chiK (tr : K →+ ZMod (ringChar K)) (k : K) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr k).val : ℕ) : ℂ) / ((ringChar K : ℕ) : ℂ))

noncomputable def psiP (tr : K →+ ZMod (ringChar K)) (u num : Polynomial K) : ℂ :=
  if u.natDegree = 0 then 1 else chiK tr ((num % u).coeff (u.natDegree - 1))

omit [Fintype K] in
lemma polyOfVec_coeff {d : ℕ} (c : Fin d → K) (j : ℕ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

lemma mem_lowP_iff {d : ℕ} {f : Polynomial K} :
    f ∈ lowP d ↔ ∀ j ≥ d, f.coeff j = 0 := by
  constructor
  · intro hf j hj
    simp only [lowP, Finset.mem_image] at hf
    rcases hf with ⟨c, _, rfl⟩
    rw [polyOfVec_coeff]
    exact dite_eq_right_iff.mpr (fun h => by omega)
  · intro hf
    simp only [lowP, Finset.mem_image]
    refine ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [polyOfVec_coeff]
    by_cases hj : j < d
    · simp [hj]
    · simp only [hj, dite_false]
      exact (hf j (by omega)).symm

lemma mem_lowP {d : ℕ} {f : Polynomial K} :
    f ∈ lowP d ↔ f.degree < (d : WithBot ℕ) := by
  rw [mem_lowP_iff]
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hf0]
      norm_cast
      by_contra h
      have hge : d ≤ f.natDegree := Nat.le_of_not_lt h
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0 (hf f.natDegree hge)
  · intro hlt j hj
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))

lemma card_lowP (d : ℕ) : (lowP (K := K) d).card = (Fintype.card K) ^ d := by
  have hinj : Function.Injective
      (fun c : Fin d → K => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) := by
    intro c₁ c₂ h
    funext i
    have hc := congr_arg (fun p => p.coeff i.val) h
    simp only [polyOfVec_coeff, i.isLt, dite_true] at hc
    exact hc
  have : (lowP (K := K) d).card = (Finset.univ : Finset (Fin d → K)).card := by
    unfold lowP
    convert Finset.card_image_of_injective (Finset.univ : Finset (Fin d → K)) hinj
  rw [this]
  simp

lemma mod_mem_lowP {u : Polynomial K} (hu : u.Monic) (f : Polynomial K) :
    f % u ∈ lowP u.natDegree := by
  rw [mem_lowP, ← Polynomial.degree_eq_natDegree hu.ne_zero]
  exact Polynomial.degree_mod_lt f hu.ne_zero

lemma eq_of_dvd_sub {u : Polynomial K} (hu : u.Monic) {f g : Polynomial K}
    (hf : f ∈ lowP u.natDegree) (hg : g ∈ lowP u.natDegree) (h : u ∣ f - g) : f = g := by
  by_contra hne
  have hne' : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hle : u.degree ≤ (f - g).degree := Polynomial.degree_le_of_dvd h hne'
  have h1 : f.degree < u.degree := by
    rw [Polynomial.degree_eq_natDegree hu.ne_zero]; exact mem_lowP.mp hf
  have h2 : g.degree < u.degree := by
    rw [Polynomial.degree_eq_natDegree hu.ne_zero]; exact mem_lowP.mp hg
  exact not_lt_of_ge hle (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt h1 h2))

omit [Fintype K] in
lemma dvd_sub_mod (u f : Polynomial K) : u ∣ f - f % u := by
  have hdiv : u * (f / u) + f % u = f := EuclideanDomain.div_add_mod f u
  exact ⟨f / u, by linear_combination -hdiv⟩

lemma mod_eq_of_mem {u : Polynomial K} (hu : u.Monic) {f : Polynomial K}
    (hf : f ∈ lowP u.natDegree) : f % u = f :=
  eq_of_dvd_sub hu (mod_mem_lowP hu f) hf (by
    have := dvd_sub_mod u f
    have h2 : f % u - f = -(f - f % u) := by ring
    rw [h2]; exact (dvd_neg).mpr this)

omit [Fintype K] in
lemma isCoprime_mod_iff {f g : Polynomial K} : IsCoprime (f % g) g ↔ IsCoprime f g := by
  have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (f / g), ?_⟩
    calc
      a * f + (b - a * (f / g)) * g = a * (g * (f / g) + f % g) + (b - a * (f / g)) * g := by
        rw [hdiv]
      _ = a * (f % g) + b * g := by ring
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (f / g), ?_⟩
    calc
      a * (f % g) + (b + a * (f / g)) * g = a * (g * (f / g) + f % g) + b * g := by ring
      _ = a * f + b * g := by rw [hdiv]
      _ = 1 := hab

end Basic

section F2a
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma f2a_prime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)

instance f2a_neZero : NeZero (ringChar K) := ⟨(f2a_prime (K := K)).ne_zero⟩

lemma f2a_chiK_eq (tr : K →+ ZMod (ringChar K)) (k : K) :
    chiK tr k = ((ZMod.toCircle (tr k) : Circle) : ℂ) := by
  rw [ZMod.toCircle_apply]
  rfl

lemma f2a_chiK_add (tr : K →+ ZMod (ringChar K)) (a b : K) :
    chiK tr (a + b) = chiK tr a * chiK tr b := by
  rw [f2a_chiK_eq, f2a_chiK_eq, f2a_chiK_eq, map_add, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma f2a_norm_chiK (tr : K →+ ZMod (ringChar K)) (a : K) : ‖chiK tr a‖ = 1 := by
  rw [f2a_chiK_eq]
  exact Circle.norm_coe _

lemma f2a_chiK_neg (tr : K →+ ZMod (ringChar K)) (a : K) :
    chiK tr (-a) = star (chiK tr a) := by
  rw [f2a_chiK_eq, f2a_chiK_eq, map_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

lemma f2a_chiK_zero (tr : K →+ ZMod (ringChar K)) : chiK tr 0 = 1 := by
  rw [f2a_chiK_eq, map_zero, AddChar.map_zero_eq_one, Circle.coe_one]

lemma f2a_chiK_ne_one (tr : K →+ ZMod (ringChar K)) {k : K} (hk : tr k ≠ 0) :
    chiK tr k ≠ 1 := by
  rw [f2a_chiK_eq]
  intro h
  have h1 : ZMod.toCircle (tr k) = 1 := Circle.coe_eq_one.mp h
  have h2 : ZMod.toCircle (tr k) = ZMod.toCircle (0 : ZMod (ringChar K)) := by
    rw [h1, AddChar.map_zero_eq_one]
  exact hk (ZMod.injective_toCircle h2)

lemma f2a_mod_eq {u : Polynomial K} (hu : u.Monic) {a X : Polynomial K}
    (ha : a ∈ lowP u.natDegree) (h : u ∣ X - a) : X % u = a := by
  apply eq_of_dvd_sub hu (mod_mem_lowP hu X) ha
  have h1 := dvd_sub_mod u X
  have : X % u - a = (X - a) - (X - X % u) := by ring
  rw [this]
  exact dvd_sub h h1

lemma f2a_exists_ne_one (tr : K →+ ZMod (ringChar K)) (htr : ∃ x : K, tr x ≠ 0)
    {u : Polynomial K} (hu : u.Monic) (hd : u.natDegree ≠ 0) {b : Polynomial K}
    (hub : ¬ u ∣ b) : ∃ a0 ∈ lowP u.natDegree, psiP tr u (a0 * b) ≠ 1 := by
  obtain ⟨k, hk⟩ := htr
  have hu0 : u ≠ 0 := hu.ne_zero
  set g := EuclideanDomain.gcd b u with hg_def
  have hgu : g ∣ u := EuclideanDomain.gcd_dvd_right b u
  have hgb : g ∣ b := EuclideanDomain.gcd_dvd_left b u
  have hg0 : g ≠ 0 := fun h => hu0 (by rw [h] at hgu; exact zero_dvd_iff.mp hgu)
  have hgdeg : g.natDegree < u.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hgu hu0
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hub
      obtain ⟨w, hw⟩ := hgu
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hw
        exact hu0 hw
      have hdw : w.natDegree = 0 := by
        have := Polynomial.natDegree_mul hg0 hw0
        rw [← hw] at this
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdw] at hw
      have hc : w.coeff 0 ≠ 0 := by
        intro h
        rw [h, map_zero, mul_zero] at hw
        exact hu0 hw
      have hug : u ∣ g := ⟨Polynomial.C (w.coeff 0)⁻¹, by
        rw [hw, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, mul_one]⟩
      exact hug.trans hgb
  set m := u.natDegree - 1 - g.natDegree with hm
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have hbez : g = b * EuclideanDomain.gcdA b u + u * EuclideanDomain.gcdB b u :=
    EuclideanDomain.gcd_eq_gcd_ab b u
  have hPcoeff : (Polynomial.C (k * g.leadingCoeff⁻¹) * (g * Polynomial.X ^ m)).coeff
      (u.natDegree - 1) = k := by
    have : u.natDegree - 1 = g.natDegree + m := by omega
    rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow]
    have h2 : g.coeff g.natDegree = g.leadingCoeff := rfl
    rw [h2, mul_assoc, inv_mul_cancel₀ hlc, mul_one]
  have hPlow : Polynomial.C (k * g.leadingCoeff⁻¹) * (g * Polynomial.X ^ m) ∈ lowP u.natDegree := by
    rw [mem_lowP_iff]
    intro j hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (Polynomial.C (k * g.leadingCoeff⁻¹) * (g * Polynomial.X ^ m)).natDegree
        ≤ (g * Polynomial.X ^ m).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ g.natDegree + (Polynomial.X ^ m : Polynomial K).natDegree := Polynomial.natDegree_mul_le
      _ = g.natDegree + m := by rw [Polynomial.natDegree_X_pow]
      _ < j := by omega
  refine ⟨(Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m) % u,
    mod_mem_lowP hu _, ?_⟩
  have hmod : ((Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m) % u * b) % u
      = Polynomial.C (k * g.leadingCoeff⁻¹) * (g * Polynomial.X ^ m) := by
    apply f2a_mod_eq hu hPlow
    have h1 := dvd_sub_mod u (Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m)
    have : (Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m) % u * b
        - Polynomial.C (k * g.leadingCoeff⁻¹) * (g * Polynomial.X ^ m) =
        ((Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m) -
          (Polynomial.C (k * g.leadingCoeff⁻¹) * EuclideanDomain.gcdA b u * Polynomial.X ^ m) % u) * (-b)
        + u * (-(Polynomial.C (k * g.leadingCoeff⁻¹) * Polynomial.X ^ m * EuclideanDomain.gcdB b u)) := by
      linear_combination (-(Polynomial.C (k * g.leadingCoeff⁻¹) * Polynomial.X ^ m)) * hbez
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_right _ _)
  rw [psiP, if_neg hd, hmod, hPcoeff]
  exact f2a_chiK_ne_one tr hk

end F2a

section F2b
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem f2b_card_dvd_le (v : Polynomial K) (hv : v ≠ 0) (d : ℕ) (hvd : v.natDegree ≤ d) :
    ((lowP d).filter (fun z => v ∣ z)).card ≤ Fintype.card K ^ (d - v.natDegree) := by
  rw [← card_lowP (K := K) (d - v.natDegree)]
  apply Finset.card_le_card_of_injOn (fun z => z / v)
  · intro z hz
    have hz2 : z ∈ (lowP d).filter (fun z => v ∣ z) := hz
    simp only [Finset.mem_filter] at hz2
    obtain ⟨hzl, hdvd⟩ := hz2
    have hz' : v * (z / v) = z := EuclideanDomain.mul_div_cancel' hv hdvd
    show z / v ∈ lowP (d - v.natDegree)
    rw [mem_lowP]
    by_cases hq : z / v = 0
    · rw [hq, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hz0 : z ≠ 0 := by rw [← hz']; exact mul_ne_zero hv hq
      have hzd := mem_lowP.mp hzl
      rw [Polynomial.degree_eq_natDegree hz0] at hzd
      have hzd' : z.natDegree < d := by exact_mod_cast hzd
      have hdeg := Polynomial.natDegree_mul hv hq
      rw [hz'] at hdeg
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : (z / v).natDegree < d - v.natDegree)
  · intro z1 hz1 z2 hz2 heq
    have h1 : z1 ∈ (lowP d).filter (fun z => v ∣ z) := hz1
    have h2 : z2 ∈ (lowP d).filter (fun z => v ∣ z) := hz2
    simp only [Finset.mem_filter] at h1 h2
    dsimp only at heq
    rw [← EuclideanDomain.mul_div_cancel' hv h1.2, ← EuclideanDomain.mul_div_cancel' hv h2.2, heq]

end F2b

section F1
variable {K : Type} [Field K] [Fintype K]

noncomputable def f1_sig (D0 : ℕ) (v : Polynomial K) : ℕ :=
  ((lowP D0).filter (fun Q => Q.Monic ∧ Irreducible Q ∧ Q ∣ v)).card

lemma f1_sig_mono (D0 : ℕ) {v w : Polynomial K} (h : w ∣ v) : f1_sig D0 w ≤ f1_sig D0 v := by
  unfold f1_sig
  apply Finset.card_le_card
  intro Q hQ
  simp only [Finset.mem_filter] at hQ ⊢
  exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.trans h⟩

lemma f1_sig_lt (D0 : ℕ) {P v w : Polynomial K} (hP : P.Monic) (hPi : Irreducible P)
    (hPD : P.natDegree < D0) (hPv : P ∣ v) (hPw : ¬ P ∣ w) (h : w ∣ v) :
    f1_sig D0 w < f1_sig D0 v := by
  unfold f1_sig
  apply Finset.card_lt_card
  refine HasSubset.Subset.ssubset_of_not_subset ?_ ?_
  · intro Q hQ
    simp only [Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.trans h⟩
  · intro hsub
    have hPmem : P ∈ (lowP D0).filter (fun Q => Q.Monic ∧ Irreducible Q ∧ Q ∣ v) := by
      simp only [Finset.mem_filter]
      refine ⟨?_, hP, hPi, hPv⟩
      rw [mem_lowP, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact_mod_cast hPD
    have := hsub hPmem
    simp only [Finset.mem_filter] at this
    exact hPw this.2.2.2

lemma f1_sig_le (D0 : ℕ) (v : Polynomial K) : f1_sig D0 v ≤ Fintype.card K ^ D0 := by
  unfold f1_sig
  rw [← card_lowP (K := K) D0]
  exact Finset.card_filter_le _ _

lemma f1_tau_peel {P w : Polynomial K} (hP : P.Monic) (hPi : Irreducible P) (hw : w.Monic)
    (hPw : ¬ P ∣ w) (a : ℕ) : tauP (P ^ a * w) ≤ (a + 1) * tauP w := by
  unfold tauP
  have hsub : (lowP ((P ^ a * w).natDegree + 1)).filter (fun e => e.Monic ∧ e ∣ P ^ a * w) ⊆
      ((Finset.range (a + 1)) ×ˢ ((lowP (w.natDegree + 1)).filter
        (fun e => e.Monic ∧ e ∣ w))).image (fun x => P ^ x.1 * x.2) := by
    intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨-, heM, hediv⟩ := he
    obtain ⟨i, e', he'P, rfl⟩ := WfDvdMonoid.max_power_factor heM.ne_zero hPi
    have he'M : e'.Monic := (hP.pow i).of_mul_monic_left heM
    have hcop : IsCoprime (P ^ a) e' := ((hPi.coprime_iff_not_dvd).mpr he'P).pow_left
    have he'w : e' ∣ w := hcop.symm.dvd_of_dvd_mul_left ((dvd_mul_left e' (P ^ i)).trans hediv)
    have hia : i < a + 1 := by
      by_contra hlt
      push_neg at hlt
      have h1 : P ^ (a + 1) ∣ P ^ a * w :=
        (pow_dvd_pow P hlt).trans ((dvd_mul_right _ _).trans hediv)
      rw [pow_succ] at h1
      exact hPw ((mul_dvd_mul_iff_left (pow_ne_zero a hPi.ne_zero)).mp h1)
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Prod.exists]
    refine ⟨i, e', ⟨hia, ?_, he'M, he'w⟩, rfl⟩
    rw [mem_lowP, Polynomial.degree_eq_natDegree he'M.ne_zero]
    have := Polynomial.natDegree_le_of_dvd he'w hw.ne_zero
    exact_mod_cast Nat.lt_succ_of_le this
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]

lemma f1_deg_lift {P v a b : Polynomial K} (hP : P.Monic) (hv : v.Monic)
    (ha : a ∈ lowP v.natDegree) (hb : b ∈ lowP P.natDegree) :
    a + v * b ∈ lowP (P * v).natDegree := by
  rw [hP.natDegree_mul hv, mem_lowP]
  rw [mem_lowP] at ha hb
  have h1 : a.degree < ((P.natDegree + v.natDegree : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le ha (by exact_mod_cast Nat.le_add_left _ _)
  have h2 : (v * b).degree < ((P.natDegree + v.natDegree : ℕ) : WithBot ℕ) := by
    by_cases hb0 : b = 0
    · rw [hb0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hbn : b.natDegree < P.natDegree := by
        rw [Polynomial.degree_eq_natDegree hb0] at hb; exact_mod_cast hb
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hv.ne_zero,
        Polynomial.degree_eq_natDegree hb0]
      norm_cast
      omega
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)

lemma f1_lift {P v : Polynomial K} (hP : P.Monic) (hPi : Irreducible P) (hv : v.Monic) :
    Fintype.card K ^ P.natDegree * (unitsP v).card ≤
      (unitsP (P * v)).card + (if P ∣ v then 0 else (unitsP v).card) := by
  have hmemU : ∀ x, x ∈ unitsP v ↔ x ∈ lowP v.natDegree ∧ IsCoprime x v := by
    intro x; simp only [unitsP, Finset.mem_filter]
  have hmemUP : ∀ x, x ∈ unitsP (P * v) ↔ x ∈ lowP (P * v).natDegree ∧ IsCoprime x (P * v) := by
    intro x; simp only [unitsP, Finset.mem_filter]
  have hSc : ((unitsP v) ×ˢ (lowP (K := K) P.natDegree)).card =
      (unitsP v).card * Fintype.card K ^ P.natDegree := by
    rw [Finset.card_product, card_lowP]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (unitsP v) ×ˢ (lowP (K := K) P.natDegree)) (fun x => ¬ P ∣ x.1 + v * x.2)
  have hinj : ∀ x ∈ (unitsP v) ×ˢ (lowP (K := K) P.natDegree),
      ∀ y ∈ (unitsP v) ×ˢ (lowP (K := K) P.natDegree),
      x.1 + v * x.2 = y.1 + v * y.2 → x = y := by
    intro x hx y hy hxy
    rw [Finset.mem_product] at hx hy
    have h1 : x.1 = y.1 := eq_of_dvd_sub hv ((hmemU _).mp hx.1).1 ((hmemU _).mp hy.1).1
      ⟨y.2 - x.2, by linear_combination hxy⟩
    have h2 : v * x.2 = v * y.2 := by rw [h1] at hxy; exact add_left_cancel hxy
    exact Prod.ext h1 (mul_left_cancel₀ hv.ne_zero h2)
  have hgood : ((unitsP v ×ˢ lowP (K := K) P.natDegree).filter
      (fun x => ¬ P ∣ x.1 + v * x.2)).card ≤ (unitsP (P * v)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x.1 + v * x.2)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx
      obtain ⟨⟨hx1, hx2⟩, hnd⟩ := hx
      simp only [Finset.mem_coe]
      show x.1 + v * x.2 ∈ unitsP (P * v)
      rw [hmemUP]
      obtain ⟨hx1l, hx1c⟩ := (hmemU _).mp hx1
      refine ⟨f1_deg_lift hP hv hx1l hx2, ?_⟩
      exact IsCoprime.mul_right ((hPi.coprime_iff_not_dvd.mpr hnd).symm)
        (hx1c.add_mul_left_left x.2)
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      exact hinj x hx.1 y hy.1 hxy
  rw [hSc] at hsplit
  rw [mul_comm, ← hsplit]
  apply add_le_add hgood
  split_ifs with hPv
  · apply le_of_eq
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
    intro x hx hPx
    rw [Finset.mem_product] at hx
    have hx1c := ((hmemU _).mp hx.1).2
    have hPx1 : P ∣ x.1 := by
      have := dvd_sub hPx (dvd_mul_of_dvd_left hPv x.2)
      simpa using this
    exact hPi.not_isUnit (hx1c.isUnit_of_dvd' hPx1 hPv)
  · apply Finset.card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx
      exact hx.1.1
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, not_not] at hx hy
      have hxy1 : x.1 = y.1 := hxy
      have hd : P ∣ v * (x.2 - y.2) := by
        have := dvd_sub hx.2 hy.2
        rw [hxy1] at this
        have e : y.1 + v * x.2 - (y.1 + v * y.2) = v * (x.2 - y.2) := by ring
        rw [e] at this; exact this
      have hd2 : P ∣ x.2 - y.2 := (hPi.prime.dvd_or_dvd hd).resolve_left hPv
      exact Prod.ext hxy1 (eq_of_dvd_sub hP hx.1.2 hy.1.2 hd2)

lemma f1_lift_dvd {P v : Polynomial K} (hP : P.Monic) (hPi : Irreducible P) (hv : v.Monic)
    (hPv : P ∣ v) : Fintype.card K ^ P.natDegree * (unitsP v).card ≤ (unitsP (P * v)).card := by
  have h := f1_lift hP hPi hv
  rw [if_pos hPv, add_zero] at h
  exact h

lemma f1_lift_two {P v : Polynomial K} (hP : P.Monic) (hPi : Irreducible P) (hv : v.Monic) :
    Fintype.card K ^ P.natDegree * (unitsP v).card ≤ 2 * (unitsP (P * v)).card := by
  have h := f1_lift hP hPi hv
  have hq : 2 ≤ Fintype.card K ^ P.natDegree :=
    (Fintype.one_lt_card).trans_le (Nat.le_self_pow hPi.natDegree_pos.ne' _)
  have h2 : 2 * (unitsP v).card ≤ Fintype.card K ^ P.natDegree * (unitsP v).card :=
    Nat.mul_le_mul_right _ hq
  generalize Fintype.card K ^ P.natDegree * (unitsP v).card = A at h h2 ⊢
  split_ifs at h <;> omega

lemma f1_units_pow {P w : Polynomial K} (hP : P.Monic) (hPi : Irreducible P) (hw : w.Monic)
    (a : ℕ) (ha : 1 ≤ a) :
    Fintype.card K ^ (a * P.natDegree) * (unitsP w).card ≤ 2 * (unitsP (P ^ a * w)).card := by
  induction a with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simpa using f1_lift_two hP hPi hw
    · have ih' := ih hpos
      have hdv : P ∣ P ^ m * w := dvd_mul_of_dvd_left (dvd_pow_self P hpos.ne') w
      have hl := f1_lift_dvd hP hPi ((hP.pow m).mul hw) hdv
      rw [show P * (P ^ m * w) = P ^ (m + 1) * w by ring] at hl
      calc Fintype.card K ^ ((m + 1) * P.natDegree) * (unitsP w).card
          = Fintype.card K ^ P.natDegree *
              (Fintype.card K ^ (m * P.natDegree) * (unitsP w).card) := by
            rw [show (m + 1) * P.natDegree = P.natDegree + m * P.natDegree by ring, pow_add]; ring
        _ ≤ Fintype.card K ^ P.natDegree * (2 * (unitsP (P ^ m * w)).card) :=
            Nat.mul_le_mul_left _ ih'
        _ = 2 * (Fintype.card K ^ P.natDegree * (unitsP (P ^ m * w)).card) := by ring
        _ ≤ 2 * (unitsP (P ^ (m + 1) * w)).card := Nat.mul_le_mul_left _ hl

lemma f1_main (D0 : ℕ) : ∀ n : ℕ, ∀ u : Polynomial K, u.Monic → u.natDegree = n →
    ∃ k : ℕ, k * D0 ≤ n ∧ tauP u ≤ (n + 1) ^ (f1_sig D0 u) * 2 ^ k ∧
      Fintype.card K ^ n ≤ 2 ^ (f1_sig D0 u) * 2 ^ k * (unitsP u).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu hdeg
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu hdeg
    subst hu1
    have htau : tauP (1 : Polynomial K) ≤ 1 := by
      unfold tauP
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha.2.1
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one ha.2.2))
      have hb1 : b = 1 := Polynomial.eq_one_of_monic_natDegree_zero hb.2.1
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hb.2.2))
      rw [ha1, hb1]
    have h0 : (0 : Polynomial K) ∈ unitsP 1 := by
      simp only [unitsP, Finset.mem_filter]
      refine ⟨?_, isCoprime_one_right⟩
      rw [mem_lowP]; simp
    have hc : 1 ≤ (unitsP (1 : Polynomial K)).card := Finset.card_pos.mpr ⟨0, h0⟩
    refine ⟨0, by simp, ?_, ?_⟩
    · calc tauP (1 : Polynomial K) ≤ 1 := htau
        _ ≤ (0 + 1) ^ f1_sig D0 1 * 2 ^ 0 := by simp
    · calc Fintype.card K ^ 0 = 1 := pow_zero _
        _ ≤ (unitsP (1 : Polynomial K)).card := hc
        _ ≤ 2 ^ f1_sig D0 1 * 2 ^ 0 * (unitsP (1 : Polynomial K)).card :=
          Nat.le_mul_of_pos_left _ (by positivity)
  · have hnu : ¬ IsUnit u := by
      intro h
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      omega
    obtain ⟨P, hPm, hPi, hPu⟩ := Polynomial.exists_monic_irreducible_factor u hnu
    obtain ⟨a, w, hPw, hfac⟩ := WfDvdMonoid.max_power_factor hu.ne_zero hPi
    have hwm : w.Monic := (hPm.pow a).of_mul_monic_left (by rw [← hfac]; exact hu)
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exfalso
        subst h
        rw [pow_zero, one_mul] at hfac
        exact hPw (hfac ▸ hPu)
      · exact h
    have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
    have hdegu : n = a * P.natDegree + w.natDegree := by
      rw [← hdeg, hfac, (hPm.pow a).natDegree_mul hwm, hPm.natDegree_pow]
    have hwlt : w.natDegree < n := by nlinarith
    have hwu : w ∣ u := ⟨P ^ a, by rw [hfac, mul_comm]⟩
    obtain ⟨kw, hkw, htw, huw⟩ := ih w.natDegree hwlt w hwm rfl
    have htpeel : tauP u ≤ (a + 1) * tauP w := by
      rw [hfac]; exact f1_tau_peel hPm hPi hwm hPw a
    have hupeel : Fintype.card K ^ (a * P.natDegree) * (unitsP w).card ≤ 2 * (unitsP u).card := by
      rw [hfac]; exact f1_units_pow hPm hPi hwm a ha
    have hqn : Fintype.card K ^ n =
        Fintype.card K ^ (a * P.natDegree) * Fintype.card K ^ w.natDegree := by
      rw [hdegu, pow_add]
    have hal : a ≤ n := by nlinarith
    by_cases hsmall : P.natDegree < D0
    · have hsig := f1_sig_lt D0 hPm hPi hsmall hPu hPw hwu
      refine ⟨kw, by omega, ?_, ?_⟩
      · calc tauP u ≤ (a + 1) * tauP w := htpeel
          _ ≤ (n + 1) * ((w.natDegree + 1) ^ f1_sig D0 w * 2 ^ kw) :=
              Nat.mul_le_mul (by omega) htw
          _ ≤ (n + 1) * ((n + 1) ^ f1_sig D0 w * 2 ^ kw) := by
              apply Nat.mul_le_mul_left
              apply Nat.mul_le_mul_right
              exact Nat.pow_le_pow_left (by omega) _
          _ = (n + 1) ^ (f1_sig D0 w + 1) * 2 ^ kw := by ring
          _ ≤ (n + 1) ^ f1_sig D0 u * 2 ^ kw := by
              apply Nat.mul_le_mul_right
              exact Nat.pow_le_pow_right (by omega) hsig
      · calc Fintype.card K ^ n
            = Fintype.card K ^ (a * P.natDegree) * Fintype.card K ^ w.natDegree := hqn
          _ ≤ Fintype.card K ^ (a * P.natDegree) *
                (2 ^ f1_sig D0 w * 2 ^ kw * (unitsP w).card) := Nat.mul_le_mul_left _ huw
          _ = 2 ^ f1_sig D0 w * 2 ^ kw *
                (Fintype.card K ^ (a * P.natDegree) * (unitsP w).card) := by ring
          _ ≤ 2 ^ f1_sig D0 w * 2 ^ kw * (2 * (unitsP u).card) := Nat.mul_le_mul_left _ hupeel
          _ = 2 ^ (f1_sig D0 w + 1) * 2 ^ kw * (unitsP u).card := by ring
          _ ≤ 2 ^ f1_sig D0 u * 2 ^ kw * (unitsP u).card := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_right
              exact Nat.pow_le_pow_right (by norm_num) hsig
    · push_neg at hsmall
      have hsig := f1_sig_mono D0 hwu
      refine ⟨kw + a, ?_, ?_, ?_⟩
      · have : a * D0 ≤ a * P.natDegree := Nat.mul_le_mul_left a hsmall
        nlinarith
      · calc tauP u ≤ (a + 1) * tauP w := htpeel
          _ ≤ 2 ^ a * ((w.natDegree + 1) ^ f1_sig D0 w * 2 ^ kw) :=
              Nat.mul_le_mul Nat.lt_two_pow_self htw
          _ ≤ 2 ^ a * ((n + 1) ^ f1_sig D0 u * 2 ^ kw) := by
              apply Nat.mul_le_mul_left
              apply Nat.mul_le_mul_right
              calc (w.natDegree + 1) ^ f1_sig D0 w ≤ (n + 1) ^ f1_sig D0 w :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ (n + 1) ^ f1_sig D0 u := Nat.pow_le_pow_right (by omega) hsig
          _ = (n + 1) ^ f1_sig D0 u * 2 ^ (kw + a) := by ring
      · have h2a : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
        calc Fintype.card K ^ n
            = Fintype.card K ^ (a * P.natDegree) * Fintype.card K ^ w.natDegree := hqn
          _ ≤ Fintype.card K ^ (a * P.natDegree) *
                (2 ^ f1_sig D0 w * 2 ^ kw * (unitsP w).card) := Nat.mul_le_mul_left _ huw
          _ = 2 ^ f1_sig D0 w * 2 ^ kw *
                (Fintype.card K ^ (a * P.natDegree) * (unitsP w).card) := by ring
          _ ≤ 2 ^ f1_sig D0 w * 2 ^ kw * (2 * (unitsP u).card) := Nat.mul_le_mul_left _ hupeel
          _ = 2 ^ f1_sig D0 w * (2 ^ kw * 2) * (unitsP u).card := by ring
          _ ≤ 2 ^ f1_sig D0 u * (2 ^ kw * 2 ^ a) * (unitsP u).card := by
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hsig)
                (Nat.mul_le_mul_left _ h2a)
          _ = 2 ^ f1_sig D0 u * 2 ^ (kw + a) * (unitsP u).card := by rw [pow_add]

end F1

section Stubs
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

-- F2 : character
theorem psiP_congr (tr : K →+ ZMod (ringChar K)) {u : Polynomial K} (hu : u.Monic)
    {a b : Polynomial K} (h : u ∣ a - b) : psiP tr u a = psiP tr u b := by
  have hab : a % u = b % u := by
    apply eq_of_dvd_sub hu (mod_mem_lowP hu a) (mod_mem_lowP hu b)
    have h1 := dvd_sub_mod u a
    have h2 := dvd_sub_mod u b
    have : a % u - b % u = (a - b) - (a - a % u) + (b - b % u) := by ring
    rw [this]
    exact dvd_add (dvd_sub h h1) h2
  simp only [psiP, hab]

theorem psiP_add (tr : K →+ ZMod (ringChar K)) {u : Polynomial K} (hu : u.Monic)
    (a b : Polynomial K) : psiP tr u (a + b) = psiP tr u a * psiP tr u b := by
  unfold psiP
  split_ifs
  · simp
  · rw [Polynomial.add_mod, Polynomial.coeff_add, f2a_chiK_add]

theorem psiP_neg (tr : K →+ ZMod (ringChar K)) {u : Polynomial K} (hu : u.Monic)
    (a : Polynomial K) : psiP tr u (-a) = star (psiP tr u a) := by
  unfold psiP
  split_ifs
  · simp
  · rw [Polynomial.neg_mod, Polynomial.coeff_neg, f2a_chiK_neg]

theorem norm_psiP (tr : K →+ ZMod (ringChar K)) (u a : Polynomial K) : ‖psiP tr u a‖ = 1 := by
  unfold psiP
  split_ifs
  · simp
  · exact f2a_norm_chiK tr _

theorem psiP_orth (tr : K →+ ZMod (ringChar K)) (htr : ∃ x : K, tr x ≠ 0) {u : Polynomial K}
    (hu : u.Monic) (b : Polynomial K) :
    ∑ a ∈ lowP u.natDegree, psiP tr u (a * b) =
      if u ∣ b then (Fintype.card K : ℂ) ^ u.natDegree else 0 := by
  by_cases hd : u.natDegree = 0
  · have hu1 : u = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      have h1 : u.coeff 0 = 1 := by
        have := hu.leadingCoeff
        rwa [Polynomial.leadingCoeff, hd] at this
      rw [h1, map_one]
    rw [if_pos (by rw [hu1]; exact one_dvd b)]
    have : ∀ a ∈ lowP u.natDegree, psiP tr u (a * b) = 1 := fun a _ => by simp [psiP, hd]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_lowP]
    simp
  · by_cases hub : u ∣ b
    · rw [if_pos hub]
      have : ∀ a ∈ lowP u.natDegree, psiP tr u (a * b) = 1 := by
        intro a _
        have h0 : (a * b) % u = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_right hub a)
        rw [psiP, if_neg hd, h0, Polynomial.coeff_zero, f2a_chiK_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, card_lowP]
      simp
    · rw [if_neg hub]
      obtain ⟨a0, ha0, hne⟩ := f2a_exists_ne_one tr htr hu hd hub
      have hS : (∑ a ∈ lowP u.natDegree, psiP tr u (a * b)) * psiP tr u (a0 * b) =
          ∑ a ∈ lowP u.natDegree, psiP tr u (a * b) := by
        rw [Finset.sum_mul]
        apply Finset.sum_nbij' (fun a => (a + a0) % u) (fun a => (a - a0) % u)
        · intro a _
          exact mod_mem_lowP hu _
        · intro a _
          exact mod_mem_lowP hu _
        · intro a ha
          apply f2a_mod_eq hu ha
          have h1 := dvd_sub_mod u (a + a0)
          have : (a + a0) % u - a0 - a = -((a + a0) - (a + a0) % u) := by ring
          rw [this]
          exact (dvd_neg).mpr h1
        · intro a ha
          apply f2a_mod_eq hu ha
          have h1 := dvd_sub_mod u (a - a0)
          have : (a - a0) % u + a0 - a = -((a - a0) - (a - a0) % u) := by ring
          rw [this]
          exact (dvd_neg).mpr h1
        · intro a _
          rw [← psiP_add tr hu]
          apply psiP_congr tr hu
          have h1 := dvd_sub_mod u (a + a0)
          have : a * b + a0 * b - (a + a0) % u * b = ((a + a0) - (a + a0) % u) * b := by ring
          rw [this]
          exact dvd_mul_of_dvd_left h1 b
      have h2 : (∑ a ∈ lowP u.natDegree, psiP tr u (a * b)) * (psiP tr u (a0 * b) - 1) = 0 := by
        rw [mul_sub, hS, mul_one, sub_self]
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne

-- F2 : counting
theorem card_dvd_mul_le {u : Polynomial K} (hu : u.Monic) (h : Polynomial K) :
    ((lowP u.natDegree).filter (fun z => u ∣ h * z)).card ≤
      Fintype.card K ^ (EuclideanDomain.gcd h u).natDegree := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hgu : EuclideanDomain.gcd h u ∣ u := EuclideanDomain.gcd_dvd_right h u
  have hgh : EuclideanDomain.gcd h u ∣ h := EuclideanDomain.gcd_dvd_left h u
  have hb : EuclideanDomain.gcd h u =
      h * EuclideanDomain.gcdA h u + u * EuclideanDomain.gcdB h u := EuclideanDomain.gcd_eq_gcd_ab h u
  have hg0 : EuclideanDomain.gcd h u ≠ 0 := by
    intro h0
    rw [EuclideanDomain.gcd_eq_zero_iff] at h0
    exact hu0 h0.2
  generalize EuclideanDomain.gcd h u = g at hgu hgh hb hg0 ⊢
  generalize EuclideanDomain.gcdA h u = A at hb
  generalize EuclideanDomain.gcdB h u = B at hb
  obtain ⟨u', rfl⟩ := hgu
  obtain ⟨h', rfl⟩ := hgh
  have hu'0 : u' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu0
    exact hu0 rfl
  have hcop : IsCoprime u' h' := by
    refine ⟨B, A, ?_⟩
    apply mul_left_cancel₀ hg0
    linear_combination -hb
  have hdeg : (g * u').natDegree = g.natDegree + u'.natDegree := Polynomial.natDegree_mul hg0 hu'0
  have hsub : (lowP (g * u').natDegree).filter (fun z => g * u' ∣ g * h' * z) ⊆
      (lowP (g * u').natDegree).filter (fun z => u' ∣ z) := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have h1 : g * u' ∣ g * (h' * z) := by rw [← mul_assoc]; exact hz.2
    have h2 : u' ∣ h' * z := (mul_dvd_mul_iff_left hg0).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  refine (Finset.card_le_card hsub).trans ?_
  refine (f2b_card_dvd_le u' hu'0 _ (by omega)).trans ?_
  rw [hdeg, Nat.add_sub_cancel]

theorem gcd_mul_natDegree_le {u : Polynomial K} (hu : u ≠ 0) (s y : Polynomial K) :
    (EuclideanDomain.gcd (s * y) u).natDegree ≤
      (EuclideanDomain.gcd s u).natDegree + (EuclideanDomain.gcd y u).natDegree := by
  have hs0 : EuclideanDomain.gcd s u ≠ 0 := by
    intro h0; rw [EuclideanDomain.gcd_eq_zero_iff] at h0; exact hu h0.2
  have hy0 : EuclideanDomain.gcd y u ≠ 0 := by
    intro h0; rw [EuclideanDomain.gcd_eq_zero_iff] at h0; exact hu h0.2
  have hdvd : EuclideanDomain.gcd (s * y) u ∣ EuclideanDomain.gcd s u * EuclideanDomain.gcd y u := by
    have h1 : EuclideanDomain.gcd (s * y) u ∣ s * y := EuclideanDomain.gcd_dvd_left _ _
    have h2 : EuclideanDomain.gcd (s * y) u ∣ u := EuclideanDomain.gcd_dvd_right _ _
    rw [EuclideanDomain.gcd_eq_gcd_ab s u, EuclideanDomain.gcd_eq_gcd_ab y u]
    generalize EuclideanDomain.gcdA s u = a
    generalize EuclideanDomain.gcdB s u = b
    generalize EuclideanDomain.gcdA y u = c
    generalize EuclideanDomain.gcdB y u = e
    have : (s * a + u * b) * (y * c + u * e) = (s * y) * (a * c) + u * (s * a * e + b * (y * c + u * e)) := by
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have := Polynomial.natDegree_le_of_dvd hdvd (mul_ne_zero hs0 hy0)
  rwa [Polynomial.natDegree_mul hs0 hy0] at this

theorem sum_gcd_le_tau {u : Polynomial K} (hu : u.Monic) :
    ∑ s ∈ lowP u.natDegree, (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd s u).natDegree ≤
      (tauP u : ℝ) * (Fintype.card K : ℝ) ^ u.natDegree := by
  have hu0 : u ≠ 0 := hu.ne_zero
  obtain ⟨D, hDcard, hDmem⟩ : ∃ D : Finset (Polynomial K), tauP u = D.card ∧
      ∀ e, e ∈ D ↔ (e ∈ lowP (u.natDegree + 1) ∧ e.Monic ∧ e ∣ u) :=
    ⟨_, rfl, fun e => by simp only [Finset.mem_filter]⟩
  have hmaps : ∀ s ∈ lowP u.natDegree, normalize (EuclideanDomain.gcd s u) ∈ D := by
    intro s _
    have hg0 : EuclideanDomain.gcd s u ≠ 0 := by
      intro h0; rw [EuclideanDomain.gcd_eq_zero_iff] at h0; exact hu0 h0.2
    rw [hDmem]
    refine ⟨?_, Polynomial.monic_normalize hg0,
      (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_right s u)⟩
    have hle : (EuclideanDomain.gcd s u).natDegree ≤ u.natDegree :=
      Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right s u) hu0
    rw [mem_lowP, Polynomial.degree_normalize, Polynomial.degree_eq_natDegree hg0]
    exact_mod_cast Nat.lt_succ_of_le hle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hτ : (tauP u : ℝ) * (Fintype.card K : ℝ) ^ u.natDegree =
      ∑ e ∈ D, (Fintype.card K : ℝ) ^ u.natDegree := by
    rw [Finset.sum_const, nsmul_eq_mul, hDcard]
  rw [hτ]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨_, hem, heu⟩ := (hDmem e).mp he
  have hed : e.natDegree ≤ u.natDegree := Polynomial.natDegree_le_of_dvd heu hu0
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card K : ℝ) ^ e.natDegree) ?_).trans ?_
  · intro s hs
    simp only [Finset.mem_filter] at hs
    rw [← hs.2, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_normalize)]
  · rw [nsmul_eq_mul]
    have key : ∀ T : Finset (Polynomial K), (∀ s ∈ T, s ∈ lowP u.natDegree ∧ e ∣ s) →
        (T.card : ℝ) * (Fintype.card K : ℝ) ^ e.natDegree ≤ (Fintype.card K : ℝ) ^ u.natDegree := by
      intro T hT
      have h1 : T.card ≤ ((lowP u.natDegree).filter (fun z => e ∣ z)).card :=
        Finset.card_le_card (fun s hs => by simp only [Finset.mem_filter]; exact hT s hs)
      have h2 := f2b_card_dvd_le e hem.ne_zero u.natDegree hed
      have h3 : (T.card : ℝ) ≤ (Fintype.card K : ℝ) ^ (u.natDegree - e.natDegree) := by
        exact_mod_cast h1.trans h2
      calc (T.card : ℝ) * (Fintype.card K : ℝ) ^ e.natDegree
          ≤ (Fintype.card K : ℝ) ^ (u.natDegree - e.natDegree) * (Fintype.card K : ℝ) ^ e.natDegree := by
            gcongr
        _ = (Fintype.card K : ℝ) ^ u.natDegree := by rw [← pow_add, Nat.sub_add_cancel hed]
    apply key
    intro s hs
    simp only [Finset.mem_filter] at hs
    refine ⟨hs.1, ?_⟩
    rw [← hs.2]
    exact (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left s u)

-- F1 : number theory
theorem tau_units_bound (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ u : Polynomial K, u.Monic →
    (tauP u : ℝ) ≤ C * (Fintype.card K : ℝ) ^ (δ * u.natDegree) ∧
    (Fintype.card K : ℝ) ^ u.natDegree ≤
      C * (Fintype.card K : ℝ) ^ (δ * u.natDegree) * ((unitsP u).card : ℝ) := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) ≤ (Fintype.card K : ℝ) := by positivity
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  have hq0' : (0 : ℝ) < q := by linarith
  set δ' : ℝ := δ / 2 with hδ'
  have hδ'pos : 0 < δ' := by rw [hδ']; positivity
  have hδ'ne : δ' ≠ 0 := hδ'pos.ne'
  set D0 : ℕ := ⌈1 / δ'⌉₊ with hD0
  have hD0ge : 1 ≤ δ' * D0 := by
    have : 1 / δ' ≤ (D0 : ℝ) := Nat.le_ceil _
    calc (1 : ℝ) = δ' * (1 / δ') := by field_simp
      _ ≤ δ' * D0 := mul_le_mul_of_nonneg_left this hδ'pos.le
  set S1 : ℕ := Fintype.card K ^ D0 + 1 with hS1
  have hS1pos : (0 : ℝ) < S1 := by
    have : 0 < S1 := Nat.succ_pos _
    exact_mod_cast this
  have hS1ne : (S1 : ℝ) ≠ 0 := hS1pos.ne'
  set x : ℝ := q ^ (δ' / S1) with hx
  have hx1 : 1 < x := Real.one_lt_rpow hq1 (div_pos hδ'pos hS1pos)
  set y : ℝ := x - 1 with hy
  have hypos : 0 < y := by rw [hy]; linarith
  have hyne : y ≠ 0 := hypos.ne'
  have hyinv : 0 < 1 + 1 / y := by have := one_div_pos.mpr hypos; linarith
  refine ⟨(1 + 1 / y) ^ S1 + 2 ^ S1, add_pos (pow_pos hyinv S1) (pow_pos two_pos S1), ?_⟩
  intro u hu
  obtain ⟨k, hk, htau, hunits⟩ := f1_main D0 u.natDegree u hu rfl
  set n : ℕ := u.natDegree with hn
  have hsig : f1_sig D0 u ≤ S1 := (f1_sig_le D0 u).trans (Nat.le_succ _)
  have h2k : (2 : ℝ) ^ k ≤ q ^ (δ' * n) := by
    have h2 : (2 : ℝ) ≤ q ^ (δ' * D0) := by
      calc (2 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq2
        _ = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ (δ' * D0) := Real.rpow_le_rpow_of_exponent_le hq1.le hD0ge
    calc (2 : ℝ) ^ k ≤ (q ^ (δ' * D0)) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
      _ = q ^ (δ' * D0 * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
      _ ≤ q ^ (δ' * n) := by
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        have : ((k * D0 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this
        calc δ' * D0 * k = δ' * (k * D0) := by ring
          _ ≤ δ' * n := mul_le_mul_of_nonneg_left this hδ'pos.le
  have hpoly : ((n : ℝ) + 1) ^ S1 ≤ (1 + 1 / y) ^ S1 * q ^ (δ' * n) := by
    have hb : 1 + (n : ℝ) * y ≤ x ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ y by linarith) n
      rwa [show 1 + y = x by rw [hy]; ring] at this
    have h1 : (n : ℝ) + 1 ≤ (1 + 1 / y) * x ^ n := by
      have h3 : (n : ℝ) + 1 ≤ (1 + 1 / y) * (1 + n * y) := by
        have e : (1 + 1 / y) * (1 + n * y) = (n + 1) + (1 / y + n * y) := by
          field_simp
          ring
        rw [e]
        have : 0 ≤ 1 / y + n * y := by
          exact add_nonneg (one_div_pos.mpr hypos).le (mul_nonneg (Nat.cast_nonneg _) hypos.le)
        linarith
      calc (n : ℝ) + 1 ≤ (1 + 1 / y) * (1 + n * y) := h3
        _ ≤ (1 + 1 / y) * x ^ n := mul_le_mul_of_nonneg_left hb hyinv.le
    have hxpow : (x ^ n) ^ S1 = q ^ (δ' * n) := by
      rw [← pow_mul, hx, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
      congr 1
      push_cast
      field_simp
    calc ((n : ℝ) + 1) ^ S1 ≤ ((1 + 1 / y) * x ^ n) ^ S1 :=
          pow_le_pow_left₀ (by positivity) h1 S1
      _ = (1 + 1 / y) ^ S1 * (x ^ n) ^ S1 := mul_pow _ _ _
      _ = (1 + 1 / y) ^ S1 * q ^ (δ' * n) := by rw [hxpow]
  have hsplit : q ^ (δ * n) = q ^ (δ' * n) * q ^ (δ' * n) := by
    rw [← Real.rpow_add hq0']
    congr 1
    rw [hδ']; ring
  have hqpos : 0 < q ^ (δ' * n) := Real.rpow_pos_of_pos hq0' _
  have hqpos2 : 0 < q ^ (δ * n) := Real.rpow_pos_of_pos hq0' _
  have hC1 : 0 ≤ (1 + 1 / y) ^ S1 := (pow_pos hyinv S1).le
  have hC2 : 0 ≤ (2 : ℝ) ^ S1 := by positivity
  constructor
  · have h1 : (tauP u : ℝ) ≤ ((n : ℝ) + 1) ^ (f1_sig D0 u) * 2 ^ k := by exact_mod_cast htau
    have h2 : ((n : ℝ) + 1) ^ (f1_sig D0 u) ≤ ((n : ℝ) + 1) ^ S1 :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hsig
    calc (tauP u : ℝ) ≤ ((n : ℝ) + 1) ^ (f1_sig D0 u) * 2 ^ k := h1
      _ ≤ ((1 + 1 / y) ^ S1 * q ^ (δ' * n)) * q ^ (δ' * n) :=
          mul_le_mul (h2.trans hpoly) h2k (by positivity) (by positivity)
      _ = (1 + 1 / y) ^ S1 * q ^ (δ * n) := by rw [hsplit]; ring
      _ ≤ ((1 + 1 / y) ^ S1 + 2 ^ S1) * q ^ (δ * n) := by
          apply mul_le_mul_of_nonneg_right _ hqpos2.le
          linarith
  · have h1 : q ^ n ≤ (2 : ℝ) ^ (f1_sig D0 u) * 2 ^ k * (unitsP u).card := by
      rw [hqdef]; exact_mod_cast hunits
    have h2 : (2 : ℝ) ^ (f1_sig D0 u) ≤ 2 ^ S1 := pow_le_pow_right₀ (by norm_num) hsig
    have hU : (0 : ℝ) ≤ (unitsP u).card := Nat.cast_nonneg _
    have h3 : q ^ (δ' * n) ≤ q ^ (δ * n) := by
      rw [hsplit]
      have : 1 ≤ q ^ (δ' * n) := Real.one_le_rpow hq1.le (by positivity)
      nlinarith
    calc q ^ n ≤ (2 : ℝ) ^ (f1_sig D0 u) * 2 ^ k * (unitsP u).card := h1
      _ ≤ 2 ^ S1 * q ^ (δ * n) * (unitsP u).card := by
          apply mul_le_mul_of_nonneg_right _ hU
          exact mul_le_mul h2 (h2k.trans h3) (by positivity) hC2
      _ ≤ ((1 + 1 / y) ^ S1 + 2 ^ S1) * q ^ (δ * n) * (unitsP u).card := by
          apply mul_le_mul_of_nonneg_right _ hU
          apply mul_le_mul_of_nonneg_right _ hqpos2.le
          linarith

end Stubs

section Kl
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma mk_mod (u f : Polynomial K) : AdjoinRoot.mk u (f % u) = AdjoinRoot.mk u f := by
  apply AdjoinRoot.mk_eq_mk.mpr
  have := dvd_sub_mod u f
  rw [show f % u - f = -(f - f % u) by ring]
  exact (dvd_neg).mpr this

omit [Fintype K] [DecidableEq K] in
lemma dvd_iff_mk (u f : Polynomial K) : u ∣ f ↔ AdjoinRoot.mk u f = 0 :=
  AdjoinRoot.mk_eq_zero.symm

noncomputable def invP (u x : Polynomial K) : Polynomial K :=
  if h : IsCoprime x u then (Classical.choose h) % u else 0

lemma mem_unitsP {u x : Polynomial K} : x ∈ unitsP u ↔ x ∈ lowP u.natDegree ∧ IsCoprime x u := by
  simp only [unitsP, Finset.mem_filter]

lemma invP_spec {u x : Polynomial K} (hu : u.Monic) (hx : IsCoprime x u) :
    invP u x ∈ unitsP u ∧ AdjoinRoot.mk u x * AdjoinRoot.mk u (invP u x) = 1 := by
  obtain ⟨b, hb⟩ := Classical.choose_spec hx
  have hinv : invP u x = (Classical.choose hx) % u := by simp only [invP, dif_pos hx]
  rw [hinv]
  set a := Classical.choose hx with ha_def
  refine ⟨?_, ?_⟩
  · rw [mem_unitsP]
    exact ⟨mod_mem_lowP hu a, isCoprime_mod_iff.mpr ⟨x, b, by linear_combination hb⟩⟩
  · rw [mk_mod]
    have hu0 : AdjoinRoot.mk u u = 0 := AdjoinRoot.mk_self
    have := congr_arg (AdjoinRoot.mk u) hb
    simp only [map_add, map_mul, map_one, hu0, mul_zero, add_zero] at this
    linear_combination this

lemma inv_unique {u x y y' : Polynomial K} (hu : u.Monic) (hx : IsCoprime x u)
    (hy : y ∈ lowP u.natDegree) (hy' : y' ∈ lowP u.natDegree)
    (h1 : AdjoinRoot.mk u x * AdjoinRoot.mk u y = 1)
    (h2 : AdjoinRoot.mk u x * AdjoinRoot.mk u y' = 1) : y = y' := by
  apply eq_of_dvd_sub hu hy hy'
  have : u ∣ x * (y - y') := by
    rw [dvd_iff_mk, map_mul, map_sub]
    linear_combination h1 - h2
  exact hx.symm.dvd_of_dvd_mul_left this

lemma eq_of_mk_eq {u f g : Polynomial K} (hu : u.Monic) (hf : f ∈ lowP u.natDegree)
    (hg : g ∈ lowP u.natDegree) (h : AdjoinRoot.mk u f = AdjoinRoot.mk u g) : f = g :=
  eq_of_dvd_sub hu hf hg (AdjoinRoot.mk_eq_mk.mp h)

noncomputable def KlP (tr : K →+ ZMod (ringChar K)) (u r t : Polynomial K) : ℂ :=
  ∑ x ∈ unitsP u, psiP tr u (r * x + t * invP u x)

lemma KlP_unit (tr : K →+ ZMod (ringChar K)) {u : Polynomial K} (hu : u.Monic)
    (r t b : Polynomial K) (hb : b ∈ unitsP u) :
    KlP tr u ((r * b) % u) ((t * invP u b) % u) = KlP tr u r t := by
  have hbc : IsCoprime b u := (mem_unitsP.mp hb).2
  obtain ⟨hib, hbib⟩ := invP_spec hu hbc
  have hibc : IsCoprime (invP u b) u := (mem_unitsP.mp hib).2
  unfold KlP
  symm
  refine Finset.sum_nbij' (fun x => (invP u b * x) % u) (fun y => (b * y) % u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_unitsP]
    exact ⟨mod_mem_lowP hu _, isCoprime_mod_iff.mpr (hibc.mul_left (mem_unitsP.mp hx).2)⟩
  · intro y hy
    rw [mem_unitsP]
    exact ⟨mod_mem_lowP hu _, isCoprime_mod_iff.mpr (hbc.mul_left (mem_unitsP.mp hy).2)⟩
  · intro x hx
    apply eq_of_mk_eq hu (mod_mem_lowP hu _) (mem_unitsP.mp hx).1
    simp only [mk_mod, map_mul]
    linear_combination (AdjoinRoot.mk u x) * hbib
  · intro y hy
    apply eq_of_mk_eq hu (mod_mem_lowP hu _) (mem_unitsP.mp hy).1
    simp only [mk_mod, map_mul]
    linear_combination (AdjoinRoot.mk u y) * hbib
  · intro x hx
    have hxc : IsCoprime x u := (mem_unitsP.mp hx).2
    obtain ⟨_, hxix⟩ := invP_spec hu hxc
    have hyu : (invP u b * x) % u ∈ unitsP u := by
      rw [mem_unitsP]
      exact ⟨mod_mem_lowP hu _, isCoprime_mod_iff.mpr (hibc.mul_left hxc)⟩
    obtain ⟨_, hyiy⟩ := invP_spec hu (mem_unitsP.mp hyu).2
    apply psiP_congr tr hu
    rw [dvd_iff_mk]
    simp only [map_sub, map_add, map_mul, mk_mod] at hyiy ⊢
    linear_combination (-(AdjoinRoot.mk u r * AdjoinRoot.mk u x)) * hbib
      + (AdjoinRoot.mk u t * AdjoinRoot.mk u (invP u b) *
          AdjoinRoot.mk u (invP u ((invP u b * x) % u))) * hxix
      + (-(AdjoinRoot.mk u t * AdjoinRoot.mk u (invP u x))) * hyiy

lemma norm_pow_four (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := by
  have h := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at h
  have hs : star z = (starRingEnd ℂ) z := rfl
  rw [hs]
  calc ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ)) : ℂ) ^ 2 := by push_cast; ring
    _ = (z * (starRingEnd ℂ) z) ^ 2 := by rw [h]
    _ = _ := by ring

theorem fourth_moment (tr : K →+ ZMod (ringChar K)) (htr : ∃ x : K, tr x ≠ 0) {u : Polynomial K}
    (hu : u.Monic) :
    ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree,
      (KlP tr u r' t' * KlP tr u r' t' * star (KlP tr u r' t') * star (KlP tr u r' t'))
    = ((Fintype.card K : ℂ) ^ u.natDegree) ^ 2 *
      (((unitsP u ×ˢ (unitsP u ×ˢ (unitsP u ×ˢ unitsP u))).filter (fun x =>
        u ∣ x.1 + x.2.1 - x.2.2.1 - x.2.2.2 ∧
        u ∣ invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2)).card : ℂ) := by
  have hexp : ∀ r' t', KlP tr u r' t' * KlP tr u r' t' * star (KlP tr u r' t') *
      star (KlP tr u r' t')
      = ∑ x ∈ unitsP u ×ˢ (unitsP u ×ˢ (unitsP u ×ˢ unitsP u)),
          psiP tr u (r' * (x.2.2.1 + x.2.2.2 - x.1 - x.2.1) +
            t' * (invP u x.2.2.1 + invP u x.2.2.2 - invP u x.1 - invP u x.2.1)) := by
    intro r' t'
    simp only [KlP, star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x4 _
    rw [← psiP_neg tr hu, ← psiP_neg tr hu, ← psiP_add tr hu, ← psiP_add tr hu, ← psiP_add tr hu]
    congr 1
    ring
  simp_rw [hexp]
  rw [← Finset.sum_product', Finset.sum_comm, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_product]
  dsimp only
  simp_rw [psiP_add tr hu]
  rw [← Finset.sum_mul_sum, psiP_orth tr htr hu, psiP_orth tr htr hu]
  have ha' : u ∣ x.2.2.1 + x.2.2.2 - x.1 - x.2.1 ↔ u ∣ x.1 + x.2.1 - x.2.2.1 - x.2.2.2 := by
    rw [show x.2.2.1 + x.2.2.2 - x.1 - x.2.1 = -(x.1 + x.2.1 - x.2.2.1 - x.2.2.2) by ring, dvd_neg]
  have hb' : u ∣ invP u x.2.2.1 + invP u x.2.2.2 - invP u x.1 - invP u x.2.1 ↔
      u ∣ invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2 := by
    rw [show invP u x.2.2.1 + invP u x.2.2.2 - invP u x.1 - invP u x.2.1 =
      -(invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2) by ring, dvd_neg]
  rw [ha', hb']
  by_cases ha : u ∣ x.1 + x.2.1 - x.2.2.1 - x.2.2.2 <;>
    by_cases hb : u ∣ invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2 <;>
    simp [ha, hb] <;> ring

theorem N4_le_D3 {u : Polynomial K} (hu : u.Monic) (h2 : (2 : K) ≠ 0) :
    ((unitsP u ×ˢ (unitsP u ×ˢ (unitsP u ×ˢ unitsP u))).filter (fun x =>
        u ∣ x.1 + x.2.1 - x.2.2.1 - x.2.2.2 ∧
        u ∣ invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2)).card ≤
    ((lowP u.natDegree ×ˢ (lowP u.natDegree ×ˢ lowP u.natDegree)).filter (fun s =>
        u ∣ s.1 * s.2.1 * s.2.2)).card := by
  have hinv2 : AdjoinRoot.mk u (Polynomial.C (2 : K)⁻¹) * 2 = 1 := by
    have : (2 : AdjoinRoot u) = AdjoinRoot.mk u (Polynomial.C 2) := by
      rw [AdjoinRoot.mk_C]; exact (map_ofNat _ 2).symm
    rw [this, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ h2, Polynomial.C_1, map_one]
  apply Finset.card_le_card_of_injOn
    (fun x => ((x.1 + x.2.1) % u, (x.2.2.1 - x.1) % u, (x.2.2.1 - x.2.1) % u))
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Set.mem_setOf_eq] at hx ⊢
    obtain ⟨⟨h1, h2', h3, h4⟩, hA, hB⟩ := hx
    refine ⟨⟨mod_mem_lowP hu _, mod_mem_lowP hu _, mod_mem_lowP hu _⟩, ?_⟩
    obtain ⟨_, e1⟩ := invP_spec hu (mem_unitsP.mp h1).2
    obtain ⟨_, e2⟩ := invP_spec hu (mem_unitsP.mp h2').2
    obtain ⟨_, e3⟩ := invP_spec hu (mem_unitsP.mp h3).2
    obtain ⟨_, e4⟩ := invP_spec hu (mem_unitsP.mp h4).2
    rw [dvd_iff_mk] at hA hB ⊢
    simp only [map_mul, map_add, map_sub, mk_mod] at hA hB ⊢
    set X1 := AdjoinRoot.mk u x.1
    set X2 := AdjoinRoot.mk u x.2.1
    set X3 := AdjoinRoot.mk u x.2.2.1
    set X4 := AdjoinRoot.mk u x.2.2.2
    linear_combination (-(X1 * X2 * X3 * X4)) * hB + (X2 * X3 * X4) * e1 + (X1 * X3 * X4) * e2
      - (X1 * X2 * X4) * e3 - (X1 * X2 * X3) * e4 + (X1 * X2 - (X1 + X2) * X3) * hA
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Set.mem_setOf_eq] at hx hy
    obtain ⟨⟨hx1, hx2, hx3, hx4⟩, hxA, _⟩ := hx
    obtain ⟨⟨hy1, hy2, hy3, hy4⟩, hyA, _⟩ := hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hs, hyy, hz⟩ := hxy
    have hs' := congr_arg (AdjoinRoot.mk u) hs
    have hy' := congr_arg (AdjoinRoot.mk u) hyy
    have hz' := congr_arg (AdjoinRoot.mk u) hz
    rw [dvd_iff_mk] at hxA hyA
    simp only [mk_mod, map_add, map_sub] at hs' hy' hz' hxA hyA
    have e1 : x.1 = y.1 := eq_of_mk_eq hu (mem_unitsP.mp hx1).1 (mem_unitsP.mp hy1).1 (by
      linear_combination (AdjoinRoot.mk u (Polynomial.C (2 : K)⁻¹)) * (hs' - hy' + hz')
        - (AdjoinRoot.mk u x.1 - AdjoinRoot.mk u y.1) * hinv2)
    have e2 : x.2.1 = y.2.1 := eq_of_mk_eq hu (mem_unitsP.mp hx2).1 (mem_unitsP.mp hy2).1 (by
      rw [e1] at hs'; linear_combination hs')
    have e3 : x.2.2.1 = y.2.2.1 := eq_of_mk_eq hu (mem_unitsP.mp hx3).1 (mem_unitsP.mp hy3).1 (by
      rw [e1] at hy'; linear_combination hy')
    have e4 : x.2.2.2 = y.2.2.2 := eq_of_mk_eq hu (mem_unitsP.mp hx4).1 (mem_unitsP.mp hy4).1 (by
      rw [e1, e2, e3] at hxA; linear_combination hyA - hxA)
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

theorem D3_le {u : Polynomial K} (hu : u.Monic) :
    (((lowP u.natDegree ×ˢ (lowP u.natDegree ×ˢ lowP u.natDegree)).filter (fun s =>
        u ∣ s.1 * s.2.1 * s.2.2)).card : ℝ) ≤
    (∑ s ∈ lowP u.natDegree, (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd s u).natDegree) ^ 2 := by
  have hcard : ((lowP u.natDegree ×ˢ (lowP u.natDegree ×ˢ lowP u.natDegree)).filter (fun s =>
        u ∣ s.1 * s.2.1 * s.2.2)).card =
      ∑ s ∈ lowP (K := K) u.natDegree, ∑ y ∈ lowP (K := K) u.natDegree,
        ((lowP u.natDegree).filter (fun z => u ∣ (s * y) * z)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.card_filter]
  rw [hcard, sq, Finset.sum_mul_sum]
  push_cast
  apply Finset.sum_le_sum; intro s _
  apply Finset.sum_le_sum; intro y _
  have hq : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  calc (((lowP u.natDegree).filter (fun z => u ∣ (s * y) * z)).card : ℝ)
      ≤ (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (s * y) u).natDegree := by
        exact_mod_cast card_dvd_mul_le hu (s * y)
    _ ≤ (Fintype.card K : ℝ) ^ ((EuclideanDomain.gcd s u).natDegree +
          (EuclideanDomain.gcd y u).natDegree) :=
        pow_le_pow_right₀ hq (gcd_mul_natDegree_le hu.ne_zero s y)
    _ = _ := pow_add _ _ _

lemma fiber_card_le {u : Polynomial K} (hu : u.Monic) (r t : Polynomial K)
    (p : Polynomial K × Polynomial K) :
    ((unitsP u).filter (fun b => ((r * b) % u, (t * invP u b) % u) = p)).card ≤
      ((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card := by
  by_cases hne : ((unitsP u).filter (fun b => ((r * b) % u, (t * invP u b) % u) = p)).Nonempty
  · obtain ⟨b0, hb0⟩ := hne
    rw [Finset.mem_filter] at hb0
    obtain ⟨hb0u, hb0p⟩ := hb0
    obtain ⟨_, f0⟩ := invP_spec hu (mem_unitsP.mp hb0u).2
    apply Finset.card_le_card_of_injOn (fun b => (b - b0) % u)
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb ⊢
      obtain ⟨hbu, hbp⟩ := hb
      obtain ⟨_, f1⟩ := invP_spec hu (mem_unitsP.mp hbu).2
      rw [← hb0p, Prod.mk.injEq] at hbp
      obtain ⟨g1, g2⟩ := hbp
      have g1' := congr_arg (AdjoinRoot.mk u) g1
      have g2' := congr_arg (AdjoinRoot.mk u) g2
      simp only [mk_mod, map_mul] at g1' g2'
      refine ⟨mod_mem_lowP hu _, ?_, ?_⟩
      · rw [dvd_iff_mk]; simp only [map_mul, mk_mod, map_sub]
        linear_combination g1'
      · rw [dvd_iff_mk]; simp only [map_mul, mk_mod, map_sub]
        linear_combination (-(AdjoinRoot.mk u t * AdjoinRoot.mk u b)) * f0
          + (AdjoinRoot.mk u t * AdjoinRoot.mk u b0) * f1
          + (-(AdjoinRoot.mk u b * AdjoinRoot.mk u b0)) * g2'
    · intro b hb b' hb' h
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb hb'
      apply eq_of_mk_eq hu (mem_unitsP.mp hb.1).1 (mem_unitsP.mp hb'.1).1
      have h' := congr_arg (AdjoinRoot.mk u) h
      simp only [mk_mod, map_sub] at h'
      linear_combination h'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem orbit_bound (tr : K →+ ZMod (ringChar K)) {u : Polynomial K} (hu : u.Monic)
    (r t : Polynomial K) :
    ((unitsP u).card : ℝ) * ‖KlP tr u r t‖ ^ 4 ≤
      (((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card : ℝ) *
        ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree, ‖KlP tr u r' t'‖ ^ 4 := by
  have hφ : ∀ b ∈ unitsP u, ((r * b) % u, (t * invP u b) % u) ∈
      lowP (K := K) u.natDegree ×ˢ lowP (K := K) u.natDegree :=
    fun b _ => Finset.mem_product.mpr ⟨mod_mem_lowP hu _, mod_mem_lowP hu _⟩
  have hF : ∀ b ∈ unitsP u, ‖KlP tr u ((r * b) % u) ((t * invP u b) % u)‖ ^ 4 =
      ‖KlP tr u r t‖ ^ 4 := fun b hb => by rw [KlP_unit tr hu r t b hb]
  calc ((unitsP u).card : ℝ) * ‖KlP tr u r t‖ ^ 4
      = ∑ b ∈ unitsP u, ‖KlP tr u ((r * b) % u) ((t * invP u b) % u)‖ ^ 4 := by
        rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p ∈ lowP (K := K) u.natDegree ×ˢ lowP (K := K) u.natDegree,
          ∑ b ∈ (unitsP u).filter (fun b => ((r * b) % u, (t * invP u b) % u) = p),
            ‖KlP tr u ((r * b) % u) ((t * invP u b) % u)‖ ^ 4 :=
        (Finset.sum_fiberwise_of_maps_to hφ _).symm
    _ ≤ ∑ p ∈ lowP (K := K) u.natDegree ×ˢ lowP (K := K) u.natDegree,
          (((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card : ℝ) *
            ‖KlP tr u p.1 p.2‖ ^ 4 := by
        apply Finset.sum_le_sum; intro p _
        rw [Finset.sum_congr rfl (g := fun _ => ‖KlP tr u p.1 p.2‖ ^ 4) (fun b hb => by
          have h := (Finset.mem_filter.mp hb).2
          rw [← h])]
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast fiber_card_le hu r t p
    _ = (((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card : ℝ) *
          ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree, ‖KlP tr u r' t'‖ ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_product]

lemma norm_pow_four' (z : ℂ) : ((‖z‖ : ℂ)) ^ 4 = z * z * star z * star z := by
  rw [← norm_pow_four z]; push_cast; ring

theorem kl_pow4_bound (tr : K →+ ZMod (ringChar K)) (htr : ∃ x : K, tr x ≠ 0) (h2 : (2 : K) ≠ 0)
    {u : Polynomial K} (hu : u.Monic) (r t : Polynomial K) :
    ((unitsP u).card : ℝ) * ‖KlP tr u r t‖ ^ 4 ≤
      (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree *
      ((Fintype.card K : ℝ) ^ u.natDegree) ^ 2 *
      ((tauP u : ℝ) * (Fintype.card K : ℝ) ^ u.natDegree) ^ 2 := by
  have hW : (((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree := by
    have hsub : ((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card ≤
        ((lowP u.natDegree).filter (fun z => u ∣ EuclideanDomain.gcd r t * z)).card := by
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      rw [EuclideanDomain.gcd_eq_gcd_ab r t]
      have := dvd_add (dvd_mul_of_dvd_left hw.2.1 (EuclideanDomain.gcdA r t))
        (dvd_mul_of_dvd_left hw.2.2 (EuclideanDomain.gcdB r t))
      convert this using 1
      ring
    exact_mod_cast hsub.trans (card_dvd_mul_le hu _)
  set N4 := ((unitsP u ×ˢ (unitsP u ×ˢ (unitsP u ×ˢ unitsP u))).filter (fun x =>
        u ∣ x.1 + x.2.1 - x.2.2.1 - x.2.2.2 ∧
        u ∣ invP u x.1 + invP u x.2.1 - invP u x.2.2.1 - invP u x.2.2.2)).card with hN4
  have hM : ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree, ‖KlP tr u r' t'‖ ^ 4 =
      ((Fintype.card K : ℝ) ^ u.natDegree) ^ 2 * (N4 : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [norm_pow_four']
    exact fourth_moment tr htr hu
  have hN : (N4 : ℝ) ≤
      (∑ s ∈ lowP u.natDegree, (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd s u).natDegree) ^ 2 :=
    le_trans (by exact_mod_cast N4_le_D3 hu h2) (D3_le hu)
  have hG := sum_gcd_le_tau hu
  have hG0 : 0 ≤ ∑ s ∈ lowP u.natDegree, (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd s u).natDegree :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hS0 : 0 ≤ ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree, ‖KlP tr u r' t'‖ ^ 4 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  calc ((unitsP u).card : ℝ) * ‖KlP tr u r t‖ ^ 4
      ≤ (((lowP u.natDegree).filter (fun w => u ∣ r * w ∧ u ∣ t * w)).card : ℝ) *
        ∑ r' ∈ lowP u.natDegree, ∑ t' ∈ lowP u.natDegree, ‖KlP tr u r' t'‖ ^ 4 :=
        orbit_bound tr hu r t
    _ ≤ (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree *
        (((Fintype.card K : ℝ) ^ u.natDegree) ^ 2 * (N4 : ℝ)) := by
        rw [← hM]; exact mul_le_mul_of_nonneg_right hW hS0
    _ ≤ (Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree *
        (((Fintype.card K : ℝ) ^ u.natDegree) ^ 2 *
          ((tauP u : ℝ) * (Fintype.card K : ℝ) ^ u.natDegree) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hN.trans (pow_le_pow_left₀ hG0 hG 2)
    _ = _ := by ring

end Kl


section Final
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma inner_filter_eq {u x : Polynomial K} (hu : u.Monic) (hx : x ∈ unitsP u) :
    @Finset.filter (Polynomial K) (fun y => u ∣ (x * y - 1)) (Classical.decPred _) (unitsP u)
      = {invP u x} := by
  have hxc := (mem_unitsP.mp hx).2
  obtain ⟨hi, hxi⟩ := invP_spec hu hxc
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hdy⟩
    apply inv_unique hu hxc (mem_unitsP.mp hy).1 (mem_unitsP.mp hi).1 _ hxi
    rw [dvd_iff_mk, map_sub, map_mul, map_one, sub_eq_zero] at hdy
    exact hdy
  · rintro rfl
    refine ⟨hi, ?_⟩
    rw [dvd_iff_mk, map_sub, map_mul, map_one, hxi, sub_self]

omit [Fintype K] [DecidableEq K] in
lemma two_ne_zero_of_char (hp : 3 ≤ ringChar K) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by rw [Nat.cast_ofNat]; exact h
  have := Nat.le_of_dvd two_pos (ringChar.dvd h')
  omega

lemma rpow_four (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ (4 : ℕ) = x ^ (4 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

theorem final_ineq (tr : K →+ ZMod (ringChar K)) (htr : ∃ x : K, tr x ≠ 0) (h2 : (2 : K) ≠ 0)
    {C ε C1 : ℝ} (hC : 0 < C) (hε : 0 < ε) (hC1 : 0 < C1) {n : ℕ} {u : Polynomial K}
    (hu : u.Monic) (hd : (u.natDegree : ℝ) ≤ C * (n : ℝ))
    (hτ : (tauP u : ℝ) ≤ C1 * (Fintype.card K : ℝ) ^ (ε / C * u.natDegree))
    (hU : (Fintype.card K : ℝ) ^ u.natDegree ≤
      C1 * (Fintype.card K : ℝ) ^ (ε / C * u.natDegree) * ((unitsP u).card : ℝ))
    (r t : Polynomial K) :
    ‖KlP tr u r t‖ ≤ C1 ^ ((3 : ℝ) / 4) * (Fintype.card K : ℝ) ^ (ε * (n : ℝ)) *
      ((Fintype.card K : ℝ) ^ u.natDegree) ^ ((3 : ℝ) / 4) *
      ((Fintype.card K : ℝ) ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree) ^
        ((1 : ℝ) / 4) := by
  set Q : ℝ := (Fintype.card K : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  have hQ0 : 0 ≤ Q := by linarith
  set A : ℝ := Q ^ (ε / C * u.natDegree) with hA
  set B : ℝ := Q ^ u.natDegree with hB
  set G : ℝ := Q ^ (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree with hG
  set k : ℝ := ‖KlP tr u r t‖ with hk
  set U : ℝ := ((unitsP u).card : ℝ) with hUdef
  have hA0 : 0 ≤ A := Real.rpow_nonneg hQ0 _
  have hB0 : 0 < B := pow_pos (by linarith) _
  have hG0 : 0 ≤ G := pow_nonneg hQ0 _
  have hk0 : 0 ≤ k := norm_nonneg _
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hT0 : 0 ≤ (tauP u : ℝ) := Nat.cast_nonneg _
  have hmain := kl_pow4_bound tr htr h2 hu r t
  rw [← hQ, ← hB, ← hG, ← hk, ← hUdef] at hmain
  have hk4 : 0 ≤ k ^ 4 := by positivity
  have step1 : B * k ^ 4 ≤ C1 * A * (G * B ^ 2 * ((tauP u : ℝ) * B) ^ 2) := by
    calc B * k ^ 4 ≤ (C1 * A * U) * k ^ 4 := mul_le_mul_of_nonneg_right hU hk4
      _ = C1 * A * (U * k ^ 4) := by ring
      _ ≤ C1 * A * (G * B ^ 2 * ((tauP u : ℝ) * B) ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
  have step2 : G * B ^ 2 * ((tauP u : ℝ) * B) ^ 2 ≤ G * B ^ 2 * ((C1 * A) * B) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hτ hB0.le
  have step3 : B * k ^ 4 ≤ B * (C1 ^ 3 * A ^ 3 * B ^ 3 * G) := by
    calc B * k ^ 4 ≤ C1 * A * (G * B ^ 2 * ((C1 * A) * B) ^ 2) :=
          step1.trans (mul_le_mul_of_nonneg_left step2 (by positivity))
      _ = B * (C1 ^ 3 * A ^ 3 * B ^ 3 * G) := by ring
  have hk4b : k ^ 4 ≤ C1 ^ 3 * A ^ 3 * B ^ 3 * G := le_of_mul_le_mul_left step3 hB0
  have hexp : 3 * (ε / C * u.natDegree) ≤ 4 * (ε * n) := by
    have h1 : ε / C * u.natDegree ≤ ε * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      nlinarith
    have h2' : 0 ≤ ε * n := by positivity
    linarith
  have hA3 : A ^ 3 ≤ (Q ^ (ε * (n : ℝ))) ^ (4 : ℕ) := by
    rw [rpow_four _ _ hQ0, hA, ← Real.rpow_natCast, ← Real.rpow_mul hQ0]
    apply Real.rpow_le_rpow_of_exponent_le hQ1
    push_cast
    linarith
  set R : ℝ := C1 ^ ((3 : ℝ) / 4) * Q ^ (ε * (n : ℝ)) * B ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4)
    with hR
  have hR0 : 0 ≤ R := by positivity
  have hR4 : R ^ (4 : ℕ) = C1 ^ 3 * (Q ^ (ε * (n : ℝ))) ^ (4 : ℕ) * B ^ 3 * G := by
    rw [hR, mul_pow, mul_pow, mul_pow, rpow_four _ _ hC1.le, rpow_four _ _ hB0.le,
      rpow_four _ _ hG0]
    norm_num
  have hfin : k ^ 4 ≤ R ^ 4 := by
    rw [hR4]
    calc k ^ 4 ≤ C1 ^ 3 * A ^ 3 * B ^ 3 * G := hk4b
      _ ≤ C1 ^ 3 * (Q ^ (ε * (n : ℝ))) ^ (4 : ℕ) * B ^ 3 * G := by
        apply mul_le_mul_of_nonneg_right _ hG0
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hA3 (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num) hR0 hfin

end Final

end EDKL

theorem Conjectures.TwinPrimes.FqoddOddKloostermanFourthMoment : (
by
  classical
  exact (
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (tr : K →+ ZMod (ringChar K)) (C ε : ℝ),
    3 ≤ ringChar K → (∃ x : K, tr x ≠ 0) → 0 < C → 0 < ε →
    let q : ℕ := Fintype.card K;
    let p : ℕ := ringChar K;
    let psiPoly : Polynomial K → Polynomial K → ℂ := fun num u =>
      if u.natDegree = 0 then 1 else
      let k : K := (num % u).coeff (u.natDegree - 1);
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr k).val : ℕ) : ℂ) / (p : ℂ));
    ∃ C₀ > (0 : ℝ), ∀ (n : ℕ) (u r t : Polynomial K),
      1 ≤ n → u.Monic → (u.natDegree : ℝ) ≤ C * (n : ℝ) →
      let unitsMod : Finset (Polynomial K) :=
        @Finset.filter (Polynomial K) (fun x => IsCoprime x u)
          (Classical.decPred _)
          (@Finset.image (Fin u.natDegree → K) (Polynomial K) (Classical.decEq _)
            (fun c => ∑ i : Fin u.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ);
      let klSum : ℂ := ∑ x ∈ unitsMod,
        ∑ y ∈ (@Finset.filter (Polynomial K) (fun y => u ∣ (x * y - 1)) (Classical.decPred _) unitsMod),
          psiPoly (r * x + t * y) u;
      let gDeg : ℕ := (EuclideanDomain.gcd (EuclideanDomain.gcd r t) u).natDegree;
      ‖klSum‖ ≤ C₀ * (q : ℝ) ^ (ε * (n : ℝ)) *
        ((q : ℝ) ^ u.natDegree) ^ ((3 : ℝ) / 4) * ((q : ℝ) ^ gDeg) ^ ((1 : ℝ) / 4))
)
) := by
  intro K _ _ _ tr C ε hp htr hC hε q p psiPoly
  have h2 : (2 : K) ≠ 0 := EDKL.two_ne_zero_of_char hp
  obtain ⟨C1, hC1, hb⟩ := EDKL.tau_units_bound (K := K) (ε / C) (div_pos hε hC)
  refine ⟨C1 ^ ((3 : ℝ) / 4), Real.rpow_pos_of_pos hC1 _, ?_⟩
  intro n u r t hn hu hd unitsMod klSum gDeg
  have hk : klSum = EDKL.KlP tr u r t := by
    show (∑ x ∈ EDKL.unitsP u, ∑ y ∈ (@Finset.filter (Polynomial K) (fun y => u ∣ (x * y - 1))
      (Classical.decPred _) (EDKL.unitsP u)), psiPoly (r * x + t * y) u) = _
    unfold EDKL.KlP
    apply Finset.sum_congr rfl
    intro x hx
    rw [EDKL.inner_filter_eq hu hx, Finset.sum_singleton]
    rfl
  rw [hk]
  exact EDKL.final_ineq tr htr h2 hC hε hC1 hu hd (hb u hu).1 (hb u hu).2 r t
