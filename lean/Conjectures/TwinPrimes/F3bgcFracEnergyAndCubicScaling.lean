import Mathlib

namespace EEFT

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

section TauB
variable {K : Type} [Field K] [Fintype K]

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

end TauB

end EEFT

namespace EEFR
open Polynomial
open scoped Classical

abbrev P3 := Polynomial (ZMod 3)

noncomputable def VS (d : ℕ) : Finset P3 := EEFT.lowP (K := ZMod 3) d

noncomputable def MS (d : ℕ) : Finset P3 :=
  @Finset.image (Fin d → ZMod 3) P3 (Classical.decEq _)
    (fun c => X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)) Finset.univ

noncomputable def Dv (u : P3) : Finset P3 := (VS (u.natDegree + 1)).filter (fun e => e.Monic ∧ e ∣ u)

lemma card3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3

lemma mem_VS {d : ℕ} {f : P3} : f ∈ VS d ↔ f.degree < (d : WithBot ℕ) := EEFT.mem_lowP

lemma card_VS (d : ℕ) : (VS d).card = 3 ^ d := by
  unfold VS; rw [EEFT.card_lowP, card3]

lemma tau_eq (u : P3) : EEFT.tauP u = (Dv u).card := by
  unfold EEFT.tauP Dv VS
  congr 1
  ext e
  simp only [Finset.mem_filter]

lemma mem_MS {d : ℕ} {f : P3} : f ∈ MS d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    simp only [MS, Finset.mem_image] at hf
    obtain ⟨c, _, rfl⟩ := hf
    have hlt : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := mem_VS.mp (by
      simp only [VS, EEFT.lowP, Finset.mem_image]; exact ⟨c, Finset.mem_univ _, rfl⟩)
    refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
    exact Polynomial.natDegree_X_pow d
  · rintro ⟨hm, hd⟩
    have hmem : f - X ^ d ∈ VS d := by
      unfold VS
      rw [EEFT.mem_lowP_iff]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      rcases Nat.eq_or_lt_of_le hj with h | h
      · subst h
        have : f.coeff f.natDegree = 1 := hm
        rw [← hd, this]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [show j ≠ d by omega]
    simp only [VS, EEFT.lowP, Finset.mem_image] at hmem
    obtain ⟨c, _, hc⟩ := hmem
    simp only [MS, Finset.mem_image]
    exact ⟨c, Finset.mem_univ _, by rw [hc]; ring⟩

lemma card_MS_le (d : ℕ) : (MS d).card ≤ 3 ^ d := by
  unfold MS
  refine (@Finset.card_image_le (Fin d → ZMod 3) P3 Finset.univ _ (Classical.decEq _)).trans ?_
  simp

lemma MS_ne_zero {d : ℕ} {x : P3} (hx : x ∈ MS d) : x ≠ 0 := (mem_MS.mp hx).1.ne_zero

lemma cnt_MS_dvd (d : ℕ) {q : P3} (hq : q.Monic) :
    ((MS d).filter (fun x => q ∣ x)).card * 3 ^ q.natDegree ≤ 3 ^ d := by
  by_cases h : q.natDegree ≤ d
  · have hc : ((MS d).filter (fun x => q ∣ x)).card ≤ (MS (d - q.natDegree)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / q)
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
        obtain ⟨hxm, hdv⟩ := hx
        obtain ⟨hmon, hdeg⟩ := mem_MS.mp hxm
        obtain ⟨w, rfl⟩ := hdv
        simp only [Finset.mem_coe]
        rw [mul_div_cancel_left₀ _ hq.ne_zero]
        have hw : w.Monic := hq.of_mul_monic_left hmon
        rw [mem_MS]
        refine ⟨hw, ?_⟩
        rw [hq.natDegree_mul hw] at hdeg
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        obtain ⟨u, rfl⟩ := hx.2
        obtain ⟨v, rfl⟩ := hy.2
        simp only [mul_div_cancel_left₀ _ hq.ne_zero] at hxy
        rw [hxy]
    calc ((MS d).filter (fun x => q ∣ x)).card * 3 ^ q.natDegree
        ≤ 3 ^ (d - q.natDegree) * 3 ^ q.natDegree :=
          Nat.mul_le_mul_right _ (hc.trans (card_MS_le _))
      _ = 3 ^ d := by rw [← pow_add, Nat.sub_add_cancel h]
  · have : (MS d).filter (fun x => q ∣ x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hdv
      obtain ⟨hmon, hdeg⟩ := mem_MS.mp hx
      have := Polynomial.natDegree_le_of_dvd hdv hmon.ne_zero
      omega
    rw [this]; simp

lemma cnt_VS_dvd (d : ℕ) {q : P3} (hq : q ≠ 0) :
    ((VS d).filter (fun y => y ≠ 0 ∧ q ∣ y)).card * 3 ^ q.natDegree ≤ 3 ^ d := by
  by_cases h : q.natDegree ≤ d
  · have hc : ((VS d).filter (fun y => y ≠ 0 ∧ q ∣ y)).card ≤ (VS (d - q.natDegree)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / q)
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
        obtain ⟨hxm, hx0, hdv⟩ := hx
        obtain ⟨w, rfl⟩ := hdv
        simp only [Finset.mem_coe]
        rw [mul_div_cancel_left₀ _ hq]
        have hw : w ≠ 0 := by rintro rfl; simp at hx0
        rw [mem_VS] at hxm ⊢
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq hw), Polynomial.natDegree_mul hq hw] at hxm
        rw [Polynomial.degree_eq_natDegree hw]
        have : q.natDegree + w.natDegree < d := by exact_mod_cast hxm
        exact_mod_cast (by omega : w.natDegree < d - q.natDegree)
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        obtain ⟨u, rfl⟩ := hx.2.2
        obtain ⟨v, rfl⟩ := hy.2.2
        simp only [mul_div_cancel_left₀ _ hq] at hxy
        rw [hxy]
    calc ((VS d).filter (fun y => y ≠ 0 ∧ q ∣ y)).card * 3 ^ q.natDegree
        ≤ 3 ^ (d - q.natDegree) * 3 ^ q.natDegree :=
          Nat.mul_le_mul_right _ (hc.trans (card_VS _).le)
      _ = 3 ^ d := by rw [← pow_add, Nat.sub_add_cancel h]
  · have : (VS d).filter (fun y => y ≠ 0 ∧ q ∣ y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx ⟨hx0, hdv⟩
      have h1 := Polynomial.natDegree_le_of_dvd hdv hx0
      have h2 := mem_VS.mp hx
      rw [Polynomial.degree_eq_natDegree hx0] at h2
      have : x.natDegree < d := by exact_mod_cast h2
      omega
    rw [this]; simp

lemma mem_Dv {u e : P3} (hu : u ≠ 0) : e ∈ Dv u ↔ e.Monic ∧ e ∣ u := by
  unfold Dv
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [mem_VS, Polynomial.degree_eq_natDegree h.1.ne_zero]
    have := Polynomial.natDegree_le_of_dvd h.2 hu
    exact_mod_cast (by omega : e.natDegree < u.natDegree + 1)

lemma gcd_ne_zero_right {a b : P3} (hb : b ≠ 0) : gcd a b ≠ 0 := by
  intro h; exact hb ((gcd_eq_zero_iff a b).mp h).2

lemma gcd_monic_right {a b : P3} (hb : b ≠ 0) : (gcd a b).Monic := by
  rw [← normalize_gcd]; exact Polynomial.monic_normalize (gcd_ne_zero_right hb)

lemma gcd_mem_Dv_right (a : P3) {b : P3} (hb : b ≠ 0) : gcd a b ∈ Dv b :=
  (mem_Dv hb).mpr ⟨gcd_monic_right hb, gcd_dvd_right a b⟩

lemma gcd_mem_Dv_left {a : P3} (b : P3) (ha : a ≠ 0) : gcd a b ∈ Dv a := by
  rw [gcd_comm]; exact gcd_mem_Dv_right b ha

/-- monic divisor sums: Σ over nonzero f of degree < D of 3^deg gcd(f,l) -/
lemma sum_gcd_VS {l : P3} (hl : l ≠ 0) (D : ℕ) :
    ∑ f ∈ (VS D).filter (fun f => f ≠ 0), 3 ^ (gcd f l).natDegree ≤ (Dv l).card * 3 ^ D := by
  have hmaps : ∀ f ∈ (VS D).filter (fun f => f ≠ 0), gcd f l ∈ Dv l :=
    fun f _ => gcd_mem_Dv_right f hl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hjm, _⟩ := (mem_Dv hl).mp hj
  have hsub : ((VS D).filter (fun f => f ≠ 0)).filter (fun f => gcd f l = j) ⊆
      (VS D).filter (fun y => y ≠ 0 ∧ j ∣ y) := by
    intro f hf
    simp only [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1.1, hf.1.2, ?_⟩
    rw [← hf.2]; exact gcd_dvd_left f l
  calc ∑ f ∈ ((VS D).filter (fun f => f ≠ 0)).filter (fun f => gcd f l = j), 3 ^ (gcd f l).natDegree
      = ∑ f ∈ ((VS D).filter (fun f => f ≠ 0)).filter (fun f => gcd f l = j), 3 ^ j.natDegree := by
        apply Finset.sum_congr rfl
        intro f hf
        rw [(Finset.mem_filter.mp hf).2]
    _ = (((VS D).filter (fun f => f ≠ 0)).filter (fun f => gcd f l = j)).card * 3 ^ j.natDegree := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((VS D).filter (fun y => y ≠ 0 ∧ j ∣ y)).card * 3 ^ j.natDegree :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ 3 ^ D := cnt_VS_dvd D hjm.ne_zero

/-- splitting a divisibility of a product -/
lemma card_split {α : Type*} (T : Finset α) (A B : α → P3) {p : P3} (hp : p.Monic) :
    (T.filter (fun t => p ∣ A t * B t)).card ≤
      ∑ j ∈ Dv p, (T.filter (fun t => j ∣ A t ∧ p / j ∣ B t)).card := by
  have hp0 := hp.ne_zero
  have hmaps : ∀ t ∈ T.filter (fun t => p ∣ A t * B t), gcd p (A t) ∈ Dv p :=
    fun t _ => gcd_mem_Dv_left (A t) hp0
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  obtain ⟨⟨htT, hdv⟩, hg⟩ := ht
  refine ⟨htT, hg ▸ gcd_dvd_right p (A t), ?_⟩
  have h1 : p ∣ gcd p (A t) * B t := dvd_gcd_mul_of_dvd_mul hdv
  rw [hg] at h1
  obtain ⟨hjm, hjp⟩ := (mem_Dv hp0).mp hj
  have hpj : p = j * (p / j) := (EuclideanDomain.mul_div_cancel' hjm.ne_zero hjp).symm
  rw [hpj] at h1
  exact (mul_dvd_mul_iff_left hjm.ne_zero).mp h1

lemma div_monic {p j : P3} (hp : p.Monic) (hj : j.Monic) (hjp : j ∣ p) :
    (p / j).Monic ∧ p.natDegree = j.natDegree + (p / j).natDegree := by
  have hpj : j * (p / j) = p := EuclideanDomain.mul_div_cancel' hj.ne_zero hjp
  have hm : (p / j).Monic := hj.of_mul_monic_left (hpj.symm ▸ hp)
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← hpj]
  exact hj.natDegree_mul hm

lemma cnt_pair_dvd (n : ℕ) {r : P3} (hr : r.Monic) :
    ((MS n ×ˢ MS n).filter (fun z => r ∣ z.1 * z.2)).card * 3 ^ r.natDegree ≤
      (Dv r).card * 3 ^ (2 * n) := by
  have h1 := card_split (MS n ×ˢ MS n) (fun z => z.1) (fun z => z.2) hr
  calc ((MS n ×ˢ MS n).filter (fun z => r ∣ z.1 * z.2)).card * 3 ^ r.natDegree
      ≤ (∑ j ∈ Dv r, ((MS n ×ˢ MS n).filter (fun z => j ∣ z.1 ∧ r / j ∣ z.2)).card) * 3 ^ r.natDegree :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ j ∈ Dv r, ((MS n ×ˢ MS n).filter (fun z => j ∣ z.1 ∧ r / j ∣ z.2)).card * 3 ^ r.natDegree :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Dv r, 3 ^ (2 * n) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjm, hjr⟩ := (mem_Dv hr.ne_zero).mp hj
        obtain ⟨hqm, hdeg⟩ := div_monic hr hjm hjr
        rw [Finset.filter_product (fun x => j ∣ x) (fun x => r / j ∣ x), Finset.card_product, hdeg]
        calc ((MS n).filter (fun x => j ∣ x)).card * ((MS n).filter (fun x => r / j ∣ x)).card *
              3 ^ (j.natDegree + (r / j).natDegree)
            = (((MS n).filter (fun x => j ∣ x)).card * 3 ^ j.natDegree) *
              (((MS n).filter (fun x => r / j ∣ x)).card * 3 ^ (r / j).natDegree) := by ring
          _ ≤ 3 ^ n * 3 ^ n := Nat.mul_le_mul (cnt_MS_dvd n hjm) (cnt_MS_dvd n hqm)
          _ = 3 ^ (2 * n) := by ring
    _ = (Dv r).card * 3 ^ (2 * n) := by rw [Finset.sum_const, smul_eq_mul]

/-- fibre bound for (y1,y2) ↦ y1*z2 + y2*z1 -/
lemma fibre_le {z1 z2 : P3} (W : P3) {n : ℕ} (H : ℕ) (hz1 : z1.natDegree = n) (hz10 : z1 ≠ 0)
    (hcop : IsCoprime z1 z2) :
    ((VS H ×ˢ VS H).filter (fun y => y.1 * z2 + y.2 * z1 = W)).card ≤ 3 ^ (H - n) := by
  set Sf := (VS H ×ˢ VS H).filter (fun y => y.1 * z2 + y.2 * z1 = W) with hSf
  rcases Finset.eq_empty_or_nonempty Sf with he | ⟨y0, hy0⟩
  · rw [he]; simp
  have hy0' := Finset.mem_filter.mp hy0
  rw [← card_VS (H - n)]
  apply Finset.card_le_card_of_injOn (fun y => (y.1 - y0.1) / z1)
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hdvd : z1 ∣ y.1 - y0.1 := by
      apply hcop.dvd_of_dvd_mul_right
      have : (y.1 - y0.1) * z2 = z1 * (y0.2 - y.2) := by linear_combination hy'.2 - hy0'.2
      rw [this]; exact dvd_mul_right _ _
    obtain ⟨t, ht⟩ := hdvd
    simp only [Finset.mem_coe]
    rw [ht, mul_div_cancel_left₀ _ hz10, mem_VS]
    by_cases ht0 : t = 0
    · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    have hmem1 := mem_VS.mp (Finset.mem_product.mp hy'.1).1
    have hmem2 := mem_VS.mp (Finset.mem_product.mp hy0'.1).1
    have hsub : (y.1 - y0.1).degree < H :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hmem1 hmem2)
    rw [ht, Polynomial.degree_eq_natDegree (mul_ne_zero hz10 ht0), Polynomial.natDegree_mul hz10 ht0] at hsub
    rw [Polynomial.degree_eq_natDegree ht0]
    have : z1.natDegree + t.natDegree < H := by exact_mod_cast hsub
    exact_mod_cast (by omega : t.natDegree < H - n)
  · intro y hy y' hy' hyy
    have hy1 := Finset.mem_filter.mp hy
    have hy2 := Finset.mem_filter.mp hy'
    simp only at hyy
    have hd1 : z1 ∣ y.1 - y0.1 := by
      apply hcop.dvd_of_dvd_mul_right
      have : (y.1 - y0.1) * z2 = z1 * (y0.2 - y.2) := by linear_combination hy1.2 - hy0'.2
      rw [this]; exact dvd_mul_right _ _
    have hd2 : z1 ∣ y'.1 - y0.1 := by
      apply hcop.dvd_of_dvd_mul_right
      have : (y'.1 - y0.1) * z2 = z1 * (y0.2 - y'.2) := by linear_combination hy2.2 - hy0'.2
      rw [this]; exact dvd_mul_right _ _
    have e1 := EuclideanDomain.mul_div_cancel' hz10 hd1
    have e2 := EuclideanDomain.mul_div_cancel' hz10 hd2
    have heq1 : y.1 = y'.1 := by
      have : y.1 - y0.1 = y'.1 - y0.1 := by rw [← e1, ← e2, hyy]
      linear_combination this
    have heq2 : y.2 = y'.2 := by
      have : y.2 * z1 = y'.2 * z1 := by linear_combination hy1.2 - hy2.2 - heq1 * z2
      exact mul_right_cancel₀ hz10 this
    exact Prod.ext heq1 heq2

/-- gcd decomposition of a pair of monic polynomials -/
lemma gcd_decomp {a : ℕ} {x1 x2 : P3} (h1 : x1 ∈ MS a) (h2 : x2 ∈ MS a) :
    (gcd x1 x2).Monic ∧ (gcd x1 x2).natDegree ≤ a ∧
    x1 / gcd x1 x2 ∈ MS (a - (gcd x1 x2).natDegree) ∧
    x2 / gcd x1 x2 ∈ MS (a - (gcd x1 x2).natDegree) ∧
    IsCoprime (x1 / gcd x1 x2) (x2 / gcd x1 x2) ∧
    gcd x1 x2 * (x1 / gcd x1 x2) = x1 ∧ gcd x1 x2 * (x2 / gcd x1 x2) = x2 := by
  obtain ⟨hm1, hd1⟩ := mem_MS.mp h1
  obtain ⟨hm2, hd2⟩ := mem_MS.mp h2
  have hgm : (gcd x1 x2).Monic := gcd_monic_right hm2.ne_zero
  obtain ⟨x1', x2', e1, e2, hu⟩ := extract_gcd x1 x2
  set g := gcd x1 x2 with hg
  have hg0 := hgm.ne_zero
  have q1 : x1 / g = x1' := (EuclideanDomain.eq_div_of_mul_eq_right hg0 e1.symm).symm
  have q2 : x2 / g = x2' := (EuclideanDomain.eq_div_of_mul_eq_right hg0 e2.symm).symm
  have hm1' : x1'.Monic := hgm.of_mul_monic_left (e1 ▸ hm1)
  have hm2' : x2'.Monic := hgm.of_mul_monic_left (e2 ▸ hm2)
  have hdeg1 : x1.natDegree = g.natDegree + x1'.natDegree := by
    rw [← hgm.natDegree_mul hm1', ← e1]
  have hdeg2 : x2.natDegree = g.natDegree + x2'.natDegree := by
    rw [← hgm.natDegree_mul hm2', ← e2]
  rw [q1, q2]
  refine ⟨hgm, by omega, mem_MS.mpr ⟨hm1', by omega⟩, mem_MS.mpr ⟨hm2', by omega⟩,
    (gcd_isUnit_iff x1' x2').mp hu, e1.symm, e2.symm⟩

/-- regrouping a sum over pairs of monic polynomials by their gcd -/
lemma regroup (a : ℕ) (F : P3 → P3 → ℕ) (G : P3 → P3 → P3 → ℕ)
    (hFG : ∀ g z1 z2 : P3, g.Monic → g.natDegree ≤ a → z1 ∈ MS (a - g.natDegree) →
      z2 ∈ MS (a - g.natDegree) → IsCoprime z1 z2 → F (g * z1) (g * z2) ≤ G g z1 z2) :
    ∑ x1 ∈ MS a, ∑ x2 ∈ MS a, F x1 x2 ≤
      ∑ m ∈ Finset.range (a + 1), ∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m),
        if IsCoprime z1 z2 then G g z1 z2 else 0 := by
  let Hf : (Σ _ : ℕ, P3 × P3 × P3) → ℕ := fun t =>
    if IsCoprime t.2.2.1 t.2.2.2 then G t.2.1 t.2.2.1 t.2.2.2 else 0
  let φ : P3 × P3 → (Σ _ : ℕ, P3 × P3 × P3) := fun x =>
    ⟨(gcd x.1 x.2).natDegree, (gcd x.1 x.2, x.1 / gcd x.1 x.2, x.2 / gcd x.1 x.2)⟩
  let Tset : Finset (Σ _ : ℕ, P3 × P3 × P3) :=
    (Finset.range (a + 1)).sigma (fun m => MS m ×ˢ (MS (a - m) ×ˢ MS (a - m)))
  have step1 : ∑ x1 ∈ MS a, ∑ x2 ∈ MS a, F x1 x2 ≤ ∑ x ∈ MS a ×ˢ MS a, Hf (φ x) := by
    rw [Finset.sum_product]
    apply Finset.sum_le_sum; intro x1 hx1
    apply Finset.sum_le_sum; intro x2 hx2
    obtain ⟨hgm, hgd, hz1, hz2, hcop, e1, e2⟩ := gcd_decomp hx1 hx2
    simp only [Hf, φ, if_pos hcop]
    have := hFG _ _ _ hgm hgd hz1 hz2 hcop
    rwa [e1, e2] at this
  have hinj : Set.InjOn φ ↑(MS a ×ˢ MS a) := by
    intro x hx y hy hxy
    simp only [φ, Sigma.mk.injEq] at hxy
    obtain ⟨_, hxy⟩ := hxy
    have hxy' := eq_of_heq hxy
    simp only [Prod.mk.injEq] at hxy'
    obtain ⟨hg, h1, h2⟩ := hxy'
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    obtain ⟨_, _, _, _, _, ex1, ex2⟩ := gcd_decomp hx.1 hx.2
    obtain ⟨_, _, _, _, _, ey1, ey2⟩ := gcd_decomp hy.1 hy.2
    apply Prod.ext
    · rw [← ex1, ← ey1, h1, hg]
    · rw [← ex2, ← ey2, h2, hg]
  have hsub : (MS a ×ˢ MS a).image φ ⊆ Tset := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨hgm, hgd, hz1, hz2, _, _, _⟩ := gcd_decomp (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
    simp only [Tset, φ, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
    exact ⟨by omega, mem_MS.mpr ⟨hgm, rfl⟩, hz1, hz2⟩
  calc ∑ x1 ∈ MS a, ∑ x2 ∈ MS a, F x1 x2 ≤ ∑ x ∈ MS a ×ˢ MS a, Hf (φ x) := step1
    _ = ∑ t ∈ (MS a ×ˢ MS a).image φ, Hf t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ Tset, Hf t := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
        simp only [Tset, Finset.sum_sigma, Finset.sum_product, Hf]

end EEFR

namespace EEFR
open Polynomial
open scoped Classical

noncomputable def NZ (H : ℕ) : Finset P3 := (VS H).filter (fun y => y ≠ 0)

noncomputable def SS (a H : ℕ) : Finset ((P3 × P3) × (P3 × P3)) :=
  (MS a ×ˢ NZ H) ×ˢ (MS a ×ˢ NZ H)

noncomputable def UU (L : (P3 × P3) × (P3 × P3)) : P3 := L.1.2 * L.2.1 + L.2.2 * L.1.1

noncomputable def PP (L : (P3 × P3) × (P3 × P3)) : P3 := L.1.1 * L.2.1

lemma sum_SS (a H : ℕ) (Φ : (P3 × P3) × (P3 × P3) → ℕ) :
    ∑ L ∈ SS a H, Φ L = ∑ x1 ∈ MS a, ∑ x2 ∈ MS a, ∑ y ∈ NZ H ×ˢ NZ H, Φ ((x1, y.1), (x2, y.2)) := by
  simp only [SS, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x1 _
  exact Finset.sum_comm

lemma cnt_VS_dvd0 (D : ℕ) {q : P3} (hq : q ≠ 0) :
    ((VS D).filter (fun y => q ∣ y)).card ≤ 3 ^ (D - q.natDegree) := by
  have hsplit : (VS D).filter (fun y => q ∣ y) ⊆
      insert 0 ((VS D).filter (fun y => y ≠ 0 ∧ q ∣ y)) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy.1, hy0, hy.2⟩)
  have h1 := cnt_VS_dvd D hq
  by_cases h : q.natDegree ≤ D
  · have hc : ((VS D).filter (fun y => q ∣ y)).card ≤ (VS (D - q.natDegree)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / q)
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
        obtain ⟨hxm, hdv⟩ := hx
        obtain ⟨w, rfl⟩ := hdv
        simp only [Finset.mem_coe]
        rw [mul_div_cancel_left₀ _ hq]
        by_cases hw : w = 0
        · rw [hw, mem_VS, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        rw [mem_VS] at hxm ⊢
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq hw), Polynomial.natDegree_mul hq hw] at hxm
        rw [Polynomial.degree_eq_natDegree hw]
        have : q.natDegree + w.natDegree < D := by exact_mod_cast hxm
        exact_mod_cast (by omega : w.natDegree < D - q.natDegree)
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        obtain ⟨u, rfl⟩ := hx.2
        obtain ⟨v, rfl⟩ := hy.2
        simp only [mul_div_cancel_left₀ _ hq] at hxy
        rw [hxy]
    exact hc.trans (card_VS _).le
  · have hz : (VS D).filter (fun y => y ≠ 0 ∧ q ∣ y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx ⟨hx0, hdv⟩
      have h1 := Polynomial.natDegree_le_of_dvd hdv hx0
      have h2 := mem_VS.mp hx
      rw [Polynomial.degree_eq_natDegree hx0] at h2
      have : x.natDegree < D := by exact_mod_cast h2
      omega
    rw [hz] at hsplit
    have := Finset.card_le_card hsplit
    simp only [insert_empty_eq, Finset.card_singleton] at this
    rw [show D - q.natDegree = 0 by omega]; simpa using this

lemma Dv_normalize {y : P3} (hy : y ≠ 0) : Dv y = Dv (normalize y) := by
  unfold Dv
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_normalize (p := y))]
  congr 1
  ext e
  simp only [Finset.mem_filter, dvd_normalize_iff]

lemma sum_fibre {α : Type*} (Y : Finset α) (f : α → P3) (W : Finset P3) (φ : P3 → ℕ) (K : ℕ)
    (hmaps : ∀ y ∈ Y, f y ∈ W) (hK : ∀ w ∈ W, (Y.filter (fun y => f y = w)).card ≤ K) :
    ∑ y ∈ Y, φ (f y) ≤ K * ∑ w ∈ W, φ w := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  calc ∑ y ∈ Y with f y = w, φ (f y) = ∑ y ∈ Y with f y = w, φ w := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
    _ = (Y.filter (fun y => f y = w)).card * φ w := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ K * φ w := Nat.mul_le_mul_right _ (hK w hw)

lemma inner_cnt (m n : ℕ) {p : P3} (hp : p.Monic) (T : ℕ)
    (hT : ∀ e : P3, e.Monic → e.natDegree ≤ p.natDegree → (Dv e).card ≤ T) :
    ((MS m ×ˢ (MS n ×ˢ MS n)).filter (fun t => p ∣ t.1 * (t.2.1 * t.2.2))).card * 3 ^ p.natDegree ≤
      (Dv p).card * T * 3 ^ (m + 2 * n) := by
  have h1 := card_split (MS m ×ˢ (MS n ×ˢ MS n)) (fun t => t.1) (fun t => t.2.1 * t.2.2) hp
  calc ((MS m ×ˢ (MS n ×ˢ MS n)).filter (fun t => p ∣ t.1 * (t.2.1 * t.2.2))).card * 3 ^ p.natDegree
      ≤ (∑ j ∈ Dv p, ((MS m ×ˢ (MS n ×ˢ MS n)).filter
          (fun t => j ∣ t.1 ∧ p / j ∣ t.2.1 * t.2.2)).card) * 3 ^ p.natDegree :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ j ∈ Dv p, ((MS m ×ˢ (MS n ×ˢ MS n)).filter
          (fun t => j ∣ t.1 ∧ p / j ∣ t.2.1 * t.2.2)).card * 3 ^ p.natDegree := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Dv p, T * 3 ^ (m + 2 * n) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjm, hjp⟩ := (mem_Dv hp.ne_zero).mp hj
        obtain ⟨hqm, hdeg⟩ := div_monic hp hjm hjp
        rw [Finset.filter_product (fun x : P3 => j ∣ x) (fun z : P3 × P3 => p / j ∣ z.1 * z.2),
          Finset.card_product, hdeg]
        have hA := cnt_MS_dvd m hjm
        have hB := cnt_pair_dvd n hqm
        have hTq : (Dv (p / j)).card ≤ T := hT _ hqm (by omega)
        calc ((MS m).filter (fun x => j ∣ x)).card * ((MS n ×ˢ MS n).filter (fun z => p / j ∣ z.1 * z.2)).card *
              3 ^ (j.natDegree + (p / j).natDegree)
            = (((MS m).filter (fun x => j ∣ x)).card * 3 ^ j.natDegree) *
              (((MS n ×ˢ MS n).filter (fun z => p / j ∣ z.1 * z.2)).card * 3 ^ (p / j).natDegree) := by ring
          _ ≤ 3 ^ m * ((Dv (p / j)).card * 3 ^ (2 * n)) := Nat.mul_le_mul hA hB
          _ ≤ 3 ^ m * (T * 3 ^ (2 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTq)
          _ = T * 3 ^ (m + 2 * n) := by ring
    _ = (Dv p).card * T * 3 ^ (m + 2 * n) := by rw [Finset.sum_const, smul_eq_mul]; ring

lemma Rcount (a H : ℕ) {u p : P3} (hcop : IsCoprime u p) (hp : p.Monic) (T : ℕ)
    (hT : ∀ e : P3, e.Monic → e.natDegree ≤ p.natDegree → (Dv e).card ≤ T) :
    ((SS a H).filter (fun R => u * PP R = UU R * p)).card * 3 ^ p.natDegree ≤
      (a + 1) * ((Dv p).card * T * 3 ^ (2 * a + (H - a))) := by
  have hp0 := hp.ne_zero
  have hA : ((SS a H).filter (fun R => u * PP R = UU R * p)).card =
      ∑ x3 ∈ MS a, ∑ x4 ∈ MS a,
        ((NZ H ×ˢ NZ H).filter (fun y => u * (x3 * x4) = (y.1 * x4 + y.2 * x3) * p)).card := by
    rw [Finset.card_filter, sum_SS]
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x4 _
    rw [Finset.card_filter]
    rfl
  let G : P3 → P3 → P3 → ℕ := fun k z3 z4 =>
    if p ∣ k * (z3 * z4) then 3 ^ (H - (a - k.natDegree)) else 0
  have hB := regroup a (fun x3 x4 =>
      ((NZ H ×ˢ NZ H).filter (fun y => u * (x3 * x4) = (y.1 * x4 + y.2 * x3) * p)).card) G (by
    intro k z3 z4 hk hkd hz3 hz4 hcz
    have hk0 := hk.ne_zero
    obtain ⟨hz3m, hz3d⟩ := mem_MS.mp hz3
    have hz30 := hz3m.ne_zero
    simp only [G]
    by_cases hdv : p ∣ k * (z3 * z4)
    · rw [if_pos hdv]
      set W := u * (k * (z3 * z4)) / p
      have hsub : (NZ H ×ˢ NZ H).filter (fun y => u * (k * z3 * (k * z4)) = (y.1 * (k * z4) + y.2 * (k * z3)) * p) ⊆
          (VS H ×ˢ VS H).filter (fun y => y.1 * z4 + y.2 * z3 = W) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_product, NZ] at hy ⊢
        refine ⟨⟨hy.1.1.1, hy.1.2.1⟩, ?_⟩
        have e1 : k * (u * (k * (z3 * z4))) = k * ((y.1 * z4 + y.2 * z3) * p) := by
          linear_combination hy.2
        have e2 := mul_left_cancel₀ hk0 e1
        exact EuclideanDomain.eq_div_of_mul_eq_left hp0 e2.symm
      exact (Finset.card_le_card hsub).trans (fibre_le W H hz3d hz30 hcz)
    · rw [if_neg hdv]
      apply Nat.le_of_eq
      rw [Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      apply hdv
      have e1 : k * (u * (k * (z3 * z4))) = k * ((y.1 * z4 + y.2 * z3) * p) := by
        linear_combination hy
      have e2 := mul_left_cancel₀ hk0 e1
      exact hcop.symm.dvd_of_dvd_mul_left ⟨_, e2.trans (mul_comm _ _)⟩)
  rw [hA]
  refine (Nat.mul_le_mul_right _ hB).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ ((Dv p).card * T * 3 ^ (2 * a + (H - a))) ?_).trans
    (by rw [Finset.card_range, smul_eq_mul])
  intro m hm
  have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hC : (∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m),
      if IsCoprime z1 z2 then G g z1 z2 else 0) ≤
      ((MS m ×ˢ (MS (a - m) ×ˢ MS (a - m))).filter (fun t => p ∣ t.1 * (t.2.1 * t.2.2))).card *
        3 ^ (H - (a - m)) := by
    rw [Finset.card_filter, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_le_sum; intro g hg
    rw [Finset.sum_product]
    apply Finset.sum_le_sum; intro z1 _
    apply Finset.sum_le_sum; intro z2 _
    have hgd : g.natDegree = m := (mem_MS.mp hg).2
    simp only [G, hgd]
    split_ifs <;> simp
  calc (∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m),
        if IsCoprime z1 z2 then G g z1 z2 else 0) * 3 ^ p.natDegree
      ≤ ((MS m ×ˢ (MS (a - m) ×ˢ MS (a - m))).filter (fun t => p ∣ t.1 * (t.2.1 * t.2.2))).card *
          3 ^ (H - (a - m)) * 3 ^ p.natDegree := Nat.mul_le_mul_right _ hC
    _ = (((MS m ×ˢ (MS (a - m) ×ˢ MS (a - m))).filter (fun t => p ∣ t.1 * (t.2.1 * t.2.2))).card *
          3 ^ p.natDegree) * 3 ^ (H - (a - m)) := by ring
    _ ≤ ((Dv p).card * T * 3 ^ (m + 2 * (a - m))) * 3 ^ (H - (a - m)) :=
        Nat.mul_le_mul_right _ (inner_cnt m (a - m) hp T hT)
    _ = (Dv p).card * T * 3 ^ (m + 2 * (a - m) + (H - (a - m))) := by rw [pow_add]; ring
    _ ≤ (Dv p).card * T * 3 ^ (2 * a + (H - a)) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by norm_num)
        omega

lemma r0_bound (a H : ℕ) : ((SS a H).filter (fun L => UU L = 0)).card ≤ (a + 1) * 3 ^ (a + H) := by
  have hA : ((SS a H).filter (fun L => UU L = 0)).card =
      ∑ x1 ∈ MS a, ∑ x2 ∈ MS a, ((NZ H ×ˢ NZ H).filter (fun y => y.1 * x2 + y.2 * x1 = 0)).card := by
    rw [Finset.card_filter, sum_SS]
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x4 _
    rw [Finset.card_filter]
    rfl
  let G : P3 → P3 → P3 → ℕ := fun k _ _ =>
    if a - k.natDegree < H then 3 ^ (H - (a - k.natDegree)) else 0
  have hB := regroup a (fun x1 x2 =>
      ((NZ H ×ˢ NZ H).filter (fun y => y.1 * x2 + y.2 * x1 = 0)).card) G (by
    intro k z1 z2 hk hkd hz1 hz2 hcz
    have hk0 := hk.ne_zero
    obtain ⟨hz1m, hz1d⟩ := mem_MS.mp hz1
    have hz10 := hz1m.ne_zero
    have hsub : (NZ H ×ˢ NZ H).filter (fun y => y.1 * (k * z2) + y.2 * (k * z1) = 0) ⊆
        (VS H ×ˢ VS H).filter (fun y => y.1 * z2 + y.2 * z1 = 0) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_product, NZ] at hy ⊢
      refine ⟨⟨hy.1.1.1, hy.1.2.1⟩, ?_⟩
      have e1 : k * (y.1 * z2 + y.2 * z1) = k * 0 := by linear_combination hy.2
      exact mul_left_cancel₀ hk0 e1
    simp only [G]
    by_cases hlt : a - k.natDegree < H
    · rw [if_pos hlt]
      exact (Finset.card_le_card hsub).trans (fibre_le 0 H hz1d hz10 hcz)
    · rw [if_neg hlt]
      apply Nat.le_of_eq
      rw [Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy hy2
      simp only [Finset.mem_product, NZ, Finset.mem_filter] at hy
      have e1 : k * (y.1 * z2 + y.2 * z1) = k * 0 := by linear_combination hy2
      have e2 := mul_left_cancel₀ hk0 e1
      have hdv : z1 ∣ y.1 := by
        apply hcz.dvd_of_dvd_mul_right
        exact ⟨-y.2, by linear_combination e2⟩
      have h1 := Polynomial.natDegree_le_of_dvd hdv hy.1.2
      have h2 := mem_VS.mp hy.1.1
      rw [Polynomial.degree_eq_natDegree hy.1.2] at h2
      have : y.1.natDegree < H := by exact_mod_cast h2
      omega)
  rw [hA]
  refine hB.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (3 ^ (a + H)) ?_).trans
    (by rw [Finset.card_range, smul_eq_mul])
  intro m hm
  have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  calc (∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m),
        if IsCoprime z1 z2 then G g z1 z2 else 0)
      ≤ ∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m),
          (if a - m < H then 3 ^ (H - (a - m)) else 0) := by
        apply Finset.sum_le_sum; intro g hg
        apply Finset.sum_le_sum; intro z1 _
        apply Finset.sum_le_sum; intro z2 _
        have hgd : g.natDegree = m := (mem_MS.mp hg).2
        simp only [G, hgd]
        split_ifs <;> simp
    _ = (MS m).card * ((MS (a - m)).card * ((MS (a - m)).card *
          (if a - m < H then 3 ^ (H - (a - m)) else 0))) := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 ^ m * (3 ^ (a - m) * (3 ^ (a - m) * (if a - m < H then 3 ^ (H - (a - m)) else 0))) := by
        gcongr <;> exact card_MS_le _
    _ ≤ 3 ^ (a + H) := by
        split_ifs with h
        · rw [← pow_add, ← pow_add, ← pow_add]
          apply Nat.pow_le_pow_right (by norm_num)
          omega
        · simp

end EEFR

namespace EEFR
open Polynomial
open scoped Classical

lemma mem_VS_of_natDegree_lt {p : P3} {D : ℕ} (h : p.natDegree < D) : p ∈ VS D := by
  rw [mem_VS]
  exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast h)

lemma natDegree_lt_of_mem_NZ {y : P3} {H : ℕ} (hy : y ∈ NZ H) : y ≠ 0 ∧ y.natDegree < H := by
  simp only [NZ, Finset.mem_filter] at hy
  have h2 := mem_VS.mp hy.1
  rw [Polynomial.degree_eq_natDegree hy.2] at h2
  exact ⟨hy.2, by exact_mod_cast h2⟩

lemma sub_monic_mem {p q : P3} {d : ℕ} (hp : p.Monic) (hq : q.Monic) (hpd : p.natDegree = d)
    (hqd : q.natDegree = d) : p - q ∈ VS d := by
  by_cases hpq : p = q
  · rw [hpq, sub_self, mem_VS, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  rw [mem_VS]
  have hdeg : p.degree = q.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_eq_natDegree hq.ne_zero, hpd, hqd]
  have := Polynomial.degree_sub_lt hdeg hp.ne_zero (by rw [hp.leadingCoeff, hq.leadingCoeff])
  rwa [Polynomial.degree_eq_natDegree hp.ne_zero, hpd] at this

lemma f_mem_VS {y1 y2 z1 z2 : P3} {n H : ℕ} (hy1 : y1 ∈ NZ H) (hy2 : y2 ∈ NZ H)
    (hz1 : z1.natDegree = n) (hz2 : z2.natDegree = n) : y1 * z2 + y2 * z1 ∈ VS (H + n) := by
  obtain ⟨_, h1⟩ := natDegree_lt_of_mem_NZ hy1
  obtain ⟨_, h2⟩ := natDegree_lt_of_mem_NZ hy2
  apply mem_VS_of_natDegree_lt
  refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)

lemma innerI {g z1 z2 : P3} {n H : ℕ} (hg : g.Monic) (hz1 : z1 ∈ MS n) (hz2 : z2 ∈ MS n)
    (hcop : IsCoprime z1 z2) (hn : n ≤ H) :
    ∑ y ∈ NZ H ×ˢ NZ H, (if y.1 * z2 + y.2 * z1 ≠ 0 then
      3 ^ (gcd (y.1 * z2 + y.2 * z1) (g * (z1 * z2))).natDegree else 0) ≤
      (Dv (g * (z1 * z2))).card * 3 ^ (2 * H) := by
  obtain ⟨hz1m, hz1d⟩ := mem_MS.mp hz1
  obtain ⟨hz2m, hz2d⟩ := mem_MS.mp hz2
  have hl0 : g * (z1 * z2) ≠ 0 := mul_ne_zero hg.ne_zero (mul_ne_zero hz1m.ne_zero hz2m.ne_zero)
  rw [← Finset.sum_filter]
  have hfib := sum_fibre ((NZ H ×ˢ NZ H).filter (fun y => y.1 * z2 + y.2 * z1 ≠ 0))
    (fun y => y.1 * z2 + y.2 * z1) ((VS (H + n)).filter (fun f => f ≠ 0))
    (fun w => 3 ^ (gcd w (g * (z1 * z2))).natDegree) (3 ^ (H - n)) (by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_product] at hy
      exact Finset.mem_filter.mpr ⟨f_mem_VS hy.1.1 hy.1.2 hz1d hz2d, hy.2⟩) (by
      intro w _
      refine (Finset.card_le_card ?_).trans (fibre_le w H hz1d hz1m.ne_zero hcop)
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_product, NZ] at hy ⊢
      exact ⟨⟨hy.1.1.1.1, hy.1.1.2.1⟩, hy.2⟩)
  refine hfib.trans ?_
  calc 3 ^ (H - n) * ∑ w ∈ (VS (H + n)).filter (fun f => f ≠ 0), 3 ^ (gcd w (g * (z1 * z2))).natDegree
      ≤ 3 ^ (H - n) * ((Dv (g * (z1 * z2))).card * 3 ^ (H + n)) :=
        Nat.mul_le_mul_left _ (sum_gcd_VS hl0 (H + n))
    _ = (Dv (g * (z1 * z2))).card * 3 ^ (H - n + (H + n)) := by rw [pow_add]; ring
    _ = (Dv (g * (z1 * z2))).card * 3 ^ (2 * H) := by congr 2; omega

lemma Zcount {y1 y2 k1 k2 h : P3} {n H : ℕ} (hy1 : y1 ∈ NZ H) (hy2 : y2 ∈ NZ H) (hHn : H ≤ n)
    (hk1 : k1 ∈ Dv y1) (hk2 : k2 ∈ Dv y2) (hh : h.Monic) :
    ((MS n ×ˢ MS n).filter (fun z => IsCoprime z.1 z.2 ∧ y1 * z.2 + y2 * z.1 ≠ 0 ∧
        k1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ y1 * z.2 + y2 * z.1)).card *
      3 ^ (k1.natDegree + k2.natDegree + h.natDegree) ≤
      3 ^ (2 * n) * 3 ^ (gcd h (y1 * y2)).natDegree := by
  obtain ⟨hy10, hy1d⟩ := natDegree_lt_of_mem_NZ hy1
  obtain ⟨hy20, hy2d⟩ := natDegree_lt_of_mem_NZ hy2
  obtain ⟨hk1m, hk1y⟩ := (mem_Dv hy10).mp hk1
  obtain ⟨hk2m, hk2y⟩ := (mem_Dv hy20).mp hk2
  have hk10 := hk1m.ne_zero
  have hk20 := hk2m.ne_zero
  have hh0 := hh.ne_zero
  have hdk1 := Polynomial.natDegree_le_of_dvd hk1y hy10
  have hdk2 := Polynomial.natDegree_le_of_dvd hk2y hy20
  set Sol := (MS n ×ˢ MS n).filter (fun z => IsCoprime z.1 z.2 ∧ y1 * z.2 + y2 * z.1 ≠ 0 ∧
        k1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ y1 * z.2 + y2 * z.1) with hSol
  rcases Finset.eq_empty_or_nonempty Sol with hemp | ⟨z0, hz0⟩
  · rw [hemp]; simp
  -- decomposition of a solution
  have decomp : ∀ z ∈ Sol, (z.1 / k1).Monic ∧ (z.1 / k1).natDegree = n - k1.natDegree ∧
      (z.2 / k2).Monic ∧ (z.2 / k2).natDegree = n - k2.natDegree ∧
      k1 * (z.1 / k1) = z.1 ∧ k2 * (z.2 / k2) = z.2 := by
    intro z hz
    simp only [hSol, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨hz1, hz2⟩, _, _, hd1, hd2, _⟩ := hz
    obtain ⟨hz1m, hz1d⟩ := mem_MS.mp hz1
    obtain ⟨hz2m, hz2d⟩ := mem_MS.mp hz2
    obtain ⟨m1, e1⟩ := div_monic hz1m hk1m hd1
    obtain ⟨m2, e2⟩ := div_monic hz2m hk2m hd2
    exact ⟨m1, by omega, m2, by omega, EuclideanDomain.mul_div_cancel' hk10 hd1,
      EuclideanDomain.mul_div_cancel' hk20 hd2⟩
  obtain ⟨m10, d10, m20, d20, e10, e20⟩ := decomp z0 hz0
  have hz0' := (Finset.mem_filter.mp hz0).2
  set w10 := z0.1 / k1
  set w20 := z0.2 / k2
  set n1 := n - k1.natDegree
  set n2 := n - k2.natDegree
  have hyk0 : y2 * k1 ≠ 0 := mul_ne_zero hy20 hk10
  set e := gcd h (y2 * k1) with he
  have hem : e.Monic := gcd_monic_right hyk0
  have he0 : e ≠ 0 := hem.ne_zero
  obtain ⟨h2, hh2⟩ : e ∣ h := gcd_dvd_left _ _
  have h2m : h2.Monic := hem.of_mul_monic_left (hh2 ▸ hh)
  have hdh : h.natDegree = e.natDegree + h2.natDegree := by rw [hh2]; exact hem.natDegree_mul h2m
  have hcop0 : IsCoprime w10 w20 := by
    have hc := hz0'.1
    have h1 : w10 ∣ z0.1 := ⟨k1, by rw [← e10]; ring⟩
    have h2' : w20 ∣ z0.2 := ⟨k2, by rw [← e20]; ring⟩
    exact (hc.of_isCoprime_of_dvd_left h1).of_isCoprime_of_dvd_right h2'
  let ψ : P3 × P3 → P3 := fun z => (z.1 / k1) * w20 - w10 * (z.2 / k2)
  have hA : ∀ z ∈ Sol, ψ z ∈ (VS (n1 + n2)).filter (fun d => h2 ∣ d) := by
    intro z hz
    obtain ⟨m1, d1, m2, d2, ez1, ez2⟩ := decomp z hz
    have hz' := (Finset.mem_filter.mp hz).2
    rw [Finset.mem_filter]
    constructor
    · apply sub_monic_mem (m1.mul m20) (m10.mul m2)
      · rw [m1.natDegree_mul m20, d1, d20]
      · rw [m10.natDegree_mul m2, d10, d2]
    · have key : (y1 * z.2 + y2 * z.1) * w20 - (y1 * z0.2 + y2 * z0.1) * (z.2 / k2) =
          y2 * k1 * ψ z := by
        simp only [ψ]
        linear_combination (-y2 * w20) * ez1 + (y2 * (z.2 / k2)) * e10 + (-y1 * w20) * ez2 +
          (y1 * (z.2 / k2)) * e20
      have hdv : h ∣ y2 * k1 * ψ z := by
        rw [← key]
        exact dvd_sub (dvd_mul_of_dvd_left hz'.2.2.2.2 _) (dvd_mul_of_dvd_left hz0'.2.2.2.2 _)
      have hdv2 : h ∣ e * ψ z := dvd_gcd_mul_of_dvd_mul hdv
      rw [hh2] at hdv2
      exact (mul_dvd_mul_iff_left he0).mp hdv2
  have hB : Set.InjOn ψ ↑Sol := by
    intro z hz z' hz' hzz
    obtain ⟨m1, d1, m2, d2, ez1, ez2⟩ := decomp z hz
    obtain ⟨m1', d1', m2', d2', ez1', ez2'⟩ := decomp z' hz'
    simp only [ψ] at hzz
    have hrel : (z.1 / k1 - z'.1 / k1) * w20 = w10 * (z.2 / k2 - z'.2 / k2) := by
      linear_combination hzz
    have hdvd : w10 ∣ z.1 / k1 - z'.1 / k1 :=
      hcop0.dvd_of_dvd_mul_right ⟨_, hrel⟩
    have hw1 : z.1 / k1 = z'.1 / k1 := by
      by_contra hne
      have hne' : z.1 / k1 - z'.1 / k1 ≠ 0 := sub_ne_zero.mpr hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne'
      have hlt := mem_VS.mp (sub_monic_mem m1 m1' d1 d1')
      rw [Polynomial.degree_eq_natDegree hne'] at hlt
      have : (z.1 / k1 - z'.1 / k1).natDegree < n1 := by exact_mod_cast hlt
      omega
    have hw2 : z.2 / k2 = z'.2 / k2 := by
      rw [hw1, sub_self, zero_mul] at hrel
      have := (mul_eq_zero.mp hrel.symm).resolve_left m10.ne_zero
      exact sub_eq_zero.mp this
    apply Prod.ext
    · rw [← ez1, ← ez1', hw1]
    · rw [← ez2, ← ez2', hw2]
  have hcard : Sol.card ≤ 3 ^ ((n1 + n2) - h2.natDegree) :=
    (Finset.card_le_card_of_injOn ψ (fun z hz => hA z hz) hB).trans (cnt_VS_dvd0 _ h2m.ne_zero)
  have hgg : (gcd h (y1 * y2)) ≠ 0 := gcd_ne_zero_right (mul_ne_zero hy10 hy20)
  by_cases hcase : h2.natDegree ≤ n1 + n2
  · have hedv : e ∣ gcd h (y1 * y2) := dvd_gcd (gcd_dvd_left _ _)
      ((gcd_dvd_right h (y2 * k1)).trans (by rw [mul_comm y1]; exact mul_dvd_mul_left y2 hk1y))
    have hed := Polynomial.natDegree_le_of_dvd hedv hgg
    calc Sol.card * 3 ^ (k1.natDegree + k2.natDegree + h.natDegree)
        ≤ 3 ^ ((n1 + n2) - h2.natDegree) * 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) :=
          Nat.mul_le_mul_right _ hcard
      _ = 3 ^ (2 * n + e.natDegree) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ (2 * n + (gcd h (y1 * y2)).natDegree) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 3 ^ (2 * n) * 3 ^ (gcd h (y1 * y2)).natDegree := pow_add _ _ _
  · have hcard1 : Sol.card ≤ 1 := by
      have : (n1 + n2) - h2.natDegree = 0 := by omega
      rw [this, pow_zero] at hcard; exact hcard
    obtain ⟨ey1, hey1⟩ := hk1y
    obtain ⟨ey2, hey2⟩ := hk2y
    have hey10 : ey1 ≠ 0 := by rintro rfl; simp at hey1; exact hy10 hey1
    have hey20 : ey2 ≠ 0 := by rintro rfl; simp at hey2; exact hy20 hey2
    have hfz : y1 * z0.2 + y2 * z0.1 = k1 * k2 * (ey1 * w20 + ey2 * w10) := by
      rw [hey1, hey2]
      linear_combination (k1 * ey1) * e20.symm + (k2 * ey2) * e10.symm
    have hF0 : ey1 * w20 + ey2 * w10 ≠ 0 := by
      intro h0; apply hz0'.2.1; rw [hfz, h0, mul_zero]
    have hdvF : h ∣ gcd h (k1 * k2) * (ey1 * w20 + ey2 * w10) := by
      apply dvd_gcd_mul_of_dvd_mul; rw [← hfz]; exact hz0'.2.2.2.2
    have hg2 : gcd h (k1 * k2) ≠ 0 := gcd_ne_zero_right (mul_ne_zero hk10 hk20)
    have hdeg1 := Polynomial.natDegree_le_of_dvd hdvF (mul_ne_zero hg2 hF0)
    rw [Polynomial.natDegree_mul hg2 hF0] at hdeg1
    have hdegF : (ey1 * w20 + ey2 * w10).natDegree ≤
        max (ey1.natDegree + n2) (ey2.natDegree + n1) := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le_max ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by rw [d20])
      · exact (Polynomial.natDegree_mul_le).trans (by rw [d10])
    have hdy1 : y1.natDegree = k1.natDegree + ey1.natDegree := by
      rw [hey1]; exact Polynomial.natDegree_mul hk10 hey10
    have hdy2 : y2.natDegree = k2.natDegree + ey2.natDegree := by
      rw [hey2]; exact Polynomial.natDegree_mul hk20 hey20
    have hgdv : gcd h (k1 * k2) ∣ gcd h (y1 * y2) := gcd_dvd_gcd (dvd_refl h)
      (by rw [hey1, hey2]; exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
    have hgd := Polynomial.natDegree_le_of_dvd hgdv hgg
    have hmax := le_max_iff.mp (le_refl (max (ey1.natDegree + n2) (ey2.natDegree + n1)))
    calc Sol.card * 3 ^ (k1.natDegree + k2.natDegree + h.natDegree)
        ≤ 1 * 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) := Nat.mul_le_mul_right _ hcard1
      _ ≤ 3 ^ (2 * n + (gcd h (y1 * y2)).natDegree) := by
          rw [one_mul]
          apply Nat.pow_le_pow_right (by norm_num)
          have hm1 : ey1.natDegree + n2 ≤ max (ey1.natDegree + n2) (ey2.natDegree + n1) := le_max_left _ _
          have hm2 : ey2.natDegree + n1 ≤ max (ey1.natDegree + n2) (ey2.natDegree + n1) := le_max_right _ _
          rcases le_total (ey1.natDegree + n2) (ey2.natDegree + n1) with hle | hle
          · rw [max_eq_right hle] at hdegF; omega
          · rw [max_eq_left hle] at hdegF; omega
      _ = 3 ^ (2 * n) * 3 ^ (gcd h (y1 * y2)).natDegree := pow_add _ _ _

end EEFR

namespace EEFR
open Polynomial
open scoped Classical

lemma single_term {y1 y2 g : P3} {n H : ℕ} (z : P3 × P3) (hg : g.Monic) (hy1 : y1 ∈ NZ H)
    (hy2 : y2 ∈ NZ H) (hz1 : z.1 ∈ MS n) (hz2 : z.2 ∈ MS n) (hcop : IsCoprime z.1 z.2)
    (hf : y1 * z.2 + y2 * z.1 ≠ 0) :
    3 ^ (gcd (y1 * z.2 + y2 * z.1) (g * (z.1 * z.2))).natDegree ≤
      ∑ k1 ∈ Dv y1, ∑ k2 ∈ Dv y2, ∑ h ∈ Dv g,
        (if (IsCoprime z.1 z.2 ∧ y1 * z.2 + y2 * z.1 ≠ 0 ∧ k1 ∣ z.1 ∧ k2 ∣ z.2 ∧
          h ∣ y1 * z.2 + y2 * z.1) then 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) else 0) := by
  obtain ⟨hy10, _⟩ := natDegree_lt_of_mem_NZ hy1
  obtain ⟨hy20, _⟩ := natDegree_lt_of_mem_NZ hy2
  have hz10 := MS_ne_zero hz1
  have hz20 := MS_ne_zero hz2
  set f := y1 * z.2 + y2 * z.1 with hfdef
  have hk1 : gcd f z.1 ∈ Dv y1 := by
    rw [mem_Dv hy10]
    refine ⟨gcd_monic_right hz10, ?_⟩
    have h1 : gcd f z.1 ∣ y1 * z.2 := by
      have : y1 * z.2 = f - y2 * z.1 := by rw [hfdef]; ring
      rw [this]; exact dvd_sub (gcd_dvd_left _ _) (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
    exact (hcop.of_isCoprime_of_dvd_left (gcd_dvd_right f z.1)).dvd_of_dvd_mul_right h1
  have hk2 : gcd f z.2 ∈ Dv y2 := by
    rw [mem_Dv hy20]
    refine ⟨gcd_monic_right hz20, ?_⟩
    have h1 : gcd f z.2 ∣ y2 * z.1 := by
      have : y2 * z.1 = f - y1 * z.2 := by rw [hfdef]; ring
      rw [this]; exact dvd_sub (gcd_dvd_left _ _) (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
    exact (hcop.symm.of_isCoprime_of_dvd_left (gcd_dvd_right f z.2)).dvd_of_dvd_mul_right h1
  have hh : gcd f g ∈ Dv g := gcd_mem_Dv_right f hg.ne_zero
  have hdeg : (gcd f (g * (z.1 * z.2))).natDegree ≤
      (gcd f z.1).natDegree + (gcd f z.2).natDegree + (gcd f g).natDegree := by
    have hd : gcd f (g * (z.1 * z.2)) ∣ gcd f g * (gcd f z.1 * gcd f z.2) :=
      (gcd_mul_dvd_mul_gcd f g (z.1 * z.2)).trans (mul_dvd_mul_left _ (gcd_mul_dvd_mul_gcd f z.1 z.2))
    have h0 : gcd f g * (gcd f z.1 * gcd f z.2) ≠ 0 :=
      mul_ne_zero (gcd_ne_zero_right hg.ne_zero) (mul_ne_zero (gcd_ne_zero_right hz10) (gcd_ne_zero_right hz20))
    have := Polynomial.natDegree_le_of_dvd hd h0
    rw [Polynomial.natDegree_mul (gcd_ne_zero_right hg.ne_zero)
      (mul_ne_zero (gcd_ne_zero_right hz10) (gcd_ne_zero_right hz20)),
      Polynomial.natDegree_mul (gcd_ne_zero_right hz10) (gcd_ne_zero_right hz20)] at this
    omega
  have hcond : IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ gcd f z.1 ∣ z.1 ∧ gcd f z.2 ∣ z.2 ∧ gcd f g ∣ f :=
    ⟨hcop, hf, gcd_dvd_right _ _, gcd_dvd_right _ _, gcd_dvd_left _ _⟩
  calc 3 ^ (gcd f (g * (z.1 * z.2))).natDegree
      ≤ 3 ^ ((gcd f z.1).natDegree + (gcd f z.2).natDegree + (gcd f g).natDegree) :=
        Nat.pow_le_pow_right (by norm_num) hdeg
    _ = (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ gcd f z.1 ∣ z.1 ∧ gcd f z.2 ∣ z.2 ∧ gcd f g ∣ f) then
          3 ^ ((gcd f z.1).natDegree + (gcd f z.2).natDegree + (gcd f g).natDegree) else 0) := by
        rw [if_pos hcond]
    _ ≤ ∑ h ∈ Dv g, (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ gcd f z.1 ∣ z.1 ∧ gcd f z.2 ∣ z.2 ∧ h ∣ f) then
          3 ^ ((gcd f z.1).natDegree + (gcd f z.2).natDegree + h.natDegree) else 0) :=
        Finset.single_le_sum (f := fun h => (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ gcd f z.1 ∣ z.1 ∧
          gcd f z.2 ∣ z.2 ∧ h ∣ f) then 3 ^ ((gcd f z.1).natDegree + (gcd f z.2).natDegree + h.natDegree)
          else 0)) (fun _ _ => Nat.zero_le _) hh
    _ ≤ ∑ k2 ∈ Dv y2, ∑ h ∈ Dv g, (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ gcd f z.1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ f) then
          3 ^ ((gcd f z.1).natDegree + k2.natDegree + h.natDegree) else 0) :=
        Finset.single_le_sum (f := fun k2 => ∑ h ∈ Dv g, (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧
          gcd f z.1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ f) then 3 ^ ((gcd f z.1).natDegree + k2.natDegree + h.natDegree)
          else 0)) (fun _ _ => Nat.zero_le _) hk2
    _ ≤ ∑ k1 ∈ Dv y1, ∑ k2 ∈ Dv y2, ∑ h ∈ Dv g, (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧ k1 ∣ z.1 ∧ k2 ∣ z.2 ∧
          h ∣ f) then 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) else 0) :=
        Finset.single_le_sum (f := fun k1 => ∑ k2 ∈ Dv y2, ∑ h ∈ Dv g, (if (IsCoprime z.1 z.2 ∧ f ≠ 0 ∧
          k1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ f) then 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) else 0))
          (fun _ _ => Nat.zero_le _) hk1

lemma gcd_split_deg {h g y1 y2 : P3} (hhg : h ∣ g) (hg0 : g ≠ 0) :
    (gcd h (y1 * y2)).natDegree ≤ (gcd y1 g).natDegree + (gcd y2 g).natDegree := by
  have hd : gcd h (y1 * y2) ∣ gcd y1 g * gcd y2 g := by
    refine (gcd_dvd_gcd hhg (dvd_refl _)).trans ?_
    rw [gcd_comm y1 g, gcd_comm y2 g]
    exact gcd_mul_dvd_mul_gcd g y1 y2
  have h0 : gcd y1 g * gcd y2 g ≠ 0 := mul_ne_zero (gcd_ne_zero_right hg0) (gcd_ne_zero_right hg0)
  have := Polynomial.natDegree_le_of_dvd hd h0
  rwa [Polynomial.natDegree_mul (gcd_ne_zero_right hg0) (gcd_ne_zero_right hg0)] at this

lemma innerII {g : P3} {n H : ℕ} (hg : g.Monic) (hHn : H ≤ n) (T : ℕ) (hTg : (Dv g).card ≤ T)
    (hTy : ∀ y ∈ NZ H, (Dv y).card ≤ T) :
    ∑ z1 ∈ MS n, ∑ z2 ∈ MS n, (if IsCoprime z1 z2 then ∑ y ∈ NZ H ×ˢ NZ H,
      (if y.1 * z2 + y.2 * z1 ≠ 0 then 3 ^ (gcd (y.1 * z2 + y.2 * z1) (g * (z1 * z2))).natDegree else 0)
      else 0) ≤ T ^ 5 * 3 ^ (2 * n + 2 * H) := by
  have hg0 := hg.ne_zero
  rw [← Finset.sum_product' (f := fun z1 z2 => (if IsCoprime z1 z2 then ∑ y ∈ NZ H ×ˢ NZ H,
      (if y.1 * z2 + y.2 * z1 ≠ 0 then 3 ^ (gcd (y.1 * z2 + y.2 * z1) (g * (z1 * z2))).natDegree else 0)
      else 0))]
  let X : P3 × P3 → P3 × P3 → P3 → P3 → P3 → ℕ := fun z y k1 k2 h =>
    if (IsCoprime z.1 z.2 ∧ y.1 * z.2 + y.2 * z.1 ≠ 0 ∧ k1 ∣ z.1 ∧ k2 ∣ z.2 ∧
      h ∣ y.1 * z.2 + y.2 * z.1) then 3 ^ (k1.natDegree + k2.natDegree + h.natDegree) else 0
  have step1 : ∑ z ∈ MS n ×ˢ MS n, (if IsCoprime z.1 z.2 then ∑ y ∈ NZ H ×ˢ NZ H,
      (if y.1 * z.2 + y.2 * z.1 ≠ 0 then 3 ^ (gcd (y.1 * z.2 + y.2 * z.1) (g * (z.1 * z.2))).natDegree
        else 0) else 0) ≤
      ∑ z ∈ MS n ×ˢ MS n, ∑ y ∈ NZ H ×ˢ NZ H, ∑ k1 ∈ Dv y.1, ∑ k2 ∈ Dv y.2, ∑ h ∈ Dv g, X z y k1 k2 h := by
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    split_ifs with hcop
    · apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      split_ifs with hf
      · exact single_term z hg hy1 hy2 hz1 hz2 hcop hf
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine step1.trans ?_
  have step2 : ∑ z ∈ MS n ×ˢ MS n, ∑ y ∈ NZ H ×ˢ NZ H, ∑ k1 ∈ Dv y.1, ∑ k2 ∈ Dv y.2, ∑ h ∈ Dv g,
      X z y k1 k2 h = ∑ y ∈ NZ H ×ˢ NZ H, ∑ k1 ∈ Dv y.1, ∑ k2 ∈ Dv y.2, ∑ h ∈ Dv g,
      ∑ z ∈ MS n ×ˢ MS n, X z y k1 k2 h := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k2 _
    rw [Finset.sum_comm]
  rw [step2]
  have step3 : ∀ y ∈ NZ H ×ˢ NZ H, ∀ k1 ∈ Dv y.1, ∀ k2 ∈ Dv y.2, ∀ h ∈ Dv g,
      ∑ z ∈ MS n ×ˢ MS n, X z y k1 k2 h ≤ 3 ^ (2 * n) * (3 ^ (gcd y.1 g).natDegree * 3 ^ (gcd y.2 g).natDegree) := by
    intro y hy k1 hk1 k2 hk2 h hh
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    obtain ⟨hhm, hhg⟩ := (mem_Dv hg0).mp hh
    have hZ := Zcount (n := n) hy1 hy2 hHn hk1 hk2 hhm
    have hsum : ∑ z ∈ MS n ×ˢ MS n, X z y k1 k2 h =
        ((MS n ×ˢ MS n).filter (fun z => IsCoprime z.1 z.2 ∧ y.1 * z.2 + y.2 * z.1 ≠ 0 ∧
          k1 ∣ z.1 ∧ k2 ∣ z.2 ∧ h ∣ y.1 * z.2 + y.2 * z.1)).card *
          3 ^ (k1.natDegree + k2.natDegree + h.natDegree) := by
      simp only [X]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hsum]
    refine hZ.trans (Nat.mul_le_mul_left _ ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (gcd_split_deg hhg hg0)
  calc ∑ y ∈ NZ H ×ˢ NZ H, ∑ k1 ∈ Dv y.1, ∑ k2 ∈ Dv y.2, ∑ h ∈ Dv g, ∑ z ∈ MS n ×ˢ MS n, X z y k1 k2 h
      ≤ ∑ y ∈ NZ H ×ˢ NZ H, ∑ k1 ∈ Dv y.1, ∑ k2 ∈ Dv y.2, ∑ h ∈ Dv g,
          3 ^ (2 * n) * (3 ^ (gcd y.1 g).natDegree * 3 ^ (gcd y.2 g).natDegree) := by
        apply Finset.sum_le_sum; intro y hy
        apply Finset.sum_le_sum; intro k1 hk1
        apply Finset.sum_le_sum; intro k2 hk2
        apply Finset.sum_le_sum; intro h hh
        exact step3 y hy k1 hk1 k2 hk2 h hh
    _ = ∑ y ∈ NZ H ×ˢ NZ H, (Dv y.1).card * ((Dv y.2).card * ((Dv g).card *
          (3 ^ (2 * n) * (3 ^ (gcd y.1 g).natDegree * 3 ^ (gcd y.2 g).natDegree)))) := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ NZ H ×ˢ NZ H, T * (T * (T *
          (3 ^ (2 * n) * (3 ^ (gcd y.1 g).natDegree * 3 ^ (gcd y.2 g).natDegree)))) := by
        apply Finset.sum_le_sum; intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
        gcongr
        · exact hTy _ hy1
        · exact hTy _ hy2
    _ = T ^ 3 * 3 ^ (2 * n) * ((∑ y1 ∈ NZ H, 3 ^ (gcd y1 g).natDegree) *
          (∑ y2 ∈ NZ H, 3 ^ (gcd y2 g).natDegree)) := by
        rw [Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y2 _
        ring
    _ ≤ T ^ 3 * 3 ^ (2 * n) * (((Dv g).card * 3 ^ H) * ((Dv g).card * 3 ^ H)) := by
        have hS : ∑ y ∈ NZ H, 3 ^ (gcd y g).natDegree ≤ (Dv g).card * 3 ^ H := sum_gcd_VS hg0 H
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hS hS)
    _ ≤ T ^ 3 * 3 ^ (2 * n) * ((T * 3 ^ H) * (T * 3 ^ H)) := by gcongr
    _ = T ^ 5 * 3 ^ (2 * n + 2 * H) := by ring

lemma LemG (a H T : ℕ) (hT1 : 1 ≤ T)
    (hT : ∀ e : P3, e.Monic → e.natDegree ≤ 2 * a + H → (Dv e).card ≤ T) :
    ∑ L ∈ SS a H, (if UU L ≠ 0 then 3 ^ (gcd (UU L) (PP L)).natDegree else 0) ≤
      (a + 1) * (T ^ 5 * 3 ^ (2 * a + 2 * H)) := by
  have hTy : ∀ y ∈ NZ H, (Dv y).card ≤ T := by
    intro y hy
    obtain ⟨hy0, hyd⟩ := natDegree_lt_of_mem_NZ hy
    rw [Dv_normalize hy0]
    apply hT _ (Polynomial.monic_normalize hy0)
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_normalize (p := y))]
    omega
  rw [sum_SS]
  let G : P3 → P3 → P3 → ℕ := fun g z1 z2 => 3 ^ g.natDegree * ∑ y ∈ NZ H ×ˢ NZ H,
      (if y.1 * z2 + y.2 * z1 ≠ 0 then 3 ^ (gcd (y.1 * z2 + y.2 * z1) (g * (z1 * z2))).natDegree else 0)
  have hB := regroup a (fun x1 x2 => ∑ y ∈ NZ H ×ˢ NZ H,
      (if UU ((x1, y.1), (x2, y.2)) ≠ 0 then
        3 ^ (gcd (UU ((x1, y.1), (x2, y.2))) (PP ((x1, y.1), (x2, y.2)))).natDegree else 0)) G (by
    intro g z1 z2 hg hgd hz1 hz2 hcop
    simp only [G]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have hg0 := hg.ne_zero
    have e1 : UU ((g * z1, y.1), (g * z2, y.2)) = g * (y.1 * z2 + y.2 * z1) := by simp only [UU]; ring
    have e2 : PP ((g * z1, y.1), (g * z2, y.2)) = g * (g * (z1 * z2)) := by simp only [PP]; ring
    by_cases hf : y.1 * z2 + y.2 * z1 = 0
    · have h0 : UU ((g * z1, y.1), (g * z2, y.2)) = 0 := by rw [e1, hf, mul_zero]
      simp [h0, hf]
    · have hgf : UU ((g * z1, y.1), (g * z2, y.2)) ≠ 0 := by rw [e1]; exact mul_ne_zero hg0 hf
      have hl0 : g * (z1 * z2) ≠ 0 := mul_ne_zero hg0 (mul_ne_zero (MS_ne_zero hz1) (MS_ne_zero hz2))
      rw [if_pos hgf, if_pos hf, e1, e2, gcd_mul_left, hg.normalize_eq_self,
        Polynomial.natDegree_mul hg0 (gcd_ne_zero_right hl0), pow_add])
  refine hB.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (T ^ 5 * 3 ^ (2 * a + 2 * H)) ?_).trans
    (by rw [Finset.card_range, smul_eq_mul])
  intro m hm
  have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hreg : a - m ≤ H
  · calc ∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m), (if IsCoprime z1 z2 then G g z1 z2 else 0)
        ≤ ∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m), 3 ^ m * (T * 3 ^ (2 * H)) := by
          apply Finset.sum_le_sum; intro g hg
          apply Finset.sum_le_sum; intro z1 hz1
          apply Finset.sum_le_sum; intro z2 hz2
          obtain ⟨hgm, hgd⟩ := mem_MS.mp hg
          split_ifs with hcop
          · simp only [G, hgd]
            apply Nat.mul_le_mul_left
            refine (innerI hgm hz1 hz2 hcop hreg).trans (Nat.mul_le_mul_right _ ?_)
            apply hT _ (hgm.mul ((mem_MS.mp hz1).1.mul (mem_MS.mp hz2).1))
            rw [hgm.natDegree_mul ((mem_MS.mp hz1).1.mul (mem_MS.mp hz2).1),
              (mem_MS.mp hz1).1.natDegree_mul (mem_MS.mp hz2).1, (mem_MS.mp hz1).2, (mem_MS.mp hz2).2]
            omega
          · exact Nat.zero_le _
      _ = (MS m).card * ((MS (a - m)).card * ((MS (a - m)).card * (3 ^ m * (T * 3 ^ (2 * H))))) := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ m * (3 ^ (a - m) * (3 ^ (a - m) * (3 ^ m * (T * 3 ^ (2 * H))))) := by
          gcongr <;> exact card_MS_le _
      _ = T * 3 ^ (m + (a - m) + (a - m) + m + 2 * H) := by ring
      _ = T * 3 ^ (2 * a + 2 * H) := by congr 2; omega
      _ ≤ T ^ 5 * 3 ^ (2 * a + 2 * H) := by
          apply Nat.mul_le_mul_right
          calc T = T ^ 1 := (pow_one T).symm
            _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  · have hHn : H ≤ a - m := by omega
    calc ∑ g ∈ MS m, ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m), (if IsCoprime z1 z2 then G g z1 z2 else 0)
        = ∑ g ∈ MS m, 3 ^ m * ∑ z1 ∈ MS (a - m), ∑ z2 ∈ MS (a - m), (if IsCoprime z1 z2 then
            ∑ y ∈ NZ H ×ˢ NZ H, (if y.1 * z2 + y.2 * z1 ≠ 0 then
              3 ^ (gcd (y.1 * z2 + y.2 * z1) (g * (z1 * z2))).natDegree else 0) else 0) := by
          apply Finset.sum_congr rfl; intro g hg
          have hgd := (mem_MS.mp hg).2
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z1 _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z2 _
          simp only [G, hgd]
          split_ifs <;> simp
      _ ≤ ∑ g ∈ MS m, 3 ^ m * (T ^ 5 * 3 ^ (2 * (a - m) + 2 * H)) := by
          apply Finset.sum_le_sum; intro g hg
          obtain ⟨hgm, hgd⟩ := mem_MS.mp hg
          apply Nat.mul_le_mul_left
          exact innerII hgm hHn T (hT g hgm (by omega)) hTy
      _ = (MS m).card * (3 ^ m * (T ^ 5 * 3 ^ (2 * (a - m) + 2 * H))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ m * (3 ^ m * (T ^ 5 * 3 ^ (2 * (a - m) + 2 * H))) :=
          Nat.mul_le_mul_right _ (card_MS_le _)
      _ = T ^ 5 * 3 ^ (m + m + (2 * (a - m) + 2 * H)) := by ring
      _ = T ^ 5 * 3 ^ (2 * a + 2 * H) := by congr 2; omega

lemma mem_SS {a H : ℕ} {L : (P3 × P3) × (P3 × P3)} (hL : L ∈ SS a H) :
    L.1.1 ∈ MS a ∧ L.1.2 ∈ NZ H ∧ L.2.1 ∈ MS a ∧ L.2.2 ∈ NZ H := by
  simp only [SS, Finset.mem_product] at hL
  exact ⟨hL.1.1, hL.1.2, hL.2.1, hL.2.2⟩

lemma PP_monic {a H : ℕ} {L : (P3 × P3) × (P3 × P3)} (hL : L ∈ SS a H) :
    (PP L).Monic ∧ (PP L).natDegree = 2 * a := by
  obtain ⟨hx1, _, hx2, _⟩ := mem_SS hL
  refine ⟨(mem_MS.mp hx1).1.mul (mem_MS.mp hx2).1, ?_⟩
  simp only [PP]
  rw [(mem_MS.mp hx1).1.natDegree_mul (mem_MS.mp hx2).1, (mem_MS.mp hx1).2, (mem_MS.mp hx2).2]
  ring

lemma Rcount_L (a H T : ℕ) (hT : ∀ e : P3, e.Monic → e.natDegree ≤ 2 * a + H → (Dv e).card ≤ T)
    (L : (P3 × P3) × (P3 × P3)) (hL : L ∈ SS a H) :
    ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card * 3 ^ (2 * a) ≤
      (a + 1) * (T * T * 3 ^ (2 * a + (H - a))) * 3 ^ (gcd (UU L) (PP L)).natDegree := by
  obtain ⟨hPm, hPd⟩ := PP_monic hL
  obtain ⟨u, p, eU, eP, hunit⟩ := extract_gcd (UU L) (PP L)
  set G := gcd (UU L) (PP L) with hG
  have hGm : G.Monic := gcd_monic_right hPm.ne_zero
  have hpm : p.Monic := hGm.of_mul_monic_left (eP ▸ hPm)
  have hdeg : 2 * a = G.natDegree + p.natDegree := by rw [← hPd, eP]; exact hGm.natDegree_mul hpm
  have hcop : IsCoprime u p := (gcd_isUnit_iff u p).mp hunit
  have hfilt : (SS a H).filter (fun R => UU L * PP R = UU R * PP L) =
      (SS a H).filter (fun R => u * PP R = UU R * p) := by
    apply Finset.filter_congr
    intro R _
    rw [eU, eP]
    constructor
    · intro h; apply mul_left_cancel₀ hGm.ne_zero; linear_combination h
    · intro h; linear_combination G * h
  rw [hfilt]
  have hR := Rcount a H hcop hpm T (fun e he hed => hT e he (by omega))
  have hTp : (Dv p).card ≤ T := hT p hpm (by omega)
  calc ((SS a H).filter (fun R => u * PP R = UU R * p)).card * 3 ^ (2 * a)
      = (((SS a H).filter (fun R => u * PP R = UU R * p)).card * 3 ^ p.natDegree) * 3 ^ G.natDegree := by
        rw [hdeg, pow_add]; ring
    _ ≤ ((a + 1) * ((Dv p).card * T * 3 ^ (2 * a + (H - a)))) * 3 ^ G.natDegree :=
        Nat.mul_le_mul_right _ hR
    _ ≤ (a + 1) * (T * T * 3 ^ (2 * a + (H - a))) * 3 ^ G.natDegree := by gcongr

lemma Nexact_bound (a H T : ℕ) (hT1 : 1 ≤ T)
    (hT : ∀ e : P3, e.Monic → e.natDegree ≤ 2 * a + H → (Dv e).card ≤ T) :
    ((SS a H ×ˢ SS a H).filter (fun q => UU q.1 * PP q.2 = UU q.2 * PP q.1)).card ≤
      2 * ((a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a))) := by
  have hsplit : ((SS a H ×ˢ SS a H).filter (fun q => UU q.1 * PP q.2 = UU q.2 * PP q.1)).card =
      ∑ L ∈ SS a H, ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro L _
    rw [Finset.card_filter]
  have hsplit2 : ∑ L ∈ SS a H, ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card =
      ∑ L ∈ (SS a H).filter (fun L => UU L = 0),
        ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card +
      ∑ L ∈ (SS a H).filter (fun L => ¬ UU L = 0),
        ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit, hsplit2]
  have hzero : ∑ L ∈ (SS a H).filter (fun L => UU L = 0),
      ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card ≤ ((a + 1) * 3 ^ (a + H)) ^ 2 := by
    have hc : ∀ L ∈ (SS a H).filter (fun L => UU L = 0),
        ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card =
        ((SS a H).filter (fun R => UU R = 0)).card := by
      intro L hL
      obtain ⟨hLS, hL0⟩ := Finset.mem_filter.mp hL
      have hP0 : PP L ≠ 0 := (PP_monic hLS).1.ne_zero
      congr 1
      apply Finset.filter_congr
      intro R _
      rw [hL0, zero_mul]
      constructor
      · intro h; exact (mul_eq_zero.mp h.symm).resolve_right hP0
      · intro h; rw [h, zero_mul]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hr := r0_bound a H
    calc ((SS a H).filter (fun L => UU L = 0)).card * ((SS a H).filter (fun R => UU R = 0)).card
        ≤ ((a + 1) * 3 ^ (a + H)) * ((a + 1) * 3 ^ (a + H)) := Nat.mul_le_mul hr hr
      _ = ((a + 1) * 3 ^ (a + H)) ^ 2 := by ring
  have hnz : (∑ L ∈ (SS a H).filter (fun L => ¬ UU L = 0),
      ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card) * 3 ^ (2 * a) ≤
      (a + 1) * (T * T * 3 ^ (2 * a + (H - a))) * ((a + 1) * (T ^ 5 * 3 ^ (2 * a + 2 * H))) := by
    rw [Finset.sum_mul]
    calc ∑ L ∈ (SS a H).filter (fun L => ¬ UU L = 0),
          ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card * 3 ^ (2 * a)
        ≤ ∑ L ∈ (SS a H).filter (fun L => ¬ UU L = 0),
          (a + 1) * (T * T * 3 ^ (2 * a + (H - a))) * 3 ^ (gcd (UU L) (PP L)).natDegree := by
          apply Finset.sum_le_sum; intro L hL
          exact Rcount_L a H T hT L (Finset.mem_filter.mp hL).1
      _ = (a + 1) * (T * T * 3 ^ (2 * a + (H - a))) *
          ∑ L ∈ SS a H, (if UU L ≠ 0 then 3 ^ (gcd (UU L) (PP L)).natDegree else 0) := by
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ ≤ _ := Nat.mul_le_mul_left _ (LemG a H T hT1 hT)
  have hnz' : ∑ L ∈ (SS a H).filter (fun L => ¬ UU L = 0),
      ((SS a H).filter (fun R => UU L * PP R = UU R * PP L)).card ≤
      (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) := by
    have h3 : 0 < 3 ^ (2 * a) := by positivity
    refine Nat.le_of_mul_le_mul_right (hnz.trans (le_of_eq ?_)) h3
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  have hT7 : 1 ≤ T ^ 7 := Nat.one_le_pow _ _ hT1
  have hz' : ((a + 1) * 3 ^ (a + H)) ^ 2 ≤ (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) := by
    calc ((a + 1) * 3 ^ (a + H)) ^ 2 = (a + 1) ^ 2 * 1 * 3 ^ (2 * a + 2 * H) := by ring
      _ ≤ (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hT7)
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ ((a + 1) * 3 ^ (a + H)) ^ 2 + (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) :=
        Nat.add_le_add hzero hnz'
    _ ≤ (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) +
        (a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a)) := Nat.add_le_add_right hz' _
    _ = 2 * ((a + 1) ^ 2 * T ^ 7 * 3 ^ (2 * a + 2 * H + (H - a))) := by ring

end EEFR

namespace EEFR
open Polynomial
open scoped Classical

lemma one_add_le_exp' (k : ℝ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    x + 1 ≤ (1 / k + 1) * Real.exp (k * x) := by
  have h1 := Real.add_one_le_exp (k * x)
  have e : (1 / k + 1) * (k * x + 1) = (1 / k) * (k * x) + 1 / k + k * x + 1 := by ring
  have e2 : (1 / k) * (k * x) = x := by field_simp
  have hkx : 0 ≤ k * x := mul_nonneg hk.le hx
  have hk' : 0 < 1 / k := by positivity
  calc x + 1 ≤ (1 / k + 1) * (k * x + 1) := by rw [e, e2]; linarith
    _ ≤ (1 / k + 1) * Real.exp (k * x) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem part1a (ε : ℝ) (hε : 0 < ε) : ∃ Cε > (0 : ℝ), ∀ a H : ℕ, 1 ≤ a → 1 ≤ H →
    (((SS a H ×ˢ SS a H).filter (fun q => UU q.1 * PP q.2 = UU q.2 * PP q.1)).card : ℝ) ≤
      Cε * (3 : ℝ) ^ (((2 * a + 2 * H + (H - a) : ℕ) : ℝ) + ε * ((a + H : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hCb⟩ := EEFT.tau_units_bound (K := ZMod 3) (ε / 28) (by positivity)
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk0 : 0 < Real.log 3 * (ε / 4) := by positivity
  refine ⟨2 * (1 / (Real.log 3 * (ε / 4)) + 1) ^ 2 * (C + 1) ^ 7, by positivity, ?_⟩
  intro a H ha hH
  have h3 : ∀ y : ℝ, (3 : ℝ) ^ y = Real.exp (Real.log 3 * y) :=
    fun y => Real.rpow_def_of_pos (by norm_num) y
  set X : ℝ := Real.exp (Real.log 3 * ((ε / 28) * ((2 * a + H : ℕ) : ℝ))) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  set T : ℕ := max 1 ⌈C * X⌉₊ with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTb : ∀ e : P3, e.Monic → e.natDegree ≤ 2 * a + H → (Dv e).card ≤ T := by
    intro e he hed
    have h1 := (hCb e he).1
    simp only [tau_eq, card3, Nat.cast_ofNat] at h1
    rw [h3] at h1
    have h2 : ((Dv e).card : ℝ) ≤ (⌈C * X⌉₊ : ℝ) := by
      refine h1.trans (le_trans ?_ (Nat.le_ceil _))
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hed
    have h4 : (Dv e).card ≤ ⌈C * X⌉₊ := by exact_mod_cast h2
    exact h4.trans (le_max_right _ _)
  have hTr : (T : ℝ) ≤ (C + 1) * X := by
    rcases le_total 1 ⌈C * X⌉₊ with h | h
    · rw [hT, max_eq_right h]
      have := Nat.ceil_lt_add_one (show 0 ≤ C * X by positivity)
      nlinarith
    · rw [hT, max_eq_left h]
      push_cast
      nlinarith
  have hNb := Nexact_bound a H T hT1 hTb
  have hNr : (((SS a H ×ˢ SS a H).filter (fun q => UU q.1 * PP q.2 = UU q.2 * PP q.1)).card : ℝ) ≤
      2 * (((a : ℝ) + 1) ^ 2 * (T : ℝ) ^ 7 * (3 : ℝ) ^ (2 * a + 2 * H + (H - a))) := by
    exact_mod_cast hNb
  have ha1 : (a : ℝ) + 1 ≤ (1 / (Real.log 3 * (ε / 4)) + 1) * Real.exp ((Real.log 3 * (ε / 4)) * a) :=
    one_add_le_exp' _ hk0 a (by positivity)
  have ha2 : ((a : ℝ) + 1) ^ 2 ≤ (1 / (Real.log 3 * (ε / 4)) + 1) ^ 2 *
      Real.exp (Real.log 3 * ((ε / 2) * a)) := by
    have := pow_le_pow_left₀ (by positivity) ha1 2
    rw [mul_pow, ← Real.exp_nat_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  have hT7 : (T : ℝ) ^ 7 ≤ (C + 1) ^ 7 * Real.exp (Real.log 3 * ((ε / 4) * ((2 * a + H : ℕ) : ℝ))) := by
    have := pow_le_pow_left₀ (by positivity) hTr 7
    rw [mul_pow, hX, ← Real.exp_nat_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  have h3n : (3 : ℝ) ^ (2 * a + 2 * H + (H - a)) =
      Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ)) := by
    rw [← h3, Real.rpow_natCast]
  rw [h3]
  refine hNr.trans ?_
  rw [h3n]
  have hexp : Real.exp (Real.log 3 * ((ε / 2) * a)) *
      Real.exp (Real.log 3 * ((ε / 4) * ((2 * a + H : ℕ) : ℝ))) *
      Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ)) ≤
      Real.exp (Real.log 3 * (((2 * a + 2 * H + (H - a) : ℕ) : ℝ) + ε * ((a + H : ℕ) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hHr : (0 : ℝ) ≤ Real.log 3 * ε * H := by positivity
    push_cast
    nlinarith
  have hA : 0 ≤ ((a : ℝ) + 1) ^ 2 := by positivity
  have hTT : 0 ≤ (T : ℝ) ^ 7 := by positivity
  have hE1 : 0 ≤ Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ)) := (Real.exp_pos _).le
  calc 2 * (((a : ℝ) + 1) ^ 2 * (T : ℝ) ^ 7 * Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ)))
      ≤ 2 * (((1 / (Real.log 3 * (ε / 4)) + 1) ^ 2 * Real.exp (Real.log 3 * ((ε / 2) * a))) *
          ((C + 1) ^ 7 * Real.exp (Real.log 3 * ((ε / 4) * ((2 * a + H : ℕ) : ℝ)))) *
          Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ))) := by
        gcongr
    _ = 2 * (1 / (Real.log 3 * (ε / 4)) + 1) ^ 2 * (C + 1) ^ 7 *
          (Real.exp (Real.log 3 * ((ε / 2) * a)) *
          Real.exp (Real.log 3 * ((ε / 4) * ((2 * a + H : ℕ) : ℝ))) *
          Real.exp (Real.log 3 * ((2 * a + 2 * H + (H - a) : ℕ) : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

abbrev QQ := ((P3 × P3) × (P3 × P3)) × ((P3 × P3) × (P3 × P3))

noncomputable abbrev D1 (q : QQ) : P3 := (q.1.1.2 * q.1.2.1 + q.1.2.2 * q.1.1.1) * q.2.1.1 * q.2.2.1
noncomputable abbrev D2 (q : QQ) : P3 := (q.2.1.2 * q.2.2.1 + q.2.2.2 * q.2.1.1) * q.1.1.1 * q.1.2.1

lemma deg_D1 {a H : ℕ} (hH : 1 ≤ H) {L R : (P3 × P3) × (P3 × P3)} (hL : L ∈ SS a H) (hR : R ∈ SS a H) :
    ((L.1.2 * L.2.1 + L.2.2 * L.1.1) * R.1.1 * R.2.1).natDegree ≤ 3 * a + H - 1 := by
  obtain ⟨hx1, hy1, hx2, hy2⟩ := mem_SS hL
  obtain ⟨hX1, _, hX2, _⟩ := mem_SS hR
  have hyx : ∀ y x : P3, y ∈ NZ H → x ∈ MS a → (y * x).natDegree ≤ H - 1 + a := by
    intro y x hy hx
    have h1 := (natDegree_lt_of_mem_NZ hy).2
    have h2 := (mem_MS.mp hx).2
    have := Polynomial.natDegree_mul_le (p := y) (q := x)
    omega
  have hU : (L.1.2 * L.2.1 + L.2.2 * L.1.1).natDegree ≤ H - 1 + a :=
    Polynomial.natDegree_add_le_of_degree_le (hyx _ _ hy1 hx2) (hyx _ _ hy2 hx1)
  have m1 := Polynomial.natDegree_mul_le (p := (L.1.2 * L.2.1 + L.2.2 * L.1.1) * R.1.1) (q := R.2.1)
  have m2 := Polynomial.natDegree_mul_le (p := L.1.2 * L.2.1 + L.2.2 * L.1.1) (q := R.1.1)
  have d1 := (mem_MS.mp hX1).2
  have d2 := (mem_MS.mp hX2).2
  omega

lemma deg_D {a H : ℕ} (hH : 1 ≤ H) {q : QQ} (hq : q ∈ SS a H ×ˢ SS a H) :
    (D1 q - D2 q).natDegree ≤ 3 * a + H - 1 := by
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (deg_D1 hH hq1 hq2) (deg_D1 hH hq2 hq1))

lemma part1b_core {a H u : ℕ} (hH : 1 ≤ H) (hu : 3 * a + H ≤ u) {p : P3} (hp : p ∈ MS u) {q : QQ}
    (hq : q ∈ SS a H ×ˢ SS a H) : p ∣ D1 q - D2 q ↔ D1 q = D2 q := by
  constructor
  · intro h
    by_contra hne
    have h0 : D1 q - D2 q ≠ 0 := sub_ne_zero.mpr hne
    have h1 := Polynomial.natDegree_le_of_dvd h h0
    have h2 := deg_D hH hq
    have h3 := (mem_MS.mp hp).2
    omega
  · intro h; rw [h, sub_self]; exact dvd_zero _

lemma count_prime_dvd {u N : ℕ} (hu : 0 < u) {D : P3} (hD : D ≠ 0) (hdeg : D.natDegree ≤ N)
    (S : Finset P3) (hS : ∀ p ∈ S, p ∈ MS u ∧ Irreducible p) :
    (S.filter (fun p => p ∣ D)).card ≤ N / u := by
  set S' := S.filter (fun p => p ∣ D) with hS'
  have hS'm : ∀ p ∈ S', p.Monic ∧ p.natDegree = u ∧ Irreducible p := by
    intro p hp
    obtain ⟨hp1, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hi⟩ := hS p hp1
    exact ⟨(mem_MS.mp hm).1, (mem_MS.mp hm).2, hi⟩
  have hpw : (S' : Set P3).Pairwise (Function.onFun IsCoprime (fun p : P3 => p)) := by
    intro p hp p' hp' hne
    obtain ⟨hpm, _, hpi⟩ := hS'm p hp
    obtain ⟨hpm', _, hpi'⟩ := hS'm p' hp'
    show IsCoprime p p'
    rw [Irreducible.coprime_iff_not_dvd hpi]
    intro hdvd
    exact hne (Polynomial.eq_of_monic_of_associated hpm hpm' (hpi.associated_of_dvd hpi' hdvd))
  have hprod : (∏ p ∈ S', p) ∣ D :=
    Finset.prod_dvd_of_coprime hpw (fun p hp => (Finset.mem_filter.mp hp).2)
  have hdegp : (∏ p ∈ S', p).natDegree = S'.card * u := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun p hp => (hS'm p hp).1)]
    rw [Finset.sum_congr rfl (fun p hp => (hS'm p hp).2.1), Finset.sum_const, smul_eq_mul]
  have := Polynomial.natDegree_le_of_dvd hprod hD
  rw [Nat.le_div_iff_mul_le hu]
  omega

lemma sum_card_dvd {Q : Type} (PS : Finset Q) (P : Finset P3) (D : Q → P3) (K : ℕ)
    (hK : ∀ q ∈ PS, D q ≠ 0 → (P.filter (fun p => p ∣ D q)).card ≤ K) :
    ∑ p ∈ P, (PS.filter (fun q => p ∣ D q)).card ≤
      P.card * (PS.filter (fun q => D q = 0)).card + K * (PS.filter (fun q => ¬ D q = 0)).card := by
  have h1 : ∑ p ∈ P, (PS.filter (fun q => p ∣ D q)).card =
      ∑ q ∈ PS, (P.filter (fun p => p ∣ D q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∑ q ∈ PS, (P.filter (fun p => p ∣ D q)).card =
      ∑ q ∈ PS.filter (fun q => D q = 0), (P.filter (fun p => p ∣ D q)).card +
      ∑ q ∈ PS.filter (fun q => ¬ D q = 0), (P.filter (fun p => p ∣ D q)).card :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1, h2]
  apply Nat.add_le_add
  · rw [mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ P.card ?_).trans (by rw [smul_eq_mul])
    intro q _; exact Finset.card_filter_le _ _
  · rw [mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ K ?_).trans (by rw [smul_eq_mul])
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    exact hK q hq1 hq2

lemma card_NZ_le (H : ℕ) : (NZ H).card ≤ 3 ^ H := by
  unfold NZ; exact (Finset.card_filter_le _ _).trans (le_of_eq (card_VS H))

lemma card_PS (a H : ℕ) : (SS a H ×ˢ SS a H).card ≤ 3 ^ (4 * a + 4 * H) := by
  simp only [SS, Finset.card_product]
  have h1 := card_MS_le a
  have h2 := card_NZ_le H
  calc (MS a).card * (NZ H).card * ((MS a).card * (NZ H).card) *
        ((MS a).card * (NZ H).card * ((MS a).card * (NZ H).card))
      ≤ 3 ^ a * 3 ^ H * (3 ^ a * 3 ^ H) * (3 ^ a * 3 ^ H * (3 ^ a * 3 ^ H)) := by gcongr
    _ = 3 ^ (4 * a + 4 * H) := by ring

lemma part1c_core {a H u : ℕ} (hH : 1 ≤ H) (hu : 0 < u) (Pu : Finset P3)
    (hPu : ∀ p ∈ Pu, p ∈ MS u ∧ Irreducible p) :
    (∑ p ∈ Pu, (((SS a H ×ˢ SS a H).filter (fun q => p ∣ D1 q - D2 q)).card : ℝ)) / (Pu.card : ℝ) ≤
      (((SS a H ×ˢ SS a H).filter (fun q => D1 q = D2 q)).card : ℝ) +
      (((3 * a + H - 1) / u : ℕ) : ℝ) * (((3 : ℝ) ^ (4 * a + 4 * H) -
        (((SS a H ×ˢ SS a H).filter (fun q => D1 q = D2 q)).card : ℝ)) / (Pu.card : ℝ)) := by
  set PS := SS a H ×ˢ SS a H with hPS
  set K := (3 * a + H - 1) / u with hK
  have hcnt := sum_card_dvd PS Pu (fun q => D1 q - D2 q) K (by
    intro q hq hD
    exact count_prime_dvd hu hD (deg_D hH hq) Pu hPu)
  have e0 : PS.filter (fun q => D1 q - D2 q = 0) = PS.filter (fun q => D1 q = D2 q) :=
    Finset.filter_congr (fun q _ => sub_eq_zero)
  have e1 : PS.filter (fun q => ¬ D1 q - D2 q = 0) = PS.filter (fun q => ¬ D1 q = D2 q) :=
    Finset.filter_congr (fun q _ => not_congr sub_eq_zero)
  rw [e0, e1] at hcnt
  set N := (PS.filter (fun q => D1 q = D2 q)).card with hN
  set M := (PS.filter (fun q => ¬ D1 q = D2 q)).card with hM
  have hNM : N + M = PS.card := Finset.card_filter_add_card_filter_not _
  have hPSb := card_PS a H
  have hMr : (M : ℝ) ≤ (3 : ℝ) ^ (4 * a + 4 * H) - (N : ℝ) := by
    have : ((N + M : ℕ) : ℝ) ≤ ((3 ^ (4 * a + 4 * H) : ℕ) : ℝ) := by exact_mod_cast hNM ▸ hPSb
    push_cast at this
    linarith
  have hcr : (∑ p ∈ Pu, ((PS.filter (fun q => p ∣ D1 q - D2 q)).card : ℝ)) ≤
      (Pu.card : ℝ) * N + K * M := by
    have : ((∑ p ∈ Pu, (PS.filter (fun q => p ∣ D1 q - D2 q)).card : ℕ) : ℝ) ≤
        ((Pu.card * N + K * M : ℕ) : ℝ) := by exact_mod_cast hcnt
    push_cast at this
    exact this
  rcases Nat.eq_zero_or_pos Pu.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero, mul_zero, add_zero]; exact Nat.cast_nonneg _
  · have hP : (0 : ℝ) < Pu.card := by exact_mod_cast hpos
    rw [div_le_iff₀ hP]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc (∑ p ∈ Pu, ((PS.filter (fun q => p ∣ D1 q - D2 q)).card : ℝ))
        ≤ (Pu.card : ℝ) * N + K * M := hcr
      _ ≤ (Pu.card : ℝ) * N + K * ((3 : ℝ) ^ (4 * a + 4 * H) - (N : ℝ)) := by gcongr
      _ = ((N : ℝ) + (K : ℝ) * (((3 : ℝ) ^ (4 * a + 4 * H) - (N : ℝ)) / (Pu.card : ℝ))) * Pu.card := by
          field_simp

lemma exp_key (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    z ≤ -(2 * x + y - 2 * z) + (2 * x + y + 1) * (z + 1) := by
  have h1 : 0 ≤ x * z := mul_nonneg hx hz
  have h2 : 0 ≤ y * z := mul_nonneg hy hz
  have e : -(2 * x + y - 2 * z) + (2 * x + y + 1) * (z + 1) = z + (2 * (x * z) + y * z + 2 * z + 1) := by ring
  rw [e]
  linarith

lemma part2_core (c a l' : ℕ) (S R0 M₀ : ℝ) (hM : 0 ≤ M₀) (hR0 : 0 ≤ R0)
    (hS : S ≤ (3 : ℝ) ^ (2 * a + l' + c) * M₀) :
    ∃ (c₀ : ℝ), 0 < c₀ ∧ S / ((3 : ℝ) ^ (2 * a + l')) ≤
      R0 + M₀ * (3 : ℝ) ^ (-(2 * (a : ℤ) + (l' : ℤ) - 2 * (c : ℤ)) + c₀ * ((c + 1 : ℕ) : ℝ)) := by
  refine ⟨2 * (a : ℝ) + l' + 1, by positivity, ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * a + l') := by positivity
  rw [div_le_iff₀ h3]
  have hexp : (3 : ℝ) ^ c ≤ (3 : ℝ) ^ (-(2 * (a : ℤ) + (l' : ℤ) - 2 * (c : ℤ)) +
      (2 * (a : ℝ) + l' + 1) * ((c + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact exp_key _ _ _ (by positivity) (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_left hexp hM
  calc S ≤ (3 : ℝ) ^ (2 * a + l' + c) * M₀ := hS
    _ = (M₀ * (3 : ℝ) ^ c) * (3 : ℝ) ^ (2 * a + l') := by rw [pow_add]; ring
    _ ≤ (R0 + M₀ * (3 : ℝ) ^ (-(2 * (a : ℤ) + (l' : ℤ) - 2 * (c : ℤ)) +
          (2 * (a : ℝ) + l' + 1) * ((c + 1 : ℕ) : ℝ))) * (3 : ℝ) ^ (2 * a + l') := by
        apply mul_le_mul_of_nonneg_right _ h3.le
        linarith

lemma sum4_le (CA NL UB : Finset P3) (F : P3 → P3 → P3 → P3 → ℝ) (M₀ : ℝ) (hM : 0 ≤ M₀)
    (a l' c : ℕ) (hF : ∀ A A' L' u, F A A' L' u ≤ M₀)
    (hCA : CA.card ≤ 3 ^ a) (hNL : NL.card ≤ 3 ^ l') (hUB : UB.card ≤ 3 ^ c) :
    ∑ A ∈ CA, ∑ A' ∈ CA, ∑ L' ∈ NL, ∑ u ∈ UB, F A A' L' u ≤ (3 : ℝ) ^ (2 * a + l' + c) * M₀ := by
  have hCAr : (CA.card : ℝ) ≤ (3 : ℝ) ^ a := by exact_mod_cast hCA
  have hNLr : (NL.card : ℝ) ≤ (3 : ℝ) ^ l' := by exact_mod_cast hNL
  have hUBr : (UB.card : ℝ) ≤ (3 : ℝ) ^ c := by exact_mod_cast hUB
  have s1 : ∀ A A' L', ∑ u ∈ UB, F A A' L' u ≤ (3 : ℝ) ^ c * M₀ := by
    intro A A' L'
    refine (Finset.sum_le_card_nsmul _ _ M₀ (fun u _ => hF A A' L' u)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hUBr hM
  have s2 : ∀ A A', ∑ L' ∈ NL, ∑ u ∈ UB, F A A' L' u ≤ (3 : ℝ) ^ l' * ((3 : ℝ) ^ c * M₀) := by
    intro A A'
    refine (Finset.sum_le_card_nsmul _ _ _ (fun L' _ => s1 A A' L')).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hNLr (by positivity)
  have s3 : ∀ A, ∑ A' ∈ CA, ∑ L' ∈ NL, ∑ u ∈ UB, F A A' L' u ≤
      (3 : ℝ) ^ a * ((3 : ℝ) ^ l' * ((3 : ℝ) ^ c * M₀)) := by
    intro A
    refine (Finset.sum_le_card_nsmul _ _ _ (fun A' _ => s2 A A')).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hCAr (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ (fun A _ => s3 A)).trans ?_
  rw [nsmul_eq_mul]
  calc (CA.card : ℝ) * ((3 : ℝ) ^ a * ((3 : ℝ) ^ l' * ((3 : ℝ) ^ c * M₀)))
      ≤ (3 : ℝ) ^ a * ((3 : ℝ) ^ a * ((3 : ℝ) ^ l' * ((3 : ℝ) ^ c * M₀))) :=
        mul_le_mul_of_nonneg_right hCAr (by positivity)
    _ = (3 : ℝ) ^ (2 * a + l' + c) * M₀ := by ring

end EEFR

namespace EEFR

lemma mem_filter_any {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := by
  classical
  exact Finset.mem_filter

lemma card_filter_le_any {α : Type} {p : α → Prop} (inst : DecidablePred p) (s : Finset α) :
    (@Finset.filter α p inst s).card ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

lemma filter_congr_any {α : Type} {p q : α → Prop} (i1 : DecidablePred p) (i2 : DecidablePred q)
    {s : Finset α} (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p i1 s = @Finset.filter α q i2 s := by
  ext x
  rw [mem_filter_any, mem_filter_any]
  exact and_congr_right (h x)

end EEFR

theorem Conjectures.TwinPrimes.F3bgcFracEnergyAndCubicScaling : (
by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  (∀ ε : ℝ, 0 < ε → ∃ Cε > (0 : ℝ), ∀ (a H u : ℕ),
    1 ≤ a → 1 ≤ H → max a H < u →
    let nzV : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3)) (fun y => y ≠ 0) (Classical.decPred _) (vecSet3 H);
    let pairSpace := ((monicSet3 a ×ˢ nzV) ×ˢ (monicSet3 a ×ˢ nzV)) ×ˢ ((monicSet3 a ×ˢ nzV) ×ˢ (monicSet3 a ×ˢ nzV));
    let Nexact : ℕ := (@Finset.filter _ (fun q =>
      (q.1.1.2 * q.1.2.1 + q.1.2.2 * q.1.1.1) * q.2.1.1 * q.2.2.1 =
      (q.2.1.2 * q.2.2.1 + q.2.2.2 * q.2.1.1) * q.1.1.1 * q.1.2.1) (Classical.decPred _) pairSpace).card;
    let E2mod : Polynomial (ZMod 3) → ℕ := fun p => (@Finset.filter _ (fun q =>
      p ∣ ((q.1.1.2 * q.1.2.1 + q.1.2.2 * q.1.1.1) * q.2.1.1 * q.2.2.1 -
           (q.2.1.2 * q.2.2.1 + q.2.2.2 * q.2.1.1) * q.1.1.1 * q.1.2.1)) (Classical.decPred _) pairSpace).card;
    ((Nexact : ℝ) ≤ Cε * (3 : ℝ) ^ (((2 * a + 2 * H + (H - a) : ℕ) : ℝ) + ε * ((a + H : ℕ) : ℝ))) ∧
    (3 * a + H ≤ u → ∀ p ∈ primeSet3 u, E2mod p = Nexact) ∧
    ((∑ p ∈ primeSet3 u, (E2mod p : ℝ)) / ((primeSet3 u).card : ℝ) ≤
      (Nexact : ℝ) + (((3 * a + H - 1) / u : ℕ) : ℝ) * (((3 : ℝ) ^ (4 * a + 4 * H) - (Nexact : ℝ)) / ((primeSet3 u).card : ℝ)))) ∧
  (∀ (c a l' : ℕ) (B' : Polynomial (ZMod 3)) (Φ : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℝ) (M₀ : ℝ),
    1 ≤ a → 1 ≤ l' → B'.Monic → B'.natDegree = c → Squarefree B' → 0 ≤ M₀ →
    (∀ α β, 0 ≤ Φ α β ∧ Φ α β ≤ M₀) →
    let unitsB : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3)) (fun x => IsCoprime x B') (Classical.decPred _) (vecSet3 c);
    let nzL : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3)) (fun L => L ≠ 0 ∧ IsCoprime L B') (Classical.decPred _) (vecSet3 l');
    let copA : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3)) (fun A => IsCoprime A B') (Classical.decPred _) (monicSet3 a);
    ∃ (c₀ : ℝ), 0 < c₀ ∧ (∑ A ∈ copA, ∑ A' ∈ copA, ∑ L' ∈ nzL,
      ∑ u ∈ unitsB, if B' ∣ (A * u - 1) then Φ ((A' * u) % B') ((L' * u ^ 3) % B') else 0) / ((3 : ℝ) ^ (2 * a + l')) ≤
      (∑ α ∈ unitsB, ∑ β ∈ unitsB, Φ α β) / ((unitsB.card : ℝ) ^ 2) +
        M₀ * (3 : ℝ) ^ (-(2 * (a : ℤ) + (l' : ℤ) - 2 * (c : ℤ)) + c₀ * ((c + 1 : ℕ) : ℝ)))
)
) := by
  intro poly3 monic3 monicSet3 vecSet3 primeSet3 mu3 lam3 vonM3
  classical
  have hMS : ∀ d, monicSet3 d = EEFR.MS d := fun d => rfl
  have hVS : ∀ d, vecSet3 d = EEFR.VS d := fun d => rfl
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := EEFR.part1a ε hε
    refine ⟨C, hC, ?_⟩
    intro a H u ha hH hu nzV pairSpace Nexact E2mod
    have hnz : nzV = EEFR.NZ H := by
      ext y
      show y ∈ @Finset.filter _ (fun y => y ≠ 0) (Classical.decPred _) (vecSet3 H) ↔ y ∈ EEFR.NZ H
      unfold EEFR.NZ
      rw [hVS, EEFR.mem_filter_any, EEFR.mem_filter_any]
    have hps : pairSpace = EEFR.SS a H ×ˢ EEFR.SS a H := by
      show ((monicSet3 a ×ˢ nzV) ×ˢ (monicSet3 a ×ˢ nzV)) ×ˢ
        ((monicSet3 a ×ˢ nzV) ×ˢ (monicSet3 a ×ˢ nzV)) = _
      rw [hnz, hMS]
      rfl
    have hN : Nexact = ((EEFR.SS a H ×ˢ EEFR.SS a H).filter
        (fun q => EEFR.D1 q = EEFR.D2 q)).card := by
      show (@Finset.filter _ _ (Classical.decPred _) pairSpace).card = _
      rw [hps]
      congr 1
      ext q
      rw [EEFR.mem_filter_any, EEFR.mem_filter_any]
    have hE : ∀ p, E2mod p = ((EEFR.SS a H ×ˢ EEFR.SS a H).filter
        (fun q => p ∣ EEFR.D1 q - EEFR.D2 q)).card := by
      intro p
      show (@Finset.filter _ _ (Classical.decPred _) pairSpace).card = _
      rw [hps]
    have hfe : (EEFR.SS a H ×ˢ EEFR.SS a H).filter (fun q => EEFR.D1 q = EEFR.D2 q) =
        (EEFR.SS a H ×ˢ EEFR.SS a H).filter
          (fun q => EEFR.UU q.1 * EEFR.PP q.2 = EEFR.UU q.2 * EEFR.PP q.1) := by
      apply EEFR.filter_congr_any
      intro q _
      simp only [EEFR.D1, EEFR.D2, EEFR.UU, EEFR.PP, mul_assoc]
    have hprime : ∀ p ∈ primeSet3 u, p ∈ EEFR.MS u ∧ Irreducible p := by
      intro p hp
      have hp' : p ∈ monicSet3 u ∧ Irreducible p := (EEFR.mem_filter_any _).mp hp
      rw [hMS] at hp'
      exact hp'
    refine ⟨?_, ?_, ?_⟩
    · rw [hN, hfe]
      exact hb a H ha hH
    · intro hu3 p hp
      rw [hE p, hN]
      congr 1
      apply EEFR.filter_congr_any
      intro q hq
      exact EEFR.part1b_core hH hu3 (hprime p hp).1 hq
    · rw [hN]
      simp only [hE]
      have hu0 : 0 < u := by
        have := le_max_left a H
        omega
      exact EEFR.part1c_core hH hu0 (primeSet3 u) hprime
  · intro c a l' B' Φ M₀ ha hl hB hBd hBsq hM hΦ unitsB nzL copA
    have hR0 : 0 ≤ (∑ α ∈ unitsB, ∑ β ∈ unitsB, Φ α β) / ((unitsB.card : ℝ) ^ 2) := by
      apply div_nonneg
      · exact Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun β _ => (hΦ α β).1))
      · positivity
    have hcA : copA.card ≤ 3 ^ a :=
      (EEFR.card_filter_le_any _ _).trans (EEFR.card_MS_le a)
    have hcL : nzL.card ≤ 3 ^ l' :=
      (EEFR.card_filter_le_any _ _).trans (le_of_eq (EEFR.card_VS l'))
    have hcU : unitsB.card ≤ 3 ^ c :=
      (EEFR.card_filter_le_any _ _).trans (le_of_eq (EEFR.card_VS c))
    have hS := EEFR.sum4_le copA nzL unitsB (fun A A' L' v => if B' ∣ (A * v - 1) then
      Φ ((A' * v) % B') ((L' * v ^ 3) % B') else 0) M₀ hM a l' c (by
        intro A A' L' v
        split_ifs
        · exact (hΦ _ _).2
        · exact hM) hcA hcL hcU
    exact EEFR.part2_core c a l' _ _ M₀ hM hR0 hS
