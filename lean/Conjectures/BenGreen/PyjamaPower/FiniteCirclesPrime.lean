import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.FiniteCirclesCore

/-!
# Section 4 of Korsky (2026): Splitting Mod `p`, Hensel Lifting, CRT, and `lem_local`

Builds on `FiniteCirclesCore.lean` to prove the main local theorem `PyjamaUpper.lem_local`:
- Part 4: Splitting of `minPolyXi ℓ` mod `p` and `lem_local_prime`
- Part 5: Hensel lifting `p → p ^ a` (`lem_local_prime_pow`)
- Part 6: Binary CRT reduction and `lem_local`
-/

namespace PyjamaUpper

open scoped BigOperators
open Polynomial

/-! ## Part 4: Splitting `minPolyXi ℓ` Mod `p` and `lem_local_prime` -/

/-- Every monic squarefree polynomial over a field factors as a product of a finset of
    monic irreducible polynomials. -/
private lemma exists_finset_monic_irreducible_prod {K : Type*} [Field K] [DecidableEq K] :
    ∀ n : ℕ, ∀ q : K[X], q.natDegree ≤ n → q.Monic → Squarefree q →
      ∃ S : Finset K[X], (∀ h ∈ S, h.Monic ∧ Irreducible h) ∧ q = ∏ h ∈ S, h := by
  intro n
  induction n with
  | zero =>
    intro q hdeg hmon _
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (Nat.le_zero.mp hdeg)
    exact ⟨∅, by simp, by simp [hq1]⟩
  | succ m ih =>
    intro q hdeg hmon hsq
    by_cases hdeg0 : q.natDegree = 0
    · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0
      exact ⟨∅, by simp, by simp [hq1]⟩
    · have hnu : ¬ IsUnit q := by
        intro hu
        exact hdeg0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      have hq_ne : q ≠ 0 := hmon.ne_zero
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq_ne
      have hg_ne : g ≠ 0 := hg_irr.ne_zero
      have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      let h : K[X] := C g.leadingCoeff⁻¹ * g
      have hh_mon : h.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc_ne]
      have hh_irr : Irreducible h :=
        (Associated.irreducible_iff
          ⟨(Polynomial.isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit).unit,
            by dsimp [h]; rw [mul_comm]⟩).mp hg_irr
      have hh_dvd : h ∣ q := by
        rcases hg_dvd with ⟨r, rfl⟩
        refine ⟨C g.leadingCoeff * r, ?_⟩
        dsimp [h]
        calc g * r = (g * (C g.leadingCoeff⁻¹ * C g.leadingCoeff)) * r := by
              rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, mul_one]
          _ = C g.leadingCoeff⁻¹ * g * (C g.leadingCoeff * r) := by ring
      rcases hh_dvd with ⟨q', hq_eq⟩
      have hq'_mon : q'.Monic := by
        have hlc := congr_arg Polynomial.leadingCoeff hq_eq
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hh_mon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq'_sq : Squarefree q' := by
        intro x hx
        exact hsq x (dvd_trans hx ⟨h, by rw [hq_eq, mul_comm]⟩)
      have hh_deg_pos : 0 < h.natDegree := by
        by_contra h0
        have hdeg0' : h.natDegree = 0 := by omega
        have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon hdeg0'
        exact hh_irr.not_isUnit (by rw [hh1]; exact isUnit_one)
      have hq'_deg : q'.natDegree ≤ m := by
        have hsum : q.natDegree = h.natDegree + q'.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul hh_mon.ne_zero hq'_mon.ne_zero]
        omega
      obtain ⟨S', hS'_prop, hq'_prod⟩ := ih q' hq'_deg hq'_mon hq'_sq
      have hh_not_mem : h ∉ S' := by
        intro hmem
        have hh_dvd_q' : h ∣ q' := by
          rw [hq'_prod]; exact Finset.dvd_prod_of_mem _ hmem
        have hsq_dvd : h * h ∣ q := by
          rw [hq_eq]; exact mul_dvd_mul_left h hh_dvd_q'
        exact hh_irr.not_isUnit (hsq h hsq_dvd)
      refine ⟨insert h S', ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact ⟨hh_mon, hh_irr⟩
        · exact hS'_prop r hr'
      · rw [Finset.prod_insert hh_not_mem, ← hq'_prod, hq_eq]

/-- Pairwise distinct monic irreducibles divide `g` implies their product divides `g`. -/
private lemma prod_monic_irreducible_dvd {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K[X]) (hS : ∀ h ∈ S, h.Monic ∧ Irreducible h) (g : K[X])
    (hdvd : ∀ h ∈ S, h ∣ g) : (∏ h ∈ S, h) ∣ g := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prop := hS a (Finset.mem_insert_self a T)
    have hT_prop : ∀ h ∈ T, h.Monic ∧ Irreducible h := fun h hh =>
      hS h (Finset.mem_insert_of_mem hh)
    have hT_dvd : (∏ h ∈ T, h) ∣ g := ih hT_prop (fun h hh => hdvd h (Finset.mem_insert_of_mem hh))
    have hcop : IsCoprime a (∏ h ∈ T, h) := by
      refine IsCoprime.prod_right fun h hh => ?_
      have hh_prop := hT_prop h hh
      refine (ha_prop.2.coprime_iff_not_dvd).mpr fun hadvd => ha ?_
      rcases (hh_prop.2.dvd_iff.mp hadvd) with hu | hassoc
      · exact absurd hu ha_prop.2.not_isUnit
      · have heq : a = h := Polynomial.eq_of_monic_of_associated ha_prop.1 hh_prop.1 hassoc.symm
        rwa [heq]
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a T)) hT_dvd

/-- Splitting of `minPolyXi ℓ` modulo a prime `p ≥ 2 * ℓ + 1` (for prime `ℓ ≡ 11 mod 12`):
    all irreducible factors are monic, distinct, and have the same degree `f ∈ {1} ∪ [5, ∞)`. -/
private lemma minPolyXi_mod_p_factorization (ℓ p : ℕ) (hℓ : ℓ.Prime) (hℓ12 : ℓ % 12 = 11)
    [Fact p.Prime] (hpℓ : 2 * ℓ + 1 ≤ p) :
    ∃ (f : ℕ) (S_fac : Finset (ZMod p)[X]),
      (f = 1 ∨ 5 ≤ f) ∧
      (f = 1 ↔ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)) ∧
      (∀ h ∈ S_fac, h.Monic ∧ Irreducible h ∧ h.natDegree = f) ∧
      (minPolyXi ℓ).map (Int.castRingHom (ZMod p)) = ∏ h ∈ S_fac, h := by
  classical
  have hp : p.Prime := Fact.out
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ3 : 3 ≤ ℓ := by omega
  have hℓ_odd : Odd ℓ := ⟨(ℓ - 1) / 2, by omega⟩
  set d : ℕ := (ℓ - 1) / 2
  have hd_mod : d % 6 = 5 := by omega
  have h2d : 2 * d = ℓ - 1 := by omega
  -- Define `f` from the order of `p` in `(ZMod ℓ)ˣ`
  have hp_ne_ℓ : (p : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hEq
    · exact hℓ.ne_one h1
    · omega
  let u_p : (ZMod ℓ)ˣ := Units.mk0 (p : ZMod ℓ) hp_ne_ℓ
  set k : ℕ := orderOf u_p
  let f : ℕ := if Odd k then k else k / 2
  have hk_pos : 0 < k := orderOf_pos u_p
  have hf_iff : ∀ j : ℕ, (u_p ^ j = 1 ∨ u_p ^ j = -1) ↔ f ∣ j := by
    intro j
    have hsq : (u_p ^ j = 1 ∨ u_p ^ j = -1) ↔ (u_p ^ j) ^ 2 = 1 := by
      constructor
      · rintro (h | h) <;> rw [h] <;> simp
      · intro h2
        have hval : ((u_p ^ j : (ZMod ℓ)ˣ) : ZMod ℓ) ^ 2 = 1 := by
          simpa using congr_arg Units.val h2
        have hfac : (((u_p ^ j : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) *
            (((u_p ^ j : (ZMod ℓ)ˣ) : ZMod ℓ) + 1) = 0 := by
          linear_combination hval
        rcases mul_eq_zero.mp hfac with h1 | h1
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h1))
    rw [hsq, ← pow_mul, mul_comm j 2, ← orderOf_dvd_iff_pow_eq_one]
    dsimp only [f]
    split_ifs with hodd
    · have hcop : Nat.Coprime k 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
        fun h2 => by rcases hodd with ⟨m, hm⟩; rcases h2 with ⟨r, hr⟩; omega)
      exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
    · have h2k : 2 ∣ k := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd'
        · exact ⟨m, by omega⟩
        · exact absurd hodd' hodd
      have hk2f : k = 2 * (k / 2) := (Nat.mul_div_cancel' h2k).symm
      change k ∣ 2 * j ↔ k / 2 ∣ j
      conv_lhs => rw [hk2f]
      exact mul_dvd_mul_iff_left (by omega : 2 ≠ 0)
  have hf_dvd_d : f ∣ d := by
    rw [← hf_iff d]
    have hflt : u_p ^ (ℓ - 1) = 1 := by
      apply Units.ext
      change (p : ZMod ℓ) ^ (ℓ - 1) = 1
      exact ZMod.pow_card_sub_one_eq_one hp_ne_ℓ
    have hsq : (u_p ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm d 2, h2d]; exact hflt
    have hval : ((u_p ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) ^ 2 = 1 := by simpa using congr_arg Units.val hsq
    have hfac : (((u_p ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) *
        (((u_p ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) + 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h1))
  have hf_pos : 1 ≤ f := by
    dsimp only [f]
    split_ifs with hodd
    · omega
    · have : k ≠ 1 := fun h1 => hodd ⟨0, by omega⟩
      omega
  have hf_cases : f = 1 ∨ 5 ≤ f := by
    rcases hf_dvd_d with ⟨q, hq⟩
    by_cases h1 : f = 1
    · exact Or.inl h1
    · right
      have h2 : f ≠ 2 := fun hf2 => by rw [hf2] at hq; omega
      have h3 : f ≠ 3 := fun hf3 => by rw [hf3] at hq; omega
      have h4 : f ≠ 4 := fun hf4 => by rw [hf4] at hq; omega
      omega
  have hf_eq_one : f = 1 ↔ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := by
    rw [← Nat.dvd_one, ← hf_iff 1, pow_one]
    have h1 : u_p = 1 ↔ p % ℓ = 1 := by
      constructor
      · intro h
        have hv : ((p : ZMod ℓ)).val = (1 : ZMod ℓ).val := congr_arg (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ).val) h
        rwa [ZMod.val_natCast, ZMod.val_one] at hv
      · intro h
        apply Units.ext
        change (p : ZMod ℓ) = 1
        apply ZMod.val_injective ℓ
        rw [ZMod.val_natCast, ZMod.val_one, h]
    have hneg : u_p = -1 ↔ p % ℓ = ℓ - 1 := by
      have hm1 : (-1 : ZMod ℓ) = ((ℓ - 1 : ℕ) : ZMod ℓ) := by
        have hadd : ((ℓ - 1 : ℕ) : ZMod ℓ) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod ℓ), ← Nat.cast_add, show ℓ - 1 + 1 = ℓ by omega,
            ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left hadd).symm
      constructor
      · intro h
        have hv : ((p : ZMod ℓ)).val = (-1 : ZMod ℓ).val :=
          congr_arg (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ).val) h
        rw [hm1, ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      · intro h
        apply Units.ext
        change (p : ZMod ℓ) = -1
        rw [hm1]
        apply ZMod.val_injective ℓ
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega), h]
    rw [h1, hneg]
  -- Split `X^ℓ - 1` and `P_p` in `L = SplittingField (X^ℓ - 1)` over `ZMod p`
  let P_p : (ZMod p)[X] := (minPolyXi ℓ).map (Int.castRingHom (ZMod p))
  have hPp_mon : P_p.Monic := (minPolyXi_monic hℓ3).map _
  have hPp_deg : P_p.natDegree = d := by
    rw [show P_p = (minPolyXi ℓ).map (Int.castRingHom (ZMod p)) from rfl,
      (minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
  let Q : (ZMod p)[X] := X ^ ℓ - C 1
  let L := Q.SplittingField
  let _ : DecidableEq L := Classical.decEq L
  let ιL : ZMod p →+* L := algebraMap (ZMod p) L
  have hℓ_ne_p : (ℓ : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ p).mp h0
    have := Nat.le_of_dvd hℓ.pos hdvd
    omega
  have hQ_sep : Q.Separable := Polynomial.separable_X_pow_sub_C 1 hℓ_ne_p one_ne_zero
  have hQL_eq : Q.map ιL = (X ^ ℓ - C 1 : L[X]) := by simp [Q]
  have hQL_sep : (X ^ ℓ - C 1 : L[X]).Separable := by
    rw [← hQL_eq]; exact hQ_sep.map
  have hQL_spl : (X ^ ℓ - C 1 : L[X]).Splits := by
    rw [← hQL_eq]; exact Polynomial.SplittingField.splits Q
  have hQL_deg : (X ^ ℓ - C 1 : L[X]).natDegree = ℓ := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hQL_roots_card : (X ^ ℓ - C 1 : L[X]).roots.card = ℓ := by
    rw [← hQL_spl.natDegree_eq_card_roots, hQL_deg]
  have hQL_nodup : (X ^ ℓ - C 1 : L[X]).roots.Nodup := Polynomial.nodup_roots hQL_sep
  have hQL_ne0 : (X ^ ℓ - C 1 : L[X]) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hQL_deg; omega
  -- Pick a primitive `ℓ`-th root of unity `ζ ∈ L`
  have hζ_ex : ∃ ζ ∈ (X ^ ℓ - C 1 : L[X]).roots, ζ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : (X ^ ℓ - C 1 : L[X]).roots.card ≤ 1 := by
      have hsub : (X ^ ℓ - C 1 : L[X]).roots.toFinset ⊆ {1} := by
        intro x hx; exact Finset.mem_singleton.mpr (hall x (Multiset.mem_toFinset.mp hx))
      calc (X ^ ℓ - C 1 : L[X]).roots.card
          = (X ^ ℓ - C 1 : L[X]).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hQL_nodup).symm
        _ ≤ ({1} : Finset L).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton 1
    omega
  obtain ⟨ζ, hζ_mem, hζ_ne1⟩ := hζ_ex
  have hζ_pow : ζ ^ ℓ = 1 := by
    have hrt := (Polynomial.mem_roots hQL_ne0).mp hζ_mem
    simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hrt
    exact sub_eq_zero.mp hrt
  have hζ_ne0 : ζ ≠ 0 := fun h0 => by
    rw [h0, zero_pow hℓ.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hζ_ord : orderOf ζ = ℓ := by
    have hdvd : orderOf ζ ∣ ℓ := orderOf_dvd_of_pow_eq_one hζ_pow
    rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hEq
    · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne1
    · exact hEq
  -- Define `α j = ζ^j + (ζ^j)⁻¹` in `L`
  let α : ℕ → L := fun j => ζ ^ j + (ζ ^ j)⁻¹
  have hα_eq_iff : ∀ j m : ℕ, α j = α m ↔ ((j : ZMod ℓ) = (m : ZMod ℓ) ∨ (j : ZMod ℓ) = -(m : ZMod ℓ)) := by
    intro j m
    have huj : ζ ^ j ≠ 0 := pow_ne_zero j hζ_ne0
    have hum : ζ ^ m ≠ 0 := pow_ne_zero m hζ_ne0
    have hfac : α j = α m ↔ ζ ^ j = ζ ^ m ∨ ζ ^ j * ζ ^ m = 1 := by
      constructor
      · intro h
        have h0 : (ζ ^ j - ζ ^ m) * (ζ ^ j * ζ ^ m - 1) = 0 := by
          have hmul : (ζ ^ j + (ζ ^ j)⁻¹) * (ζ ^ j * ζ ^ m) =
              (ζ ^ m + (ζ ^ m)⁻¹) * (ζ ^ j * ζ ^ m) := by dsimp only [α] at h; rw [h]
          have h1 : (ζ ^ j + (ζ ^ j)⁻¹) * (ζ ^ j * ζ ^ m) = (ζ ^ j) ^ 2 * ζ ^ m + ζ ^ m := by
            field_simp [huj]
          have h2 : (ζ ^ m + (ζ ^ m)⁻¹) * (ζ ^ j * ζ ^ m) = ζ ^ j * (ζ ^ m) ^ 2 + ζ ^ j := by
            field_simp [hum]
          rw [h1, h2] at hmul
          linear_combination hmul
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h1)
      · rintro (h | h)
        · simp [α, h]
        · have hinv1 : (ζ ^ j)⁻¹ = ζ ^ m := inv_eq_of_mul_eq_one_right h
          have hinv2 : (ζ ^ m)⁻¹ = ζ ^ j := inv_eq_of_mul_eq_one_left h
          simp [α, hinv1, hinv2, add_comm]
    rw [hfac, ← pow_add]
    have hpow_eq : ζ ^ j = ζ ^ m ↔ (j : ZMod ℓ) = (m : ZMod ℓ) := by
      have hsub : ∀ a b : ℕ, b ≤ a → (ζ ^ a = ζ ^ b ↔ ℓ ∣ (a - b)) := fun a b hba => by
        have hmul : ζ ^ a = ζ ^ b * ζ ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le hba]
        have hcancel : ζ ^ b * ζ ^ (a - b) = ζ ^ b ↔ ζ ^ (a - b) = 1 :=
          ⟨fun h => mul_left_cancel₀ (pow_ne_zero b hζ_ne0) (h.trans (mul_one _).symm),
           fun h => by rw [h, mul_one]⟩
        rw [hmul, hcancel, ← orderOf_dvd_iff_pow_eq_one, hζ_ord]
      rcases le_total m j with hmj | hjm
      · rw [hsub j m hmj, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hmj, sub_eq_zero]
      · rw [eq_comm, hsub m j hjm, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hjm, sub_eq_zero,
          eq_comm]
    have hpow_add : ζ ^ (j + m) = 1 ↔ (j : ZMod ℓ) = -(m : ZMod ℓ) := by
      rw [← orderOf_dvd_iff_pow_eq_one, hζ_ord, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
      constructor
      · exact eq_neg_of_add_eq_zero_left
      · intro h; rw [h, neg_add_cancel]
    rw [hpow_eq, hpow_add]
  have hP_pL_root : ∀ j ∈ Finset.Icc 1 d, (P_p.map ιL).IsRoot (α j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    let u : Lˣ := Units.mk0 (ζ ^ j) (pow_ne_zero j hζ_ne0)
    have hu_pow : (u : L) ^ ℓ = 1 := by
      change (ζ ^ j) ^ ℓ = 1; rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    have hu_ne1 : (u : L) ≠ 1 := by
      intro h1
      change ζ ^ j = 1 at h1
      have hdvd : ℓ ∣ j := by rw [← hζ_ord]; exact orderOf_dvd_of_pow_eq_one h1
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hgeom : ∑ r ∈ Finset.range ℓ, (u : L) ^ r = 0 := by
      have hmul := geom_sum_mul (u : L) ℓ
      rw [hu_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu_ne1)
    have hkey := minPolyXi_eval₂_unit hℓ_odd u
    have hu_add : (u : L) + ((u⁻¹ : Lˣ) : L) = α j := rfl
    rw [hu_add, hgeom] at hkey
    have heval0 : Polynomial.eval₂ (Int.castRingHom L) (α j) (minPolyXi ℓ) = 0 :=
      (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero _ u.ne_zero)
    rw [Polynomial.IsRoot, Polynomial.eval_map, show P_p = (minPolyXi ℓ).map (Int.castRingHom (ZMod p)) from rfl,
      Polynomial.eval₂_map]
    have hcomp : ιL.comp (Int.castRingHom (ZMod p)) = Int.castRingHom L := RingHom.ext fun _ => by simp
    rw [hcomp]
    exact heval0
  -- Show `P_p.map ιL` has `d` distinct roots `α '' Icc 1 d`, hence splits and `P_p` is squarefree
  let P_pL : L[X] := P_p.map ιL
  have hPpL_mon : P_pL.Monic := hPp_mon.map ιL
  have hPpL_deg : P_pL.natDegree = d := by rw [hPp_mon.natDegree_map, hPp_deg]
  have hα_inj : Set.InjOn α (Finset.Icc 1 d : Set ℕ) := by
    intro j hj m hm heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj hm
    rcases (hα_eq_iff j m).mp heq with h1 | h2
    · have hmod := (ZMod.natCast_eq_natCast_iff j m ℓ).mp h1
      have hlt1 : j < ℓ := by omega
      have hlt2 : m < ℓ := by omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact hmod
    · have h0 : ((j + m : ℕ) : ZMod ℓ) = 0 := by rw [Nat.cast_add, h2, neg_add_cancel]
      have hdvd : ℓ ∣ j + m := (ZMod.natCast_eq_zero_iff (j + m) ℓ).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hroots_sub : (Finset.Icc 1 d).image α ⊆ P_pL.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPpL_mon.ne_zero).mpr (hP_pL_root j hj))
  have him_card : ((Finset.Icc 1 d).image α).card = d := by
    rw [Finset.card_image_of_injOn hα_inj, Nat.card_Icc]; omega
  have hPpL_roots_card : P_pL.roots.card = d := by
    have h1 : d ≤ P_pL.roots.card := by
      calc d = ((Finset.Icc 1 d).image α).card := him_card.symm
        _ ≤ P_pL.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ P_pL.roots.card := Multiset.toFinset_card_le _
    have h2 : P_pL.roots.card ≤ d := by
      rw [← hPpL_deg]; exact Polynomial.card_roots' P_pL
    omega
  have hPpL_roots_eq_finset : P_pL.roots.toFinset = (Finset.Icc 1 d).image α :=
    (Finset.eq_of_subset_of_card_le hroots_sub (by
      calc P_pL.roots.toFinset.card ≤ P_pL.roots.card := Multiset.toFinset_card_le _
        _ = d := hPpL_roots_card
        _ = ((Finset.Icc 1 d).image α).card := him_card.symm)).symm
  have hPpL_nodup : P_pL.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, hPpL_roots_eq_finset, him_card, hPpL_roots_card]
  have hPpL_spl : P_pL.Splits := by
    rw [Polynomial.splits_iff_card_roots, hPpL_roots_card, hPpL_deg]
  have hPp_sq : Squarefree P_p := by
    intro g hg
    by_contra hnu
    have hg_ne : g ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hg; exact hPp_mon.ne_zero (zero_dvd_iff.mp hg)
    have hg_deg : 0 < g.natDegree := by
      by_contra h0
      have hd0 : g.natDegree = 0 := by omega
      exact hnu (Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
        (Polynomial.leadingCoeff_ne_zero.mpr hg_ne) |> fun hlc => by
          rw [Polynomial.leadingCoeff, hd0] at hlc; exact Ne.isUnit hlc,
        (Polynomial.eq_C_of_natDegree_eq_zero hd0).symm⟩)
    have hgL_dvd : g.map ιL * g.map ιL ∣ P_pL := by
      rcases hg with ⟨r, hr⟩
      exact ⟨r.map ιL, by simpa [P_pL] using congr_arg (Polynomial.map ιL) hr⟩
    have hgL_spl : (g.map ιL).Splits :=
      Polynomial.Splits.of_dvd hPpL_spl hPpL_mon.ne_zero (dvd_trans (dvd_mul_right _ _) hgL_dvd)
    have hgL_deg : (g.map ιL).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective ιL.injective g
    have hgL_roots_pos : 0 < (g.map ιL).roots.card := by
      rw [← hgL_spl.natDegree_eq_card_roots, hgL_deg]; exact hg_deg
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hgL_roots_pos
    have hr_dvd : (X - C r) ∣ g.map ιL :=
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hgL_deg; omega)).mp hr)
    have hr2_dvd : (X - C r) ^ 2 ∣ P_pL := by
      rw [sq]; exact dvd_trans (mul_dvd_mul hr_dvd hr_dvd) hgL_dvd
    have hcount : 2 ≤ P_pL.roots.count r := by
      rw [Polynomial.count_roots P_pL]
      exact (Polynomial.le_rootMultiplicity_iff hPpL_mon.ne_zero).mpr hr2_dvd
    have hcount1 : P_pL.roots.count r ≤ 1 := Multiset.nodup_iff_count_le_one.mp hPpL_nodup r
    omega
  -- Factor `P_p` into a finset `S_fac` of monic irreducibles
  obtain ⟨S_fac, hS_prop, hPp_prod⟩ :=
    exists_finset_monic_irreducible_prod d P_p (by rw [hPp_deg]) hPp_mon hPp_sq
  -- Prove every `h ∈ S_fac` has `h.natDegree = f`
  have hS_deg : ∀ h ∈ S_fac, h.natDegree = f := by
    intro h hh
    have hh_mon : h.Monic := (hS_prop h hh).1
    have hh_irr : Irreducible h := (hS_prop h hh).2
    have hh_dvd : h ∣ P_p := by rw [hPp_prod]; exact Finset.dvd_prod_of_mem _ hh
    have hh_deg_pos : 0 < h.natDegree := by
      by_contra h0
      have hd0 : h.natDegree = 0 := by omega
      exact hh_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hh_mon hd0]; exact isUnit_one)
    have hhL_dvd : h.map ιL ∣ P_pL := Polynomial.map_dvd ιL hh_dvd
    have hhL_spl : (h.map ιL).Splits := Polynomial.Splits.of_dvd hPpL_spl hPpL_mon.ne_zero hhL_dvd
    have hhL_deg : (h.map ιL).natDegree = h.natDegree := hh_mon.natDegree_map ιL
    have hhL_roots_pos : 0 < (h.map ιL).roots.card := by
      rw [← hhL_spl.natDegree_eq_card_roots, hhL_deg]; exact hh_deg_pos
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hhL_roots_pos
    have hr_mem : r ∈ P_pL.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPpL_mon.ne_zero, ← Polynomial.dvd_iff_isRoot]
      exact dvd_trans (Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots (hh_mon.map ιL).ne_zero).mp hr)) hhL_dvd
    rw [hPpL_roots_eq_finset] at hr_mem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr_mem
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hj_ne_ℓ : (j : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd : ℓ ∣ j := (ZMod.natCast_eq_zero_iff j ℓ).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hα_root_h : Polynomial.eval₂ ιL (α j) h = 0 := by
      have := (Polynomial.mem_roots (hh_mon.map ιL).ne_zero).mp hr
      rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
    -- Frobenius on `α j`: `(α j)^(p^n) = α (j * p^n)` and `(α j)^(p^n) = α j ↔ f ∣ n`
    have hCharL : CharP L p := charP_of_injective_ringHom ιL.injective p
    have hα_frob : ∀ n : ℕ, (α j) ^ (p ^ n) = α (j * p ^ n) := fun n => by
      dsimp only [α]
      rw [add_pow_char_pow, ← pow_mul, inv_pow, ← pow_mul]
    have hα_fix : ∀ n : ℕ, (α j) ^ (p ^ n) = α j ↔ f ∣ n := fun n => by
      rw [hα_frob n, hα_eq_iff, ← hf_iff n]
      have hcast : ((j * p ^ n : ℕ) : ZMod ℓ) = (j : ZMod ℓ) * ((u_p ^ n : (ZMod ℓ)ˣ) : ZMod ℓ) := by
        push_cast; rfl
      rw [hcast]
      constructor
      · rintro (h1 | h2)
        · have : ((u_p ^ n : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 :=
            mul_left_cancel₀ hj_ne_ℓ (h1.trans (mul_one _).symm)
          exact Or.inl (Units.ext this)
        · have : ((u_p ^ n : (ZMod ℓ)ˣ) : ZMod ℓ) = -1 :=
            mul_left_cancel₀ hj_ne_ℓ (h2.trans (by ring))
          exact Or.inr (Units.ext this)
      · rintro (h1 | h2)
        · left; rw [h1, Units.val_one, mul_one]
        · right; rw [h2, Units.val_neg, Units.val_one, mul_neg_one]
    -- Embed `K = AdjoinRoot h` into `L` sending `root h ↦ α j`
    have : Fact (Irreducible h) := ⟨hh_irr⟩
    let K := AdjoinRoot h
    let pb := AdjoinRoot.powerBasis hh_mon.ne_zero
    let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.symm.toEquiv
    have hcardK : Fintype.card K = p ^ h.natDegree := by
      rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      rfl
    let embK : K →+* L := AdjoinRoot.lift ιL (α j) hα_root_h
    -- Lower bound: `f ∣ h.natDegree`
    have hf_dvd_deg : f ∣ h.natDegree := by
      rw [← hα_fix]
      have hpowK : (AdjoinRoot.root h) ^ Fintype.card K = AdjoinRoot.root h :=
        FiniteField.pow_card (AdjoinRoot.root h)
      have happ := congr_arg embK hpowK
      rw [map_pow, hcardK] at happ
      change (AdjoinRoot.lift ιL (α j) hα_root_h (AdjoinRoot.root h)) ^ p ^ h.natDegree =
        AdjoinRoot.lift ιL (α j) hα_root_h (AdjoinRoot.root h) at happ
      rwa [AdjoinRoot.lift_root] at happ
    -- Upper bound: `h.natDegree ≤ f` via `G = ∏_{t < f} (X - (α j)^(p^t))`
    have hdeg_le_f : h.natDegree ≤ f := by
      let G : L[X] := ∏ t ∈ Finset.range f, (X - C ((α j) ^ (p ^ t)))
      have hG_mon : G.Monic := Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
      have hG_deg : G.natDegree = f := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _]
        have h1 : ∀ t : ℕ, (X - C ((α j) ^ p ^ t)).natDegree = 1 := fun _ => Polynomial.natDegree_X_sub_C _
        simp_rw [h1]; simp
      have hG_root : G.eval (α j) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < f)) ?_
        simp
      -- `G` is fixed by Frobenius `x ↦ x ^ p`, so all coefficients satisfy `c^p = c`
      let frobL : L →+* L :=
        { toFun := fun x => x ^ p
          map_one' := one_pow p
          map_mul' := fun x y => mul_pow x y p
          map_zero' := zero_pow hp.ne_zero
          map_add' := fun x y => add_pow_char x y p }
      have hG_frob : G.map frobL = G := by
        dsimp only [G]
        rw [Polynomial.map_prod]
        have hstep : ∀ t : ℕ, (X - C ((α j) ^ p ^ t)).map frobL =
            X - C ((α j) ^ p ^ (t + 1)) := fun t => by
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          change X - C (((α j) ^ p ^ t) ^ p) = X - C ((α j) ^ p ^ (t + 1))
          rw [← pow_mul, ← pow_succ]
        simp_rw [hstep]
        have hf1 : f = (f - 1) + 1 := by omega
        have hfixf : (α j) ^ p ^ f = α j := (hα_fix f).mpr dvd_rfl
        calc ∏ t ∈ Finset.range f, (X - C ((α j) ^ p ^ (t + 1)))
            = (∏ t ∈ Finset.range (f - 1), (X - C ((α j) ^ p ^ (t + 1)))) *
                (X - C ((α j) ^ p ^ f)) := by
              conv_lhs => rw [hf1, Finset.prod_range_succ, ← hf1]
          _ = (X - C ((α j) ^ p ^ 0)) *
                ∏ t ∈ Finset.range (f - 1), (X - C ((α j) ^ p ^ (t + 1))) := by
              rw [hfixf, pow_zero, pow_one, mul_comm]
          _ = ∏ t ∈ Finset.range f, (X - C ((α j) ^ p ^ t)) := by
              conv_rhs => rw [hf1, Finset.prod_range_succ']
              rw [mul_comm]
      -- Every `c ∈ L` with `c^p = c` lies in `Set.range ιL`
      have hfix_sub : ∀ c : L, c ^ p = c → ∃ a : ZMod p, ιL a = c := by
        let Xp : L[X] := X ^ p - X
        have hXp_deg : Xp.natDegree = p := by
          have hp1 : 1 < p := hp.one_lt
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow p
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp1
        have hXp_ne : Xp ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hXp_deg; omega
        have him_sub : (Finset.univ : Finset (ZMod p)).image ιL ⊆ Xp.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hXp_ne, Polynomial.IsRoot]
          simp only [Xp, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
        have him_card' : ((Finset.univ : Finset (ZMod p)).image ιL).card = p := by
          rw [Finset.card_image_of_injective _ ιL.injective, Finset.card_univ, ZMod.card]
        have heq_set : Xp.roots.toFinset = (Finset.univ : Finset (ZMod p)).image ιL :=
          (Finset.eq_of_subset_of_card_le him_sub (by
            calc Xp.roots.toFinset.card ≤ Xp.roots.card := Multiset.toFinset_card_le _
              _ ≤ Xp.natDegree := Polynomial.card_roots' Xp
              _ = p := hXp_deg
              _ = ((Finset.univ : Finset (ZMod p)).image ιL).card := him_card'.symm)).symm
        intro c hc
        have hcmem : c ∈ Xp.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hXp_ne, Polynomial.IsRoot]
          simp [Xp, hc]
        rw [heq_set] at hcmem
        rcases Finset.mem_image.mp hcmem with ⟨a, _, ha⟩
        exact ⟨a, ha⟩
      have hcoeff_fix : ∀ n : ℕ, ∃ a : ZMod p, ιL a = G.coeff n := fun n => by
        apply hfix_sub
        have := congr_arg (fun q : L[X] => q.coeff n) hG_frob
        rwa [Polynomial.coeff_map] at this
      choose coeff0 hcoeff0 using hcoeff_fix
      let G₀ : (ZMod p)[X] := ∑ n ∈ Finset.range (G.natDegree + 1), Polynomial.monomial n (coeff0 n)
      have hG₀_map : G₀.map ιL = G := by
        ext n
        rw [Polynomial.coeff_map]
        have hcoeff_sum : G₀.coeff n =
            ∑ k ∈ Finset.range (G.natDegree + 1), (Polynomial.monomial k (coeff0 k)).coeff n :=
          map_sum (Polynomial.lcoeff (ZMod p) n) _ _
        rw [hcoeff_sum]
        have hmon : ∀ k : ℕ, (Polynomial.monomial k (coeff0 k)).coeff n =
            if k = n then coeff0 k else 0 := fun k => by
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        simp_rw [hmon]
        rw [Finset.sum_ite_eq']
        split_ifs with hn
        · exact hcoeff0 n
        · rw [map_zero]
          have hge : G.natDegree < n := by
            rw [Finset.mem_range] at hn; omega
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hge).symm
      have hG₀_ne : G₀ ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero] at hG₀_map; exact hG_mon.ne_zero hG₀_map.symm
      have hG₀_deg : G₀.natDegree = f := by
        rw [← Polynomial.natDegree_map_eq_of_injective ιL.injective G₀, hG₀_map, hG_deg]
      have hmk0 : AdjoinRoot.mk h G₀ = 0 := by
        apply embK.injective
        rw [map_zero]
        change Polynomial.eval₂ ιL (α j) G₀ = 0
        rw [← Polynomial.eval_map, hG₀_map]
        exact hG_root
      have hh_dvd_G₀ : h ∣ G₀ := (AdjoinRoot.mk_eq_zero).mp hmk0
      calc h.natDegree ≤ G₀.natDegree := Polynomial.natDegree_le_of_dvd hh_dvd_G₀ hG₀_ne
        _ = f := hG₀_deg
    exact Nat.dvd_antisymm (by
      have : h.natDegree = f := le_antisymm hdeg_le_f (Nat.le_of_dvd hh_deg_pos hf_dvd_deg)
      rw [this]) (by
      have : h.natDegree = f := le_antisymm hdeg_le_f (Nat.le_of_dvd hh_deg_pos hf_dvd_deg)
      rw [this])
  exact ⟨f, S_fac, hf_cases, hf_eq_one,
    fun h hh => ⟨(hS_prop h hh).1, (hS_prop h hh).2, hS_deg h hh⟩, hPp_prod⟩

/-- Product of units equivalence `(∀ i, M i)ˣ ≃* ∀ i, (M i)ˣ`. -/
private def piUnitsEquiv {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] :
    (∀ i, M i)ˣ ≃* ∀ i, (M i)ˣ where
  toFun u i := ⟨u.1 i, u.2 i, congr_fun u.3 i, congr_fun u.4 i⟩
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2, funext fun i => (f i).3, funext fun i => (f i).4⟩
  left_inv _ := Units.ext rfl
  right_inv _ := funext fun _ => Units.ext rfl
  map_mul' _ _ := funext fun _ => Units.ext rfl

/-- The local mod-`p` regular distribution theorem (`lem_local` at a single prime `p`). -/
lemma lem_local_prime (ℓ p : ℕ) (hℓ : ℓ.Prime) (hℓ12 : ℓ % 12 = 11)
    [Fact p.Prime] (hp0 : 60 ^ 4 ≤ p) (hpℓ : 2 * ℓ + 1 ≤ p)
    (Λ : CycloGaussMod ℓ p →+ ZMod p) (hΛ_surj : Function.Surjective Λ)
    (hsplit : (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ p z)).val) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod p),
      ∀ y : ZMod p,
        (1 - 30 * (p : ℝ) ^ (-(1 / 4 : ℝ))) *
            (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
              ((Fintype.card Ω : ℝ) ^ 2)) ≤
          ((Nat.card {g : CycloGaussMod.circleGroup ℓ p //
              (∃ h : RealRingMod ℓ p, Λ (⟨0, h⟩ * (g.1 : CycloGaussMod ℓ p)) ≠ 0) ∧
              Λ (g.1 : CycloGaussMod ℓ p) = y} : ℝ) /
            (Nat.card (CycloGaussMod.circleGroup ℓ p) : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hℓ3 : 3 ≤ ℓ := by omega
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  obtain ⟨f, S_fac, hf_cases, hf_eq_one, hS_prop, hPp_prod⟩ :=
    minPolyXi_mod_p_factorization ℓ p hℓ hℓ12 hpℓ
  let P_p : (ZMod p)[X] := (minPolyXi ℓ).map (Int.castRingHom (ZMod p))
  have hPp_mon : P_p.Monic := (minPolyXi_monic hℓ3).map _
  -- Build the finite fields `F h = AdjoinRoot h.1` for `h : S_fac`
  let F : S_fac → Type := fun h => AdjoinRoot h.1
  let _ : ∀ h : S_fac, Fact (Irreducible h.1) := fun h => ⟨(hS_prop h.1 h.2).2.1⟩
  let _ : ∀ h : S_fac, Field (F h) := fun h => AdjoinRoot.instField
  let _ : ∀ h : S_fac, DecidableEq (F h) := fun _ => Classical.decEq _
  let _ : ∀ h : S_fac, Fintype (F h) := fun h =>
    let pb := AdjoinRoot.powerBasis (hS_prop h.1 h.2).1.ne_zero
    Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.symm.toEquiv
  have hcard_F : ∀ h : S_fac, Fintype.card (F h) = p ^ f := fun h => by
    let pb := AdjoinRoot.powerBasis (hS_prop h.1 h.2).1.ne_zero
    change Fintype.card (AdjoinRoot h.1) = p ^ f
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    change p ^ h.1.natDegree = p ^ f
    rw [(hS_prop h.1 h.2).2.2]
  -- CRT RingEquiv `Φ_real : RealRingMod ℓ p ≃+* ∀ h : S_fac, F h`
  have hΦ_eval : ∀ h : S_fac, Polynomial.eval₂ (AdjoinRoot.of h.1) (AdjoinRoot.root h.1) P_p = 0 := fun h => by
    have hdvd : h.1 ∣ P_p := by dsimp only [P_p]; rw [hPp_prod]; exact Finset.dvd_prod_of_mem _ h.2
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  let Φ_hom : RealRingMod ℓ p →+* ∀ h : S_fac, F h :=
    RingHom.pi fun h => AdjoinRoot.lift (AdjoinRoot.of h.1) (AdjoinRoot.root h.1) (hΦ_eval h)
  have hΦ_inj : Function.Injective Φ_hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using AdjoinRoot.induction_on with | ih g =>
    rw [AdjoinRoot.mk_eq_zero]
    rw [show ((minPolyXi ℓ).map (Int.castRingHom (ZMod p))) = ∏ h ∈ S_fac, h from hPp_prod]
    refine prod_monic_irreducible_dvd S_fac (fun h hh => ⟨(hS_prop h hh).1, (hS_prop h hh).2.1⟩) g ?_
    intro h hh
    have h0 : Φ_hom (AdjoinRoot.mk P_p g) ⟨h, hh⟩ = 0 := congr_fun hx ⟨h, hh⟩
    have h0' : Polynomial.eval₂ (AdjoinRoot.of h) (AdjoinRoot.root h) g = 0 := by
      have hlift : Φ_hom (AdjoinRoot.mk P_p g) ⟨h, hh⟩ =
          Polynomial.eval₂ (AdjoinRoot.of h) (AdjoinRoot.root h) g :=
        AdjoinRoot.lift_mk (f := P_p) (h := hΦ_eval ⟨h, hh⟩) (g := g)
      rw [← hlift]; exact h0
    have hid : AdjoinRoot.lift (AdjoinRoot.of h) (AdjoinRoot.root h) (AdjoinRoot.eval₂_root h) =
        RingHom.id (AdjoinRoot h) :=
      AdjoinRoot.ringHom_ext (by simp) (by simp)
    have hmk : AdjoinRoot.mk h g = 0 := by
      have h1 : AdjoinRoot.lift (AdjoinRoot.of h) (AdjoinRoot.root h) (AdjoinRoot.eval₂_root h)
          (AdjoinRoot.mk h g) = Polynomial.eval₂ (AdjoinRoot.of h) (AdjoinRoot.root h) g :=
        AdjoinRoot.lift_mk (f := h) (h := AdjoinRoot.eval₂_root h) (g := g)
      rw [hid, RingHom.id_apply] at h1
      rw [h1]; exact h0'
    exact (AdjoinRoot.mk_eq_zero).mp hmk
  have hcard_real : Nat.card (RealRingMod ℓ p) = Fintype.card (∀ h : S_fac, F h) := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    let pb := AdjoinRoot.powerBasis' hPp_mon
    have hdim : pb.dim = (ℓ - 1) / 2 := by
      change P_p.natDegree = (ℓ - 1) / 2
      rw [(minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
    have hL : Nat.card (RealRingMod ℓ p) = p ^ ((ℓ - 1) / 2) := by
      rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
        ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin, hdim]
    have hdeg_sum : ∑ h : S_fac, h.1.natDegree = (ℓ - 1) / 2 := by
      have h1 : P_p.natDegree = ∑ h ∈ S_fac, h.natDegree := by
        dsimp only [P_p]
        rw [hPp_prod, Polynomial.natDegree_prod_of_monic _ _ fun h hh => (hS_prop h hh).1]
      rw [Finset.univ_eq_attach, Finset.sum_attach S_fac (fun h => h.natDegree), ← h1]
      rw [(minPolyXi_monic hℓ3).natDegree_map, minPolyXi_natDegree hℓ3]
    rw [hL, Fintype.card_pi]
    calc p ^ ((ℓ - 1) / 2) = p ^ (∑ h : S_fac, h.1.natDegree) := by rw [hdeg_sum]
      _ = ∏ h : S_fac, p ^ h.1.natDegree := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = ∏ h : S_fac, Fintype.card (F h) := by
          refine Finset.prod_congr rfl fun h _ => ?_
          rw [hcard_F h, (hS_prop h.1 h.2).2.2]
  have hΦ_bij : Function.Bijective Φ_hom := by
    have := CycloGaussMod.finite_realRingMod ℓ p hℓ3
    let _ : Fintype (RealRingMod ℓ p) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hΦ_inj, by rw [← Nat.card_eq_fintype_card]; exact hcard_real⟩
  let Φ_real : RealRingMod ℓ p ≃+* ∀ h : S_fac, F h := RingEquiv.ofBijective Φ_hom hΦ_bij
  -- Lift to `Φ_cyclo : CycloGaussMod ℓ p ≃+* ∀ h : S_fac, GaussField (F h)`
  let Φ_cyclo : CycloGaussMod ℓ p ≃+* ∀ h : S_fac, GaussField (F h) :=
    { toFun := fun a h => ⟨Φ_real a.re h, Φ_real a.im h⟩
      invFun := fun g => ⟨Φ_real.symm (fun h => (g h).re), Φ_real.symm (fun h => (g h).im)⟩
      left_inv := fun a => by apply CycloGaussMod.ext <;> simp
      right_inv := fun g => funext fun h => by apply GaussField.ext <;> simp
      map_mul' := fun a b => funext fun h => by
        apply GaussField.ext <;> simp [GaussField.mul_re, GaussField.mul_im, CycloGaussMod.mul_re, CycloGaussMod.mul_im]
      map_add' := fun a b => funext fun h => by
        apply GaussField.ext <;> simp }
  -- Circle group isomorphism `eCircle : circleGroup ℓ p ≃* ∀ h : S_fac, GaussField.circleSubgroup (F h)`
  let eUnits : (CycloGaussMod ℓ p)ˣ ≃* ∀ h : S_fac, (GaussField (F h))ˣ :=
    (Units.mapEquiv Φ_cyclo.toMulEquiv).trans (piUnitsEquiv fun h => GaussField (F h))
  have h2F : ∀ h : S_fac, (2 : F h) ≠ 0 := fun h h0 => by
    have hmap : algebraMap (ZMod p) (F h) 2 = 0 := by rw [map_ofNat]; exact h0
    exact h2p ((algebraMap (ZMod p) (F h)).injective (hmap.trans (map_zero _).symm))
  have heUnits_ratio : ∀ u : (CycloGaussMod ℓ p)ˣ,
      eUnits (CycloGaussMod.unitRatioHom ℓ p u) = fun h => GaussField.ratioHom (F h) (eUnits u h) := by
    intro u
    funext h
    apply Units.ext
    have hconj : ∀ a : CycloGaussMod ℓ p, Φ_cyclo (CycloGaussMod.conjMod ℓ p a) h =
        GaussField.conj (F h) (Φ_cyclo a h) := fun a => by
      apply GaussField.ext <;> simp [Φ_cyclo, CycloGaussMod.conjMod]
    have hmap_inv : (eUnits (Units.map (CycloGaussMod.conjMod ℓ p).toMonoidHom u)⁻¹ h : GaussField (F h)) =
        (((Units.map (GaussField.conj (F h)).toMonoidHom (eUnits u h))⁻¹ : (GaussField (F h))ˣ) :
          GaussField (F h)) := by
      have h1 : eUnits (Units.map (CycloGaussMod.conjMod ℓ p).toMonoidHom u) h =
          Units.map (GaussField.conj (F h)).toMonoidHom (eUnits u h) := by
        apply Units.ext; exact hconj u
      rw [map_inv, Pi.inv_apply, h1]
    change Φ_cyclo ((u : CycloGaussMod ℓ p) *
        ((Units.map (CycloGaussMod.conjMod ℓ p).toMonoidHom u)⁻¹ : (CycloGaussMod ℓ p)ˣ)) h = _
    rw [map_mul]
    exact congr_arg ((Φ_cyclo u h) * ·) hmap_inv
  have heUnits_mem : ∀ g : (CycloGaussMod ℓ p)ˣ,
      g ∈ CycloGaussMod.circleGroup ℓ p ↔ ∀ h : S_fac, eUnits g h ∈ GaussField.circleSubgroup (F h) := by
    intro g
    constructor
    · rintro ⟨u, rfl⟩ h
      rw [heUnits_ratio u, ← GaussField.ratioHom_range_eq_circleSubgroup (h2F h)]
      exact ⟨eUnits u h, rfl⟩
    · intro hmem
      have hex : ∀ h : S_fac, ∃ w : (GaussField (F h))ˣ, GaussField.ratioHom (F h) w = eUnits g h :=
        fun h => by
          have hh := hmem h
          rwa [← GaussField.ratioHom_range_eq_circleSubgroup (h2F h)] at hh
      choose w hw using hex
      refine ⟨eUnits.symm w, eUnits.injective ?_⟩
      rw [heUnits_ratio, eUnits.apply_symm_apply]
      exact funext hw
  let eCircle : CycloGaussMod.circleGroup ℓ p ≃* ∀ h : S_fac, GaussField.circleSubgroup (F h) :=
    { toFun := fun g h => ⟨eUnits g.1 h, (heUnits_mem g.1).mp g.2 h⟩
      invFun := fun v => ⟨eUnits.symm (fun h => (v h).1),
        (heUnits_mem _).mpr fun h => by rw [eUnits.apply_symm_apply]; exact (v h).2⟩
      left_inv := fun g => Subtype.ext (eUnits.symm_apply_apply g.1)
      right_inv := fun v => funext fun h => Subtype.ext (congr_fun (eUnits.apply_symm_apply _) h)
      map_mul' := fun g₁ g₂ => funext fun h => Subtype.ext (congr_fun (eUnits.map_mul g₁.1 g₂.1) h) }
  -- Decompose `Λ` into component additive homs `lam h : GaussField (F h) →+ ZMod p`
  let lam : ∀ h : S_fac, GaussField (F h) →+ ZMod p := fun h =>
    { toFun := fun x => Λ (Φ_cyclo.symm (Pi.single h x))
      map_zero' := by simp
      map_add' := fun x y => by rw [Pi.single_add, map_add, map_add] }
  have hΛ_decomp : ∀ a : CycloGaussMod ℓ p, Λ a = ∑ h : S_fac, lam h (Φ_cyclo a h) := fun a => by
    have hsum : Φ_cyclo a = ∑ h : S_fac, Pi.single h (Φ_cyclo a h) := by
      funext h; simp [Finset.sum_apply]
    conv_lhs => rw [← Φ_cyclo.symm_apply_apply a, hsum, map_sum, map_sum]
    rfl
  have hlam_ne : ∃ h : S_fac, lam h ≠ 0 := by
    obtain ⟨a, ha⟩ := hΛ_surj 1
    by_contra hall
    push Not at hall
    have h0 : Λ a = 0 := by
      rw [hΛ_decomp a]
      exact Finset.sum_eq_zero fun h _ => by rw [hall h]; rfl
    rw [ha] at h0
    exact one_ne_zero h0
  -- Regularity transport: component-regularity implies `∃ r : RealRingMod ℓ p, Λ (⟨0, r⟩ * g) ≠ 0`
  have hreg_imp : ∀ (g : CycloGaussMod.circleGroup ℓ p),
      (∃ h : S_fac, ∃ t : F h, lam h (GaussField.iMul t ((eCircle g h).1 : GaussField (F h))) ≠ 0) →
      ∃ r : RealRingMod ℓ p, Λ (⟨0, r⟩ * (g.1 : CycloGaussMod ℓ p)) ≠ 0 := by
    rintro g ⟨h, t, ht⟩
    refine ⟨Φ_real.symm (Pi.single h t), ?_⟩
    rw [hΛ_decomp]
    have hmul : ∀ h' : S_fac, Φ_cyclo (⟨0, Φ_real.symm (Pi.single h t)⟩ * (g.1 : CycloGaussMod ℓ p)) h' =
        ⟨0, Pi.single h t h'⟩ * Φ_cyclo (g.1 : CycloGaussMod ℓ p) h' := fun h' => by
      rw [map_mul]
      change (⟨Φ_real 0 h', Φ_real (Φ_real.symm (Pi.single h t)) h'⟩ : GaussField (F h')) * _ = _
      simp
    rw [Finset.sum_eq_single h]
    · rw [hmul h, Pi.single_eq_same]
      exact ht
    · intro h' _ hne
      rw [hmul h', Pi.single_eq_of_ne hne]
      have h0 : (⟨0, 0⟩ : GaussField (F h')) * Φ_cyclo (g.1 : CycloGaussMod ℓ p) h' = 0 := by
        change (0 : GaussField (F h')) * _ = 0; exact zero_mul _
      rw [h0, map_zero]
    · intro hab; exact absurd (Finset.mem_univ h) hab
  -- Split on `f ≥ 5` vs `f = 1`
  rcases hf_cases with hf1 | hf5
  · -- Case `f = 1`: identify each `F h ≃+* ZMod p`
    have hsplit_p := hsplit (hf_eq_one.mp hf1)
    let eF : ∀ h : S_fac, ZMod p ≃+* F h := fun h =>
      RingEquiv.ofBijective (algebraMap (ZMod p) (F h))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨(algebraMap (ZMod p) (F h)).injective, by rw [ZMod.card, hcard_F h, hf1, pow_one]⟩)
    let eG : ∀ h : S_fac, GaussField (F h) ≃+* GaussField (ZMod p) := fun h =>
      { toFun := fun a => ⟨(eF h).symm a.re, (eF h).symm a.im⟩
        invFun := fun a => ⟨eF h a.re, eF h a.im⟩
        left_inv := fun a => by apply GaussField.ext <;> simp
        right_inv := fun a => by apply GaussField.ext <;> simp
        map_mul' := fun a b => by apply GaussField.ext <;> simp
        map_add' := fun a b => by apply GaussField.ext <;> simp }
    let lam1 : S_fac → (GaussField (ZMod p) →+ ZMod p) := fun h =>
      (lam h).comp (eG h).symm.toAddMonoidHom
    have hlam1_ne : ∃ h : S_fac, lam1 h ≠ 0 := by
      rcases hlam_ne with ⟨h, hh⟩
      refine ⟨h, fun h0 => hh (AddMonoidHom.ext fun x => ?_)⟩
      have := congr_arg (fun φ : GaussField (ZMod p) →+ ZMod p => φ (eG h x)) h0
      simpa [lam1] using this
    have hdiag : ∀ z : GaussField (ZMod p), ∑ h : S_fac, lam1 h z = 0 := by
      intro z
      let zg : GaussianInt := ⟨(z.re.val : ℤ), (z.im.val : ℤ)⟩
      have hdvd : p ∣ (Λ (CycloGaussMod.gaussToRMod ℓ p zg)).val := hsplit_p zg
      have hΛ0 : Λ (CycloGaussMod.gaussToRMod ℓ p zg) = 0 := by
        apply ZMod.val_injective p
        rw [ZMod.val_zero]
        have hlt := ZMod.val_lt (Λ (CycloGaussMod.gaussToRMod ℓ p zg))
        rcases hdvd with ⟨q, hq⟩
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · omega
        · nlinarith
      rw [hΛ_decomp] at hΛ0
      have hmatch : ∀ h : S_fac, Φ_cyclo (CycloGaussMod.gaussToRMod ℓ p zg) h = (eG h).symm z := fun h => by
        apply GaussField.ext
        · change Φ_real (zg.re : RealRingMod ℓ p) h = eF h z.re
          rw [map_intCast]
          change ((z.re.val : ℤ) : F h) = algebraMap (ZMod p) (F h) z.re
          rw [Int.cast_natCast, ← ZMod.natCast_zmod_val z.re, map_natCast, ZMod.natCast_zmod_val]
        · change Φ_real (zg.im : RealRingMod ℓ p) h = eF h z.im
          rw [map_intCast]
          change ((z.im.val : ℤ) : F h) = algebraMap (ZMod p) (F h) z.im
          rw [Int.cast_natCast, ← ZMod.natCast_zmod_val z.im, map_natCast, ZMod.natCast_zmod_val]
      simp_rw [hmatch] at hΛ0
      exact hΛ0
    obtain ⟨Ω, hΩF, hΩne, X, hX⟩ := local_mod_p_case_f_eq_1 hp0 lam1 hlam1_ne hdiag
    refine ⟨Ω, hΩF, hΩne, X, fun y => ?_⟩
    -- Transport cardinality via `eCircle` and `eG`
    let eS : (∀ h : S_fac, GaussField.circleSubgroup (F h)) ≃
        (S_fac → GaussField.circleSubgroup (ZMod p)) :=
      { toFun := fun v h => ⟨Units.map (eG h).toMonoidHom (v h).1, by
          change GaussField.normSq (eG h ((v h).1 : GaussField (F h))) = 1
          have hv : ((v h).1 : GaussField (F h)).re ^ 2 + ((v h).1 : GaussField (F h)).im ^ 2 = 1 := (v h).2
          have := congr_arg (eF h).symm hv
          simpa [GaussField.normSq, eG] using this⟩
        invFun := fun w h => ⟨Units.map (eG h).symm.toMonoidHom (w h).1, by
          change GaussField.normSq ((eG h).symm ((w h).1 : GaussField (ZMod p))) = 1
          have hw : ((w h).1 : GaussField (ZMod p)).re ^ 2 + ((w h).1 : GaussField (ZMod p)).im ^ 2 = 1 := (w h).2
          have := congr_arg (eF h) hw
          simpa [GaussField.normSq, eG] using this⟩
        left_inv := fun v => funext fun h => Subtype.ext (Units.ext (by
          change (eG h).symm (eG h _) = _; exact (eG h).symm_apply_apply _))
        right_inv := fun w => funext fun h => Subtype.ext (Units.ext (by
          change eG h ((eG h).symm _) = _; exact (eG h).apply_symm_apply _)) }
    let eAll := eCircle.toEquiv.trans eS
    have hden : Nat.card (CycloGaussMod.circleGroup ℓ p) =
        Fintype.card (S_fac → GaussField.circleSubgroup (ZMod p)) := by
      rw [Nat.card_congr eAll, Nat.card_eq_fintype_card]
    have hnum : (Finset.univ.filter fun v : S_fac → GaussField.circleSubgroup (ZMod p) =>
        (∃ h, ∃ t : ZMod p, lam1 h (GaussField.iMul t ((v h).1 : GaussField (ZMod p))) ≠ 0) ∧
        ∑ h, lam1 h ((v h).1 : GaussField (ZMod p)) = y).card ≤
      Nat.card {g : CycloGaussMod.circleGroup ℓ p //
        (∃ r : RealRingMod ℓ p, Λ (⟨0, r⟩ * (g.1 : CycloGaussMod ℓ p)) ≠ 0) ∧
        Λ (g.1 : CycloGaussMod ℓ p) = y} := by
      let _ : Fintype (CycloGaussMod.circleGroup ℓ p) := Fintype.ofEquiv _ eAll.symm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card_of_injOn eAll.symm ?_ eAll.symm.injective.injOn
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hcoord : ∀ h : S_fac, ((eCircle (eAll.symm v) h).1 : GaussField (F h)) =
          (eG h).symm ((v h).1 : GaussField (ZMod p)) := fun h => by
        have : eCircle (eAll.symm v) = eS.symm v := eCircle.apply_symm_apply _
        rw [this]; rfl
      constructor
      · apply hreg_imp
        rcases hv.1 with ⟨h, t, ht⟩
        refine ⟨h, eF h t, ?_⟩
        rw [hcoord h]
        have hiMul : GaussField.iMul (eF h t) ((eG h).symm ((v h).1 : GaussField (ZMod p))) =
            (eG h).symm (GaussField.iMul t ((v h).1 : GaussField (ZMod p))) := by
          apply GaussField.ext <;> simp [eG]
        rw [hiMul]; exact ht
      · rw [hΛ_decomp]
        have hΦv : ∀ h : S_fac, Φ_cyclo ((eAll.symm v).1 : CycloGaussMod ℓ p) h =
            (eG h).symm ((v h).1 : GaussField (ZMod p)) := fun h => hcoord h
        simp_rw [hΦv]; exact hv.2
    rw [hden]
    exact le_trans (hX y) (div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity))
  · -- Case `f ≥ 5`: `Fintype.card (F h) = p ^ f ≥ p ^ 5`
    have hFq : ∀ h : S_fac, p ^ 5 ≤ Fintype.card (F h) := fun h => by
      rw [hcard_F h]; exact Nat.pow_le_pow_right hp.pos hf5
    have hres := local_mod_p_case_large_f hp0 F hFq lam hlam_ne
    refine ⟨ZMod p, inferInstance, ⟨0⟩, id, fun y => ?_⟩
    dsimp only [id]
    have hden : Nat.card (CycloGaussMod.circleGroup ℓ p) =
        Fintype.card (∀ h : S_fac, GaussField.circleSubgroup (F h)) := by
      rw [Nat.card_congr eCircle.toEquiv, Nat.card_eq_fintype_card]
    have hnum : (Finset.univ.filter fun v : ∀ h : S_fac, GaussField.circleSubgroup (F h) =>
        (∃ h, ∃ t : F h, lam h (GaussField.iMul t ((v h).1 : GaussField (F h))) ≠ 0) ∧
        ∑ h, lam h ((v h).1 : GaussField (F h)) = y).card ≤
      Nat.card {g : CycloGaussMod.circleGroup ℓ p //
        (∃ r : RealRingMod ℓ p, Λ (⟨0, r⟩ * (g.1 : CycloGaussMod ℓ p)) ≠ 0) ∧
        Λ (g.1 : CycloGaussMod ℓ p) = y} := by
      let _ : Fintype (CycloGaussMod.circleGroup ℓ p) := Fintype.ofEquiv _ eCircle.toEquiv.symm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card_of_injOn eCircle.symm ?_ eCircle.symm.injective.injOn
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      constructor
      · apply hreg_imp
        simpa using hv.1
      · rw [hΛ_decomp]
        have hΦv : ∀ h : S_fac, Φ_cyclo ((eCircle.symm v).1 : CycloGaussMod ℓ p) h =
            ((v h).1 : GaussField (F h)) := fun h => by
          have : eCircle (eCircle.symm v) = v := eCircle.apply_symm_apply v
          have h1 := congr_arg (fun f => ((f h).1 : GaussField (F h))) this
          exact h1
        simp_rw [hΦv]; exact hv.2
    rw [hden]
    exact le_trans (hres y) (div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity))


end PyjamaUpper
