import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.WeilStepanovAux

/-!
Goldbach community proof, distributed under Apache-2.0.
Source revision a072e191a07007f91e275db3e3d1749b639c61e7 in CGandGameEngineLearner/goldbach-proofs.
Original file lean/Conjectures/Goldbach/PostgrhPolyaVinogradovBurgessShortChars/WeilStepanov.lean.
The module header has been adapted to this proof package.
-/

/-!
# Weil Bound for Polynomial Character Sums via Stepanov–Schmidt (Part 2)

Completes the proof of `weil_poly_char_sum`:
- `NormMatrixNonvanishing`: proves `stepanovPhi ≠ 0` using the `d' × d'` norm matrix over
  `(K[X])[X]` and Kummer irreducibility of `W ^ d' - C c₀` over `FractionRing (FractionRing K[X])[X]`.
- `RootCountingAndMain`: bounds coset sizes via Hasse-derivative multiplicity at every `x ∈ S_c`,
  combines with `galoisCharSum_le_of_coset_upper` and `norm_charSum_le_of_even_power_bound`, and
  proves `weil_poly_char_sum`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Polynomial Finset BigOperators
open scoped Classical

local instance instFintypeGaloisFieldWS2 (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _

section NormMatrixNonvanishing

def finRot (d' : ℕ) (j : Fin d') : Fin d' ≃ Fin d' where
  toFun i := if h : (i : ℕ) + (j : ℕ) < d' then ⟨(i : ℕ) + (j : ℕ), h⟩
    else ⟨(i : ℕ) + (j : ℕ) - d', by omega⟩
  invFun r := if h : (j : ℕ) ≤ (r : ℕ) then ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  left_inv i := by
    by_cases h1 : (i : ℕ) + (j : ℕ) < d'
    · simp only [h1, dite_true]
      have h2 : (j : ℕ) ≤ (i : ℕ) + (j : ℕ) := by omega
      simp only [h2, dite_true]
      ext; dsimp; omega
    · simp only [h1, dite_false]
      have h2 : ¬ (j : ℕ) ≤ (i : ℕ) + (j : ℕ) - d' := by omega
      simp only [h2, dite_false]
      ext; dsimp; omega
  right_inv r := by
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [h1, dite_true]
      have h2 : (r : ℕ) - (j : ℕ) + (j : ℕ) < d' := by omega
      simp only [h2, dite_true]
      ext; dsimp; omega
    · simp only [h1, dite_false]
      have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
      simp only [h2, dite_false]
      ext; dsimp; omega

def degX {K : Type*} [Field K] (p : (K[X])[X]) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup fun l => (p.coeff l).natDegree

lemma coeff_natDegree_le_degX {K : Type*} [Field K] (p : (K[X])[X]) (l : ℕ) :
    (p.coeff l).natDegree ≤ degX p := by
  by_cases hl : l < p.natDegree + 1
  · exact Finset.le_sup (f := fun l => (p.coeff l).natDegree) (Finset.mem_range.mpr hl)
  · have hlt : p.natDegree < l := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp

lemma degX_C {K : Type*} [Field K] (r : K[X]) : degX (C r) = r.natDegree := by
  simp [degX]

lemma degX_zero {K : Type*} [Field K] : degX (0 : (K[X])[X]) = 0 := by
  simp [degX]

lemma degX_add_le {K : Type*} [Field K] (p q : (K[X])[X]) :
    degX (p + q) ≤ max (degX p) (degX q) := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_add]
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · exact coeff_natDegree_le_degX p l
  · exact coeff_natDegree_le_degX q l

lemma degX_mul_le {K : Type*} [Field K] (p q : (K[X])[X]) :
    degX (p * q) ≤ degX p + degX q := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_mul]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij _ => ?_⟩
  calc
    (p.coeff ij.1 * q.coeff ij.2).natDegree
      ≤ (p.coeff ij.1).natDegree + (q.coeff ij.2).natDegree := natDegree_mul_le
    _ ≤ degX p + degX q := Nat.add_le_add (coeff_natDegree_le_degX p ij.1)
        (coeff_natDegree_le_degX q ij.2)

lemma degX_sum_le {ι K : Type*} [Field K] (s : Finset ι) (h : ι → (K[X])[X]) :
    degX (∑ i ∈ s, h i) ≤ s.sup fun i => degX (h i) := by
  induction s using Finset.induction_on with
  | empty => simp [degX_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (degX_add_le _ _).trans (max_le_max le_rfl ih)

lemma degX_prod_le {ι K : Type*} [Field K] (s : Finset ι) (h : ι → (K[X])[X]) :
    degX (∏ i ∈ s, h i) ≤ ∑ i ∈ s, degX (h i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1, degX_C, natDegree_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degX_mul_le _ _).trans (Nat.add_le_add le_rfl ih)

lemma degX_neg {K : Type*} [Field K] (p : (K[X])[X]) : degX (-p) = degX p := by
  simp [degX]

lemma degX_smul_int {K : Type*} [Field K] (z : ℤ) (p : (K[X])[X]) :
    degX (z • p) ≤ degX p := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  have hz : (z : (K[X])[X]) = C (C (z : K)) := by simp
  rw [zsmul_eq_mul, hz, coeff_C_mul]
  calc
    (C (z : K) * p.coeff l).natDegree
      ≤ (C (z : K)).natDegree + (p.coeff l).natDegree := natDegree_mul_le
    _ = (p.coeff l).natDegree := by simp
    _ ≤ (Finset.range (p.natDegree + 1)).sup fun l => (p.coeff l).natDegree :=
        coeff_natDegree_le_degX p l

lemma degX_X_pow {K : Type*} [Field K] (j : ℕ) : degX ((X : (K[X])[X]) ^ j) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma degX_X_sub_C {K : Type*} [Field K] (r : K) :
    degX ((X : (K[X])[X]) - C (C r)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [sub_eq_add_neg]
  refine (degX_add_le _ _).trans ?_
  rw [degX_neg, degX_C, natDegree_C]
  have h1 : degX (X : (K[X])[X]) = 0 := by simpa using degX_X_pow (K := K) 1
  simp [h1]

def evQ {K : Type*} [Field K] (Q : ℕ) : (K[X])[X] →+* K[X] :=
  Polynomial.eval₂RingHom (RingHom.id K[X]) ((X : K[X]) ^ Q)

lemma evQ_eq_zero_imp {K : Type*} [Field K] {Q : ℕ} (hQ : 0 < Q) {H : (K[X])[X]}
    (hdeg : degX H < Q) (hev : evQ Q H = 0) : H = 0 := by
  have hrep : evQ Q H = ∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * (X : K[X]) ^ (m * Q) := by
    unfold evQ
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [← pow_mul, mul_comm Q m]
  ext l t
  simp only [coeff_zero]
  by_cases ht : t < Q
  · have hc0 : (evQ Q H).coeff (t + l * Q) = 0 := by rw [hev]; simp
    rw [hrep, coeff_finset_sum'] at hc0
    by_cases hl : l < H.natDegree + 1
    · rw [Finset.sum_eq_single l] at hc0
      · rwa [coeff_mul_X_pow] at hc0
      · intro m hm hml
        have hm_deg : (H.coeff m).natDegree < Q := (coeff_natDegree_le_degX H m).trans_lt hdeg
        rcases lt_or_gt_of_ne hml with hlt | hgt
        · have hlt_deg : (H.coeff m * (X : K[X]) ^ (m * Q)).natDegree < t + l * Q := by
            by_cases hm0 : H.coeff m = 0
            · rw [hm0, zero_mul, natDegree_zero]
              have : 0 < l * Q := Nat.mul_pos (by omega) hQ
              omega
            · refine (natDegree_mul_le).trans_lt ?_
              have hx : ((X : K[X]) ^ (m * Q)).natDegree ≤ m * Q := natDegree_X_pow_le _
              have hm1 : m + 1 ≤ l := hlt
              have hmul : (m + 1) * Q ≤ l * Q := Nat.mul_le_mul_right Q hm1
              nlinarith
          exact coeff_eq_zero_of_natDegree_lt hlt_deg
        · rw [coeff_mul_X_pow']
          have hmul : (l + 1) * Q ≤ m * Q := Nat.mul_le_mul_right Q hgt
          have hlt_mQ : t + l * Q < m * Q := by nlinarith
          simp [hlt_mQ]
      · intro hl_mem
        exact absurd (Finset.mem_range.mpr hl) hl_mem
    · have hgt : H.natDegree < l := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp
  · have hl_deg : (H.coeff l).natDegree < Q := (coeff_natDegree_le_degX H l).trans_lt hdeg
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hl_deg (by omega))

lemma algebraMap_pow_char_pow {q : ℕ} [NeZero q] (_hq : Nat.Prime q) [Fact q.Prime]
    (m : ℕ) (a : ZMod q) :
    (algebraMap (ZMod q) (GaloisField q m) a) ^ q =
      algebraMap (ZMod q) (GaloisField q m) a := by
  rw [← map_pow, ZMod.pow_card]

lemma algebraMap_pow_pow_char {q : ℕ} [NeZero q] (hq : Nat.Prime q) [Fact q.Prime]
    (m r : ℕ) (a : ZMod q) :
    (algebraMap (ZMod q) (GaloisField q m) a) ^ (q ^ r) =
      algebraMap (ZMod q) (GaloisField q m) a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, algebraMap_pow_char_pow hq]

lemma poly_pow_Q_eq_comp {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k) [Fact q.Prime]
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) :
    let K := GaloisField q (2 * k)
    let Q := q ^ (2 * k)
    let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
    f ^ Q = f.comp (X ^ Q) := by
  intro K Q f
  have hchar : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
  have hsub : ∀ α : K, (X - C α : K[X]) ^ Q = X ^ Q - C (α ^ Q) := by
    intro α
    have hadd : (X : K[X]) ^ Q = (X - C α + C α) ^ Q := by simp
    rw [add_pow_char_pow] at hadd
    rw [C_pow]
    linear_combination -hadd
  have hf_comp : f.comp ((X : K[X]) ^ Q) =
      ∏ a ∈ A, ((X : K[X]) ^ Q - C (algebraMap (ZMod q) K a)) ^ e'' a := by
    dsimp [f]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [pow_comp, sub_comp]
  rw [hf_comp]
  dsimp [f]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm (e'' a) Q, pow_mul, hsub, algebraMap_pow_pow_char hq]

lemma kummer_div_factor_root_in_base {F : Type*} [Field F] {d' : ℕ} (hd'2 : 2 ≤ d')
    {c₀ ζF : F} (hc₀ : c₀ ≠ 0) (hζF_ne0 : ζF ≠ 0)
    (hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)))
    (hζF_pow : ζF ^ d' = 1) (hred : ¬ Irreducible ((X : F[X]) ^ d' - C c₀)) :
    ∃ m : ℕ, 2 ≤ m ∧ m ∣ d' ∧ ∃ y : F, y ^ m = c₀ := by
  let P_W : F[X] := X ^ d' - C c₀
  have hPW_monic : P_W.Monic := monic_X_pow_sub_C c₀ (by omega)
  have hPW_deg : P_W.natDegree = d' := by dsimp [P_W]; rw [natDegree_X_pow_sub_C]
  have hPW_ne1 : P_W ≠ 1 := by
    intro h1
    have h0 := congrArg natDegree h1
    rw [hPW_deg, natDegree_one] at h0
    omega
  rw [hPW_monic.irreducible_iff_lt_natDegree_lt hPW_ne1] at hred
  push Not at hred
  obtain ⟨G₁, hG₁_monic, hG₁_mem, hG₁_dvd⟩ := hred
  rw [Finset.mem_Ioc, hPW_deg] at hG₁_mem
  have hG₁_pos : 0 < G₁.natDegree := hG₁_mem.1
  have hG₁_lt : G₁.natDegree < d' := lt_of_le_of_lt hG₁_mem.2 (by omega)
  let E₁ := P_W.SplittingField
  have hPW_splits : (P_W.map (algebraMap F E₁)).Splits := SplittingField.splits P_W
  have hG₁_splits : (G₁.map (algebraMap F E₁)).Splits :=
    hPW_splits.of_dvd (map_ne_zero hPW_monic.ne_zero) (Polynomial.map_dvd _ hG₁_dvd)
  have hPW_has_root : ∃ w₀ : E₁, (P_W.map (algebraMap F E₁)).eval w₀ = 0 := by
    have hcard : 0 < (P_W.map (algebraMap F E₁)).roots.card := by
      rw [splits_iff_card_roots.mp hPW_splits, Polynomial.natDegree_map, hPW_deg]; omega
    obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact ⟨w₀, (mem_roots (map_ne_zero hPW_monic.ne_zero)).mp hw₀⟩
  obtain ⟨w₀, hw₀⟩ := hPW_has_root
  have hw₀_pow : w₀ ^ d' = algebraMap F E₁ c₀ := by
    have : w₀ ^ d' - algebraMap F E₁ c₀ = 0 := by simpa [P_W] using hw₀
    exact sub_eq_zero.mp this
  have hw₀_ne0 : w₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hw₀_pow
    have hc0E : algebraMap F E₁ c₀ ≠ 0 := fun h1 =>
      hc₀ ((algebraMap F E₁).injective (h1.trans (map_zero _).symm))
    exact hc0E hw₀_pow.symm
  let ζE : E₁ := algebraMap F E₁ ζF
  have hζE_inj : Function.Injective (fun s : Fin d' => ζE ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have h1 : algebraMap F E₁ (ζF ^ (s₁ : ℕ)) = algebraMap F E₁ (ζF ^ (s₂ : ℕ)) := by
      simpa [ζE, map_pow] using hs
    exact hζF_inj ((algebraMap F E₁).injective h1)
  have hζE_pow : ∀ s : ℕ, (ζE ^ s) ^ d' = 1 := by
    intro s
    have h2 : ζE ^ d' = 1 := by
      dsimp [ζE]; rw [← map_pow, hζF_pow, map_one]
    rw [← pow_mul, mul_comm s d', pow_mul, h2, one_pow]
  have hroot_of_unity : ∀ z : E₁, z ^ d' = 1 → ∃ s : Fin d', z = ζE ^ (s : ℕ) := by
    intro z hz
    let fζ : Fin d' → E₁ := fun s => ζE ^ (s : ℕ)
    let S_roots : Finset E₁ := Finset.image fζ Finset.univ
    let R_roots : Finset E₁ := ((X ^ d' - C (1 : E₁) : E₁[X]).roots).toFinset
    have hsub : S_roots ⊆ R_roots := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨s, _, rfl⟩ := hw
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (by omega) (1 : E₁))]
      simp [fζ, hζE_pow]
    have hcard_S : S_roots.card = d' := by
      rw [Finset.card_image_of_injective Finset.univ hζE_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_R : R_roots.card ≤ d' :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C]))
    have heq : S_roots = R_roots := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzR : z ∈ R_roots := by
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (by omega) (1 : E₁))]
      simp [hz]
    rw [← heq, Finset.mem_image] at hzR
    obtain ⟨s, _, hs⟩ := hzR
    exact ⟨s, hs.symm⟩
  have hG₁_roots : ∃ S : ℕ, (G₁.aroots E₁).prod = ζE ^ S * w₀ ^ G₁.natDegree := by
    have hmap_dvd := Polynomial.map_dvd (algebraMap F E₁) hG₁_dvd
    have hall : ∀ r ∈ G₁.aroots E₁, ∃ s : Fin d', r = ζE ^ (s : ℕ) * w₀ := by
      intro r hr
      rw [mem_aroots, aeval_def, eval₂_eq_eval_map] at hr
      have hrP : (P_W.map (algebraMap F E₁)).eval r = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hmap_dvd hr.2
      have hr_pow : r ^ d' = w₀ ^ d' := by
        have : r ^ d' - algebraMap F E₁ c₀ = 0 := by simpa [P_W] using hrP
        rw [sub_eq_zero.mp this, hw₀_pow]
      have hz : (r * w₀⁻¹) ^ d' = 1 := by
        rw [mul_pow, inv_pow, hr_pow, mul_inv_cancel₀ (pow_ne_zero _ hw₀_ne0)]
      obtain ⟨s, hs⟩ := hroot_of_unity (r * w₀⁻¹) hz
      exact ⟨s, by rw [← hs, mul_assoc, inv_mul_cancel₀ hw₀_ne0, mul_one]⟩
    have hcard_G₁ : (G₁.aroots E₁).card = G₁.natDegree := by
      have hs := splits_iff_card_roots.mp hG₁_splits
      simpa [Polynomial.natDegree_map] using hs
    have hprod_aux : ∀ m : Multiset E₁, (∀ r ∈ m, ∃ s : Fin d', r = ζE ^ (s : ℕ) * w₀) →
        ∃ S : ℕ, m.prod = ζE ^ S * w₀ ^ m.card := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @cons r m ih =>
        obtain ⟨s, rfl⟩ := hm r (Multiset.mem_cons_self r m)
        obtain ⟨S, hS⟩ := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        refine ⟨(s : ℕ) + S, ?_⟩
        rw [Multiset.prod_cons, Multiset.card_cons, hS, pow_add, pow_succ]
        ring
    obtain ⟨S, hS⟩ := hprod_aux (G₁.aroots E₁) hall
    rw [hcard_G₁] at hS
    exact ⟨S, hS⟩
  obtain ⟨S, hS⟩ := hG₁_roots
  have hconst_G₁ : algebraMap F E₁ (G₁.coeff 0) =
      (-1 : E₁) ^ G₁.natDegree * (G₁.aroots E₁).prod := by
    have hm_eq : G₁.map (algebraMap F E₁) =
        (Multiset.map (fun r : E₁ => X - C r) (G₁.aroots E₁)).prod := by
      have hmon : (G₁.map (algebraMap F E₁)).Monic := hG₁_monic.map _
      exact hG₁_splits.eq_prod_roots_of_monic hmon
    have hev0 := congrArg (eval 0) hm_eq
    have hmap_ev0 : (G₁.map (algebraMap F E₁)).eval 0 = algebraMap F E₁ (G₁.coeff 0) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map]
    rw [hmap_ev0, eval_multiset_prod, Multiset.map_map] at hev0
    have hneg : (Multiset.map (eval 0 ∘ fun r : E₁ => X - C r) (G₁.aroots E₁)).prod =
        (-1 : E₁) ^ (G₁.aroots E₁).card * (G₁.aroots E₁).prod := by
      have hterm : Multiset.map (eval 0 ∘ fun r : E₁ => X - C r) (G₁.aroots E₁) =
          Multiset.map (fun r : E₁ => (-1 : E₁) * r) (G₁.aroots E₁) := by
        refine Multiset.map_congr rfl fun r _ => ?_
        simp
      rw [hterm, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    have hcard_G₁ : (G₁.aroots E₁).card = G₁.natDegree := by
      have hs := splits_iff_card_roots.mp hG₁_splits
      simpa [Polynomial.natDegree_map] using hs
    rw [hev0, hneg, hcard_G₁]
  let uF : F := ((-1 : F) ^ G₁.natDegree * ζF ^ S)⁻¹ * G₁.coeff 0
  have huF_pow : algebraMap F E₁ uF = w₀ ^ G₁.natDegree := by
    dsimp [uF]
    rw [map_mul, map_inv₀, map_mul, map_pow, map_pow, map_neg, map_one]
    change ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ * algebraMap F E₁ (G₁.coeff 0) = _
    rw [hconst_G₁, hS]
    have hζE_ne0 : ζE ≠ 0 := fun h0 =>
      hζF_ne0 ((algebraMap F E₁).injective (h0.trans (map_zero _).symm))
    have hunit_ne0 : (-1 : E₁) ^ G₁.natDegree * ζE ^ S ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hζE_ne0)
    calc
      ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ *
          ((-1 : E₁) ^ G₁.natDegree * (ζE ^ S * w₀ ^ G₁.natDegree))
        = (((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ * ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)) *
            w₀ ^ G₁.natDegree := by ring
      _ = w₀ ^ G₁.natDegree := by rw [inv_mul_cancel₀ hunit_ne0, one_mul]
  let kdeg := G₁.natDegree
  let t := Nat.gcd kdeg d'
  have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left d' hG₁_pos
  have ht_le_k : t ≤ kdeg := Nat.gcd_le_left d' hG₁_pos
  have ht_lt_d' : t < d' := ht_le_k.trans_lt hG₁_lt
  have ht_dvd_d' : t ∣ d' := Nat.gcd_dvd_right kdeg d'
  let m := d' / t
  have hm_mul : m * t = d' := Nat.div_mul_cancel ht_dvd_d'
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hle1 : m ≤ 1 := by omega
    have hdt : d' ≤ t := by
      calc d' = m * t := hm_mul.symm
        _ ≤ 1 * t := Nat.mul_le_mul_right t hle1
        _ = t := one_mul t
    omega
  have huF_ne0 : uF ≠ 0 := by
    intro h0
    rw [h0, map_zero] at huF_pow
    exact pow_ne_zero kdeg hw₀_ne0 huF_pow.symm
  let uF_u : Fˣ := Units.mk0 uF huF_ne0
  let c₀_u : Fˣ := Units.mk0 c₀ hc₀
  let a_b := Nat.gcdA kdeg d'
  let b_b := Nat.gcdB kdeg d'
  have hbez : (t : ℤ) = (kdeg : ℤ) * a_b + (d' : ℤ) * b_b := Nat.gcd_eq_gcd_ab kdeg d'
  let y_u : Fˣ := uF_u ^ a_b * c₀_u ^ b_b
  let y : F := (y_u : F)
  have hy_E : algebraMap F E₁ y = w₀ ^ t := by
    have hmap_zpow : ∀ (v : Fˣ) (z : ℤ),
        algebraMap F E₁ ((v ^ z : Fˣ) : F) =
          ((Units.map (algebraMap F E₁).toMonoidHom v : E₁ˣ) ^ z : E₁ˣ) := by
      intro v z
      simp [Units.coe_map]
    dsimp [y, y_u]
    rw [map_mul, hmap_zpow, hmap_zpow]
    have hu_eq : Units.map (algebraMap F E₁).toMonoidHom uF_u =
        (Units.mk0 w₀ hw₀_ne0) ^ kdeg := by
      ext
      simpa [uF_u] using huF_pow
    have hc_eq : Units.map (algebraMap F E₁).toMonoidHom c₀_u =
        (Units.mk0 w₀ hw₀_ne0) ^ d' := by
      ext
      simpa [c₀_u] using hw₀_pow.symm
    rw [hu_eq, hc_eq, ← Units.val_mul, ← zpow_natCast (Units.mk0 w₀ hw₀_ne0) kdeg,
      ← zpow_natCast (Units.mk0 w₀ hw₀_ne0) d', ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← hbez, zpow_natCast]
    rfl
  have hy_pow_m : y ^ m = c₀ := by
    apply (algebraMap F E₁).injective
    rw [map_pow, hy_E, ← pow_mul, mul_comm t m, hm_mul, hw₀_pow]
  exact ⟨m, hm_ge2, ⟨t, hm_mul.symm⟩, y, hy_pow_m⟩

lemma poly_W_pow_sub_C_irreducible {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k)
    [Fact q.Prime] (d' : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1) :
    let K := GaloisField q (2 * k)
    let L := FractionRing K[X]
    let F₁ := FractionRing L[X]
    let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
    let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C (algebraMap (ZMod q) K a))) ^ e'' a
    let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
    let φ₁ : K[X] →+* L := algebraMap K[X] L
    let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
    let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
    Irreducible ((X : F₁[X]) ^ d' - C (φ₃ (φ₂ c₀))) := by
  intro K L F₁ f f_Z c₀ φ₁ φ₂ φ₃
  have hf_monic : f.Monic := by
    refine monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hφ₁_inj : Function.Injective φ₁ := IsFractionRing.injective K[X] L
  have hφ₁_f : φ₁ f ≠ 0 := fun h => hf_ne0 (hφ₁_inj (h.trans (map_zero φ₁).symm))
  let α : ZMod q → L := fun a => φ₁ (C (algebraMap (ZMod q) K a))
  have hα_inj : Function.Injective α := fun a b hab =>
    (algebraMap (ZMod q) K).injective (C_injective (hφ₁_inj hab))
  let c₀L : L[X] := φ₂ c₀
  have hc₀L_eq : c₀L = C (φ₁ (f ^ (d' - 1))) * ∏ a ∈ A, (X - C (α a)) ^ e'' a := by
    dsimp [c₀L, c₀, φ₂, f_Z]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Polynomial.map_pow, Polynomial.map_sub, α]
  have hc₀L_ne0 : c₀L ≠ 0 := by
    rw [hc₀L_eq]
    refine mul_ne_zero ?_ ?_
    · rw [C_ne_zero, map_pow]
      exact pow_ne_zero _ hφ₁_f
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hφ₃_inj : Function.Injective φ₃ := IsFractionRing.injective L[X] F₁
  have hc₀F_ne0 : φ₃ c₀L ≠ 0 := fun h => hc₀L_ne0 (hφ₃_inj (h.trans (map_zero φ₃).symm))
  have hrootMult_c₀ : ∀ a ∈ A, c₀L.rootMultiplicity (α a) = e'' a := by
    intro a ha
    rw [hc₀L_eq, rootMultiplicity_C_mul (by rw [map_pow]; exact pow_ne_zero _ hφ₁_f)]
    rw [← Finset.mul_prod_erase A _ ha]
    have h1_ne : (X - C (α a)) ^ e'' a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    have h2_ne : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne), rootMultiplicity_X_sub_C_pow]
    have hzero : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b).rootMultiplicity (α a) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      rw [IsRoot.def, eval_prod] at hroot
      have hne0 : (∏ b ∈ A.erase a, eval (α a) ((X - C (α b)) ^ e'' b)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        rw [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (hα_inj h.symm))
      exact hne0 hroot
    rw [hzero, add_zero]
  obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_gZ : orderOf gZ = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgZ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  let m₁ := (q - 1) / d'
  have hm₁_mul : m₁ * d' = q - 1 := Nat.div_mul_cancel hd'_dvd
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm₁_mul; have := hq.two_le; omega
  let ζ₀ : (ZMod q)ˣ := gZ ^ m₁
  have hord_ζ₀ : orderOf ζ₀ = d' := by
    dsimp [ζ₀]
    rw [orderOf_pow, hord_gZ, ← hm₁_mul, Nat.gcd_eq_right (dvd_mul_right m₁ d'),
      Nat.mul_div_cancel_left _ hm₁_pos]
  let embedKF₁ : K →+* F₁ := φ₃.comp (C.comp (φ₁.comp C))
  have hembed_inj : Function.Injective embedKF₁ :=
    hφ₃_inj.comp (C_injective.comp (hφ₁_inj.comp C_injective))
  let ζF : F₁ := embedKF₁ (algebraMap (ZMod q) K (ζ₀ : ZMod q))
  have hζF_ne0 : ζF ≠ 0 := by
    dsimp [ζF]
    intro h0
    have h1 : algebraMap (ZMod q) K (ζ₀ : ZMod q) = 0 :=
      hembed_inj (h0.trans (map_zero embedKF₁).symm)
    have hz : ((ζ₀ : (ZMod q)ˣ) : ZMod q) = 0 :=
      (algebraMap (ZMod q) K).injective (h1.trans (map_zero (algebraMap (ZMod q) K)).symm)
    exact Units.ne_zero ζ₀ hz
  have hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have hpowZ : embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) : ZMod q)) =
        embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) : ZMod q)) := by
      simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using hs
    have hvalZ : (ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) = (ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) := Units.ext <|
      (algebraMap (ZMod q) K).injective (hembed_inj hpowZ)
    exact Fin.ext ((pow_injOn_Iio_orderOf (x := ζ₀)) (by simp [hord_ζ₀])
      (by simp [hord_ζ₀]) hvalZ)
  have hζF_pow : ζF ^ d' = 1 := by
    have h1 : ζ₀ ^ d' = 1 := by rw [← hord_ζ₀]; exact pow_orderOf_eq_one ζ₀
    have : ((ζ₀ ^ d' : (ZMod q)ˣ) : ZMod q) = 1 := by rw [h1, Units.val_one]
    simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (embedKF₁ ∘ algebraMap (ZMod q) K) this
  by_contra hred
  obtain ⟨m, hm_ge2, hm_dvd_d', y, hy_pow_m⟩ :=
    kummer_div_factor_root_in_base hd'2 hc₀F_ne0 hζF_ne0 hζF_inj hζF_pow hred
  obtain ⟨⟨u_L, v_L⟩, hv_L⟩ := IsLocalization.surj (nonZeroDivisors L[X]) y
  have hv_ne0 : v_L.1 ≠ 0 := nonZeroDivisors.ne_zero v_L.2
  have huv_eq : u_L ^ m = c₀L * v_L.1 ^ m := by
    apply hφ₃_inj
    have h1 : y * φ₃ v_L.1 = φ₃ u_L := hv_L
    calc
      φ₃ (u_L ^ m) = (φ₃ u_L) ^ m := map_pow _ _ _
      _ = (y * φ₃ v_L.1) ^ m := by rw [← h1]
      _ = y ^ m * (φ₃ v_L.1) ^ m := mul_pow _ _ _
      _ = φ₃ c₀L * φ₃ (v_L.1 ^ m) := by rw [hy_pow_m, map_pow]
      _ = φ₃ (c₀L * v_L.1 ^ m) := (map_mul _ _ _).symm
  have hu_ne0 : u_L ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at huv_eq
    exact mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0) huv_eq.symm
  have hrm_pow : ∀ (p : L[X]) (_hp : p ≠ 0) (n : ℕ) (a : L),
      (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
    intro p hp n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
      ring
  have hm_dvd_e : ∀ a ∈ A, m ∣ e'' a := by
    intro a ha
    have hmult := congrArg (fun p : L[X] => p.rootMultiplicity (α a)) huv_eq
    rw [hrm_pow u_L hu_ne0 m,
      rootMultiplicity_mul (mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0)),
      hrm_pow v_L.1 hv_ne0 m, hrootMult_c₀ a ha] at hmult
    have hdiff : m * u_L.rootMultiplicity (α a) = e'' a + m * v_L.1.rootMultiplicity (α a) := hmult
    have h1 : m ∣ m * u_L.rootMultiplicity (α a) := dvd_mul_right _ _
    rw [hdiff] at h1
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp h1
  have hm_dvd_gcd : m ∣ Nat.gcd d' (A.gcd e'') :=
    Nat.dvd_gcd hm_dvd_d' (Finset.dvd_gcd hm_dvd_e)
  rw [hgcd] at hm_dvd_gcd
  have : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hm_dvd_gcd
  omega

lemma circulant_matrix_det_zero_dvd {F : Type*} [Field F] {d' : ℕ} (hd'2 : 2 ≤ d')
    (c₀ : F) (C_val : Fin d' → F) (hC_ne0 : ∃ i, C_val i ≠ 0)
    (u : Fin d' → F) (hu_ne0 : u ≠ 0)
    (hu_mul : (Matrix.of fun r j : Fin d' =>
        if h : (j : ℕ) ≤ (r : ℕ) then C_val ⟨(r : ℕ) - (j : ℕ), by omega⟩
        else c₀ * C_val ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩).mulVec u = 0) :
    ∃ Q_C Q_U : F[X], Q_C ≠ 0 ∧ Q_U ≠ 0 ∧ Q_C.natDegree < d' ∧ Q_U.natDegree < d' ∧
      (X ^ d' - C c₀) ∣ Q_C * Q_U := by
  let M_F : Matrix (Fin d') (Fin d') F := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_val ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_val ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  let Q_C : F[X] := ∑ i : Fin d', C (C_val i) * X ^ (i : ℕ)
  let Q_U : F[X] := ∑ j : Fin d', C (u j) * X ^ (j : ℕ)
  have hQU_ne0 : Q_U ≠ 0 := by
    have hj0 : ∃ j : Fin d', u j ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne0 (funext h0)
    obtain ⟨j₀, hj₀⟩ := hj0
    intro h0
    apply hj₀
    have hc := congrArg (fun p : F[X] => p.coeff (j₀ : ℕ)) h0
    dsimp [Q_U] at hc
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hc
    · simpa using hc
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hQC_ne0 : Q_C ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hC_ne0
    intro h0
    apply hi₀
    have hc := congrArg (fun p : F[X] => p.coeff (i₀ : ℕ)) h0
    dsimp [Q_C] at hc
    rw [coeff_finset_sum', Finset.sum_eq_single i₀] at hc
    · simpa using hc
    · intro i _ hii₀
      have hne : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hii₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hQC_deg : Q_C.natDegree < d' := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun i _ => (natDegree_C_mul_X_pow_le _ _).trans_lt i.2⟩
  have hQU_deg : Q_U.natDegree < d' := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j _ => (natDegree_C_mul_X_pow_le _ _).trans_lt j.2⟩
  let P_W : F[X] := X ^ d' - C c₀
  let Quot : F[X] := ∑ i : Fin d', ∑ j : Fin d',
    if d' ≤ (i : ℕ) + (j : ℕ) then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d') else 0
  have hdvd_PW : P_W ∣ Q_C * Q_U := by
    refine ⟨Quot, ?_⟩
    have hsplit_prod : Q_C * Q_U = P_W * Quot + ∑ j : Fin d', ∑ i : Fin d',
        (if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
        else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) := by
      dsimp [Q_C, Q_U, P_W, Quot]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : (i : ℕ) + (j : ℕ) < d'
      · have hnot : ¬ d' ≤ (i : ℕ) + (j : ℕ) := by omega
        simp only [hlt, hnot, ite_true, ite_false, mul_zero, zero_add]
        rw [map_mul, pow_add]; ring
      · have hge : d' ≤ (i : ℕ) + (j : ℕ) := by omega
        simp only [hlt, hge, ite_true, ite_false]
        have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        calc
          C (C_val i) * X ^ (i : ℕ) * (C (u j) * X ^ (j : ℕ))
            = C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ)) := by
                rw [map_mul, pow_add]; ring
          _ = C (C_val i * u j) * (X ^ d' * X ^ ((i : ℕ) + (j : ℕ) - d')) := by
                conv_lhs => rw [hexp, pow_add]
          _ = (X ^ d' - C c₀) * (C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) +
                C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d') := by
                rw [map_mul (C : F →+* F[X]) (c₀ * C_val i) (u j),
                  map_mul (C : F →+* F[X]) c₀ (C_val i),
                  map_mul (C : F →+* F[X]) (C_val i) (u j)]; ring
    have hrem0 : (∑ j : Fin d', ∑ i : Fin d',
        if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
        else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) = 0 := by
      have hswap : ∀ j : Fin d', (∑ i : Fin d',
          if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
          else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) =
          ∑ r : Fin d', C (M_F r j * u j) * X ^ (r : ℕ) := by
        intro j
        refine (Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_).symm
        dsimp only [finRot, Equiv.coe_fn_symm_mk, M_F, Matrix.of_apply]
        by_cases h1 : (j : ℕ) ≤ (r : ℕ)
        · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
          simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
        · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
          have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
          simp only [h1, dite_false, Fin.val_mk]
          simp only [h2, ite_false, heq, mul_assoc]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hdot : ∑ j : Fin d', M_F r j * u j = 0 := by
        have := congrArg (fun v => v r) hu_mul
        simpa [M_F, Matrix.mulVec, dotProduct] using this
      rw [← Finset.sum_mul, ← map_sum (C : F →+* F[X]), hdot, map_zero, zero_mul]
    rw [hsplit_prod, hrem0, add_zero]
  exact ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩

lemma stepanovPhi_ne_zero {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k) [Fact q.Prime]
    (d' J D_g N : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1)
    (hNd' : N * d' = q ^ (2 * k) - 1)
    (hdeg_lt : d' * (D_g + (d' - 1) * (∏ a ∈ A, (X - C (algebraMap (ZMod q) (GaloisField q (2 * k)) a)) ^ e'' a).natDegree) <
      q ^ (2 * k))
    (g : Fin d' → Fin J → (GaloisField q (2 * k))[X])
    (hg_ne0 : ∃ i j, g i j ≠ 0) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    stepanovPhi d' J (q ^ (2 * k)) N
      (∏ a ∈ A, (X - C (algebraMap (ZMod q) (GaloisField q (2 * k)) a)) ^ e'' a) g ≠ 0 := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
  let E := f.natDegree
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  let B : Fin d' → (K[X])[X] := fun i => ∑ j : Fin J, C (g i j) * X ^ (j : ℕ)
  let C_poly : Fin d' → (K[X])[X] := fun i => B i * C (f ^ (d' - 1 - (i : ℕ)))
  let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C (algebraMap (ZMod q) K a))) ^ e'' a
  let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
  let M' : Matrix (Fin d') (Fin d') (K[X])[X] := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  have hB_deg : ∀ i : Fin d', degX (B i) ≤ D_g - 1 := by
    intro i
    refine (degX_sum_le Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (degX_mul_le _ _).trans ?_
    rw [degX_C, degX_X_pow, add_zero]
    have := hg_deg i j
    omega
  have hC_deg : ∀ i : Fin d', degX (C_poly i) + (i : ℕ) * E ≤ D_g + (d' - 1) * E := by
    intro i
    dsimp [C_poly]
    have h1 := degX_mul_le (B i) (C (f ^ (d' - 1 - (i : ℕ))))
    rw [degX_C] at h1
    have h2 : (f ^ (d' - 1 - (i : ℕ))).natDegree ≤ (d' - 1 - (i : ℕ)) * E := natDegree_pow_le
    have h3 := hB_deg i
    have hi : (i : ℕ) ≤ d' - 1 := by omega
    have hD_g : 0 < D_g := by obtain ⟨i₀, j₀, _⟩ := hg_ne0; have := hg_deg i₀ j₀; omega
    calc
      degX (B i * C (f ^ (d' - 1 - (i : ℕ)))) + (i : ℕ) * E
        ≤ (D_g - 1 + (d' - 1 - (i : ℕ)) * E) + (i : ℕ) * E := by gcongr; exact h1.trans (Nat.add_le_add h3 h2)
      _ = (D_g - 1) + ((d' - 1 - (i : ℕ)) + (i : ℕ)) * E := by ring
      _ = (D_g - 1) + (d' - 1) * E := by rw [Nat.sub_add_cancel hi]
      _ ≤ D_g + (d' - 1) * E := by omega
  have hdegX_fZ : degX f_Z = 0 := by
    dsimp [f_Z]
    have hle := degX_prod_le A fun a => (X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a
    have hterm : ∀ a ∈ A, degX ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a) = 0 := by
      intro a _
      induction e'' a with
      | zero => rw [pow_zero, ← C_1, degX_C, natDegree_one]
      | succ n ih =>
        rw [pow_succ]
        have := degX_mul_le ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ n)
          (X - C (C (algebraMap (ZMod q) K a)))
        rw [ih, degX_X_sub_C] at this
        omega
    have hsum0 : ∑ a ∈ A, degX ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a) = 0 :=
      Finset.sum_eq_zero fun a ha => hterm a ha
    omega
  have hc₀_deg : degX c₀ ≤ (d' - 1) * E := by
    dsimp [c₀]
    have h1 := degX_mul_le (C (f ^ (d' - 1))) f_Z
    rw [degX_C, hdegX_fZ, add_zero] at h1
    exact h1.trans natDegree_pow_le
  have hM'_deg : ∀ r j : Fin d', degX (M' r j) + (r : ℕ) * E ≤ D_g + (d' - 1) * E + (j : ℕ) * E := by
    intro r j
    dsimp [M']
    split_ifs with hjr
    · let idx : Fin d' := ⟨(r : ℕ) - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have hidx : (idx : ℕ) + (j : ℕ) = (r : ℕ) := by dsimp [idx]; omega
      calc
        degX (C_poly idx) + (r : ℕ) * E
          = degX (C_poly idx) + (idx : ℕ) * E + (j : ℕ) * E := by rw [← hidx]; ring
        _ ≤ D_g + (d' - 1) * E + (j : ℕ) * E := Nat.add_le_add_right hi _
    · let idx : Fin d' := ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have h1 := degX_mul_le c₀ (C_poly idx)
      have hC_sub : degX (C_poly idx) ≤ D_g + (d' - 1) * E - (idx : ℕ) * E := by omega
      have hmul : degX c₀ + degX (C_poly idx) + (r : ℕ) * E ≤
          ((d' - 1) * E) + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E := by gcongr
      have hfin : (d' - 1) * E + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E ≤
          D_g + (d' - 1) * E + (j : ℕ) * E := by
        have hidx_eq : (idx : ℕ) + (j : ℕ) = (r : ℕ) + d' := by dsimp [idx]; omega
        have hle_i : (idx : ℕ) * E ≤ (d' - 1) * E := Nat.mul_le_mul_right E (by omega)
        have hsum1 : (d' - 1) * E + (r : ℕ) * E + E = (idx : ℕ) * E + (j : ℕ) * E := by
          calc
            (d' - 1) * E + (r : ℕ) * E + E = ((d' - 1) + 1 + (r : ℕ)) * E := by ring
            _ = ((r : ℕ) + d') * E := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d'), add_comm]
            _ = ((idx : ℕ) + (j : ℕ)) * E := by rw [← hidx_eq]
            _ = (idx : ℕ) * E + (j : ℕ) * E := by ring
        omega
      exact (Nat.add_le_add_right h1 _).trans (hmul.trans hfin)
  have hdet_deg : degX M'.det < Q := by
    rw [Matrix.det_apply]
    refine (degX_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (pow_pos hq.pos (2 * k))]
    intro σ _
    refine (degX_smul_int _ _).trans_lt ?_
    have hprod_le : degX (∏ r : Fin d', M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by
      have h1 := degX_prod_le (Finset.univ : Finset (Fin d')) fun r => M' (σ r) r
      have h2 : ∑ r : Fin d', (degX (M' (σ r) r) + (σ r : ℕ) * E) ≤
          ∑ r : Fin d', (D_g + (d' - 1) * E + (r : ℕ) * E) :=
        Finset.sum_le_sum fun r _ => hM'_deg (σ r) r
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      have hperm : ∑ r : Fin d', ((σ r : ℕ) * E) = ∑ r : Fin d', ((r : ℕ) * E) :=
        Equiv.sum_comp σ (fun r : Fin d' => (r : ℕ) * E)
      rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have hsum_deg : ∑ r : Fin d', degX (M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by omega
      exact h1.trans hsum_deg
    exact hprod_le.trans_lt hdeg_lt
  intro hPhi0
  have hev_c₀ : evQ Q c₀ = (f * f ^ N) ^ d' := by
    dsimp [c₀]
    rw [map_mul]
    have h1 : evQ Q (C (f ^ (d' - 1))) = f ^ (d' - 1) := by simp [evQ]
    have h2 : evQ Q f_Z = f ^ Q := by
      have hcomp : evQ Q f_Z = f.comp (X ^ Q) := by
        dsimp [f_Z, f]
        rw [map_prod, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [map_pow, map_sub, pow_comp, sub_comp]
        simp [evQ, coe_eval₂RingHom]
      rw [hcomp]
      exact (poly_pow_Q_eq_comp hq hk A e'').symm
    rw [h1, h2, ← pow_add]
    have hexp : (d' - 1) + Q = (1 + N) * d' := by
      have hQ1 : 1 ≤ Q := Nat.one_le_pow (2 * k) q hq.pos
      have hmul : (1 + N) * d' = d' + N * d' := by ring
      omega
    rw [hexp, mul_comm (1 + N) d', pow_mul, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm d' N, pow_mul]
  let w : K[X] := f * f ^ N
  have hw_pow : w ^ d' = evQ Q c₀ := hev_c₀.symm
  have hlin : ∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) = 0 := by
    have hterm : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) =
        f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
      intro i
      dsimp [C_poly, B, w]
      rw [map_mul, map_sum]
      have hC : evQ Q (C (f ^ (d' - 1 - (i : ℕ)))) = f ^ (d' - 1 - (i : ℕ)) := by
        simp [evQ, coe_eval₂RingHom]
      have hterm_j : ∀ j : Fin J, evQ Q (C (g i j) * X ^ (j : ℕ)) = g i j * X ^ ((j : ℕ) * Q) := by
        intro j
        rw [map_mul, map_pow]
        simp [evQ, coe_eval₂RingHom, ← pow_mul, mul_comm Q (j : ℕ)]
      simp_rw [hterm_j, hC]
      rw [mul_pow, ← pow_mul f N (i : ℕ), mul_comm N (i : ℕ)]
      have hi_le : (i : ℕ) ≤ d' - 1 := by omega
      calc
        (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ (d' - 1 - (i : ℕ)) *
            (f ^ (i : ℕ) * f ^ ((i : ℕ) * N))
          = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              ((f ^ (d' - 1 - (i : ℕ)) * f ^ (i : ℕ)) * f ^ ((i : ℕ) * N)) := by ring
        _ = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              (f ^ (d' - 1) * f ^ ((i : ℕ) * N)) := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
        _ = f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hPhi_rew : (∑ i : Fin d', (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) =
        stepanovPhi d' J Q N f g := by
      unfold stepanovPhi
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hPhi_rew, hPhi0, mul_zero]
  let v : Fin d' → K[X] := fun r => w ^ (r : ℕ)
  have hM'_ev_v : ((evQ Q).mapMatrix M'.transpose).mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.zero_apply, v]
    have hmul_j : (∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ)) * w ^ (j : ℕ) = 0 := by
      rw [hlin, zero_mul]
    rw [Finset.sum_mul] at hmul_j
    let termFn : Fin d' → K[X] := fun i =>
      if (i : ℕ) + (j : ℕ) < d' then evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ))
      else evQ Q c₀ * evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ) - d')
    have hterm_eq : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) * w ^ (j : ℕ) = termFn i := by
      intro i
      dsimp [termFn]
      split_ifs with hlt
      · rw [mul_assoc, ← pow_add]
      · have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        conv_lhs => rw [mul_assoc, ← pow_add, hexp, pow_add, hw_pow]
        ring
    simp_rw [hterm_eq] at hmul_j
    have hsum_rot : ∑ r : Fin d', evQ Q (M' r j) * w ^ (r : ℕ) = ∑ i : Fin d', termFn i := by
      refine Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_
      dsimp only [finRot, Equiv.coe_fn_symm_mk, M', Matrix.of_apply, termFn]
      by_cases h1 : (j : ℕ) ≤ (r : ℕ)
      · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
        simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
      · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
        have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
        simp only [h1, dite_false, Fin.val_mk]
        simp only [h2, ite_false, heq, map_mul, mul_assoc]
    rw [hsum_rot, hmul_j]
  have hdet_ev0 : evQ Q M'.det = 0 := by
    have hdetT : ((evQ Q).mapMatrix M'.transpose).det = 0 := by
      have hadj := Matrix.adjugate_mul ((evQ Q).mapMatrix M'.transpose)
      have hmul := congrArg (fun M => (M.mulVec v) ⟨0, by omega⟩) hadj
      rw [← Matrix.mulVec_mulVec, hM'_ev_v, Matrix.mulVec_zero, Pi.zero_apply] at hmul
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, v, pow_zero,
        mul_one] using hmul.symm
    have hmap_det : ((evQ Q).mapMatrix M'.transpose).det = evQ Q M'.det := by
      rw [← RingHom.map_det, Matrix.det_transpose]
    exact hmap_det.symm.trans hdetT
  have hH0 : M'.det = 0 := evQ_eq_zero_imp (pow_pos hq.pos (2 * k)) hdet_deg hdet_ev0
  let L := FractionRing K[X]
  let F₁ := FractionRing L[X]
  let φ₁ : K[X] →+* L := algebraMap K[X] L
  let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
  let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
  let φ : (K[X])[X] →+* F₁ := φ₃.comp φ₂
  have hdet_F₁ : (φ.mapMatrix M').det = 0 := by
    rw [← RingHom.map_det, hH0, map_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_F₁
  obtain ⟨u, hu_ne0, hu_mul⟩ := hdet_F₁
  have hC_ne0 : ∃ i : Fin d', φ (C_poly i) ≠ 0 := by
    obtain ⟨i₀, j₀, hg_ne⟩ := hg_ne0
    have hφ_inj : Function.Injective φ := (IsFractionRing.injective L[X] F₁).comp
      (Polynomial.map_injective φ₁ (IsFractionRing.injective K[X] L))
    refine ⟨i₀, fun h0 => ?_⟩
    have hC0 : C_poly i₀ = 0 := hφ_inj (h0.trans (map_zero φ).symm)
    have hB0 : B i₀ = 0 := by
      dsimp [C_poly] at hC0
      have hfpow : (C (f ^ (d' - 1 - (i₀ : ℕ))) : (K[X])[X]) ≠ 0 := by
        rw [C_ne_zero]; exact pow_ne_zero _ hf_ne0
      exact (mul_eq_zero.mp hC0).resolve_right hfpow
    have hcoeff := congrArg (fun p : (K[X])[X] => p.coeff (j₀ : ℕ)) hB0
    dsimp [B] at hcoeff
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ite_true] at hcoeff
      exact hg_ne hcoeff
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hM_eq : φ.mapMatrix M' = Matrix.of fun r j : Fin d' =>
      if h : (j : ℕ) ≤ (r : ℕ) then φ (C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩)
      else φ c₀ * φ (C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩) := by
    ext r j
    dsimp [M']
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_true]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_false, map_mul]
  rw [hM_eq] at hu_mul
  obtain ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩ :=
    circulant_matrix_det_zero_dvd hd'2 (φ c₀) (fun i => φ (C_poly i)) hC_ne0 u hu_ne0 hu_mul
  have hPW_irr : Irreducible ((X : F₁[X]) ^ d' - C (φ c₀)) :=
    poly_W_pow_sub_C_irreducible hq hk d' hd'2 hd'_dvd A e'' hgcd
  have hPW_prime : Prime ((X : F₁[X]) ^ d' - C (φ c₀)) := hPW_irr.prime
  rcases hPW_prime.dvd_or_dvd hdvd_PW with hdiv1 | hdiv2
  · have hle := natDegree_le_of_dvd hdiv1 hQC_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega
  · have hle := natDegree_le_of_dvd hdiv2 hQU_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega

end NormMatrixNonvanishing

section RootCountingAndMain

lemma dvd_pow_of_hasseDeriv_eq_zero {K : Type*} [Field K] {Φ : K[X]} {x : K} {M : ℕ}
    (hderiv : ∀ b < M, (hasseDeriv b Φ).eval x = 0) :
    (X - C x) ^ M ∣ Φ := by
  have hcomp : Polynomial.X ^ M ∣ taylor x Φ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro b hb
    rw [taylor_coeff]
    exact hderiv b hb
  rcases hcomp with ⟨q, hq⟩
  have hid := congrArg (fun p : K[X] => p.comp (X - C x)) hq
  have hL : (taylor x Φ).comp (X - C x) = Φ := by
    dsimp [taylor]
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hL, mul_comp, pow_comp, X_comp] at hid
  exact ⟨q.comp (X - C x), hid⟩

lemma stepanov_param_ineqs {E d' R : ℕ} (hd'2 : 2 ≤ d')
    (hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R) :
    0 < (R * R) / (4 * d' * (E + 2)) ∧
    0 < R / d' + 8 * (E + 2) ^ 2 * d' ∧
    R * ((R * R) / (4 * d' * (E + 2)) + R * E + (R / d' + 8 * (E + 2) ^ 2 * d')) <
      d' * (R / d' + 8 * (E + 2) ^ 2 * d') * ((R * R) / (4 * d' * (E + 2))) ∧
    d' * ((R * R) / (4 * d' * (E + 2)) + (d' - 1) * E) < R * R := by
  set Q := R * R
  set K₁ := 8 * (E + 2) ^ 2 * d'
  set J := R / d' + K₁
  set D_g := Q / (4 * d' * (E + 2))
  have hE2_le : E + 2 ≤ (E + 2) ^ 2 := by
    calc E + 2 = (E + 2) * 1 := (mul_one _).symm
      _ ≤ (E + 2) * (E + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (E + 2) ^ 2 := (sq _).symm
  have hd_le : d' ≤ d' ^ 2 := by
    calc d' = d' * 1 := (mul_one _).symm
      _ ≤ d' * d' := Nat.mul_le_mul_left _ (by omega)
      _ = d' ^ 2 := (sq _).symm
  have hE2_ge4 : 4 ≤ (E + 2) ^ 2 := by
    have : 2 * 2 ≤ (E + 2) * (E + 2) := Nat.mul_le_mul (by omega) (by omega)
    simpa [sq] using this
  have hd_ge4 : 4 ≤ d' ^ 2 := by
    have : 2 * 2 ≤ d' * d' := Nat.mul_le_mul hd'2 hd'2
    simpa [sq] using this
  have hR_ge1600 : 1600 ≤ R := by
    have h1 : 100 * 4 * 4 ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    omega
  have hR_le_Q : R ≤ Q := by
    change R ≤ R * R
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * R := Nat.mul_le_mul_left R (by omega)
  have h100_le_R : 100 * (E + 2) * d' ≤ R := by
    have h1 : 100 * (E + 2) * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    exact h1.trans hR_big
  have h8_le_R : 8 * d' * (E + 2) ≤ R := by
    have h1 : 8 * d' * (E + 2) = 8 * (E + 2) * d' := by ring
    have h2 : 8 * (E + 2) * d' ≤ 100 * (E + 2) * d' := by gcongr; norm_num
    exact (h1.le.trans h2).trans h100_le_R
  have h4_le_Q : 4 * d' * (E + 2) ≤ Q := by
    have : 4 * d' * (E + 2) ≤ 8 * d' * (E + 2) := by
      have : 4 * (d' * (E + 2)) ≤ 8 * (d' * (E + 2)) := Nat.mul_le_mul_right _ (by norm_num)
      linarith
    exact (this.trans h8_le_R).trans hR_le_Q
  have hD_g_pos : 0 < D_g := Nat.div_pos h4_le_Q (by positivity)
  have hK₁_pos : 0 < K₁ := by positivity
  have hJ_pos : 0 < J := Nat.add_pos_right _ hK₁_pos
  have hdim_lt : R * (D_g + R * E + J) < d' * J * D_g := by
    have h1 : R < d' * (R / d') + d' := by
      have hdm := Nat.div_add_mod R d'
      have hmod := Nat.mod_lt R (by omega : 0 < d')
      omega
    have hdK1 : d' * K₁ = 8 * ((E + 2) ^ 2 * d' ^ 2) := by
      change d' * (8 * (E + 2) ^ 2 * d') = _; ring
    have hd_le_big : d' ≤ (E + 2) ^ 2 * d' ^ 2 := by
      calc d' = 1 * d' := (one_mul d').symm
        _ ≤ (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul (by omega) hd_le
    have hK₁_d' : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * K₁ - d' := by
      have h7 : 7 * (E + 2) ^ 2 * d' ^ 2 = 7 * ((E + 2) ^ 2 * d' ^ 2) := by ring
      omega
    have hdJ_eq : d' * J = d' * (R / d') + d' * K₁ := Nat.mul_add d' (R / d') K₁
    have hdJM : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * J - R := by omega
    have hQ_div : Q ≤ 4 * d' * (E + 2) * D_g + 4 * d' * (E + 2) := by
      have hdm := Nat.div_add_mod Q (4 * d' * (E + 2))
      have hmod := Nat.mod_lt Q (by positivity : 0 < 4 * d' * (E + 2))
      change 4 * d' * (E + 2) * D_g + Q % (4 * d' * (E + 2)) = Q at hdm
      omega
    have h8_le_Q : 8 * d' * (E + 2) ≤ Q := h8_le_R.trans hR_le_Q
    have hD_g_lb : Q / 2 ≤ 4 * d' * (E + 2) * D_g := by
      have h2 : 2 * (4 * d' * (E + 2)) = 8 * d' * (E + 2) := by ring
      omega
    have hJ_le : J ≤ R := by
      have h1' : R / d' ≤ R / 2 := Nat.div_le_div_left hd'2 (by omega)
      have h2' : 8 * K₁ ≤ R := by
        have hmul : 8 * K₁ = 64 * (E + 2) ^ 2 * d' := by change 8 * (8 * (E + 2) ^ 2 * d') = _; ring
        have hle : 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
          calc 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' := by gcongr; norm_num
            _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul_left _ hd_le
        exact (hmul.le.trans hle).trans hR_big
      omega
    have hLHS : R * (R * E + J) ≤ (E + 2) * Q := by
      calc
        R * (R * E + J) ≤ R * (R * E + R) := by gcongr
        _ = (E + 1) * Q := by change _ = (E + 1) * (R * R); ring
        _ ≤ (E + 2) * Q := Nat.mul_le_mul_right Q (by omega)
    have hRHS : (E + 2) * Q < (d' * J - R) * D_g := by
      have hmul1 : 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) =
          4 * (7 * (E + 2) ^ 2 * d' ^ 2 * D_g) := by ring
      have hQ_ge16 : 16 ≤ Q := (by norm_num : 16 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      have h4Q_lt : 4 * Q < 14 * (Q / 2) := by omega
      have h14_le : 14 * (Q / 2) ≤ 7 * d' * (Q / 2) := by
        have : 14 ≤ 7 * d' := by omega
        exact Nat.mul_le_mul_right (Q / 2) this
      have hmul2 : (E + 2) * Q * 4 < 7 * (E + 2) * d' * (Q / 2) := by
        have hL : (E + 2) * Q * 4 = (E + 2) * (4 * Q) := by ring
        have hR : 7 * (E + 2) * d' * (Q / 2) = (E + 2) * (7 * d' * (Q / 2)) := by ring
        rw [hL, hR]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h4Q_lt h14_le) (by omega)
      have hmul3 : 7 * (E + 2) * d' * (Q / 2) ≤ 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) :=
        Nat.mul_le_mul_left _ hD_g_lb
      have hmul4 : 7 * (E + 2) ^ 2 * d' ^ 2 * D_g ≤ (d' * J - R) * D_g :=
        Nat.mul_le_mul_right D_g hdJM
      omega
    have hR_le_dJ : R ≤ d' * J := by
      have hd_le_dK : d' ≤ d' * K₁ := Nat.le_mul_of_pos_right d' hK₁_pos
      omega
    have hsub_mul : (d' * J - R) * D_g = d' * J * D_g - R * D_g := Nat.sub_mul _ _ _
    have hRD_le : R * D_g ≤ d' * J * D_g := Nat.mul_le_mul_right D_g hR_le_dJ
    have hdist : R * (D_g + R * E + J) = R * D_g + R * (R * E + J) := by ring
    omega
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    have h1 : d' * D_g ≤ Q / 4 := by
      have hmul_le : (4 * d' * (E + 2)) * D_g ≤ Q := Nat.mul_div_le Q _
      have h4_le : 4 * (d' * D_g) ≤ (4 * d' * (E + 2)) * D_g := by
        have h1' : 4 * (d' * D_g) = (4 * d' * 1) * D_g := by ring
        rw [h1']
        exact Nat.mul_le_mul_right D_g (Nat.mul_le_mul_left (4 * d') (by omega))
      omega
    have h2 : d' * ((d' - 1) * E) ≤ R := by
      have hle1 : d' * ((d' - 1) * E) ≤ d' ^ 2 * (E + 2) := by
        have ha : (d' - 1) * E ≤ d' * (E + 2) := Nat.mul_le_mul (Nat.sub_le d' 1) (by omega)
        calc d' * ((d' - 1) * E) ≤ d' * (d' * (E + 2)) := Nat.mul_le_mul_left d' ha
          _ = d' ^ 2 * (E + 2) := by ring
      have hle2 : d' ^ 2 * (E + 2) ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
        calc d' ^ 2 * (E + 2) = 1 * (E + 2) * d' ^ 2 := by ring
          _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr; norm_num
      exact (hle1.trans hle2).trans hR_big
    have hR_le_half : R ≤ Q / 2 := by
      have h2R : 2 * R ≤ Q := by
        change 2 * R ≤ R * R
        exact Nat.mul_le_mul_right R (by omega)
      omega
    have hdist : d' * (D_g + (d' - 1) * E) = d' * D_g + d' * ((d' - 1) * E) := by ring
    have hQ4 : Q / 4 + Q / 2 < Q := by
      have : 4 ≤ Q := (by norm_num : 4 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      omega
    omega
  exact ⟨hD_g_pos, hJ_pos, hdim_lt, hdeg_lt⟩

lemma stepanov_final_real_bound {Q R d' D_g N E J K₁ Sc Acard : ℕ}
    (hQ_eq : Q = R * R) (hd'2 : 2 ≤ d') (hR1 : 1 ≤ R) (hE_le : E ≤ Acard * d')
    (hK₁ : K₁ = 8 * (E + 2) ^ 2 * d') (hJ : J = R / d' + K₁)
    (hD_le_Q : D_g ≤ Q) (hNd' : N * d' = Q - 1)
    (hM_mul_le : R * Sc ≤ D_g + (d' - 1) * N * E + (J - 1) * Q) :
    (Sc : ℝ) ≤ (Q : ℝ) / (d' : ℝ) +
      ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ) := by
  have hQ_R : (Q : ℝ) = (R : ℝ) ^ 2 := by
    rw [hQ_eq]; push_cast; ring
  have hM_mulR : (R : ℝ) * (Sc : ℝ) ≤
      (D_g : ℝ) + ((d' - 1) * N * E : ℕ) + ((J - 1) * Q : ℕ) := by
    exact_mod_cast hM_mul_le
  have hD_le : (D_g : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : (D_g : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hD_le_Q
    linarith
  have hN_le : (((d' - 1) * N * E : ℕ) : ℝ) ≤ (E : ℝ) * (R : ℝ) ^ 2 := by
    have h1 : (d' - 1) * N ≤ Q := by
      calc (d' - 1) * N ≤ d' * N := Nat.mul_le_mul_right N (by omega)
        _ = N * d' := mul_comm _ _
        _ ≤ Q := by rw [hNd']; omega
    have h2 : (((d' - 1) * N * E : ℕ) : ℝ) ≤ (Q : ℝ) * (E : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right E h1
    nlinarith
  have hJ_le : (((J - 1) * Q : ℕ) : ℝ) ≤
      (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2 := by
    have h1 : J - 1 ≤ R / d' + K₁ := by omega
    have h2 : (((J - 1 : ℕ) : ℝ)) ≤ ((R / d' : ℕ) : ℝ) + (K₁ : ℝ) := by exact_mod_cast h1
    have hd'_posR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
    have hdiv_le : ((R / d' : ℕ) : ℝ) ≤ (R : ℝ) / (d' : ℝ) := by
      rw [le_div_iff₀ hd'_posR]
      exact_mod_cast Nat.div_mul_le_self R d'
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    calc
      (((J - 1) * Q : ℕ) : ℝ) = ((J - 1 : ℕ) : ℝ) * (Q : ℝ) := by push_cast; ring
      _ ≤ ((R : ℝ) / (d' : ℝ) + (K₁ : ℝ)) * (Q : ℝ) := by gcongr; linarith
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (Q : ℝ) := by ring
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2 := by rw [hQ_R]
  have hK_le : (K₁ : ℝ) + (E : ℝ) + 1 ≤
      ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) := by
    have hK1_le : K₁ ≤ 8 * (Acard * d' + 2) ^ 2 * d' := by rw [hK₁]; gcongr
    have : K₁ + E + 1 ≤ 8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 := by omega
    exact_mod_cast this
  have hS_bound : (R : ℝ) * (Sc : ℝ) ≤
      (R : ℝ) * ((Q : ℝ) / (d' : ℝ) +
        ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ)) := by
    calc
      (R : ℝ) * (Sc : ℝ)
        ≤ (D_g : ℝ) + ((d' - 1) * N * E : ℕ) + ((J - 1) * Q : ℕ) := hM_mulR
      _ ≤ (R : ℝ) ^ 2 + (E : ℝ) * (R : ℝ) ^ 2 +
            ((R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2) := by linarith
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + ((K₁ : ℝ) + (E : ℝ) + 1) * (R : ℝ) ^ 2 := by ring
      _ ≤ (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) +
            ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ) ^ 2 := by gcongr
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ) +
            ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ)) := by ring
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  exact le_of_mul_le_mul_left hS_bound hR_posR

lemma coset_card_upper_of_stepanov {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (ZMod q)) (e'' : ZMod q → ℕ)
    (he''_le : ∀ a ∈ A, e'' a ≤ orderOf χ')
    (hgcd : Nat.gcd (orderOf χ') (A.gcd e'') = 1)
    (hk_big : 100 * (A.card * orderOf χ' + 2) ^ 2 * (orderOf χ') ^ 2 ≤ q ^ k)
    (c : GaloisField q (2 * k)) :
    ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
      (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ^
        ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
      (q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ) +
        (8 * (A.card * orderOf χ' + 2) ^ 2 * orderOf χ' + A.card * orderOf χ' + 2 : ℕ) *
          (q : ℝ) ^ k := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let R := q ^ k
  let d' := orderOf χ'
  let N := (Q - 1) / d'
  let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
  let E := f.natDegree
  have hE_le : E ≤ A.card * d' := by
    dsimp [E, f]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ a ∈ A, ((X - C (algebraMap (ZMod q) K a) : K[X]) ^ e'' a).natDegree
        ≤ ∑ a ∈ A, e'' a := Finset.sum_le_sum fun a _ =>
            (natDegree_pow_le).trans (by simp)
      _ ≤ ∑ _a ∈ A, d' := Finset.sum_le_sum fun a ha => he''_le a ha
      _ = A.card * d' := by simp
  have hQ_eq : Q = R * R := by dsimp [Q, R]; rw [two_mul, pow_add]
  have hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R := by
    have hE' : E + 2 ≤ A.card * d' + 2 := by omega
    calc
      100 * (E + 2) ^ 2 * d' ^ 2 ≤ 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 := by gcongr
      _ ≤ R := hk_big
  let M := R
  let K₁ := 8 * (E + 2) ^ 2 * d'
  let J := M / d' + K₁
  let D_g := Q / (4 * d' * (E + 2))
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd.trans (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow k q hq.pos
  have hparams := stepanov_param_ineqs (E := E) (d' := d') (R := R) hd'2 hR_big
  have hD_g_pos : 0 < D_g := by dsimp [D_g]; rw [hQ_eq]; exact hparams.1
  have hJ_pos : 0 < J := hparams.2.1
  have hdim_lt : M * (D_g + M * E + J) < d' * J * D_g := by
    dsimp [D_g, M, J, K₁]; rw [hQ_eq]; exact hparams.2.2.1
  obtain ⟨g, hg_ne0, hg_deg, hg_zero⟩ :=
    exists_nonzero_stepanov_coeff hd'2 hM_ge1 hD_g_pos hJ_pos f c hdim_lt
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    dsimp [D_g]; rw [hQ_eq]; exact hparams.2.2.2
  have hPhi_ne0 : stepanovPhi d' J Q N f g ≠ 0 :=
    stepanovPhi_ne_zero hq hk d' J D_g N hd'2 hd'_dvd A e'' hgcd hNd' hdeg_lt g hg_ne0 hg_deg
  have hcharK : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
  have hQ_pow : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m := ⟨2 * k, by omega, rfl⟩
  have hMN : M ≤ N := by
    have hq_ge3 : 3 ≤ q := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
      omega
    have hq_le_R : q ≤ R := Nat.le_self_pow (by omega) q
    have hd'_lt_R : d' ≤ R - 1 := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
      omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [hQ_eq]
    have hRd : R * d' ≤ R * (R - 1) := Nat.mul_le_mul_left R hd'_lt_R
    have hR1 : R * (R - 1) = R * R - R := Nat.mul_sub_one R R
    dsimp [M]
    omega
  let S_c := Finset.univ.filter fun x : K => f.eval x ≠ 0 ∧ (f.eval x) ^ N = c
  have hS_eq : S_c = Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a) ^ ((q ^ (2 * k) - 1) / orderOf χ') = c := by
    ext x
    simp [S_c, f, N, Q, d', eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  rw [← hS_eq]
  let Φ := stepanovPhi d' J Q N f g
  have hroot_mult : ∀ x ∈ S_c, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hfx_ne0 : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hfc : (f.eval x) ^ N = c := (Finset.mem_filter.mp hx).2.2
    have hxQ : x ^ Q = x := by
      have hc : Fintype.card K = Q := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2 * k) (by omega)
      rw [← hc]
      exact FiniteField.pow_card x
    have hderiv0 : ∀ b < M, (hasseDeriv b Φ).eval x = 0 := by
      intro b hb
      have hMQ : M < Q := by
        have h2R : 2 ≤ R := hq.two_le.trans (Nat.le_self_pow (by omega) q)
        have hlt : R * 1 < R * R := Nat.mul_lt_mul_of_pos_left (by omega) hM_ge1
        dsimp [M]; rw [hQ_eq]; omega
      have hid := stepanovP_eval_eq q hQ_pow (hb.trans hMQ) (hb.le.trans hMN) f c g hxQ hfc
      rw [hg_zero b hb, eval_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero b hfx_ne0)
    have hdvd_M : (X - C x) ^ M ∣ Φ := dvd_pow_of_hasseDeriv_eq_zero hderiv0
    exact (le_rootMultiplicity_iff hPhi_ne0).mpr hdvd_M
  have hsum_mult : M * S_c.card ≤ Φ.roots.card := by
    have hcount_le : ∀ (m : Multiset K) (T : Finset K), ∑ x ∈ T, m.count x ≤ m.card := by
      intro m T
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        rw [Multiset.card_cons]
        have hsplit : ∑ x ∈ T, (a ::ₘ m).count x =
            (if a ∈ T then 1 else 0) + ∑ x ∈ T, m.count x := by
          have hterm : ∀ x ∈ T, (a ::ₘ m).count x =
              (if x = a then 1 else 0) + m.count x := by
            intro x _
            by_cases hxa : x = a
            · subst hxa; simp [Multiset.count_cons_self]; omega
            · simp [Multiset.count_cons_of_ne hxa, hxa]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsplit]
        split_ifs <;> omega
    calc
      M * S_c.card = ∑ _x ∈ S_c, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S_c, Φ.rootMultiplicity x := Finset.sum_le_sum fun x hx => hroot_mult x hx
      _ = ∑ x ∈ S_c, Φ.roots.count x := by simp [Polynomial.count_roots]
      _ ≤ Φ.roots.card := hcount_le Φ.roots S_c
  have hPhi_deg : Φ.natDegree ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by
    unfold Φ stepanovPhi
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    have hg1 : (g i j).natDegree ≤ D_g := (hg_deg i j).le
    have hf1 : (f ^ ((i : ℕ) * N)).natDegree ≤ (d' - 1) * N * E := by
      refine natDegree_pow_le.trans ?_
      have hi : (i : ℕ) ≤ d' - 1 := by omega
      exact Nat.mul_le_mul_right E (Nat.mul_le_mul_right N hi)
    have hx1 : ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree ≤ (J - 1) * Q := by
      refine (natDegree_X_pow_le _).trans ?_
      have hj : (j : ℕ) ≤ J - 1 := by omega
      exact Nat.mul_le_mul_right Q hj
    calc
      (g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)).natDegree
        ≤ (g i j * f ^ ((i : ℕ) * N)).natDegree + ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
            natDegree_mul_le
      _ ≤ (g i j).natDegree + (f ^ ((i : ℕ) * N)).natDegree +
            ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by gcongr
  have hM_mul_le : R * S_c.card ≤ D_g + (d' - 1) * N * E + (J - 1) * Q :=
    hsum_mult.trans ((Polynomial.card_roots' Φ).trans hPhi_deg)
  simpa [Q, R, d', Nat.cast_pow] using
    stepanov_final_real_bound hQ_eq hd'2 hM_ge1 hE_le rfl rfl (Nat.div_le_self Q _) hNd' hM_mul_le

theorem weil_poly_char_sum {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {A : Finset (ZMod q)} (hA : A.Nonempty)
    (e : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ ∣ e a)) :
    ‖∑ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤
      ((A.card : ℝ) - 1) * Real.sqrt (q : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨χ', e'', hd'2, hd'_dvd, he''_le, hgcd, hnot'', hχ_eq⟩ :=
    reduce_char_and_exp hq hχ hA e hnot
  have hrew : (∑ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a)) =
      ∑ x : ZMod q, χ' (∏ a ∈ A, (x - a) ^ e'' a) :=
    Finset.sum_congr rfl fun x _ => hχ_eq x
  rw [hrew]
  refine norm_charSum_le_of_even_power_bound hq χ' A hA e'' hnot'' ?_
  let d' := orderOf χ'
  let k₀ := max 1 (100 * (A.card * d' + 2) ^ 2 * d' ^ 2)
  let C₀ : ℝ := ((8 * (A.card * d' + 2) ^ 2 * d' + A.card * d' + 2 : ℕ) : ℝ)
  let C : ℝ := (d' : ℝ) ^ 2 * C₀ + (d' : ℝ) * (A.card : ℝ)
  refine ⟨k₀, C, by positivity, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk_big : 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 ≤ q ^ k := by
    have h1 : 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 ≤ k := (le_max_right 1 _).trans hk
    have h2 : k < 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2)
    have h3 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
    omega
  exact galoisCharSum_le_of_coset_upper hq hk1 χ' hd'2 hd'_dvd A e'' C₀ (by positivity)
    (fun c _ => coset_card_upper_of_stepanov hq hk1 χ' hd'2 hd'_dvd A e'' he''_le hgcd hk_big c)

end RootCountingAndMain

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
