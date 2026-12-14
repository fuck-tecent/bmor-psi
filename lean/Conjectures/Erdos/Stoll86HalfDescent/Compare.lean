import Conjectures.Erdos.Stoll86HalfDescent.Hensel

noncomputable section

namespace Conjectures.Erdos.Stoll86HalfDescent.Compare

open Polynomial IsUltrametricDist Filter Topology
open Conjectures.Erdos.Stoll86HalfDescent.Hensel
open scoped NNReal Classical

/-! ### Part A: Elementary Gaussian elimination over any field (zero LinearAlgebra imports!) -/

lemma exists_nontrivial_kernel {F : Type*} [Field F] :
    ∀ (m n : ℕ), m < n → ∀ (A : Fin m → Fin n → F),
      ∃ v : Fin n → F, v ≠ 0 ∧ ∀ i : Fin m, ∑ j : Fin n, A i j * v j = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn _
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_, fun i => Fin.elim0 i⟩
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  | succ m ih =>
    intro n hn A
    by_cases hrow0 : ∀ j : Fin n, A 0 j = 0
    · obtain ⟨v, hv_ne, hv_eq⟩ := ih n (by omega) (fun i j => A i.succ j)
      refine ⟨v, hv_ne, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => hv_eq i') i
      simp [hrow0]
    · push Not at hrow0
      rcases hrow0 with ⟨j₀, hj₀⟩
      cases n with
      | zero => omega
      | succ n' =>
        let A' : Fin m → Fin n' → F := fun i k =>
          A i.succ (j₀.succAbove k) - (A i.succ j₀ / A 0 j₀) * A 0 (j₀.succAbove k)
        obtain ⟨v', hv'_ne, hv'_eq⟩ := ih n' (by omega) A'
        let c : F := -(A 0 j₀)⁻¹ * ∑ k : Fin n', A 0 (j₀.succAbove k) * v' k
        let v : Fin (n' + 1) → F := j₀.insertNth c v'
        have hv_ne : v ≠ 0 := by
          intro h0
          apply hv'_ne
          ext k
          have := congrFun h0 (j₀.succAbove k)
          simpa [v] using this
        have hsum_split : ∀ (f : Fin (n' + 1) → F),
            ∑ j : Fin (n' + 1), f j = f j₀ + ∑ k : Fin n', f (j₀.succAbove k) :=
          fun f => Fin.sum_univ_succAbove f j₀
        have hv0 : v j₀ = c := by simp [v]
        have hvk : ∀ k : Fin n', v (j₀.succAbove k) = v' k := fun k => by simp [v]
        refine ⟨v, hv_ne, fun i => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [hsum_split]
          simp_rw [hv0, hvk]
          dsimp only [c]
          calc A 0 j₀ * (-(A 0 j₀)⁻¹ * ∑ k : Fin n', A 0 (j₀.succAbove k) * v' k) +
                ∑ k : Fin n', A 0 (j₀.succAbove k) * v' k
              = (-(A 0 j₀ * (A 0 j₀)⁻¹) + 1) * ∑ k : Fin n', A 0 (j₀.succAbove k) * v' k := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hj₀]; ring
        · rw [hsum_split]
          simp_rw [hv0, hvk]
          have hrow := hv'_eq i'
          dsimp only [A'] at hrow
          have hrew : ∑ k : Fin n', (A i'.succ (j₀.succAbove k) -
                (A i'.succ j₀ / A 0 j₀) * A 0 (j₀.succAbove k)) * v' k =
              (∑ k : Fin n', A i'.succ (j₀.succAbove k) * v' k) -
              (A i'.succ j₀ / A 0 j₀) * ∑ k : Fin n', A 0 (j₀.succAbove k) * v' k := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hrew] at hrow
          dsimp only [c]
          rw [div_eq_mul_inv] at hrow
          linear_combination hrow

/-! ### Part B: `AdjoinRoot F` algebra (conjugation, unique decomposition, norm, ideal identities) -/

lemma isCoprime_f_deriv (g : ℕ) :
    let l := 2 * g + 1
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ l + 1)
    IsCoprime f (Polynomial.derivative f) := by
  intro l f
  have hl_ne : (l : Padic 2) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5_ne : (5 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_five_padic]; norm_num)
  have hderiv : Polynomial.derivative f = C (20 * (l : Padic 2)) * X ^ (2 * g) := by
    dsimp only [f, l]
    have hf' : (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1) =
        C 20 * X ^ (2 * g + 1) + C 5 := by simp only [map_ofNat]; ring
    rw [hf', derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow]
    rw [show 2 * g + 1 - 1 = 2 * g by omega]
    simp only [map_mul, map_ofNat, map_natCast]; ring
  refine ⟨C (5 : Padic 2)⁻¹, C (-(5 * (l : Padic 2))⁻¹) * X, ?_⟩
  rw [hderiv]
  have h1 : C (5 : Padic 2)⁻¹ * f = C 4 * X ^ (2 * g + 1) + 1 := by
    dsimp only [f, l]
    have hf' : (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1) =
        C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by simp only [map_ofNat]
    rw [hf', ← mul_assoc, ← map_mul, inv_mul_cancel₀ h5_ne, map_one, one_mul]
  have h2 : C (-(5 * (l : Padic 2))⁻¹) * X * (C (20 * (l : Padic 2)) * X ^ (2 * g)) =
      -(C 4 * X ^ (2 * g + 1)) := by
    have hc : (-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2)) = -4 := by
      calc (-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2))
          = -4 * ((5 * (l : Padic 2))⁻¹ * (5 * (l : Padic 2))) := by ring
        _ = -4 := by rw [inv_mul_cancel₀ (mul_ne_zero h5_ne hl_ne), mul_one]
    calc C (-(5 * (l : Padic 2))⁻¹) * X * (C (20 * (l : Padic 2)) * X ^ (2 * g))
        = (C (-(5 * (l : Padic 2))⁻¹) * C (20 * (l : Padic 2))) * (X ^ (2 * g) * X) := by ring
      _ = C ((-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2))) * X ^ (2 * g + 1) := by
          rw [← map_mul, ← pow_succ]
      _ = C (-4) * X ^ (2 * g + 1) := by rw [hc]
      _ = -(C 4 * X ^ (2 * g + 1)) := by simp
  rw [h1, h2]; ring

lemma isCoprime_linear_of_eval_ne {p : Polynomial (Padic 2)} {a : Padic 2}
    (ha : p.eval a ≠ 0) : IsCoprime p (X - C a) := by
  have hdvd : (X - C a) ∣ (p - C (p.eval a)) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨C (p.eval a)⁻¹, -C (p.eval a)⁻¹ * q, ?_⟩
  have h1 : p - (X - C a) * q = C (p.eval a) := by linear_combination hq
  calc C (p.eval a)⁻¹ * p + -C (p.eval a)⁻¹ * q * (X - C a)
      = C (p.eval a)⁻¹ * (p - (X - C a) * q) := by ring
    _ = C (p.eval a)⁻¹ * C (p.eval a) := by rw [h1]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]

lemma adjoinRoot_of_mul_cancel {f D : Polynomial (Padic 2)} (hD : D ≠ 0)
    (δ : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f))
    (h : AdjoinRoot.of _ D * δ = 0) : δ = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective δ
  set F : Polynomial (Polynomial (Padic 2)) :=
    (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  have hFm : F.Monic := monic_X_pow_sub_C f (by omega)
  have hFd : F.natDegree = 2 := by dsimp only [F]; exact natDegree_X_pow_sub_C f
  have hmk : AdjoinRoot.mk F (C D * g) = 0 := by rw [map_mul]; exact h
  have hdvd : F ∣ C D * g := AdjoinRoot.mk_eq_zero.1 hmk
  set r := g %ₘ F
  have hgr : r + F * (g /ₘ F) = g := modByMonic_add_div g F
  have hFr : F ∣ C D * r := by
    have h1 : C D * r = C D * g - F * (C D * (g /ₘ F)) := by
      have := congrArg (fun p => C D * p) hgr; linear_combination this
    rw [h1]; exact dvd_sub hdvd (dvd_mul_right F _)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hCDr_ne : C D * r ≠ 0 := mul_ne_zero (C_ne_zero.2 hD) hr_ne
    have hle := Polynomial.natDegree_le_of_dvd hFr hCDr_ne
    have hF_ne1 : F ≠ 1 := by
      intro h1; have := congrArg Polynomial.natDegree h1; rw [hFd, natDegree_one] at this; omega
    have hr_lt : r.natDegree < F.natDegree := natDegree_modByMonic_lt g hFm hF_ne1
    have hdeg_eq : (C D * r).natDegree = r.natDegree := natDegree_C_mul hD
    omega
  rw [hr0, zero_add] at hgr
  exact AdjoinRoot.mk_eq_zero.2 ⟨g /ₘ F, hgr.symm⟩

lemma root_sq_eq (f : Polynomial (Padic 2)) :
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    (AdjoinRoot.root F) ^ 2 = AdjoinRoot.of F f := by
  intro F
  have hroot := AdjoinRoot.eval₂_root F
  dsimp only [F] at hroot ⊢
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at hroot
  exact sub_eq_zero.1 hroot

def conjF (f : Polynomial (Padic 2)) :
    AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) →+*
    AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (-AdjoinRoot.root _) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, root_sq_eq f, sub_self])

lemma conjF_of (f p : Polynomial (Padic 2)) :
    conjF f (AdjoinRoot.of _ p) = AdjoinRoot.of _ p := AdjoinRoot.lift_of _

lemma conjF_root (f : Polynomial (Padic 2)) :
    conjF f (AdjoinRoot.root _) = -AdjoinRoot.root _ := AdjoinRoot.lift_root _

lemma decomp_exists (f : Polynomial (Padic 2))
    (z : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)) :
    ∃ a b : Polynomial (Padic 2), z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _ := by
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  have hFm : F.Monic := monic_X_pow_sub_C f (by omega)
  have hFd : F.natDegree = 2 := by dsimp only [F]; exact natDegree_X_pow_sub_C f
  have hF_ne1 : F ≠ 1 := by
    intro h1; have := congrArg Polynomial.natDegree h1; rw [hFd, natDegree_one] at this; omega
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  set r := g %ₘ F
  have hdm : r + F * (g /ₘ F) = g := modByMonic_add_div g F
  have hr_lt : r.natDegree < 2 := by
    have hlt : r.natDegree < F.natDegree := natDegree_modByMonic_lt g hFm hF_ne1
    omega
  set r0 := r.coeff 0
  set r1 := r.coeff 1
  have hr_eq : r = C r0 + C r1 * X := by
    rw [AddMonoidAlgebra.ext_iff]
    refine Finsupp.ext fun k => ?_
    change r.coeff k = (C r0 + C r1 * X).coeff k
    rw [coeff_add, coeff_C, coeff_C_mul_X]
    match k with
    | 0 => simp [r0]
    | 1 => simp [r1]
    | k + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, zero_add]
      have h0 : r.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [show k + 2 ≠ 1 by omega, ite_false]
      exact h0
  refine ⟨r0, r1, ?_⟩
  have hmk : AdjoinRoot.mk F g = AdjoinRoot.mk F r := by
    rw [← hdm, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  change AdjoinRoot.mk F g = AdjoinRoot.of F r0 + AdjoinRoot.of F r1 * AdjoinRoot.root F
  rw [hmk, hr_eq, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

lemma decomp_unique {f a b : Polynomial (Padic 2)}
    (h : AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) a +
         AdjoinRoot.of _ b * AdjoinRoot.root _ = 0) : a = 0 ∧ b = 0 := by
  set F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  have hFd : F.natDegree = 2 := by dsimp only [F]; exact natDegree_X_pow_sub_C f
  have hmk : AdjoinRoot.mk F (C a + C b * X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_X]; exact h
  have hdvd : F ∣ (C a + C b * X) := AdjoinRoot.mk_eq_zero.1 hmk
  have hdeg : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le).trans (by simp)
  have hzero : C a + C b * X = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  constructor
  · have hc0 := congrArg (fun p : Polynomial (Polynomial (Padic 2)) => p.coeff 0) hzero
    simpa using hc0
  · have hc1 := congrArg (fun p : Polynomial (Polynomial (Padic 2)) => p.coeff 1) hzero
    simpa using hc1

lemma ofF_injective (f : Polynomial (Padic 2)) :
    Function.Injective (AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)) := by
  intro a b hab
  have h0 : AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) (a - b) +
      AdjoinRoot.of _ 0 * AdjoinRoot.root _ = 0 := by
    rw [map_sub, map_zero, zero_mul, add_zero, sub_eq_zero]; exact hab
  exact sub_eq_zero.1 (decomp_unique h0).1

def normF (f : Polynomial (Padic 2))
    (z : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)) :
    Polynomial (Padic 2) :=
  let a := (decomp_exists f z).choose
  let b := (decomp_exists f z).choose_spec.choose
  a ^ 2 - b ^ 2 * f

lemma mul_conjF_eq_of_normF (f : Polynomial (Padic 2))
    (z : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)) :
    z * conjF f z = AdjoinRoot.of _ (normF f z) := by
  dsimp only [normF]
  set a := (decomp_exists f z).choose
  set b := (decomp_exists f z).choose_spec.choose
  have hz : z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _ :=
    (decomp_exists f z).choose_spec.choose_spec
  have hcz : conjF f z = AdjoinRoot.of _ a - AdjoinRoot.of _ b * AdjoinRoot.root _ := by
    rw [hz, map_add, map_mul, conjF_of, conjF_of, conjF_root]; ring
  change z * conjF f z = AdjoinRoot.of _ (a ^ 2 - b ^ 2 * f)
  rw [hcz, hz]
  have hY2 := root_sq_eq f
  calc (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) *
        (AdjoinRoot.of _ a - AdjoinRoot.of _ b * AdjoinRoot.root _)
      = (AdjoinRoot.of _ a) ^ 2 - (AdjoinRoot.of _ b) ^ 2 * (AdjoinRoot.root _) ^ 2 := by ring
    _ = AdjoinRoot.of _ (a ^ 2 - b ^ 2 * f) := by
        rw [hY2, ← map_pow, ← map_pow, ← map_mul, ← map_sub]

lemma normF_eq_of_decomp {f a b : Polynomial (Padic 2)}
    {z : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)}
    (hz : z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) :
    normF f z = a ^ 2 - b ^ 2 * f := by
  apply ofF_injective f
  rw [← mul_conjF_eq_of_normF]
  have hcz : conjF f z = AdjoinRoot.of _ a - AdjoinRoot.of _ b * AdjoinRoot.root _ := by
    rw [hz, map_add, map_mul, conjF_of, conjF_of, conjF_root]; ring
  change z * conjF f z = AdjoinRoot.of _ (a ^ 2 - b ^ 2 * f)
  rw [hcz, hz]
  have hY2 := root_sq_eq f
  calc (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) *
        (AdjoinRoot.of _ a - AdjoinRoot.of _ b * AdjoinRoot.root _)
      = (AdjoinRoot.of _ a) ^ 2 - (AdjoinRoot.of _ b) ^ 2 * (AdjoinRoot.root _) ^ 2 := by ring
    _ = AdjoinRoot.of _ (a ^ 2 - b ^ 2 * f) := by
        rw [hY2, ← map_pow, ← map_pow, ← map_mul, ← map_sub]

lemma normF_mul (f : Polynomial (Padic 2)) (z₁ z₂ : AdjoinRoot _) :
    normF f (z₁ * z₂) = normF f z₁ * normF f z₂ := by
  apply ofF_injective f
  rw [map_mul, ← mul_conjF_eq_of_normF, ← mul_conjF_eq_of_normF, ← mul_conjF_eq_of_normF, map_mul]
  ring

lemma normF_of (f p : Polynomial (Padic 2)) : normF f (AdjoinRoot.of _ p) = p ^ 2 := by
  have hz : AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) p =
      AdjoinRoot.of _ p + AdjoinRoot.of _ 0 * AdjoinRoot.root _ := by simp
  rw [normF_eq_of_decomp hz]; ring

lemma ofF_dvd_ofF_iff {f p q : Polynomial (Padic 2)} :
    AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) p ∣
    AdjoinRoot.of _ q ↔ p ∣ q := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, b, rfl⟩ := decomp_exists f w
    have h0 : AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) (q - p * a) +
        AdjoinRoot.of _ (-(p * b)) * AdjoinRoot.root _ = 0 := by
      simp only [map_sub, map_neg, map_mul]
      linear_combination hw
    exact ⟨a, sub_eq_zero.1 (decomp_unique h0).1⟩
  · rintro ⟨r, rfl⟩
    exact ⟨AdjoinRoot.of _ r, map_mul _ _ _⟩

lemma ofF_dvd_decomp_iff {f d a b : Polynomial (Padic 2)} :
    AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) d ∣
      (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) ↔ d ∣ a ∧ d ∣ b := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, q, rfl⟩ := decomp_exists f w
    have h0 : AdjoinRoot.of ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f) (a - d * p) +
        AdjoinRoot.of _ (b - d * q) * AdjoinRoot.root _ = 0 := by
      simp only [map_sub, map_mul]
      linear_combination hw
    rcases decomp_unique h0 with ⟨ha, hb⟩
    exact ⟨⟨p, sub_eq_zero.1 ha⟩, ⟨q, sub_eq_zero.1 hb⟩⟩
  · rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
    refine ⟨AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _, ?_⟩
    simp only [map_mul]; ring

lemma normF_natDegree_eq_max {g : ℕ} (a b : Polynomial (Padic 2)) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    (b = 0 → (a ^ 2 - b ^ 2 * f).natDegree = 2 * a.natDegree) ∧
    (b ≠ 0 → (a ^ 2 - b ^ 2 * f).natDegree = max (2 * a.natDegree) (2 * b.natDegree + (2 * g + 1))) := by
  intro f
  have h20ne : (20 : Padic 2) ≠ 0 := by
    rw [show (20 : Padic 2) = 4 * 5 by norm_num]
    exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_four_padic]; norm_num))
      (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
  have hf_deg : f.natDegree = 2 * g + 1 := by
    have hf' : f = C 20 * X ^ (2 * g + 1) + C 5 := by dsimp only [f]; simp only [map_ofNat]; ring
    rw [hf', natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul h20ne, natDegree_X_pow]
    · rw [natDegree_C_mul h20ne, natDegree_X_pow, natDegree_C]; omega
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  constructor
  · intro hb0; subst hb0; simp [natDegree_pow]
  · intro hb_ne
    have hda : (a ^ 2).natDegree = 2 * a.natDegree := natDegree_pow a 2
    have hdb : (b ^ 2 * f).natDegree = 2 * b.natDegree + (2 * g + 1) := by
      rw [natDegree_mul (pow_ne_zero 2 hb_ne) hf_ne, natDegree_pow, hf_deg]
    have hne_deg : (a ^ 2).natDegree ≠ (b ^ 2 * f).natDegree := by rw [hda, hdb]; omega
    rcases lt_or_gt_of_ne hne_deg with hlt | hgt
    · rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_neg]),
        natDegree_neg, hdb, max_eq_right (by omega)]
    · rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]),
        hda, max_eq_left (by omega)]

lemma I_mul_conj_eq {g : ℕ} {u v : Polynomial (Padic 2)}
    (hdvd : u ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2)) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun u₀ v₀ : Polynomial (Padic 2) =>
      Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
    I u v * I u (-v) = Ideal.span ({AdjoinRoot.of F u} : Set (AdjoinRoot F)) := by
  intro f F I
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  rcases hdvd with ⟨w, hw⟩
  have hle : I u v * I u (-v) ≤ Ideal.span ({ofF u} : Set (AdjoinRoot F)) := by
    dsimp only [I]
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.1 ha with rfl | ha' <;> rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rcases Set.mem_singleton_iff.1 hb' with rfl
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rcases Set.mem_singleton_iff.1 ha' with rfl
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rcases Set.mem_singleton_iff.1 ha' with rfl
      rcases Set.mem_singleton_iff.1 hb' with rfl
      have hprod : (Y - ofF v) * (Y - ofF (-v)) = ofF u * ofF w := by
        rw [← map_mul, ← hw, map_sub, map_pow, map_neg]
        linear_combination hY2
      rw [hprod]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  -- Reverse inclusion: gcd(u, 2*v, w) is a unit because f is squarefree
  have hge : Ideal.span ({ofF u} : Set (AdjoinRoot F)) ≤ I u v * I u (-v) := by
    rw [Ideal.span_singleton_le_iff_mem]
    set d₁ := EuclideanDomain.gcd u (C 2 * v)
    set d := EuclideanDomain.gcd d₁ w
    have hd_u : d ∣ u := (EuclideanDomain.gcd_dvd_left d₁ w).trans (EuclideanDomain.gcd_dvd_left u _)
    have hd_2v : d ∣ C 2 * v := (EuclideanDomain.gcd_dvd_left d₁ w).trans (EuclideanDomain.gcd_dvd_right u _)
    have hd_w : d ∣ w := EuclideanDomain.gcd_dvd_right d₁ w
    have hd_v : d ∣ v := by
      have h2ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
      rcases hd_2v with ⟨r, hr⟩
      refine ⟨C (2 : Padic 2)⁻¹ * r, ?_⟩
      calc v = C (2 : Padic 2)⁻¹ * (C 2 * v) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
        _ = C (2 : Padic 2)⁻¹ * (d * r) := by rw [hr]
        _ = d * (C (2 : Padic 2)⁻¹ * r) := by ring
    have hd2_f : d ^ 2 ∣ f := by
      have hf_eq : f = v ^ 2 + u * w := by linear_combination hw
      rw [hf_eq]
      exact dvd_add (pow_dvd_pow_of_dvd hd_v 2) (by rw [sq]; exact mul_dvd_mul hd_u hd_w)
    have hd_unit : IsUnit d := by
      rcases hd2_f with ⟨r, hr⟩
      have hdf : d ∣ f := ⟨d * r, by rw [hr]; ring⟩
      have hdf' : d ∣ Polynomial.derivative f := by
        rw [hr, derivative_mul, derivative_pow]
        refine ⟨2 * Polynomial.derivative d * r + d * Polynomial.derivative r, ?_⟩
        simp only [Nat.cast_ofNat, map_ofNat]; ring
      rcases isCoprime_f_deriv g with ⟨s, t, hst⟩
      exact isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hdf s) (dvd_mul_of_dvd_right hdf' t))
    -- Express 1 = r1 * u + r2 * (C 2 * v) + r3 * w
    have hd1_bez : d₁ = u * EuclideanDomain.gcdA u (C 2 * v) + (C 2 * v) * EuclideanDomain.gcdB u (C 2 * v) :=
      EuclideanDomain.gcd_eq_gcd_ab u (C 2 * v)
    have hd_bez : d = d₁ * EuclideanDomain.gcdA d₁ w + w * EuclideanDomain.gcdB d₁ w :=
      EuclideanDomain.gcd_eq_gcd_ab d₁ w
    rcases hd_unit.exists_left_inv with ⟨dinv, hdinv⟩
    set r1 := dinv * EuclideanDomain.gcdA d₁ w * EuclideanDomain.gcdA u (C 2 * v)
    set r2 := dinv * EuclideanDomain.gcdA d₁ w * EuclideanDomain.gcdB u (C 2 * v)
    set r3 := dinv * EuclideanDomain.gcdB d₁ w
    have h1eq : r1 * u + r2 * (C 2 * v) + r3 * w = 1 := by
      dsimp only [r1, r2, r3]
      calc dinv * EuclideanDomain.gcdA d₁ w * EuclideanDomain.gcdA u (C 2 * v) * u +
            dinv * EuclideanDomain.gcdA d₁ w * EuclideanDomain.gcdB u (C 2 * v) * (C 2 * v) +
            dinv * EuclideanDomain.gcdB d₁ w * w
          = dinv * ((u * EuclideanDomain.gcdA u (C 2 * v) + (C 2 * v) * EuclideanDomain.gcdB u (C 2 * v)) *
              EuclideanDomain.gcdA d₁ w + w * EuclideanDomain.gcdB d₁ w) := by ring
        _ = dinv * d := by rw [← hd1_bez, ← hd_bez]
        _ = 1 := hdinv
    have hmem1 : ofF u * ofF u ∈ I u v * I u (-v) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
    have hmem2 : ofF u * ofF (C 2 * v) ∈ I u v * I u (-v) := by
      have heq : ofF u * ofF (C 2 * v) =
          ofF u * (Y - ofF (-v)) - (Y - ofF v) * ofF u := by
        rw [map_mul, map_ofNat, map_ofNat, map_neg]; ring
      rw [heq]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _)))
    have hmem3 : ofF u * ofF w ∈ I u v * I u (-v) := by
      have hprod : (Y - ofF v) * (Y - ofF (-v)) = ofF u * ofF w := by
        rw [← map_mul, ← hw, map_sub, map_pow, map_neg]; linear_combination hY2
      rw [← hprod]
      exact Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hu_comb : ofF u = ofF r1 * (ofF u * ofF u) + ofF r2 * (ofF u * ofF (C 2 * v)) +
        ofF r3 * (ofF u * ofF w) := by
      have hof1 : ofF r1 * ofF u + ofF r2 * ofF (C 2 * v) + ofF r3 * ofF w = 1 := by
        have := congrArg ofF h1eq
        simpa [map_add, map_mul, map_one] using this
      calc ofF u = (ofF r1 * ofF u + ofF r2 * ofF (C 2 * v) + ofF r3 * ofF w) * ofF u := by
            rw [hof1, one_mul]
        _ = ofF r1 * (ofF u * ofF u) + ofF r2 * (ofF u * ofF (C 2 * v)) +
            ofF r3 * (ofF u * ofF w) := by ring
    rw [hu_comb]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem1) (Ideal.mul_mem_left _ _ hmem2))
      (Ideal.mul_mem_left _ _ hmem3)
  exact le_antisymm hle hge

lemma ideal_map_conjF_I {f u v : Polynomial (Padic 2)} :
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun u₀ v₀ : Polynomial (Padic 2) =>
      Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
    Ideal.map (conjF f) (I u v) = I u (-v) := by
  intro F I
  dsimp only [I]
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨a, ha, rfl⟩
    rcases Set.mem_insert_iff.1 ha with rfl | ha'
    · rw [conjF_of]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rcases Set.mem_singleton_iff.1 ha' with rfl
      rw [map_sub, conjF_root, conjF_of]
      have heq : -AdjoinRoot.root F - AdjoinRoot.of F v = -(AdjoinRoot.root F - AdjoinRoot.of F (-v)) := by
        rw [map_neg]; ring
      rw [heq]
      exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz'
    · exact Ideal.subset_span ⟨AdjoinRoot.of F u, Set.mem_insert _ _, conjF_of f u⟩
    · rcases Set.mem_singleton_iff.1 hz' with rfl
      have hmem : -(AdjoinRoot.root F - AdjoinRoot.of F (-v)) ∈
          Ideal.span (conjF f '' {AdjoinRoot.of F u, AdjoinRoot.root F - AdjoinRoot.of F v}) := by
        refine Ideal.subset_span ⟨AdjoinRoot.root F - AdjoinRoot.of F v,
          Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
        rw [map_sub, conjF_root, conjF_of, map_neg]; ring
      simpa using Submodule.neg_mem _ hmem

lemma exists_irred_factor_of_deg_pos :
    ∀ (n : ℕ) (p : Polynomial (Padic 2)), p.natDegree = n → 1 ≤ n →
      ∃ π : Polynomial (Padic 2), Irreducible π ∧ π ∣ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hdeg hn
    have hp_ne : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hp_nu : ¬ IsUnit p := by
      intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
    by_cases hirr : Irreducible p
    · exact ⟨p, hirr, dvd_refl p⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, hanu, hbnu⟩ := hirr hp_nu
      have ha_ne : a ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, zero_mul])
      have hb_ne : b ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, mul_zero])
      have ha_pos : 1 ≤ a.natDegree := by
        by_contra h0
        have ha0 : a.natDegree = 0 := by omega
        exact hanu (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree ha_ne, ha0]; rfl))
      have hb_pos : 1 ≤ b.natDegree := by
        by_contra h0
        have hb0 : b.natDegree = 0 := by omega
        exact hbnu (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hb_ne, hb0]; rfl))
      have hsum : a.natDegree + b.natDegree = n := by rw [← hdeg, hab, natDegree_mul ha_ne hb_ne]
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := ih a.natDegree (by omega) a rfl ha_pos
      exact ⟨π, hπ_irr, hπ_dvd.trans ⟨b, hab⟩⟩

lemma not_sq_mul_X_sub_one_X_sub_x {x : Padic 2} (hx_ne1 : x ≠ 1)
    {A u : Polynomial (Padic 2)} {c : Padic 2} (hc : c ≠ 0) (hu : u ≠ 0)
    (heq : A ^ 2 = C c * ((X - 1) * (X - C x) * u ^ 2)) : False := by
  -- Strong induction on u.natDegree peeling off factors of (X - 1)
  have main : ∀ (k : ℕ) (A u : Polynomial (Padic 2)), u.natDegree = k → u ≠ 0 →
      A ^ 2 = C c * ((X - 1) * (X - C x) * u ^ 2) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A u hdeg hu_ne hsq
      have hX1_ne : (X : Polynomial (Padic 2)) - 1 ≠ 0 := by
        simpa [map_one] using X_sub_C_ne_zero (1 : Padic 2)
      have hA1 : A.eval 1 = 0 := by
        have h := congrArg (Polynomial.eval 1) hsq
        simp only [eval_pow, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul, mul_zero] at h
        exact eq_zero_of_pow_eq_zero h
      have hX1_A : (X - 1) ∣ A := by
        simpa [map_one] using dvd_iff_isRoot.2 hA1
      rcases hX1_A with ⟨A₁, hA₁⟩
      have hcancel1 : (X - 1) * A₁ ^ 2 = C c * ((X - C x) * u ^ 2) := by
        apply mul_left_cancel₀ hX1_ne
        calc (X - 1) * ((X - 1) * A₁ ^ 2) = A ^ 2 := by rw [hA₁]; ring
          _ = C c * ((X - 1) * (X - C x) * u ^ 2) := hsq
          _ = (X - 1) * (C c * ((X - C x) * u ^ 2)) := by ring
      have hu1 : u.eval 1 = 0 := by
        have h := congrArg (Polynomial.eval 1) hcancel1
        simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_pow, sub_self, zero_mul] at h
        have h1x : (1 : Padic 2) - x ≠ 0 := sub_ne_zero.2 hx_ne1.symm
        have hcu : u.eval 1 ^ 2 = 0 := by
          have := (mul_eq_zero.1 h.symm).resolve_left hc
          exact (mul_eq_zero.1 this).resolve_left h1x
        exact eq_zero_of_pow_eq_zero hcu
      have hX1_u : (X - 1) ∣ u := by
        simpa [map_one] using dvd_iff_isRoot.2 hu1
      rcases hX1_u with ⟨u₁, hu₁⟩
      have hu₁_ne : u₁ ≠ 0 := fun h0 => hu_ne (by rw [hu₁, h0, mul_zero])
      have hu₁_deg : u₁.natDegree < k := by
        have hmX1 : (X - (1 : Polynomial (Padic 2))).Monic := by
          simpa [map_one] using monic_X_sub_C (1 : Padic 2)
        have hd : u.natDegree = 1 + u₁.natDegree := by
          rw [hu₁, hmX1.natDegree_mul' hu₁_ne]
          have : (X - (1 : Polynomial (Padic 2))).natDegree = 1 := by
            simpa [map_one] using natDegree_X_sub_C (1 : Padic 2)
          rw [this]
        omega
      have hsq1 : A₁ ^ 2 = C c * ((X - 1) * (X - C x) * u₁ ^ 2) := by
        apply mul_left_cancel₀ hX1_ne
        calc (X - 1) * A₁ ^ 2 = C c * ((X - C x) * u ^ 2) := hcancel1
          _ = (X - 1) * (C c * ((X - 1) * (X - C x) * u₁ ^ 2)) := by rw [hu₁]; ring
      exact ih u₁.natDegree hu₁_deg A₁ u₁ rfl hu₁_ne hsq1
  exact main u.natDegree A u rfl hu heq

lemma half_natDegree_eq_g {g : ℕ} {x y : Padic 2} (hx_ne1 : x ≠ 1)
    (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1)
    {u v : Polynomial (Padic 2)}
    (hu_monic : u.Monic) (hu_le : u.natDegree ≤ g)
    (hu_dvd : u ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2))
    (hprinc :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₀ v₀ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
      Submodule.IsPrincipal ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5))) :
    u.natDegree = g := by
  set f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  set F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  set I := fun u₀ v₀ : Polynomial (Padic 2) =>
    Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
  rcases hprinc with ⟨γ, hγ⟩
  change (I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) = Ideal.span {γ} at hγ
  have hconj : (I u (-v)) ^ 2 * I (X - C x) (-(C (-5 * y))) * I (X - 1) (-(C 5)) =
      Ideal.span {conjF f γ} := by
    have hmap := congrArg (Ideal.map (conjF f)) hγ
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, ideal_map_conjF_I, ideal_map_conjF_I,
      ideal_map_conjF_I, Ideal.map_span, Set.image_singleton] at hmap
    exact hmap
  have hx_dvd : (X - C x) ∣ f - (C (-5 * y)) ^ 2 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_C]
    have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by dsimp only [f]; simp only [map_ofNat]
    rw [hf', eval_mul, eval_add, eval_mul, eval_pow, eval_C, eval_C, eval_X, eval_one]
    linear_combination -5 * hy_eq
  have h1_dvd : (X - 1) ∣ f - (C 5) ^ 2 := by
    have hroot : (f - (C 5) ^ 2).IsRoot 1 := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_C]
      have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by dsimp only [f]; simp only [map_ofNat]
      rw [hf']; norm_num
    simpa [map_one] using dvd_iff_isRoot.2 hroot
  have hprod : Ideal.span ({AdjoinRoot.of F ((X - 1) * (X - C x) * u ^ 2)} : Set (AdjoinRoot F)) =
      Ideal.span ({AdjoinRoot.of F (normF f γ)} : Set (AdjoinRoot F)) := by
    have hmul := congrArg₂ (· * ·) hγ hconj
    rw [Ideal.span_singleton_mul_span_singleton, mul_conjF_eq_of_normF] at hmul
    rw [← hmul]
    have hlhs : ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)) *
        ((I u (-v)) ^ 2 * I (X - C x) (-C (-5 * y)) * I (X - 1) (-C 5)) =
        (I u v * I u (-v)) ^ 2 * (I (X - C x) (C (-5 * y)) * I (X - C x) (-C (-5 * y))) *
        (I (X - 1) (C 5) * I (X - 1) (-C 5)) := by ring
    rw [hlhs, I_mul_conj_eq hu_dvd, I_mul_conj_eq hx_dvd, I_mul_conj_eq h1_dvd]
    rw [pow_two (Ideal.span _), Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      ← map_mul, ← map_mul, ← map_mul]
    dsimp only [F, f]; congr 2; exact congrArg (AdjoinRoot.of _) (by ring)
  have hdvd1 : (X - 1) * (X - C x) * u ^ 2 ∣ normF f γ := by
    rw [← ofF_dvd_ofF_iff, ← Ideal.mem_span_singleton, hprod]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hdvd2 : normF f γ ∣ (X - 1) * (X - C x) * u ^ 2 := by
    rw [← ofF_dvd_ofF_iff, ← Ideal.mem_span_singleton, ← hprod]
    exact Ideal.subset_span (Set.mem_singleton _)
  rcases hdvd1 with ⟨c_poly, hc_poly⟩
  have hD_ne : (X - 1) * (X - C x) * u ^ 2 ≠ 0 := by
    have h1 : (X : Polynomial (Padic 2)) - 1 ≠ 0 := by simpa [map_one] using X_sub_C_ne_zero (1 : Padic 2)
    exact mul_ne_zero (mul_ne_zero h1 (X_sub_C_ne_zero x)) (pow_ne_zero 2 hu_monic.ne_zero)
  have hc_ne : c_poly ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc_poly
    rw [hc_poly] at hdvd2; exact hD_ne (zero_dvd_iff.1 hdvd2)
  have hc_deg : c_poly.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 hD_ne
    rw [hc_poly, natDegree_mul hD_ne hc_ne] at hle; omega
  set c0 := c_poly.coeff 0
  have hc_eq : c_poly = C c0 := eq_C_of_natDegree_eq_zero hc_deg
  have hc0_ne : c0 ≠ 0 := by intro h0; rw [h0, map_zero] at hc_eq; exact hc_ne hc_eq
  obtain ⟨A, B, hγ_dec⟩ := decomp_exists f γ
  have hnorm_eq : A ^ 2 - B ^ 2 * f = C c0 * ((X - 1) * (X - C x) * u ^ 2) := by
    rw [← normF_eq_of_decomp hγ_dec, hc_poly, hc_eq, mul_comm]
  have hB_ne : B ≠ 0 := by
    intro hB0; rw [hB0, zero_pow (by omega), zero_mul, sub_zero] at hnorm_eq
    exact not_sq_mul_X_sub_one_X_sub_x hx_ne1 hc0_ne hu_monic.ne_zero hnorm_eq
  have hdeg_lhs := (normF_natDegree_eq_max (g := g) A B).2 hB_ne
  have hdeg_rhs : (C c0 * ((X - 1) * (X - C x) * u ^ 2)).natDegree = 2 + 2 * u.natDegree := by
    rw [natDegree_C_mul hc0_ne]
    have hm1 : (X - (1 : Polynomial (Padic 2))).Monic := by simpa [map_one] using monic_X_sub_C (1 : Padic 2)
    have hmx : (X - C x).Monic := monic_X_sub_C x
    have hmu : (u ^ 2).Monic := hu_monic.pow 2
    rw [(hm1.mul hmx).natDegree_mul hmu, hm1.natDegree_mul hmx, natDegree_pow]
    have hd1 : (X - (1 : Polynomial (Padic 2))).natDegree = 1 := by
      simpa [map_one] using natDegree_X_sub_C (1 : Padic 2)
    rw [hd1, natDegree_X_sub_C]
  rw [hnorm_eq, hdeg_rhs] at hdeg_lhs
  omega

/-! ### Part C: Comparison theorem `IsSquare (d / d₀)` -/

lemma square_of_normF_eq {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {p₀ q₀ u' u₀' : Polynomial (Padic 2)} {c₀ : Padic 2}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hc₀ : c₀ ≠ 0)
    (hrel : p₀ ^ 2 - q₀ ^ 2 * (5 * (4 * X ^ (2 * g + 1) + 1)) = C c₀ * (u' * u₀')) :
    IsSquare ((-5 : K) ^ (u'.natDegree + u₀'.natDegree) *
      (u'.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹))) := by
  set f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  have h2K : (2 : K) ≠ 0 := norm_pos_iff.mp (by
    have h := hi.norm_map_of_map_zero (map_zero ι) (2 : Padic 2)
    rw [map_ofNat, norm_two_padic] at h; rw [h]; norm_num)
  have hf_ev : f.eval₂ ι (-(w ^ 2)⁻¹) = 0 := f_eval₂_eq_zero (ι := ι) hw h2K
  have hev := congrArg (Polynomial.eval₂ ι (-(w ^ 2)⁻¹)) hrel
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_pow, hf_ev, mul_zero, sub_zero,
    eval₂_mul, eval₂_C, eval₂_mul] at hev
  -- Leading coeff comparison: (-5)^(deg u' + deg u₀') / c₀ is a square in Padic 2!
  have hprod_m : (u' * u₀').Monic := hu'_m.mul hu₀'_m
  have hprod_deg : (u' * u₀').natDegree = u'.natDegree + u₀'.natDegree := hu'_m.natDegree_mul hu₀'_m
  have hlc_rhs : (C c₀ * (u' * u₀')).leadingCoeff = c₀ := by
    rw [leadingCoeff_mul, leadingCoeff_C, hprod_m.leadingCoeff, mul_one]
  have hdeg_rhs : (C c₀ * (u' * u₀')).natDegree = u'.natDegree + u₀'.natDegree := by
    rw [natDegree_C_mul hc₀, hprod_deg]
  have h20ne : (20 : Padic 2) ≠ 0 := by
    rw [show (20 : Padic 2) = 4 * 5 by norm_num]
    exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_four_padic]; norm_num))
      (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
  have hf_deg : f.natDegree = 2 * g + 1 := by
    have hf' : f = C 20 * X ^ (2 * g + 1) + C 5 := by dsimp only [f]; simp only [map_ofNat]; ring
    rw [hf', natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul h20ne, natDegree_X_pow]
    · rw [natDegree_C_mul h20ne, natDegree_X_pow, natDegree_C]; omega
  have hf_lc : f.leadingCoeff = 20 := by
    have hf' : f = C 20 * X ^ (2 * g + 1) + C 5 := by dsimp only [f]; simp only [map_ofNat]; ring
    rw [hf', leadingCoeff_add_of_degree_lt']
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    · rw [degree_C (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num)),
        degree_C_mul h20ne, degree_X_pow]
      have hlt : (0 : ℕ) < 2 * g + 1 := by omega
      exact WithBot.coe_lt_coe.2 hlt
  have hsq_coeff : IsSquare ((-5 : Padic 2) ^ (u'.natDegree + u₀'.natDegree) / c₀) := by
    by_cases hq0 : q₀ = 0
    · rw [hq0, zero_pow (by omega), zero_mul, sub_zero] at hrel
      have hdeg_eq : 2 * p₀.natDegree = u'.natDegree + u₀'.natDegree := by
        rw [← natDegree_pow, hrel, hdeg_rhs]
      have hlc_eq : p₀.leadingCoeff ^ 2 = c₀ := by
        rw [← leadingCoeff_pow, hrel, hlc_rhs]
      rw [← hdeg_eq, ← hlc_eq]
      refine ⟨(-5 : Padic 2) ^ p₀.natDegree / p₀.leadingCoeff, ?_⟩
      rw [← sq, div_pow, ← pow_mul, mul_comm p₀.natDegree 2]
    · have hda : (p₀ ^ 2).natDegree = 2 * p₀.natDegree := natDegree_pow p₀ 2
      have hdb : (q₀ ^ 2 * f).natDegree = 2 * q₀.natDegree + (2 * g + 1) := by
        have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
        rw [natDegree_mul (pow_ne_zero 2 hq0) hf_ne, natDegree_pow, hf_deg]
      have hne_deg : (p₀ ^ 2).natDegree ≠ (q₀ ^ 2 * f).natDegree := by rw [hda, hdb]; omega
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · have hdeg_eq : 2 * q₀.natDegree + (2 * g + 1) = u'.natDegree + u₀'.natDegree := by
          rw [← hdb, ← hdeg_rhs, ← hrel, sub_eq_add_neg,
            natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_neg]), natDegree_neg]
        have hlc_eq : -(q₀.leadingCoeff ^ 2 * 20) = c₀ := by
          rw [← hlc_rhs, ← hrel, sub_eq_add_neg,
            leadingCoeff_add_of_degree_lt (by
              rw [degree_neg]
              exact degree_lt_degree hlt),
            leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_pow, hf_lc]
        rw [← hdeg_eq, ← hlc_eq]
        refine ⟨(-5 : Padic 2) ^ (q₀.natDegree + g) / (2 * q₀.leadingCoeff), ?_⟩
        have h5ne : (-5 : Padic 2) ≠ 0 := neg_ne_zero.2 (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
        have hden : -(q₀.leadingCoeff ^ 2 * 20) = (2 * q₀.leadingCoeff) ^ 2 * (-5) := by ring
        rw [hden, show 2 * q₀.natDegree + (2 * g + 1) = (q₀.natDegree + g) * 2 + 1 by omega,
          pow_succ, mul_div_mul_right _ _ h5ne, ← sq, div_pow, ← pow_mul]
      · have hdeg_eq : 2 * p₀.natDegree = u'.natDegree + u₀'.natDegree := by
          rw [← hda, ← hdeg_rhs, ← hrel, sub_eq_add_neg,
            natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg])]
        have hlc_eq : p₀.leadingCoeff ^ 2 = c₀ := by
          rw [← hlc_rhs, ← hrel, sub_eq_add_neg,
            leadingCoeff_add_of_degree_lt' (by
              rw [degree_neg]
              exact degree_lt_degree hgt),
            leadingCoeff_pow]
        rw [← hdeg_eq, ← hlc_eq]
        refine ⟨(-5 : Padic 2) ^ p₀.natDegree / p₀.leadingCoeff, ?_⟩
        rw [← sq, div_pow, ← pow_mul, mul_comm p₀.natDegree 2]
  rcases hsq_coeff with ⟨s, hs⟩
  refine ⟨ι s * p₀.eval₂ ι (-(w ^ 2)⁻¹), ?_⟩
  have hc₀K : ι c₀ ≠ 0 := by
    have h := hi.norm_map_of_map_zero (map_zero ι) c₀
    exact norm_pos_iff.mp (by rw [h]; exact norm_pos_iff.2 hc₀)
  have hsK : ι s * ι s = (-5 : K) ^ (u'.natDegree + u₀'.natDegree) / ι c₀ := by
    have := congrArg ι hs
    simpa [map_mul, map_div₀, map_pow, map_neg, map_ofNat] using this.symm
  calc (-5 : K) ^ (u'.natDegree + u₀'.natDegree) * (u'.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹))
      = ((-5 : K) ^ (u'.natDegree + u₀'.natDegree) / ι c₀) *
          (ι c₀ * (u'.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹))) := by
        rw [div_eq_mul_inv, mul_assoc _ (ι c₀)⁻¹, ← mul_assoc (ι c₀)⁻¹, inv_mul_cancel₀ hc₀K, one_mul]
    _ = (ι s * ι s) * (p₀.eval₂ ι (-(w ^ 2)⁻¹)) ^ 2 := by rw [← hsK, ← hev]
    _ = (ι s * p₀.eval₂ ι (-(w ^ 2)⁻¹)) * (ι s * p₀.eval₂ ι (-(w ^ 2)⁻¹)) := by ring

lemma I_factor_eq {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {a b v : Polynomial (Padic 2)}
    (hab_ne : a * b ≠ 0) (hab_deg : (a * b).natDegree < 2 * g + 1)
    (hdvd : a * b ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2)) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun u₀ v₀ : Polynomial (Padic 2) =>
      Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
    I (a * b) v = I a v * I b v := by
  intro f F I
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz'
    · rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
    · rcases Set.mem_singleton_iff.1 hz' with rfl
      have hcop : IsCoprime (a * b) (C 2 * v) := by
        have h2u : IsUnit (C (2 : Padic 2)) := isUnit_C.2 (isUnit_iff_ne_zero.2
          (norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)))
        rw [mul_comm (C 2) v]
        refine (isCoprime_mul_unit_right_right h2u (a * b) v).2 ?_
        rw [← EuclideanDomain.gcd_isUnit_iff]
        set d := EuclideanDomain.gcd (a * b) v
        have hd1 : d ∣ a * b := EuclideanDomain.gcd_dvd_left _ _
        have hd2 : d ∣ v := EuclideanDomain.gcd_dvd_right _ _
        have hdf : d ∣ f := by
          rcases hdvd with ⟨r, hr⟩
          have : f = v ^ 2 + (a * b) * r := by linear_combination hr
          rw [this]; exact dvd_add (dvd_pow hd2 (by omega)) (dvd_mul_of_dvd_left hd1 r)
        rcases isCoprime_f_of_deg_lt hi hw hab_ne hab_deg with ⟨s, t, hst⟩
        exact isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hd1 s) (dvd_mul_of_dvd_right hdf t))
      rcases hcop with ⟨s, t, hst⟩
      have h1 : ofF s * ofF (a * b) + ofF t * ofF (C 2 * v) = 1 := by
        have := congrArg ofF hst; simpa [map_add, map_mul, map_one] using this
      have hmem_ab : ofF (a * b) ∈ I a v * I b v := by
        rw [map_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
      have hmem_2v : ofF (C 2 * v) * (Y - ofF v) ∈ I a v * I b v := by
        rcases hdvd with ⟨r, hr⟩
        have heq : ofF (C 2 * v) * (Y - ofF v) = ofF (a * b) * ofF r - (Y - ofF v) * (Y - ofF v) := by
          rw [← map_mul, ← hr, map_sub, map_pow, map_mul, map_ofNat, map_ofNat]
          dsimp only [f] at hY2
          linear_combination hY2
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hmem_ab)
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hcomb : Y - ofF v = ofF s * (ofF (a * b) * (Y - ofF v)) + ofF t * (ofF (C 2 * v) * (Y - ofF v)) := by
        calc Y - ofF v = (ofF s * ofF (a * b) + ofF t * ofF (C 2 * v)) * (Y - ofF v) := by rw [h1, one_mul]
          _ = ofF s * (ofF (a * b) * (Y - ofF v)) + ofF t * (ofF (C 2 * v) * (Y - ofF v)) := by ring
      rw [hcomb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hmem_ab))
        (Ideal.mul_mem_left _ _ hmem_2v)
  · dsimp only [I]
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.1 hx₁ with rfl | hx₁' <;> rcases Set.mem_insert_iff.1 hx₂ with rfl | hx₂'
    · rw [← map_mul]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rcases Set.mem_singleton_iff.1 hx₂' with rfl
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rcases Set.mem_singleton_iff.1 hx₁' with rfl
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rcases Set.mem_singleton_iff.1 hx₁' with rfl
      rcases Set.mem_singleton_iff.1 hx₂' with rfl
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma ideal_mul_span_cancel {f D : Polynomial (Padic 2)} (hD : D ≠ 0)
    (J : Ideal (AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f)))
    (β : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f))
    (hmul : J * Ideal.span ({AdjoinRoot.of _ D} : Set _) =
      Ideal.span ({AdjoinRoot.of _ D} : Set _) * Ideal.span ({β} : Set _)) :
    J = Ideal.span ({β} : Set _) := by
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let ofF := AdjoinRoot.of F
  apply le_antisymm
  · intro z hz
    have hmem : z * ofF D ∈ Ideal.span ({ofF D} : Set (AdjoinRoot F)) * Ideal.span ({β} : Set (AdjoinRoot F)) := by
      rw [← hmul]; exact Ideal.mul_mem_mul hz (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨w, hw⟩
    have h0 : ofF D * (z - β * w) = 0 := by linear_combination hw
    rw [Ideal.mem_span_singleton]
    exact ⟨w, sub_eq_zero.1 (adjoinRoot_of_mul_cancel hD _ h0)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : ofF D * β ∈ J * Ideal.span ({ofF D} : Set (AdjoinRoot F)) := by
      rw [hmul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.subset_span (Set.mem_singleton _))
    have hle' : J * Ideal.span ({ofF D} : Set (AdjoinRoot F)) ≤
        Submodule.map (LinearMap.mulRight (AdjoinRoot F) (ofF D)) J := by
      rw [Ideal.mul_le]
      intro a ha b hb
      rcases Ideal.mem_span_singleton.1 hb with ⟨r, rfl⟩
      refine ⟨a * r, Ideal.mul_mem_right _ _ ha, ?_⟩
      change (a * r) * ofF D = a * (ofF D * r)
      ring
    rcases hle' hmem with ⟨y, hy, hy_eq⟩
    have h0 : ofF D * (β - y) = 0 := by
      have hy' : y * ofF D = ofF D * β := hy_eq
      linear_combination -hy'
    rw [sub_eq_zero.1 (adjoinRoot_of_mul_cancel hD _ h0)]
    exact hy

private lemma irred_to_prime {π : Polynomial (Padic 2)} (hπ : Irreducible π) : Prime π := by
  refine ⟨hπ.ne_zero, hπ.not_isUnit, fun a b hab => ?_⟩
  by_cases h : π ∣ a
  · exact Or.inl h
  · right
    have hcop : IsCoprime π a := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      set d := EuclideanDomain.gcd π a
      have hdπ : d ∣ π := EuclideanDomain.gcd_dvd_left π a
      rcases hdπ with ⟨r, hr⟩
      rcases hπ.isUnit_or_isUnit hr with hu | hr_u
      · exact hu
      · exfalso; apply h
        rcases hr_u.exists_right_inv with ⟨ri, hri⟩
        have hπd : π ∣ d := ⟨ri, by
          calc d = d * (r * ri) := by rw [hri, mul_one]
            _ = (d * r) * ri := by ring
            _ = π * ri := by rw [← hr]⟩
        exact dvd_trans hπd (EuclideanDomain.gcd_dvd_right π a)
    exact hcop.dvd_of_dvd_mul_left hab

private lemma compare_no_irred_dvd_beta {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {u' u₀' v v₀ : Polynomial (Padic 2)}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hu'_le : u'.natDegree ≤ g) (hu₀'_le : u₀'.natDegree ≤ g)
    (hcop_u'_vv : IsCoprime (EuclideanDomain.gcd u' u₀') (v - v₀))
    {β' : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1)))}
    {cβ : Padic 2} (hcβ_ne : cβ ≠ 0)
    (hL'2_eq :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) ^ 2 = Ideal.span ({β'} : Set (AdjoinRoot F)))
    (hnorm_β'_eq : normF (5 * (4 * X ^ (2 * g + 1) + 1)) β' = C cβ * (u' * u₀') ^ 2) :
    ∀ π : Polynomial (Padic 2), Irreducible π → ¬ (AdjoinRoot.of _ π ∣ β') := by
  let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let I := fun u₁ v₁ : Polynomial (Padic 2) =>
    Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  let L' : Ideal (AdjoinRoot F) := I u' v * I u₀' (-v₀)
  intro π hπ_irr hπ_dvd
  have hπ_prime : Prime π := irred_to_prime hπ_irr
  have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
  have hπ_norm : π ∣ (u' * u₀') ^ 2 := by
    rcases hπ_dvd with ⟨w₀, hw₀⟩
    have h1 : normF f β' = π ^ 2 * normF f w₀ := by rw [hw₀, normF_mul, normF_of]
    have h2 : π ∣ C cβ * (u' * u₀') ^ 2 := by rw [← hnorm_β'_eq, h1]; exact ⟨π * normF f w₀, by ring⟩
    rcases h2 with ⟨r, hr⟩
    refine ⟨C cβ⁻¹ * r, ?_⟩
    calc (u' * u₀') ^ 2 = C cβ⁻¹ * (C cβ * (u' * u₀') ^ 2) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcβ_ne, map_one, one_mul]
      _ = C cβ⁻¹ * (π * r) := by rw [hr]
      _ = π * (C cβ⁻¹ * r) := by ring
  have hπ_uu₀ : π ∣ u' ∨ π ∣ u₀' := hπ_prime.dvd_or_dvd (hπ_prime.dvd_of_dvd_pow hπ_norm)
  have hπ_deg_lt : π.natDegree < 2 * g + 1 := by
    rcases hπ_uu₀ with h | h
    · have := Polynomial.natDegree_le_of_dvd h hu'_m.ne_zero; omega
    · have := Polynomial.natDegree_le_of_dvd h hu₀'_m.ne_zero; omega
  have hπ_not_f : ¬ (π ∣ f) := by
    intro hf_dvd
    rcases isCoprime_f_of_deg_lt hi hw hπ_ne hπ_deg_lt with ⟨s, t, hst⟩
    exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right (dvd_refl π) s) (dvd_mul_of_dvd_right hf_dvd t)))
  have hL'2_sub : ∀ z ∈ L' ^ 2, ofF π ∣ z := by
    intro z hz
    change z ∈ (I u' v * I u₀' (-v₀)) ^ 2 at hz
    rw [hL'2_eq, Ideal.mem_span_singleton] at hz
    rcases hz with ⟨w₀, rfl⟩
    exact hπ_dvd.trans (dvd_mul_right β' w₀)
  have h2ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
  have hπ_not_2 : ¬ (π ∣ C (2 : Padic 2)) := fun hd =>
    hπ_irr.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 h2ne)))
  by_cases hπu' : π ∣ u'
  · by_cases hπu₀' : π ∣ u₀'
    · have hπ_not_vv : ¬ (π ∣ (v - v₀)) := by
        intro hdv
        have hdg : π ∣ EuclideanDomain.gcd u' u₀' := EuclideanDomain.dvd_gcd hπu' hπu₀'
        rcases hcop_u'_vv with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by
          rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hdg s) (dvd_mul_of_dvd_right hdv t)))
      have hmem : ((Y - ofF v) * (Y - ofF (-v₀))) ^ 2 ∈ L' ^ 2 := by
        rw [pow_two, pow_two]; exact Ideal.mul_mem_mul
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hsq_exp : ((Y - ofF v) * (Y - ofF (-v₀))) ^ 2 =
          ofF ((f - v * v₀) ^ 2 + (v₀ - v) ^ 2 * f) + ofF (C 2 * (f - v * v₀) * (v₀ - v)) * Y := by
        have h1 : (Y - ofF v) * (Y - ofF (-v₀)) = ofF (f - v * v₀) + ofF (v₀ - v) * Y := by
          rw [ofF.map_neg, ofF.map_sub, ofF.map_sub, ofF.map_mul v v₀]; linear_combination hY2
        rw [h1]
        have h2 : ofF (C 2 * (f - v * v₀) * (v₀ - v)) = 2 * ofF (f - v * v₀) * ofF (v₀ - v) := by
          rw [ofF.map_mul, ofF.map_mul, map_ofNat, map_ofNat]
        rw [h2, ofF.map_add, ofF.map_pow, ofF.map_mul, ofF.map_pow]
        linear_combination (ofF (v₀ - v)) ^ 2 * hY2
      have hπ_elem := hL'2_sub _ hmem
      rw [hsq_exp] at hπ_elem
      have hdvd_pair := ofF_dvd_decomp_iff.1 hπ_elem
      have hπ_not_v0v : ¬ (π ∣ (v₀ - v)) := fun hd => hπ_not_vv (by simpa [neg_sub] using hd.neg_right)
      have hπ_fvv : π ∣ (f - v * v₀) := by
        have h1 := hπ_prime.dvd_or_dvd hdvd_pair.2
        have h2 := h1.resolve_right hπ_not_v0v
        exact (hπ_prime.dvd_or_dvd h2).resolve_left hπ_not_2
      have hπ_v0f : π ∣ (v₀ - v) ^ 2 * f := by
        have := dvd_sub hdvd_pair.1 (dvd_pow hπ_fvv (by omega : 2 ≠ 0))
        simpa using this
      rcases hπ_prime.dvd_or_dvd hπ_v0f with h1 | h2
      · exact hπ_not_v0v (hπ_prime.dvd_of_dvd_pow h1)
      · exact hπ_not_f h2
    · have hmem : ((Y - ofF v) * ofF u₀') ^ 2 ∈ L' ^ 2 := by
        rw [pow_two, pow_two]; exact Ideal.mul_mem_mul
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert _ _)))
      have hsq_exp : ((Y - ofF v) * ofF u₀') ^ 2 =
          ofF (u₀' ^ 2 * (f + v ^ 2)) + ofF (-(C 2 * u₀' ^ 2 * v)) * Y := by
        have h2 : ofF (-(C 2 * u₀' ^ 2 * v)) = -(2 * ofF u₀' ^ 2 * ofF v) := by
          rw [ofF.map_neg, ofF.map_mul, ofF.map_mul, map_ofNat, map_ofNat, ofF.map_pow]
        rw [h2, ofF.map_mul, ofF.map_pow, ofF.map_add, ofF.map_pow]
        linear_combination ofF u₀' ^ 2 * hY2
      have hπ_elem := hL'2_sub _ hmem
      rw [hsq_exp] at hπ_elem
      have hdvd_pair := ofF_dvd_decomp_iff.1 hπ_elem
      have hπ_v : π ∣ v := by
        have h1 : π ∣ C 2 * u₀' ^ 2 * v := by simpa using hdvd_pair.2.neg_right
        rcases hπ_prime.dvd_or_dvd h1 with h2 | h3
        · rcases hπ_prime.dvd_or_dvd h2 with h4 | h5
          · exact (hπ_not_2 h4).elim
          · exact (hπu₀' (hπ_prime.dvd_of_dvd_pow h5)).elim
        · exact h3
      have hπ_fv2 : π ∣ f + v ^ 2 :=
        (hπ_prime.dvd_or_dvd hdvd_pair.1).resolve_left (fun h => hπu₀' (hπ_prime.dvd_of_dvd_pow h))
      exact hπ_not_f (by simpa using dvd_sub hπ_fv2 (dvd_pow hπ_v (by omega : 2 ≠ 0)))
  · have hmem : (ofF u' * (Y - ofF (-v₀))) ^ 2 ∈ L' ^ 2 := by
      rw [pow_two, pow_two]; exact Ideal.mul_mem_mul
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hsq_exp : (ofF u' * (Y - ofF (-v₀))) ^ 2 =
        ofF (u' ^ 2 * (f + v₀ ^ 2)) + ofF (C 2 * u' ^ 2 * v₀) * Y := by
      have h2 : ofF (C 2 * u' ^ 2 * v₀) = 2 * ofF u' ^ 2 * ofF v₀ := by
        rw [ofF.map_mul, ofF.map_mul, map_ofNat, map_ofNat, ofF.map_pow]
      rw [h2, ofF.map_mul, ofF.map_pow, ofF.map_add, ofF.map_pow, ofF.map_neg]
      linear_combination ofF u' ^ 2 * hY2
    have hπ_elem := hL'2_sub _ hmem
    rw [hsq_exp] at hπ_elem
    have hdvd_pair := ofF_dvd_decomp_iff.1 hπ_elem
    have hπ_v₀ : π ∣ v₀ := by
      rcases hπ_prime.dvd_or_dvd hdvd_pair.2 with h2 | h3
      · rcases hπ_prime.dvd_or_dvd h2 with h4 | h5
        · exact (hπ_not_2 h4).elim
        · exact (hπu' (hπ_prime.dvd_of_dvd_pow h5)).elim
      · exact h3
    have hπ_fv2 : π ∣ f + v₀ ^ 2 :=
      (hπ_prime.dvd_or_dvd hdvd_pair.1).resolve_left (fun h => hπu' (hπ_prime.dvd_of_dvd_pow h))
    exact hπ_not_f (by simpa using dvd_sub hπ_fv2 (dvd_pow hπ_v₀ (by omega : 2 ≠ 0)))

private lemma compare_small_g'_impossible {g g' : ℕ} (hg'_pos : 1 ≤ g') (hsmall : 2 * g' ≤ g)
    {u' u₀' v v₀ : Polynomial (Padic 2)}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hu'_deg : u'.natDegree = g') (hu₀'_deg : u₀'.natDegree = g')
    {β' : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1)))}
    {cβ : Padic 2} (hcβ_ne : cβ ≠ 0)
    (hL'2_eq :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) ^ 2 = Ideal.span ({β'} : Set (AdjoinRoot F)))
    (hnorm_β'_eq : normF (5 * (4 * X ^ (2 * g + 1) + 1)) β' = C cβ * (u' * u₀') ^ 2)
    (hno_irred_β' : ∀ π : Polynomial (Padic 2), Irreducible π → ¬ (AdjoinRoot.of _ π ∣ β')) : False := by
  let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let I := fun u₁ v₁ : Polynomial (Padic 2) =>
    Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
  let ofF := AdjoinRoot.of F
  let L' : Ideal (AdjoinRoot F) := I u' v * I u₀' (-v₀)
  have hη_mem : ofF ((u' * u₀') ^ 2) ∈ L' ^ 2 := by
    rw [ofF.map_pow, pow_two, pow_two]
    have h1 : ofF (u' * u₀') ∈ L' := by
      rw [ofF.map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
    exact Ideal.mul_mem_mul h1 h1
  change ofF ((u' * u₀') ^ 2) ∈ (I u' v * I u₀' (-v₀)) ^ 2 at hη_mem
  rw [hL'2_eq, Ideal.mem_span_singleton] at hη_mem
  rcases hη_mem with ⟨γ', hγ'⟩
  have hnorm_γ' : normF f γ' = C cβ⁻¹ * (u' * u₀') ^ 2 := by
    have h1 := congrArg (normF f) hγ'
    rw [normF_of, normF_mul, hnorm_β'_eq] at h1
    have hU2_ne : (u' * u₀') ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hu'_m.ne_zero hu₀'_m.ne_zero)
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 hcβ_ne) hU2_ne)
    calc C cβ * (u' * u₀') ^ 2 * normF f γ' = ((u' * u₀') ^ 2) ^ 2 := h1.symm
      _ = (C cβ * C cβ⁻¹) * ((u' * u₀') ^ 2 * (u' * u₀') ^ 2) := by
          rw [← map_mul, mul_inv_cancel₀ hcβ_ne, map_one, one_mul, sq]
      _ = C cβ * (u' * u₀') ^ 2 * (C cβ⁻¹ * (u' * u₀') ^ 2) := by ring
  obtain ⟨a, b, hγ'_dec⟩ := decomp_exists f γ'
  have hdeg_γ' : (normF f γ').natDegree = 4 * g' := by
    rw [hnorm_γ', natDegree_C_mul (inv_ne_zero hcβ_ne), natDegree_pow, hu'_m.natDegree_mul hu₀'_m]; omega
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hmax := (normF_natDegree_eq_max (g := g) a b).2 hb_ne
    rw [← normF_eq_of_decomp hγ'_dec, hdeg_γ'] at hmax
    omega
  rw [hb0, map_zero, zero_mul, add_zero] at hγ'_dec
  have ha_deg : a.natDegree = 2 * g' := by
    have h1 := (normF_natDegree_eq_max (g := g) a 0).1 rfl
    have hγ'_dec0 : γ' = AdjoinRoot.of _ a + AdjoinRoot.of _ 0 * AdjoinRoot.root _ := by
      rw [hγ'_dec, map_zero, zero_mul, add_zero]
    rw [← normF_eq_of_decomp hγ'_dec0, hdeg_γ'] at h1; omega
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, natDegree_zero] at ha_deg; omega
  have ha_dvd : a ∣ (u' * u₀') ^ 2 := by
    rw [← ofF_dvd_ofF_iff (f := f)]
    refine ⟨β', ?_⟩
    change ofF ((u' * u₀') ^ 2) = ofF a * β'
    rw [hγ', hγ'_dec, mul_comm]
  rcases ha_dvd with ⟨b_poly, hb_poly⟩
  have hb_deg : b_poly.natDegree = 2 * g' := by
    have hU2_deg : ((u' * u₀') ^ 2).natDegree = 4 * g' := by
      rw [natDegree_pow, hu'_m.natDegree_mul hu₀'_m]; omega
    have hb_ne : b_poly ≠ 0 := fun h0 => (pow_ne_zero 2 (mul_ne_zero hu'_m.ne_zero hu₀'_m.ne_zero))
      (by rw [hb_poly, h0, mul_zero])
    rw [hb_poly, natDegree_mul ha_ne hb_ne, ha_deg] at hU2_deg; omega
  have hβ'_eq_b : β' = ofF b_poly := by
    have h0 : ofF a * (β' - ofF b_poly) = 0 := by
      calc ofF a * (β' - ofF b_poly) = β' * ofF a - ofF (a * b_poly) := by rw [ofF.map_mul]; ring
        _ = ofF ((u' * u₀') ^ 2) - ofF ((u' * u₀') ^ 2) := by rw [← hγ'_dec, ← hγ', ← hb_poly]
        _ = 0 := sub_self _
    exact sub_eq_zero.1 (adjoinRoot_of_mul_cancel ha_ne _ h0)
  obtain ⟨π, hπ_irr, hπ_dvd⟩ := exists_irred_factor_of_deg_pos (2 * g') b_poly hb_deg (by omega)
  rcases hπ_dvd with ⟨q, hq⟩
  exact hno_irred_β' π hπ_irr ⟨ofF q, by change β' = ofF π * ofF q; rw [hβ'_eq_b, hq, ofF.map_mul]⟩

private lemma compare_construct_V {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {u' u₀' v v₀ : Polynomial (Padic 2)}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hu'_le : u'.natDegree ≤ g) (hu₀'_le : u₀'.natDegree ≤ g)
    (hu'_dvd : u' ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2))
    (hu₀'_dvd : u₀' ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v₀ ^ 2))
    (hcop_u'_vv : IsCoprime (EuclideanDomain.gcd u' u₀') (v - v₀)) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun u₁ v₁ : Polynomial (Padic 2) =>
      Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
    ∃ V : Polynomial (Padic 2), u' * u₀' ∣ f - V ^ 2 ∧ I (u' * u₀') V ≤ I u' v * I u₀' (-v₀) := by
  intro f F I
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  set d_gcd := EuclideanDomain.gcd u' u₀'
  have hd_u' : d_gcd ∣ u' := EuclideanDomain.gcd_dvd_left u' u₀'
  have hd_u₀' : d_gcd ∣ u₀' := EuclideanDomain.gcd_dvd_right u' u₀'
  have hd_ne : d_gcd ≠ 0 := fun h0 => hu'_m.ne_zero (zero_dvd_iff.1 (h0 ▸ hd_u'))
  have hd_v_add : d_gcd ∣ v + v₀ := by
    have hdiff : d_gcd ∣ (v - v₀) * (v + v₀) := by
      have h1 : (v - v₀) * (v + v₀) = (f - v₀ ^ 2) - (f - v ^ 2) := by ring
      rw [h1]; exact dvd_sub (hd_u₀'.trans hu₀'_dvd) (hd_u'.trans hu'_dvd)
    exact hcop_u'_vv.dvd_of_dvd_mul_left hdiff
  rcases hd_v_add with ⟨t_vv, ht_vv⟩
  let r_bez := EuclideanDomain.gcdA u' u₀'
  let s_bez := EuclideanDomain.gcdB u' u₀'
  have hbez : d_gcd = u' * r_bez + u₀' * s_bez := EuclideanDomain.gcd_eq_gcd_ab u' u₀'
  let V₁ : Polynomial (Padic 2) := v - u' * r_bez * t_vv
  have hV₁_u' : u' ∣ V₁ - v := ⟨-(r_bez * t_vv), by dsimp only [V₁]; ring⟩
  have hV₁_u₀' : u₀' ∣ V₁ + v₀ := by
    refine ⟨s_bez * t_vv, ?_⟩
    dsimp only [V₁]
    calc v - u' * r_bez * t_vv + v₀ = (v + v₀) - u' * r_bez * t_vv := by ring
      _ = d_gcd * t_vv - u' * r_bez * t_vv := by rw [ht_vv]
      _ = (u' * r_bez + u₀' * s_bez) * t_vv - u' * r_bez * t_vv := by rw [hbez]
      _ = u₀' * (s_bez * t_vv) := by ring
  rcases hd_u₀' with ⟨u₀_q, hu₀_q⟩
  let M : Polynomial (Padic 2) := u' * u₀_q
  have hMd_eq : M * d_gcd = u' * u₀' := by dsimp only [M]; rw [hu₀_q]; ring
  have hd_M : d_gcd ∣ M := dvd_mul_of_dvd_left hd_u' u₀_q
  have hM_dvd : M ∣ f - V₁ ^ 2 := by
    have hu'_fV1 : u' ∣ f - V₁ ^ 2 := by
      have h1 : f - V₁ ^ 2 = (f - v ^ 2) - (V₁ - v) * (V₁ + v) := by ring
      rw [h1]; exact dvd_sub hu'_dvd (dvd_mul_of_dvd_left hV₁_u' _)
    have hu₀'_fV1 : u₀' ∣ f - V₁ ^ 2 := by
      have h1 : f - V₁ ^ 2 = (f - v₀ ^ 2) - (V₁ + v₀) * (V₁ - v₀) := by ring
      rw [h1]; exact dvd_sub hu₀'_dvd (dvd_mul_of_dvd_left hV₁_u₀' _)
    rcases hu'_fV1 with ⟨q₁, hq₁⟩
    rcases hu₀'_fV1 with ⟨q₂, hq₂⟩
    have hq₁_dvd : u₀_q ∣ q₁ := by
      rcases hd_u' with ⟨u'_q, hu'_q⟩
      have hcop_q : IsCoprime u'_q u₀_q := by
        refine ⟨r_bez, s_bez, ?_⟩
        apply mul_left_cancel₀ hd_ne
        calc d_gcd * (r_bez * u'_q + s_bez * u₀_q) = (d_gcd * u'_q) * r_bez + (d_gcd * u₀_q) * s_bez := by ring
          _ = u' * r_bez + u₀' * s_bez := by rw [← hu'_q, ← hu₀_q]
          _ = d_gcd * 1 := by rw [mul_one, ← hbez]
      have h1 : u₀_q ∣ u'_q * q₁ := by
        refine ⟨q₂, ?_⟩
        apply mul_left_cancel₀ hd_ne
        calc d_gcd * (u'_q * q₁) = (d_gcd * u'_q) * q₁ := by ring
          _ = u' * q₁ := by rw [← hu'_q]
          _ = u₀' * q₂ := hq₁.symm.trans hq₂
          _ = d_gcd * (u₀_q * q₂) := by rw [hu₀_q]; ring
      exact hcop_q.symm.dvd_of_dvd_mul_left h1
    rcases hq₁_dvd with ⟨q₃, hq₃⟩
    exact ⟨q₃, by dsimp only [M]; rw [hq₁, hq₃]; ring⟩
  rcases hM_dvd with ⟨W_M, hW_M⟩
  have hcop_d_2V1 : IsCoprime d_gcd (C 2 * V₁) := by
    have h2u : IsUnit (C (2 : Padic 2)) := isUnit_C.2 (isUnit_iff_ne_zero.2
      (norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)))
    rw [mul_comm (C 2) V₁]
    refine (isCoprime_mul_unit_right_right h2u d_gcd V₁).2 ?_
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set k := EuclideanDomain.gcd d_gcd V₁
    have hk1 : k ∣ d_gcd := EuclideanDomain.gcd_dvd_left _ _
    have hk2 : k ∣ V₁ := EuclideanDomain.gcd_dvd_right _ _
    have hkf : k ∣ f := by
      have : f = V₁ ^ 2 + M * W_M := by linear_combination hW_M
      rw [this]; exact dvd_add (dvd_pow hk2 (by omega)) (dvd_mul_of_dvd_left (hk1.trans hd_M) _)
    have hd_deg : d_gcd.natDegree < 2 * g + 1 := by
      have := Polynomial.natDegree_le_of_dvd hd_u' hu'_m.ne_zero; omega
    rcases isCoprime_f_of_deg_lt hi hw hd_ne hd_deg with ⟨s, t, hst⟩
    exact isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hk1 s) (dvd_mul_of_dvd_right hkf t))
  rcases hcop_d_2V1 with ⟨a_h, b_h, hab_h⟩
  let V : Polynomial (Padic 2) := V₁ + M * (b_h * W_M)
  have hV_u' : u' ∣ V - v := by
    have : V - v = (V₁ - v) + u' * (u₀_q * (b_h * W_M)) := by dsimp only [V, M]; ring
    rw [this]; exact dvd_add hV₁_u' (dvd_mul_right u' _)
  have hV_u₀' : u₀' ∣ V + v₀ := by
    have hu₀'_M : u₀' ∣ M := by
      rcases hd_u' with ⟨u'_q, hu'_q⟩
      exact ⟨u'_q, by dsimp only [M]; rw [hu'_q, hu₀_q]; ring⟩
    have : V + v₀ = (V₁ + v₀) + M * (b_h * W_M) := by dsimp only [V]; ring
    rw [this]; exact dvd_add hV₁_u₀' (dvd_mul_of_dvd_left hu₀'_M _)
  have hV_sq : u' * u₀' ∣ f - V ^ 2 := by
    rw [← hMd_eq]
    rcases hd_M with ⟨M_q, hM_q⟩
    refine ⟨a_h * W_M - M_q * (b_h * W_M) ^ 2, ?_⟩
    have h1 : f - V ^ 2 = M * (W_M - C 2 * V₁ * (b_h * W_M) - M * (b_h * W_M) ^ 2) := by
      dsimp only [V]; simp only [map_ofNat]; linear_combination hW_M
    have h2 : W_M - C 2 * V₁ * (b_h * W_M) = d_gcd * (a_h * W_M) := by
      linear_combination -W_M * hab_h
    rw [h1, h2, hM_q]; ring
  refine ⟨V, hV_sq, ?_⟩
  rw [Ideal.span_le]
  intro z hz
  rcases Set.mem_insert_iff.1 hz with rfl | hz'
  · rw [ofF.map_mul]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
  · rcases Set.mem_singleton_iff.1 hz' with rfl
    have hYV1 : Y - ofF V ∈ I u' v := by
      rcases hV_u' with ⟨r, hr⟩
      have heq : Y - ofF V = (Y - ofF v) - ofF u' * ofF r := by rw [← ofF.map_mul, ← hr, ofF.map_sub]; ring
      rw [heq]; exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hYV2 : Y - ofF V ∈ I u₀' (-v₀) := by
      rcases hV_u₀' with ⟨r, hr⟩
      have heq : Y - ofF V = (Y - ofF (-v₀)) - ofF u₀' * ofF r := by
        rw [← ofF.map_mul u₀' r, ← hr, ofF.map_add V v₀, ofF.map_neg]; ring
      rw [heq]; exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hcop_U_2V : IsCoprime (u' * u₀') (C 2 * V) := by
      have h2u : IsUnit (C (2 : Padic 2)) := isUnit_C.2 (isUnit_iff_ne_zero.2
        (norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)))
      rw [mul_comm (C 2) V]
      refine (isCoprime_mul_unit_right_right h2u (u' * u₀') V).2 ?_
      refine IsCoprime.mul_left ?_ ?_
      · rw [← EuclideanDomain.gcd_isUnit_iff]
        set k := EuclideanDomain.gcd u' V
        have hk1 : k ∣ u' := EuclideanDomain.gcd_dvd_left _ _
        have hk2 : k ∣ V := EuclideanDomain.gcd_dvd_right _ _
        have hkf : k ∣ f := by
          rcases hV_sq with ⟨r, hr⟩
          have : f = V ^ 2 + u' * (u₀' * r) := by linear_combination hr
          rw [this]; exact dvd_add (dvd_pow hk2 (by omega)) (dvd_mul_of_dvd_left hk1 _)
        rcases isCoprime_f_of_deg_lt hi hw hu'_m.ne_zero (by omega) with ⟨s, t, hst⟩
        exact isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hk1 s) (dvd_mul_of_dvd_right hkf t))
      · rw [← EuclideanDomain.gcd_isUnit_iff]
        set k := EuclideanDomain.gcd u₀' V
        have hk1 : k ∣ u₀' := EuclideanDomain.gcd_dvd_left _ _
        have hk2 : k ∣ V := EuclideanDomain.gcd_dvd_right _ _
        have hkf : k ∣ f := by
          rcases hV_sq with ⟨r, hr⟩
          have : f = V ^ 2 + u₀' * (u' * r) := by linear_combination hr
          rw [this]; exact dvd_add (dvd_pow hk2 (by omega)) (dvd_mul_of_dvd_left hk1 _)
        rcases isCoprime_f_of_deg_lt hi hw hu₀'_m.ne_zero (by omega) with ⟨s, t, hst⟩
        exact isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hk1 s) (dvd_mul_of_dvd_right hkf t))
    rcases hcop_U_2V with ⟨s, t, hst⟩
    have h1 : ofF s * ofF (u' * u₀') + ofF t * ofF (C 2 * V) = 1 := by
      have := congrArg ofF hst; simpa [map_add, map_mul, map_one] using this
    have hmem_U : ofF (u' * u₀') ∈ I u' v * I u₀' (-v₀) := by
      rw [map_mul]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (Set.mem_insert _ _))
    have hmem_2V : ofF (C 2 * V) * (Y - ofF V) ∈ I u' v * I u₀' (-v₀) := by
      rcases hV_sq with ⟨r, hr⟩
      have heq : ofF (C 2 * V) * (Y - ofF V) = ofF (u' * u₀') * ofF r - (Y - ofF V) * (Y - ofF V) := by
        rw [← map_mul, ← hr, map_sub, map_pow, map_mul, map_ofNat, map_ofNat]
        dsimp only [f] at hY2
        linear_combination hY2
      rw [heq]; exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hmem_U) (Ideal.mul_mem_mul hYV1 hYV2)
    have hcomb : Y - ofF V = ofF s * (ofF (u' * u₀') * (Y - ofF V)) + ofF t * (ofF (C 2 * V) * (Y - ofF V)) := by
      calc Y - ofF V = (ofF s * ofF (u' * u₀') + ofF t * ofF (C 2 * V)) * (Y - ofF V) := by rw [h1, one_mul]
        _ = ofF s * (ofF (u' * u₀') * (Y - ofF V)) + ofF t * (ofF (C 2 * V) * (Y - ofF V)) := by ring
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hmem_U)) (Ideal.mul_mem_left _ _ hmem_2V)

private lemma C_mul_modByMonic {c : Padic 2} {P U : Polynomial (Padic 2)} (hU : U.Monic) :
    (C c * P) %ₘ U = C c * (P %ₘ U) := by
  have hdm : P %ₘ U + U * (P /ₘ U) = P := modByMonic_add_div P U
  have h1 : C c * P = C c * (P %ₘ U) + U * (C c * (P /ₘ U)) := by
    linear_combination C c * hdm.symm
  have hmul0 : (U * (C c * (P /ₘ U))) %ₘ U = 0 :=
    (modByMonic_eq_zero_iff_dvd hU).2 (dvd_mul_right U _)
  rw [h1, add_modByMonic, hmul0, add_zero]
  refine (modByMonic_eq_self_iff hU).2 ?_
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, degree_zero]
    exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hU.ne_zero)
  · by_cases h0 : P %ₘ U = 0
    · rw [h0, mul_zero, degree_zero]
      exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hU.ne_zero)
    · have hlt := degree_modByMonic_lt P hU
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.2 hc) h0), natDegree_C_mul hc,
        ← degree_eq_natDegree h0]
      exact hlt

private lemma compare_large_g'_find_eta
    {g g' : ℕ} (hg : 1 ≤ g) (hg'_pos : 1 ≤ g') (hlarge : g < 2 * g')
    {u' u₀' v v₀ V : Polynomial (Padic 2)}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hu'_deg : u'.natDegree = g') (hu₀'_deg : u₀'.natDegree = g')
    {β' : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1)))}
    {cβ : Padic 2} (hcβ_ne : cβ ≠ 0)
    (hL'2_eq :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) ^ 2 = Ideal.span ({β'} : Set (AdjoinRoot F)))
    (hL'_mul_conj :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) * Ideal.map (conjF f) (I u' v * I u₀' (-v₀)) =
        Ideal.span ({AdjoinRoot.of F (u' * u₀')} : Set (AdjoinRoot F)))
    (hI_V_le :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      I (u' * u₀') V ≤ I u' v * I u₀' (-v₀))
    (hnorm_β'_eq : normF (5 * (4 * X ^ (2 * g + 1) + 1)) β' = C cβ * (u' * u₀') ^ 2) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    ∃ (p q U_pol a : Polynomial (Padic 2)),
      (p ≠ 0 ∨ q ≠ 0) ∧
      U_pol ≠ 0 ∧ U_pol.natDegree ≤ g ∧
      normF f (AdjoinRoot.of F p + AdjoinRoot.of F q * AdjoinRoot.root F) = (u' * u₀') * U_pol ∧
      (AdjoinRoot.of F p + AdjoinRoot.of F q * AdjoinRoot.root F) ^ 2 = β' * AdjoinRoot.of F a ∧
      a ^ 2 = C cβ⁻¹ * U_pol ^ 2 ∧ a.natDegree = U_pol.natDegree ∧ a ≠ 0 := by
  let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let I := fun u₁ v₁ : Polynomial (Padic 2) =>
    Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  let L' : Ideal (AdjoinRoot F) := I u' v * I u₀' (-v₀)
  set kp := g' + g / 2 + 1
  set kq := g' - g / 2
  have hdim : 2 * g' < kp + kq := by omega
  set Uprod := u' * u₀'
  have hUprod_m : Uprod.Monic := hu'_m.mul hu₀'_m
  have hUprod_deg : Uprod.natDegree = 2 * g' := by
    dsimp only [Uprod]; rw [hu'_m.natDegree_mul hu₀'_m, hu'_deg, hu₀'_deg]; omega
  let basisPoly : Fin (kp + kq) → Polynomial (Padic 2) := fun j =>
    if h : j.val < kp then X ^ j.val else X ^ (j.val - kp) * V
  let A_mat : Fin (2 * g') → Fin (kp + kq) → Padic 2 := fun i j =>
    ((basisPoly j) %ₘ Uprod).coeff i.val
  obtain ⟨vec, hvec_ne, hvec_eq⟩ := exists_nontrivial_kernel (2 * g') (kp + kq) hdim A_mat
  let p : Polynomial (Padic 2) := ∑ i ∈ Finset.range kp, Polynomial.monomial i
    (if h : i < kp + kq then vec ⟨i, h⟩ else 0)
  let q : Polynomial (Padic 2) := ∑ i ∈ Finset.range kq, Polynomial.monomial i
    (if h : kp + i < kp + kq then vec ⟨kp + i, h⟩ else 0)
  have hp_deg : p.natDegree ≤ g' + g / 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
    dsimp only [p]; rw [coeff_sum_monomial]
    simp only [show ¬ k < kp by omega, ite_false]
  have hq_deg : q.natDegree ≤ g' - g / 2 - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
    dsimp only [q]; rw [coeff_sum_monomial]
    simp only [show ¬ k < kq by omega, ite_false]
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hvec_ne; ext ⟨j, hj⟩
    by_cases hlt : j < kp
    · have hc := congrArg (fun P : Polynomial (Padic 2) => P.coeff j) hboth.1
      dsimp only [p] at hc; rw [coeff_sum_monomial] at hc
      simp only [hlt, hj, dite_true, ite_true, coeff_zero] at hc; exact hc
    · have hc := congrArg (fun P : Polynomial (Padic 2) => P.coeff (j - kp)) hboth.2
      dsimp only [q] at hc; rw [coeff_sum_monomial] at hc
      have hj2 : j - kp < kq := by omega
      have hjeq : kp + (j - kp) = j := by omega
      simp only [hj2, ite_true, hjeq, hj, dite_true, coeff_zero] at hc; exact hc
  have hcomb_eq : p + q * V = ∑ j : Fin (kp + kq), C (vec j) * basisPoly j := by
    have hsplit : ∑ j : Fin (kp + kq), C (vec j) * basisPoly j =
        (∑ i ∈ Finset.range kp, if h : i < kp + kq then C (vec ⟨i, h⟩) * X ^ i else 0) +
        (∑ i ∈ Finset.range kq, if h : kp + i < kp + kq then C (vec ⟨kp + i, h⟩) * (X ^ i * V) else 0) := by
      rw [Fin.sum_univ_add]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi2 : i.val < kp + kq := by omega
        simp only [hi2, dite_true, basisPoly, Fin.val_castAdd, i.isLt]
        rfl
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi2 : kp + i.val < kp + kq := by omega
        have hnot : ¬ (kp + i.val < kp) := by omega
        simp only [hi2, dite_true, basisPoly, Fin.val_natAdd, hnot, dite_false, Nat.add_sub_cancel_left]
        rfl
    rw [hsplit]
    congr 1
    · dsimp only [p]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : i < kp + kq := by have := Finset.mem_range.1 hi; omega
      simp only [hi2, dite_true, ← Polynomial.C_mul_X_pow_eq_monomial]
    · dsimp only [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : kp + i < kp + kq := by have := Finset.mem_range.1 hi; omega
      simp only [hi2, dite_true, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  have hUprod_dvd_pq : Uprod ∣ p + q * V := by
    rw [← modByMonic_eq_zero_iff_dvd hUprod_m]
    have hUprod_ne1 : Uprod ≠ 1 := by
      intro h1; have := congrArg Polynomial.natDegree h1; rw [hUprod_deg, natDegree_one] at this; omega
    have hrem_lt : ((p + q * V) %ₘ Uprod).natDegree < 2 * g' := by
      rw [← hUprod_deg]; exact natDegree_modByMonic_lt _ hUprod_m hUprod_ne1
    have hmod_sum : (p + q * V) %ₘ Uprod = ∑ j : Fin (kp + kq), C (vec j) * ((basisPoly j) %ₘ Uprod) := by
      rw [hcomb_eq]
      have hlin : ∀ (s : Finset (Fin (kp + kq))),
          (∑ j ∈ s, C (vec j) * basisPoly j) %ₘ Uprod =
          ∑ j ∈ s, C (vec j) * ((basisPoly j) %ₘ Uprod) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [zero_modByMonic]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, ih, C_mul_modByMonic hUprod_m]
      exact hlin Finset.univ
    ext k
    rw [coeff_zero]
    by_cases hk : k < 2 * g'
    · rw [hmod_sum, sum_coeff]
      have hterm : ∀ j ∈ Finset.univ, (C (vec j) * ((basisPoly j) %ₘ Uprod)).coeff k =
          A_mat ⟨k, hk⟩ j * vec j := fun j _ => by
        rw [coeff_C_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      exact hvec_eq ⟨k, hk⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  let η : AdjoinRoot F := ofF p + ofF q * Y
  have hη_L' : η ∈ L' := by
    apply hI_V_le
    rcases hUprod_dvd_pq with ⟨s, hs⟩
    have heq : η = ofF Uprod * ofF s + ofF q * (Y - ofF V) := by
      dsimp only [η]; rw [← ofF.map_mul, ← hs, ofF.map_add, ofF.map_mul]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hNη_ne : normF f η ≠ 0 := by
    intro h0
    rw [normF_eq_of_decomp rfl] at h0
    by_cases hq0 : q = 0
    · rw [hq0, zero_pow (by omega), zero_mul, sub_zero] at h0
      exact (hpq_ne.resolve_right (not_not.2 hq0)) (eq_zero_of_pow_eq_zero h0)
    · have hmax := (normF_natDegree_eq_max (g := g) p q).2 hq0
      rw [h0, natDegree_zero] at hmax; omega
  have hNη_deg : (normF f η).natDegree ≤ 2 * g' + g := by
    rw [normF_eq_of_decomp rfl]
    by_cases hq0 : q = 0
    · rw [(normF_natDegree_eq_max (g := g) p q).1 hq0]; omega
    · rw [(normF_natDegree_eq_max (g := g) p q).2 hq0]; omega
  have hUprod_dvd_Nη : Uprod ∣ normF f η := by
    rw [← ofF_dvd_ofF_iff (f := f), ← Ideal.mem_span_singleton]
    change ofF (normF f η) ∈ Ideal.span ({AdjoinRoot.of F (u' * u₀')} : Set (AdjoinRoot F))
    rw [← hL'_mul_conj, ← mul_conjF_eq_of_normF]
    exact Ideal.mul_mem_mul hη_L' (Ideal.mem_map_of_mem (conjF f) hη_L')
  rcases hUprod_dvd_Nη with ⟨U_pol, hU_pol⟩
  have hU_ne : U_pol ≠ 0 := fun h0 => hNη_ne (by rw [hU_pol, h0, mul_zero])
  have hU_deg : U_pol.natDegree ≤ g := by
    have : (normF f η).natDegree = 2 * g' + U_pol.natDegree := by
      rw [hU_pol, hUprod_m.natDegree_mul' hU_ne, hUprod_deg]
    omega
  have hη2_mem : η ^ 2 ∈ L' ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hη_L' hη_L'
  change η ^ 2 ∈ (I u' v * I u₀' (-v₀)) ^ 2 at hη2_mem
  rw [hL'2_eq, Ideal.mem_span_singleton] at hη2_mem
  rcases hη2_mem with ⟨γ', hγ'⟩
  have hnorm_γ' : normF f γ' = C cβ⁻¹ * U_pol ^ 2 := by
    have h1 := congrArg (normF f) hγ'
    rw [pow_two η, normF_mul, normF_mul, ← sq, hnorm_β'_eq, hU_pol] at h1
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 hcβ_ne) (pow_ne_zero 2 hUprod_m.ne_zero))
    calc C cβ * Uprod ^ 2 * normF f γ' = (Uprod * U_pol) ^ 2 := h1.symm
      _ = (C cβ * C cβ⁻¹) * (Uprod ^ 2 * U_pol ^ 2) := by
          rw [← map_mul, mul_inv_cancel₀ hcβ_ne, map_one, one_mul]; ring
      _ = C cβ * Uprod ^ 2 * (C cβ⁻¹ * U_pol ^ 2) := by ring
  obtain ⟨a, b, hγ'_dec⟩ := decomp_exists f γ'
  have hdeg_γ' : (normF f γ').natDegree = 2 * U_pol.natDegree := by
    rw [hnorm_γ', natDegree_C_mul (inv_ne_zero hcβ_ne), natDegree_pow]
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hmax := (normF_natDegree_eq_max (g := g) a b).2 hb_ne
    rw [← normF_eq_of_decomp hγ'_dec, hdeg_γ'] at hmax; omega
  rw [hb0, map_zero, zero_mul, add_zero] at hγ'_dec
  have ha_sq : a ^ 2 = C cβ⁻¹ * U_pol ^ 2 := by
    have hγ'_dec0 : γ' = AdjoinRoot.of _ a + AdjoinRoot.of _ 0 * AdjoinRoot.root _ := by
      rw [hγ'_dec, map_zero, zero_mul, add_zero]
    have h1 := normF_eq_of_decomp hγ'_dec0
    rw [zero_pow (by omega), zero_mul, sub_zero] at h1
    exact h1.symm.trans hnorm_γ'
  have ha_deg : a.natDegree = U_pol.natDegree := by
    have h1 : 2 * a.natDegree = 2 * U_pol.natDegree := by
      rw [← natDegree_pow, ha_sq, natDegree_C_mul (inv_ne_zero hcβ_ne), natDegree_pow]
    omega
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at ha_sq
    exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero hcβ_ne)) (pow_ne_zero 2 hU_ne) ha_sq.symm
  exact ⟨p, q, U_pol, a, hpq_ne, hU_ne, hU_deg, hU_pol, hγ'.trans (by rw [hγ'_dec]), ha_sq, ha_deg, ha_ne⟩

private lemma compare_large_g'_peel_gcd {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {u' u₀' p q U_pol a : Polynomial (Padic 2)}
    {β' : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1)))}
    {cβ : Padic 2} (hcβ_ne : cβ ≠ 0)
    (hpq_ne : p ≠ 0 ∨ q ≠ 0) (hU_ne : U_pol ≠ 0) (hU_deg : U_pol.natDegree ≤ g)
    (hU_pol :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      normF f (AdjoinRoot.of F p + AdjoinRoot.of F q * AdjoinRoot.root F) = (u' * u₀') * U_pol)
    (hη2_eq :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      (AdjoinRoot.of F p + AdjoinRoot.of F q * AdjoinRoot.root F) ^ 2 = β' * AdjoinRoot.of F a)
    (ha_sq : a ^ 2 = C cβ⁻¹ * U_pol ^ 2) (ha_deg : a.natDegree = U_pol.natDegree) (ha_ne : a ≠ 0)
    (hno_irred_β' : ∀ π : Polynomial (Padic 2), Irreducible π → ¬ (AdjoinRoot.of _ π ∣ β')) :
    ∃ (p₀ q₀ : Polynomial (Padic 2)) (c₀ : Padic 2),
      c₀ ≠ 0 ∧ p₀ ^ 2 - q₀ ^ 2 * (5 * (4 * X ^ (2 * g + 1) + 1)) = C c₀ * (u' * u₀') := by
  let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := root_sq_eq f
  let η : AdjoinRoot F := ofF p + ofF q * Y
  set r := EuclideanDomain.gcd p q
  have hr_ne : r ≠ 0 := by
    intro h0
    have hp0 : p = 0 := zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left p q)
    have hq0 : q = 0 := zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right p q)
    rcases hpq_ne with h | h <;> exact h (by assumption)
  rcases EuclideanDomain.gcd_dvd_left p q with ⟨p₀, hp₀⟩
  rcases EuclideanDomain.gcd_dvd_right p q with ⟨q₀, hq₀⟩
  change p = r * p₀ at hp₀
  change q = r * q₀ at hq₀
  have hcop_p₀q₀ : IsCoprime p₀ q₀ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hr_ne
    calc r * (EuclideanDomain.gcdA p q * p₀ + EuclideanDomain.gcdB p q * q₀)
        = (r * p₀) * EuclideanDomain.gcdA p q + (r * q₀) * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₀, ← hq₀]
      _ = r * 1 := by rw [mul_one, ← EuclideanDomain.gcd_eq_gcd_ab p q]
  let η₀ : AdjoinRoot F := ofF p₀ + ofF q₀ * Y
  have hη_fac : η = ofF r * η₀ := by
    calc η = ofF p + ofF q * Y := rfl
      _ = ofF (r * p₀) + ofF (r * q₀) * Y := by rw [← hp₀, ← hq₀]
      _ = ofF r * η₀ := by dsimp only [η₀]; rw [ofF.map_mul r p₀, ofF.map_mul r q₀]; ring
  have hrel_ra : ofF (r ^ 2) * η₀ ^ 2 = β' * ofF a := by
    rw [ofF.map_pow, ← mul_pow, ← hη_fac]
    exact hη2_eq
  have ha_dvd_r2 : a ∣ r ^ 2 := by
    set g₁ := EuclideanDomain.gcd a (r ^ 2)
    have hg₁_a : g₁ ∣ a := EuclideanDomain.gcd_dvd_left a (r ^ 2)
    have hg₁_r2 : g₁ ∣ r ^ 2 := EuclideanDomain.gcd_dvd_right a (r ^ 2)
    have hg₁_ne : g₁ ≠ 0 := fun h0 => ha_ne (zero_dvd_iff.1 (h0 ▸ hg₁_a))
    rcases hg₁_a with ⟨a', ha'⟩
    rcases hg₁_r2 with ⟨r', hr'⟩
    have ha'_ne : a' ≠ 0 := fun h0 => ha_ne (by rw [ha', h0, mul_zero])
    have hcop_a'r' : IsCoprime a' r' := by
      refine ⟨EuclideanDomain.gcdA a (r ^ 2), EuclideanDomain.gcdB a (r ^ 2), ?_⟩
      apply mul_left_cancel₀ hg₁_ne
      calc g₁ * (EuclideanDomain.gcdA a (r ^ 2) * a' + EuclideanDomain.gcdB a (r ^ 2) * r')
          = (g₁ * a') * EuclideanDomain.gcdA a (r ^ 2) + (g₁ * r') * EuclideanDomain.gcdB a (r ^ 2) := by ring
        _ = a * EuclideanDomain.gcdA a (r ^ 2) + r ^ 2 * EuclideanDomain.gcdB a (r ^ 2) := by rw [← ha', ← hr']
        _ = g₁ * 1 := by rw [mul_one, ← EuclideanDomain.gcd_eq_gcd_ab a (r ^ 2)]
    by_cases ha'_deg : a'.natDegree = 0
    · have ha'_u : IsUnit a' := isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree ha'_ne, ha'_deg]; rfl)
      rcases ha'_u.exists_right_inv with ⟨a'i, ha'i⟩
      exact ⟨a'i * r', by
        calc r ^ 2 = g₁ * r' := hr'
          _ = g₁ * (a' * a'i) * r' := by rw [ha'i, mul_one]
          _ = (g₁ * a') * (a'i * r') := by ring
          _ = a * (a'i * r') := by rw [← ha']⟩
    · exfalso
      obtain ⟨π, hπ_irr, hπ_a'⟩ := exists_irred_factor_of_deg_pos a'.natDegree a' rfl (by omega)
      have hπ_prime : Prime π := irred_to_prime hπ_irr
      have hπ_not_r' : ¬ (π ∣ r') := by
        intro hr'd
        rcases hcop_a'r' with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hπ_a' s) (dvd_mul_of_dvd_right hr'd t)))
      have hcancel : ofF r' * η₀ ^ 2 = β' * ofF a' := by
        have h0 : ofF g₁ * (ofF r' * η₀ ^ 2 - β' * ofF a') = 0 := by
          calc ofF g₁ * (ofF r' * η₀ ^ 2 - β' * ofF a')
              = ofF (g₁ * r') * η₀ ^ 2 - β' * ofF (g₁ * a') := by rw [ofF.map_mul g₁ r', ofF.map_mul g₁ a']; ring
            _ = ofF (r ^ 2) * η₀ ^ 2 - β' * ofF a := by rw [← hr', ← ha']
            _ = 0 := sub_eq_zero.2 hrel_ra
        exact sub_eq_zero.1 (adjoinRoot_of_mul_cancel hg₁_ne _ h0)
      have hπ_η02 : ofF π ∣ ofF r' * η₀ ^ 2 := by
        rcases hπ_a' with ⟨w₀, hw₀⟩
        exact ⟨β' * ofF w₀, by rw [hcancel, hw₀, ofF.map_mul π w₀]; ring⟩
      have hη02_exp : ofF r' * η₀ ^ 2 = ofF (r' * (p₀ ^ 2 + q₀ ^ 2 * f)) + ofF (r' * (C 2 * p₀ * q₀)) * Y := by
        dsimp only [η₀]
        have h2 : ofF (r' * (C 2 * p₀ * q₀)) = ofF r' * (2 * ofF p₀ * ofF q₀) := by
          rw [ofF.map_mul r' _, ofF.map_mul (C 2 * p₀) q₀, ofF.map_mul (C 2) p₀, map_ofNat, map_ofNat]
        rw [h2, ofF.map_mul r' _, ofF.map_add (p₀ ^ 2) _, ofF.map_pow p₀ 2, ofF.map_mul (q₀ ^ 2) f, ofF.map_pow q₀ 2]
        linear_combination ofF r' * ofF q₀ ^ 2 * hY2
      rw [hη02_exp] at hπ_η02
      rcases ofF_dvd_decomp_iff.1 hπ_η02 with ⟨hd1, hd2⟩
      have hπ_sum : π ∣ p₀ ^ 2 + q₀ ^ 2 * f := (hπ_prime.dvd_or_dvd hd1).resolve_left hπ_not_r'
      have hπ_2pq : π ∣ C 2 * p₀ * q₀ := (hπ_prime.dvd_or_dvd hd2).resolve_left hπ_not_r'
      have h2ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
      have hπ_not_2 : ¬ (π ∣ C (2 : Padic 2)) := fun hd =>
        hπ_irr.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 h2ne)))
      have hπ_pq : π ∣ p₀ ∨ π ∣ q₀ := by
        rcases hπ_prime.dvd_or_dvd hπ_2pq with h1 | h2
        · exact Or.inl ((hπ_prime.dvd_or_dvd h1).resolve_left hπ_not_2)
        · exact Or.inr h2
      have hπ_deg_lt : π.natDegree < 2 * g + 1 := by
        have h1 : π ∣ a := hπ_a'.trans ⟨g₁, by rw [ha', mul_comm]⟩
        have := Polynomial.natDegree_le_of_dvd h1 ha_ne; omega
      have hπ_not_f : ¬ (π ∣ f) := by
        intro hf_dvd
        rcases isCoprime_f_of_deg_lt hi hw hπ_irr.ne_zero hπ_deg_lt with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right (dvd_refl π) s) (dvd_mul_of_dvd_right hf_dvd t)))
      rcases hπ_pq with hπp | hπq
      · have hπ_q2f : π ∣ q₀ ^ 2 * f := by simpa using dvd_sub hπ_sum (dvd_pow hπp (by omega : 2 ≠ 0))
        have hπq : π ∣ q₀ := hπ_prime.dvd_of_dvd_pow ((hπ_prime.dvd_or_dvd hπ_q2f).resolve_right hπ_not_f)
        rcases hcop_p₀q₀ with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hπp s) (dvd_mul_of_dvd_right hπq t)))
      · have hπ_p2 : π ∣ p₀ ^ 2 := by simpa using dvd_sub hπ_sum (dvd_mul_of_dvd_left (dvd_pow hπq (by omega : 2 ≠ 0)) f)
        have hπp : π ∣ p₀ := hπ_prime.dvd_of_dvd_pow hπ_p2
        rcases hcop_p₀q₀ with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hπp s) (dvd_mul_of_dvd_right hπq t)))
  rcases ha_dvd_r2 with ⟨t_ra, ht_ra⟩
  have ht_ne : t_ra ≠ 0 := fun h0 => (pow_ne_zero 2 hr_ne) (by rw [ht_ra, h0, mul_zero])
  have ht_deg : t_ra.natDegree = 0 := by
    by_contra hpos
    obtain ⟨π, hπ_irr, hπ_t⟩ := exists_irred_factor_of_deg_pos t_ra.natDegree t_ra rfl (by omega)
    have hβ'_eq : β' = ofF t_ra * η₀ ^ 2 := by
      have h0 : ofF a * (β' - ofF t_ra * η₀ ^ 2) = 0 := by
        calc ofF a * (β' - ofF t_ra * η₀ ^ 2) = β' * ofF a - ofF (a * t_ra) * η₀ ^ 2 := by rw [ofF.map_mul a t_ra]; ring
          _ = β' * ofF a - ofF (r ^ 2) * η₀ ^ 2 := by rw [← ht_ra]
          _ = 0 := sub_eq_zero.2 hrel_ra.symm
      exact sub_eq_zero.1 (adjoinRoot_of_mul_cancel ha_ne _ h0)
    rcases hπ_t with ⟨w₀, hw₀⟩
    exact hno_irred_β' π hπ_irr ⟨ofF w₀ * η₀ ^ 2, by change β' = ofF π * (ofF w₀ * η₀ ^ 2); rw [hβ'_eq, hw₀, ofF.map_mul π w₀]; ring⟩
  have hU_eq_r2 : ∃ c₀ : Padic 2, c₀ ≠ 0 ∧ U_pol = C c₀ * r ^ 2 := by
    set t0 := t_ra.coeff 0
    have ht_C : t_ra = C t0 := eq_C_of_natDegree_eq_zero ht_deg
    have ht0_ne : t0 ≠ 0 := fun h0 => ht_ne (by rw [ht_C, h0, map_zero])
    have ha_eq : a = C t0⁻¹ * r ^ 2 := by
      calc a = C t0⁻¹ * (C t0 * a) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0_ne, map_one, one_mul]
        _ = C t0⁻¹ * r ^ 2 := by rw [mul_comm (C t0), ← ht_C, ← ht_ra]
    have hU2_eq : U_pol ^ 2 = C (cβ * (t0⁻¹) ^ 2) * (r ^ 2) ^ 2 := by
      have h1 : C cβ * a ^ 2 = U_pol ^ 2 := by
        rw [ha_sq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcβ_ne, map_one, one_mul]
      rw [← h1, ha_eq, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    have hU_dvd_r2 : r ^ 2 ∣ U_pol := by
      set g₂ := EuclideanDomain.gcd U_pol (r ^ 2)
      have hg₂_ne : g₂ ≠ 0 := fun h0 => hU_ne (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
      rcases EuclideanDomain.gcd_dvd_left U_pol (r ^ 2) with ⟨U₁, hU₁⟩
      rcases EuclideanDomain.gcd_dvd_right U_pol (r ^ 2) with ⟨R₁, hR₁⟩
      have hcop1 : IsCoprime U₁ R₁ := by
        refine ⟨EuclideanDomain.gcdA U_pol (r ^ 2), EuclideanDomain.gcdB U_pol (r ^ 2), ?_⟩
        apply mul_left_cancel₀ hg₂_ne
        calc g₂ * (EuclideanDomain.gcdA U_pol (r ^ 2) * U₁ + EuclideanDomain.gcdB U_pol (r ^ 2) * R₁)
            = (g₂ * U₁) * EuclideanDomain.gcdA U_pol (r ^ 2) + (g₂ * R₁) * EuclideanDomain.gcdB U_pol (r ^ 2) := by ring
          _ = U_pol * EuclideanDomain.gcdA U_pol (r ^ 2) + r ^ 2 * EuclideanDomain.gcdB U_pol (r ^ 2) := by rw [← hU₁, ← hR₁]
          _ = g₂ * 1 := by rw [mul_one, ← EuclideanDomain.gcd_eq_gcd_ab U_pol (r ^ 2)]
      have hR₁_dvd : R₁ ∣ U₁ ^ 2 := by
        refine ⟨C (cβ * (t0⁻¹) ^ 2) * R₁, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hg₂_ne)
        calc g₂ ^ 2 * U₁ ^ 2 = U_pol ^ 2 := by rw [hU₁]; ring
          _ = C (cβ * (t0⁻¹) ^ 2) * (r ^ 2) ^ 2 := hU2_eq
          _ = g₂ ^ 2 * (R₁ * (C (cβ * (t0⁻¹) ^ 2) * R₁)) := by rw [hR₁]; ring
      have hR₁_unit : IsUnit R₁ := by
        have hd1 : R₁ ∣ 1 := by
          rcases IsCoprime.pow_left (m := 2) hcop1 with ⟨s, t, hst⟩
          rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hR₁_dvd s) (dvd_mul_of_dvd_right (dvd_refl R₁) t)
        exact isUnit_of_dvd_one hd1
      rcases hR₁_unit.exists_right_inv with ⟨R₁i, hR₁i⟩
      exact ⟨R₁i * U₁, by
        calc U_pol = g₂ * U₁ := hU₁
          _ = g₂ * (R₁ * R₁i) * U₁ := by rw [hR₁i, mul_one]
          _ = (g₂ * R₁) * (R₁i * U₁) := by ring
          _ = r ^ 2 * (R₁i * U₁) := by rw [← hR₁]⟩
    rcases hU_dvd_r2 with ⟨cp, hcp⟩
    have hcp_ne : cp ≠ 0 := fun h0 => hU_ne (by rw [hcp, h0, mul_zero])
    have hcp_deg : cp.natDegree = 0 := by
      have h1 : (U_pol ^ 2).natDegree = 2 * (r ^ 2).natDegree := by
        rw [hU2_eq, natDegree_C_mul (mul_ne_zero hcβ_ne (pow_ne_zero 2 (inv_ne_zero ht0_ne))), natDegree_pow]
      have h2 : U_pol.natDegree = (r ^ 2).natDegree + cp.natDegree := by
        rw [hcp, natDegree_mul (pow_ne_zero 2 hr_ne) hcp_ne]
      rw [natDegree_pow] at h1; omega
    set c0 := cp.coeff 0
    have hcp_C : cp = C c0 := eq_C_of_natDegree_eq_zero hcp_deg
    exact ⟨c0, fun h0 => hcp_ne (by rw [hcp_C, h0, map_zero]), by rw [hcp, hcp_C, mul_comm]⟩
  rcases hU_eq_r2 with ⟨c₀, hc₀_ne, hU_c₀⟩
  refine ⟨p₀, q₀, c₀, hc₀_ne, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr_ne)
  calc r ^ 2 * (p₀ ^ 2 - q₀ ^ 2 * f) = (r * p₀) ^ 2 - (r * q₀) ^ 2 * f := by ring
    _ = p ^ 2 - q ^ 2 * f := by rw [← hp₀, ← hq₀]
    _ = normF f η := (normF_eq_of_decomp rfl).symm
    _ = (u' * u₀') * (C c₀ * r ^ 2) := by rw [hU_pol, hU_c₀]
    _ = r ^ 2 * (C c₀ * (u' * u₀')) := by ring

private lemma compare_large_g'_rel {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g g' : ℕ} (hg : 1 ≤ g) (hg'_pos : 1 ≤ g') (hlarge : g < 2 * g')
    {w : K} (hw : w ^ (2 * g + 1) = 2)
    {u' u₀' v v₀ V : Polynomial (Padic 2)}
    (hu'_m : u'.Monic) (hu₀'_m : u₀'.Monic) (hu'_deg : u'.natDegree = g') (hu₀'_deg : u₀'.natDegree = g')
    {β' : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1)))}
    {cβ : Padic 2} (hcβ_ne : cβ ≠ 0)
    (hL'2_eq :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) ^ 2 = Ideal.span ({β'} : Set (AdjoinRoot F)))
    (hL'_mul_conj :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u' v * I u₀' (-v₀)) * Ideal.map (conjF f) (I u' v * I u₀' (-v₀)) =
        Ideal.span ({AdjoinRoot.of F (u' * u₀')} : Set (AdjoinRoot F)))
    (hI_V_le :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      I (u' * u₀') V ≤ I u' v * I u₀' (-v₀))
    (hnorm_β'_eq : normF (5 * (4 * X ^ (2 * g + 1) + 1)) β' = C cβ * (u' * u₀') ^ 2)
    (hno_irred_β' : ∀ π : Polynomial (Padic 2), Irreducible π → ¬ (AdjoinRoot.of _ π ∣ β')) :
    ∃ (p₀ q₀ : Polynomial (Padic 2)) (c₀ : Padic 2),
      c₀ ≠ 0 ∧ p₀ ^ 2 - q₀ ^ 2 * (5 * (4 * X ^ (2 * g + 1) + 1)) = C c₀ * (u' * u₀') := by
  obtain ⟨p, q, U_pol, a, hpq_ne, hU_ne, hU_deg, hU_pol, hη2_eq, ha_sq, ha_deg, ha_ne⟩ :=
    compare_large_g'_find_eta hg hg'_pos hlarge hu'_m hu₀'_m hu'_deg hu₀'_deg hcβ_ne hL'2_eq
      hL'_mul_conj hI_V_le hnorm_β'_eq
  exact compare_large_g'_peel_gcd hi hw hcβ_ne hpq_ne hU_ne hU_deg hU_pol hη2_eq ha_sq ha_deg ha_ne
    hno_irred_β'

lemma half_compare_isSquare {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} (hg : 1 ≤ g) {w : K} (hw : w ^ (2 * g + 1) = 2)
    {x y : Padic 2} (hx_ne1 : x ≠ 1) (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1)
    {u v u₀ v₀ : Polynomial (Padic 2)}
    (hu_m : u.Monic) (hu_le : u.natDegree ≤ g)
    (hu_dvd : u ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2))
    (hu₀_m : u₀.Monic) (hu₀_deg : u₀.natDegree = g)
    (hu₀_dvd : u₀ ∣ (5 * (4 * X ^ (2 * g + 1) + 1) - v₀ ^ 2))
    (hprinc :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      Submodule.IsPrincipal ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)))
    (α₀ : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 -
      Polynomial.C (5 * (4 * X ^ (2 * g + 1) + 1))))
    (hα₀_gen :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      (I u₀ v₀) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) = Ideal.span {α₀})
    (hα₀_norm : α₀ * conjF _ α₀ = AdjoinRoot.of _ ((X - 1) * (X - C x) * u₀ ^ 2))
    (hα₀_bar_x1 :
      let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
      let I := fun u₁ v₁ : Polynomial (Padic 2) =>
        Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
      ∀ z ∈ I (X - C x) (C (-5 * y)) * I (X - 1) (C 5),
        conjF f α₀ * z ∈ Ideal.span ({AdjoinRoot.of F ((X - 1) * (X - C x))} : Set (AdjoinRoot F))) :
    let d := (-5 : K) ^ u.natDegree * u.eval₂ ι (-(w ^ 2)⁻¹)
    let d₀ := (-5 : K) ^ u₀.natDegree * u₀.eval₂ ι (-(w ^ 2)⁻¹)
    IsSquare (d / d₀) := by
  intro d d₀
  let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  let I := fun u₁ v₁ : Polynomial (Padic 2) =>
    Ideal.span ({AdjoinRoot.of F u₁, AdjoinRoot.root F - AdjoinRoot.of F v₁} : Set (AdjoinRoot F))
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hu_deg : u.natDegree = g := half_natDegree_eq_g hx_ne1 hy_eq hu_m hu_le hu_dvd hprinc
  rcases hprinc with ⟨γ, hγ⟩
  change (I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) = Ideal.span {γ} at hγ
  let L : Ideal (AdjoinRoot F) := I u v * I u₀ (-v₀)
  have hγ_in_x1 : γ ∈ I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) := by
    have hmem : γ ∈ (I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5) := by
      rw [hγ]; exact Ideal.subset_span (Set.mem_singleton _)
    rw [mul_assoc] at hmem
    exact Ideal.mul_le_right hmem
  have hβ_ex : ∃ β : AdjoinRoot F, conjF f α₀ * γ = ofF ((X - 1) * (X - C x)) * β :=
    Ideal.mem_span_singleton.1 (hα₀_bar_x1 γ hγ_in_x1)
  rcases hβ_ex with ⟨β, hβ_eq⟩
  have hL2_eq : L ^ 2 = Ideal.span ({β} : Set (AdjoinRoot F)) := by
    have hD1x : (X - (1 : Polynomial (Padic 2))) * (X - C x) * u₀ ^ 2 ≠ 0 := by
      have h1 : (X : Polynomial (Padic 2)) - 1 ≠ 0 := by simpa [map_one] using X_sub_C_ne_zero (1 : Padic 2)
      exact mul_ne_zero (mul_ne_zero h1 (X_sub_C_ne_zero x)) (pow_ne_zero 2 hu₀_m.ne_zero)
    refine ideal_mul_span_cancel hD1x (L ^ 2) β ?_
    have h1 : L ^ 2 * Ideal.span ({α₀} : Set (AdjoinRoot F)) =
        Ideal.span ({γ} : Set (AdjoinRoot F)) * Ideal.span ({ofF (u₀ ^ 2)} : Set (AdjoinRoot F)) := by
      change L ^ 2 * Ideal.span {α₀} = Ideal.span {γ} * Ideal.span {ofF (u₀ ^ 2)}
      rw [← hα₀_gen, ← hγ]
      have hrew : L ^ 2 * ((I u₀ v₀) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)) =
          ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)) * (I u₀ v₀ * I u₀ (-v₀)) ^ 2 := by
        dsimp only [L]; ring
      have hspan_sq : Ideal.span ({ofF u₀} : Set (AdjoinRoot F)) ^ 2 =
          Ideal.span ({ofF (u₀ ^ 2)} : Set (AdjoinRoot F)) := by
        rw [pow_two, Ideal.span_singleton_mul_span_singleton, ← ofF.map_mul, ← sq]
      rw [hrew, I_mul_conj_eq hu₀_dvd, hspan_sq]
    have h2 := congrArg (fun J => J * Ideal.span ({conjF f α₀} : Set (AdjoinRoot F))) h1
    rw [mul_assoc, Ideal.span_singleton_mul_span_singleton, hα₀_norm] at h2
    rw [h2, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton]
    congr 1; ext z; simp only [Set.mem_singleton_iff]
    have hprod : γ * ofF (u₀ ^ 2) * conjF f α₀ = ofF ((X - 1) * (X - C x) * u₀ ^ 2) * β := by
      calc γ * ofF (u₀ ^ 2) * conjF f α₀ = ofF (u₀ ^ 2) * (conjF f α₀ * γ) := by ring
        _ = ofF (u₀ ^ 2) * (ofF ((X - 1) * (X - C x)) * β) := by rw [hβ_eq]
        _ = ofF ((X - 1) * (X - C x) * u₀ ^ 2) * β := by
            rw [ofF.map_mul ((X - 1) * (X - C x)) (u₀ ^ 2)]; ring
    rw [hprod]
  -- Factor out monic g_com = gcd(gcd u u₀, v - v₀)
  set g_raw := EuclideanDomain.gcd (EuclideanDomain.gcd u u₀) (v - v₀)
  have hg_raw_u : g_raw ∣ u := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left u u₀)
  have hg_raw_u₀ : g_raw ∣ u₀ := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right u u₀)
  have hg_raw_vv : g_raw ∣ (v - v₀) := EuclideanDomain.gcd_dvd_right _ _
  have hg_raw_ne : g_raw ≠ 0 := fun h0 => hu_m.ne_zero (zero_dvd_iff.1 (h0 ▸ hg_raw_u))
  let g_com : Polynomial (Padic 2) := C (g_raw.leadingCoeff)⁻¹ * g_raw
  have hg_com_m : g_com.Monic := by
    dsimp only [g_com, Monic]; rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hg_raw_ne)]
  have hg_com_u : g_com ∣ u := by
    rcases hg_raw_u with ⟨r, hr⟩
    refine ⟨C g_raw.leadingCoeff * r, ?_⟩
    dsimp only [g_com]; rw [hr]; rw [← mul_assoc, mul_comm (C (g_raw.leadingCoeff)⁻¹ * g_raw),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hg_raw_ne), map_one, one_mul]
  have hg_com_u₀ : g_com ∣ u₀ := by
    rcases hg_raw_u₀ with ⟨r, hr⟩
    refine ⟨C g_raw.leadingCoeff * r, ?_⟩
    dsimp only [g_com]; rw [hr]; rw [← mul_assoc, mul_comm (C (g_raw.leadingCoeff)⁻¹ * g_raw),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hg_raw_ne), map_one, one_mul]
  have hg_com_vv : g_com ∣ (v - v₀) := by
    rcases hg_raw_vv with ⟨r, hr⟩
    refine ⟨C g_raw.leadingCoeff * r, ?_⟩
    dsimp only [g_com]; rw [hr]; rw [← mul_assoc, mul_comm (C (g_raw.leadingCoeff)⁻¹ * g_raw),
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hg_raw_ne), map_one, one_mul]
  rcases hg_com_u with ⟨u', hu'⟩
  rcases hg_com_u₀ with ⟨u₀', hu₀'⟩
  have hu'_m : u'.Monic := by
    have := hu_m.leadingCoeff; rw [hu', leadingCoeff_mul, hg_com_m.leadingCoeff, one_mul] at this; exact this
  have hu₀'_m : u₀'.Monic := by
    have := hu₀_m.leadingCoeff; rw [hu₀', leadingCoeff_mul, hg_com_m.leadingCoeff, one_mul] at this; exact this
  have hg'_eq : u'.natDegree = u₀'.natDegree := by
    have h1 : g = g_com.natDegree + u'.natDegree := by rw [← hu_deg, hu', hg_com_m.natDegree_mul hu'_m]
    have h2 : g = g_com.natDegree + u₀'.natDegree := by rw [← hu₀_deg, hu₀', hg_com_m.natDegree_mul hu₀'_m]
    omega
  set g' := u'.natDegree
  have hg'_le : g' ≤ g := by
    have h1 : g = g_com.natDegree + g' := by rw [← hu_deg, hu', hg_com_m.natDegree_mul hu'_m]
    omega
  have hcop_u'_vv : IsCoprime (EuclideanDomain.gcd u' u₀') (v - v₀) := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set k := EuclideanDomain.gcd (EuclideanDomain.gcd u' u₀') (v - v₀)
    have hku' : k ∣ u' := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left u' u₀')
    have hku₀' : k ∣ u₀' := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right u' u₀')
    have hkvv : k ∣ v - v₀ := EuclideanDomain.gcd_dvd_right _ _
    have hgk_u : g_com * k ∣ u := by rw [hu']; exact mul_dvd_mul_left g_com hku'
    have hgk_u₀ : g_com * k ∣ u₀ := by rw [hu₀']; exact mul_dvd_mul_left g_com hku₀'
    have hgk_vv : g_com * k ∣ v - v₀ := by
      have hdiff : g_com * k ∣ (v - v₀) * (v + v₀) := by
        have h1 : (v - v₀) * (v + v₀) = (f - v₀ ^ 2) - (f - v ^ 2) := by ring
        rw [h1]; exact dvd_sub (hgk_u₀.trans hu₀_dvd) (hgk_u.trans hu_dvd)
      have hcop_add : IsCoprime (g_com * k) (v + v₀) := by
        rw [← EuclideanDomain.gcd_isUnit_iff]
        set d := EuclideanDomain.gcd (g_com * k) (v + v₀)
        have hd1 : d ∣ g_com * k := EuclideanDomain.gcd_dvd_left _ _
        have hd2 : d ∣ v + v₀ := EuclideanDomain.gcd_dvd_right _ _
        have hd_ne : d ≠ 0 := fun h0 => hu_m.ne_zero (zero_dvd_iff.1 (h0 ▸ hd1.trans hgk_u))
        by_contra hnu
        have hd_pos : 1 ≤ d.natDegree := by
          by_contra h0
          have hd0 : d.natDegree = 0 := by omega
          exact hnu (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hd_ne, hd0]; rfl))
        obtain ⟨π, hπ_irr, hπ_d⟩ := exists_irred_factor_of_deg_pos d.natDegree d rfl hd_pos
        have hπ_prime : Prime π := irred_to_prime hπ_irr
        have hπ_u : π ∣ u := hπ_d.trans (hd1.trans hgk_u)
        have hπ_vv : π ∣ v - v₀ := by
          rcases hπ_prime.dvd_or_dvd (hπ_d.trans hd1) with h1 | h2
          · exact h1.trans hg_com_vv
          · exact h2.trans hkvv
        have hπ_2v : π ∣ C 2 * v := by
          have : C 2 * v = (v - v₀) + (v + v₀) := by simp only [map_ofNat]; ring
          rw [this]; exact dvd_add hπ_vv (hπ_d.trans hd2)
        have h2ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
        have hπ_not_2 : ¬ (π ∣ C (2 : Padic 2)) := fun hd =>
          hπ_irr.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 h2ne)))
        have hπ_v : π ∣ v := (hπ_prime.dvd_or_dvd hπ_2v).resolve_left hπ_not_2
        have hπ_f : π ∣ f := by
          have h1 : π ∣ f - v ^ 2 := hπ_u.trans hu_dvd
          have : f = (f - v ^ 2) + v ^ 2 := by ring
          rw [this]; exact dvd_add h1 (dvd_pow hπ_v (by omega : 2 ≠ 0))
        have hπ_deg : π.natDegree < 2 * g + 1 := by
          have := Polynomial.natDegree_le_of_dvd hπ_u hu_m.ne_zero; omega
        rcases isCoprime_f_of_deg_lt hi hw hπ_irr.ne_zero hπ_deg with ⟨s, t, hst⟩
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (by
          rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right (dvd_refl π) s) (dvd_mul_of_dvd_right hπ_f t)))
      exact hcop_add.dvd_of_dvd_mul_right hdiff
    have hgk_raw : g_com * k ∣ g_raw :=
      EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd hgk_u hgk_u₀) hgk_vv
    have hgk_com : g_com * k ∣ g_com := by
      rcases hgk_raw with ⟨r, hr⟩
      refine ⟨C (g_raw.leadingCoeff)⁻¹ * r, ?_⟩
      dsimp only [g_com]
      calc C g_raw.leadingCoeff⁻¹ * g_raw = C g_raw.leadingCoeff⁻¹ * (g_com * k * r) := by rw [hr]
        _ = g_com * k * (C g_raw.leadingCoeff⁻¹ * r) := by ring
    rcases hgk_com with ⟨r, hr⟩
    have hkr : k * r = 1 := by
      apply mul_left_cancel₀ hg_com_m.ne_zero
      rw [mul_one, ← mul_assoc]; exact hr.symm
    exact isUnit_of_dvd_one ⟨r, hkr.symm⟩
  by_cases hg'0 : g' = 0
  · have hu'_1 : u' = 1 := eq_one_of_monic_natDegree_zero hu'_m hg'0
    have hu₀'_1 : u₀' = 1 := eq_one_of_monic_natDegree_zero hu₀'_m (hg'_eq.symm.trans hg'0)
    have hu_eq : u = u₀ := by rw [hu', hu₀', hu'_1, hu₀'_1]
    have hd_eq : d = d₀ := by dsimp only [d, d₀]; rw [hu_eq]
    have hd₀_ne : d₀ ≠ 0 := by
      dsimp only [d₀]
      have h5K : (-5 : K) ≠ 0 := neg_ne_zero.2 (norm_pos_iff.mp (by
        have h := hi.norm_map_of_map_zero (map_zero ι) (5 : Padic 2)
        rw [map_ofNat, norm_five_padic] at h; rw [h]; norm_num))
      exact mul_ne_zero (pow_ne_zero _ h5K) (eval₂_ne_zero_of_deg_lt hi hw u₀ hu₀_m.ne_zero (by omega))
    rw [hd_eq, div_self hd₀_ne]; exact ⟨1, by ring⟩
  have hg'_pos : 1 ≤ g' := by omega
  let L' : Ideal (AdjoinRoot F) := I u' v * I u₀' (-v₀)
  have hI_v_eq : I g_com (-v₀) = I g_com (-v) := by
    dsimp only [I]
    rcases hg_com_vv with ⟨r, hr⟩
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz
    · rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        have heq : Y - ofF (-v₀) = (Y - ofF (-v)) - ofF g_com * ofF r := by
          rw [← map_mul, ← hr, map_sub, map_neg, map_neg]; ring
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        have heq : Y - ofF (-v) = (Y - ofF (-v₀)) + ofF g_com * ofF r := by
          rw [← map_mul, ← hr, map_sub, map_neg, map_neg]; ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have hL_fac : L = Ideal.span ({ofF g_com} : Set (AdjoinRoot F)) * L' := by
    have h1 : I u v = I g_com v * I u' v := by
      rw [hu']; exact I_factor_eq hi hw (hu' ▸ hu_m.ne_zero) (by rw [← hu', hu_deg]; omega) (hu' ▸ hu_dvd)
    have h2 : I u₀ (-v₀) = I g_com (-v₀) * I u₀' (-v₀) := by
      have hdvd_neg : u₀ ∣ f - (-v₀) ^ 2 := by simpa [neg_sq] using hu₀_dvd
      rw [hu₀']; exact I_factor_eq hi hw (hu₀' ▸ hu₀_m.ne_zero) (by rw [← hu₀', hu₀_deg]; omega) (hu₀' ▸ hdvd_neg)
    have hg_dvd : g_com ∣ f - v ^ 2 := dvd_trans ⟨u', hu'⟩ hu_dvd
    calc L = I u v * I u₀ (-v₀) := rfl
      _ = (I g_com v * I u' v) * (I g_com (-v) * I u₀' (-v₀)) := by rw [h1, h2, hI_v_eq]
      _ = (I g_com v * I g_com (-v)) * L' := by dsimp only [L']; ring
      _ = Ideal.span ({ofF g_com} : Set (AdjoinRoot F)) * L' := by rw [I_mul_conj_eq hg_dvd]
  have hg2_span : Ideal.span ({ofF g_com} : Set (AdjoinRoot F)) ^ 2 =
      Ideal.span ({ofF (g_com ^ 2)} : Set (AdjoinRoot F)) := by
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, ← ofF.map_mul, ← sq]
  have hβ'_ex : ∃ β' : AdjoinRoot F, β = ofF (g_com ^ 2) * β' := by
    have hmem : β ∈ Ideal.span ({ofF (g_com ^ 2)} : Set (AdjoinRoot F)) * L' ^ 2 := by
      have h1 : L ^ 2 = Ideal.span ({ofF (g_com ^ 2)} : Set (AdjoinRoot F)) * L' ^ 2 := by
        rw [hL_fac, mul_pow, hg2_span]
      rw [← h1, hL2_eq]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mem_span_singleton.1 (Ideal.mul_le_left hmem)
  rcases hβ'_ex with ⟨β', hβ'_eq⟩
  have hL'2_eq : L' ^ 2 = Ideal.span ({β'} : Set (AdjoinRoot F)) := by
    refine ideal_mul_span_cancel (pow_ne_zero 2 hg_com_m.ne_zero) (L' ^ 2) β' ?_
    rw [mul_comm (L' ^ 2), Ideal.span_singleton_mul_span_singleton, ← hβ'_eq, ← hL2_eq, hL_fac,
      mul_pow (Ideal.span ({ofF g_com} : Set (AdjoinRoot F))) L', hg2_span]
  have hu'_dvd : u' ∣ f - v ^ 2 := dvd_trans ⟨g_com, by rw [hu', mul_comm]⟩ hu_dvd
  have hu₀'_dvd : u₀' ∣ f - v₀ ^ 2 := dvd_trans ⟨g_com, by rw [hu₀', mul_comm]⟩ hu₀_dvd
  have hL'_mul_conj : L' * Ideal.map (conjF f) L' = Ideal.span ({ofF (u' * u₀')} : Set (AdjoinRoot F)) := by
    dsimp only [L']
    rw [Ideal.map_mul, ideal_map_conjF_I, ideal_map_conjF_I, neg_neg]
    have hrew : (I u' v * I u₀' (-v₀)) * (I u' (-v) * I u₀' v₀) =
        (I u' v * I u' (-v)) * (I u₀' v₀ * I u₀' (-v₀)) := by ring
    rw [hrew, I_mul_conj_eq hu'_dvd, I_mul_conj_eq hu₀'_dvd,
      Ideal.span_singleton_mul_span_singleton, ← map_mul]
  have hnorm_β' : ∃ cβ : Padic 2, cβ ≠ 0 ∧ normF f β' = C cβ * (u' * u₀') ^ 2 := by
    have hconj : (Ideal.map (conjF f) L') ^ 2 = Ideal.span ({conjF f β'} : Set (AdjoinRoot F)) := by
      rw [← Ideal.map_pow, hL'2_eq, Ideal.map_span, Set.image_singleton]
    have hprod : Ideal.span ({ofF ((u' * u₀') ^ 2)} : Set (AdjoinRoot F)) =
        Ideal.span ({ofF (normF f β')} : Set (AdjoinRoot F)) := by
      have hmul := congrArg₂ (· * ·) hL'2_eq hconj
      rw [Ideal.span_singleton_mul_span_singleton, mul_conjF_eq_of_normF, ← mul_pow, hL'_mul_conj,
        pow_two (Ideal.span _), Ideal.span_singleton_mul_span_singleton, ← map_mul, ← sq] at hmul
      exact hmul
    have hd1 : (u' * u₀') ^ 2 ∣ normF f β' := by
      rw [← ofF_dvd_ofF_iff, ← Ideal.mem_span_singleton, hprod]; exact Ideal.subset_span (Set.mem_singleton _)
    have hd2 : normF f β' ∣ (u' * u₀') ^ 2 := by
      rw [← ofF_dvd_ofF_iff, ← Ideal.mem_span_singleton, ← hprod]; exact Ideal.subset_span (Set.mem_singleton _)
    rcases hd1 with ⟨cp, hcp⟩
    have hU2_ne : (u' * u₀') ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hu'_m.ne_zero hu₀'_m.ne_zero)
    have hcp_ne : cp ≠ 0 := fun h0 => hU2_ne (zero_dvd_iff.1 (by rw [hcp, h0, mul_zero] at hd2; exact hd2))
    have hcp_deg : cp.natDegree = 0 := by
      have hle := Polynomial.natDegree_le_of_dvd hd2 hU2_ne
      rw [hcp, natDegree_mul hU2_ne hcp_ne] at hle; omega
    set c0 := cp.coeff 0
    have hcp_C : cp = C c0 := eq_C_of_natDegree_eq_zero hcp_deg
    refine ⟨c0, fun h0 => hcp_ne (by rw [hcp_C, h0, map_zero]), ?_⟩
    rw [hcp, hcp_C, mul_comm]
  rcases hnorm_β' with ⟨cβ, hcβ_ne, hnorm_β'_eq⟩
  have hno_irred_β' := compare_no_irred_dvd_beta hi hw hu'_m hu₀'_m hg'_le (by omega)
    hcop_u'_vv hcβ_ne hL'2_eq hnorm_β'_eq
  by_cases hsmall : 2 * g' ≤ g
  · exact (compare_small_g'_impossible hg'_pos hsmall hu'_m hu₀'_m rfl hg'_eq.symm
      hcβ_ne hL'2_eq hnorm_β'_eq hno_irred_β').elim
  push Not at hsmall
  obtain ⟨V, _, hI_V_le⟩ := compare_construct_V hi hw hu'_m hu₀'_m hg'_le (by omega)
    hu'_dvd hu₀'_dvd hcop_u'_vv
  obtain ⟨p₀, q₀, c₀, hc₀_ne, hp₀q₀_eq⟩ := compare_large_g'_rel hi hg hg'_pos hsmall hw
    hu'_m hu₀'_m rfl hg'_eq.symm hcβ_ne hL'2_eq hL'_mul_conj hI_V_le hnorm_β'_eq hno_irred_β'
  have hsq_dd' : IsSquare ((-5 : K) ^ (u'.natDegree + u₀'.natDegree) *
      (u'.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹))) :=
    square_of_normF_eq hi hw hu'_m hu₀'_m hc₀_ne hp₀q₀_eq
  rcases hsq_dd' with ⟨s, hs⟩
  have hd₀_ne : d₀ ≠ 0 := by
    dsimp only [d₀]
    have h5K : (-5 : K) ≠ 0 := neg_ne_zero.2 (norm_pos_iff.mp (by
      have h := hi.norm_map_of_map_zero (map_zero ι) (5 : Padic 2)
      rw [map_ofNat, norm_five_padic] at h; rw [h]; norm_num))
    exact mul_ne_zero (pow_ne_zero _ h5K) (eval₂_ne_zero_of_deg_lt hi hw u₀ hu₀_m.ne_zero (by omega))
  refine ⟨((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) / d₀, ?_⟩
  have hdeg_add : u.natDegree + u₀.natDegree = 2 * g_com.natDegree + (u'.natDegree + u₀'.natDegree) := by
    have h1 : u.natDegree = g_com.natDegree + u'.natDegree := by rw [hu', hg_com_m.natDegree_mul hu'_m]
    have h2 : u₀.natDegree = g_com.natDegree + u₀'.natDegree := by rw [hu₀', hg_com_m.natDegree_mul hu₀'_m]
    omega
  have hdd₀ : d * d₀ = ((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) *
      ((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) := by
    dsimp only [d, d₀]
    calc ((-5 : K) ^ u.natDegree * u.eval₂ ι (-(w ^ 2)⁻¹)) * ((-5 : K) ^ u₀.natDegree * u₀.eval₂ ι (-(w ^ 2)⁻¹))
        = (-5 : K) ^ (u.natDegree + u₀.natDegree) * (u.eval₂ ι (-(w ^ 2)⁻¹) * u₀.eval₂ ι (-(w ^ 2)⁻¹)) := by
          rw [pow_add]; ring
      _ = ((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹)) ^ 2 *
          ((-5 : K) ^ (u'.natDegree + u₀'.natDegree) * (u'.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹))) := by
          have hev_u : u.eval₂ ι (-(w ^ 2)⁻¹) = g_com.eval₂ ι (-(w ^ 2)⁻¹) * u'.eval₂ ι (-(w ^ 2)⁻¹) := by
            rw [hu', eval₂_mul]
          have hev_u₀ : u₀.eval₂ ι (-(w ^ 2)⁻¹) = g_com.eval₂ ι (-(w ^ 2)⁻¹) * u₀'.eval₂ ι (-(w ^ 2)⁻¹) := by
            rw [hu₀', eval₂_mul]
          rw [hdeg_add, pow_add, mul_comm 2 g_com.natDegree, pow_mul, hev_u, hev_u₀]; ring
      _ = ((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) *
          ((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) := by rw [hs]; ring
  calc d / d₀ = (d * d₀) / (d₀ * d₀) := by rw [mul_div_mul_right _ _ hd₀_ne]
    _ = (((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) / d₀) *
        (((-5 : K) ^ g_com.natDegree * g_com.eval₂ ι (-(w ^ 2)⁻¹) * s) / d₀) := by
      rw [hdd₀, div_mul_div_comm]

end Conjectures.Erdos.Stoll86HalfDescent.Compare

end
