import Mathlib

namespace EEJ
open Polynomial UniqueFactorizationMonoid

noncomputable section

abbrev P3 := Polynomial (ZMod 3)
abbrev K3 := AlgebraicClosure (ZMod 3)

def ι : ZMod 3 →+* K3 := algebraMap (ZMod 3) K3

lemma ι_inj : Function.Injective ι := (algebraMap (ZMod 3) K3).injective

def chi (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

lemma chi_mul (a b : ZMod 3) : chi (a * b) = chi a * chi b := by
  revert a b; decide

lemma chi_one : chi 1 = 1 := by decide

lemma chi_zero : chi 0 = 0 := by decide

lemma chi_neg_one : chi (-1) = -1 := by decide

lemma chi_sq {a : ZMod 3} (ha : a ≠ 0) : chi a * chi a = 1 := by
  revert a; decide

def chiHom : ZMod 3 →* ℤ where
  toFun := chi
  map_one' := chi_one
  map_mul' := chi_mul

lemma chi_pow (a : ZMod 3) (n : ℕ) : chi (a ^ n) = chi a ^ n := map_pow chiHom a n

lemma N_prod {f : P3} (hf : f.Monic) (g : P3) :
    ι (resultant f g) = ((f.map ι).roots.map (fun α => (g.map ι).eval α)).prod := by
  rw [← resultant_map_map]
  have h1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective ι_inj f
  have h2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective ι_inj g
  rw [← h1, resultant_eq_prod_eval (f.map ι) (g.map ι) g.natDegree h2.le (IsAlgClosed.splits _),
    (hf.map ι).leadingCoeff, one_pow, one_mul]

lemma N_mul_right {f : P3} (hf : f.Monic) (g1 g2 : P3) :
    resultant f (g1 * g2) = resultant f g1 * resultant f g2 := by
  apply ι_inj
  rw [map_mul, N_prod hf, N_prod hf, N_prod hf, ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  rw [Polynomial.map_mul, eval_mul]

lemma N_add_mul {f : P3} (hf : f.Monic) (g h : P3) :
    resultant f (g + f * h) = resultant f g := by
  apply ι_inj
  rw [N_prod hf, N_prod hf]
  congr 1
  apply Multiset.map_congr rfl
  intro α hα
  have hr : (f.map ι).eval α = 0 := ((mem_roots (hf.map ι).ne_zero).mp hα).eq_zero
  rw [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hr, zero_mul, add_zero]

lemma N_mul_left {f1 f2 : P3} (h1 : f1.Monic) (h2 : f2.Monic) (g : P3) :
    resultant (f1 * f2) g = resultant f1 g * resultant f2 g := by
  apply ι_inj
  rw [map_mul, N_prod (h1.mul h2), N_prod h1, N_prod h2, Polynomial.map_mul,
    roots_mul ((h1.map ι).mul (h2.map ι)).ne_zero, Multiset.map_add, Multiset.prod_add]

lemma N_C (f : P3) (c : ZMod 3) : resultant f (C c) = c ^ f.natDegree := by
  rw [natDegree_C]
  simp

lemma N_one (g : P3) : resultant 1 g = 1 := by
  rw [natDegree_one]
  simp

lemma N_ne_zero {f : P3} (hf : f.Monic) (g : P3) : resultant f g ≠ 0 ↔ IsCoprime f g := by
  rw [← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime hf]

lemma N_multiset (s : Multiset P3) (hs : ∀ p ∈ s, p.Monic) (g : P3) :
    resultant s.prod g = (s.map (fun p => resultant p g)).prod := by
  induction s using Multiset.induction with
  | empty => simp [N_one]
  | cons a s ih =>
    have hm : s.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic s id (fun i hi =>
        hs i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      N_mul_left (hs a (Multiset.mem_cons_self a s)) hm g,
      ih (fun p hp => hs p (Multiset.mem_cons_of_mem hp))]

def nm (B : P3) : P3 := C B.leadingCoeff⁻¹ * B

lemma nm_monic {B : P3} (hB : B ≠ 0) : (nm B).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hB))

lemma nm_natDegree {B : P3} (hB : B ≠ 0) : (nm B).natDegree = B.natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hB))

lemma nm_mul {B B' : P3} (hB : B ≠ 0) (hB' : B' ≠ 0) : nm (B * B') = nm B * nm B' := by
  unfold nm
  rw [leadingCoeff_mul, mul_inv, C_mul]
  ring

lemma nm_eq_self {g : P3} (hg : g.Monic) : nm g = g := by
  unfold nm
  rw [hg.leadingCoeff, inv_one, C_1, one_mul]

lemma eq_C_nm {B : P3} (hB : B ≠ 0) : B = C B.leadingCoeff * nm B := by
  unfold nm
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hB), C_1, one_mul]

def Jc (A B : P3) : ℤ := chi (resultant (nm B) A)

lemma J_mul_left {B : P3} (hB : B ≠ 0) (A1 A2 : P3) : Jc (A1 * A2) B = Jc A1 B * Jc A2 B := by
  unfold Jc
  rw [N_mul_right (nm_monic hB), chi_mul]

lemma J_add_mul {B : P3} (hB : B ≠ 0) (A H : P3) : Jc (A + B * H) B = Jc A B := by
  unfold Jc
  have : B * H = nm B * (C B.leadingCoeff * H) := by
    conv_lhs => rw [eq_C_nm hB]
    ring
  rw [this, N_add_mul (nm_monic hB)]

lemma J_mul_right {B B' : P3} (hB : B ≠ 0) (hB' : B' ≠ 0) (A : P3) :
    Jc A (B * B') = Jc A B * Jc A B' := by
  unfold Jc
  rw [nm_mul hB hB', N_mul_left (nm_monic hB) (nm_monic hB'), chi_mul]

lemma J_C {B : P3} (hB : B ≠ 0) (c : ZMod 3) : Jc (C c) B = chi c ^ B.natDegree := by
  unfold Jc
  rw [N_C, nm_natDegree hB, chi_pow]

lemma J_one {B : P3} (hB : B ≠ 0) : Jc 1 B = 1 := by
  rw [← C_1, J_C hB, chi_one, one_pow]

lemma J_sq {A B : P3} (hB : B ≠ 0) (h : IsCoprime A B) : Jc A B * Jc A B = 1 := by
  unfold Jc
  apply chi_sq
  rw [N_ne_zero (nm_monic hB)]
  obtain ⟨a, b, hab⟩ := h
  refine ⟨b * C B.leadingCoeff, a, ?_⟩
  rw [← hab]
  conv_rhs => rw [eq_C_nm hB]
  ring

def rho (A B : P3) : ℤ :=
  ((-1 : ℤ) ^ (A.natDegree * B.natDegree)) * (chi A.leadingCoeff ^ B.natDegree) *
    (chi B.leadingCoeff ^ A.natDegree)

lemma chi_lc_sq {A : P3} (hA : A ≠ 0) : chi A.leadingCoeff * chi A.leadingCoeff = 1 :=
  chi_sq (leadingCoeff_ne_zero.mpr hA)

lemma J_recip {A B : P3} (hA : A ≠ 0) (hB : B ≠ 0) : Jc A B = rho B A * Jc B A := by
  unfold Jc rho
  have hdA := nm_natDegree hA
  have hdB := nm_natDegree hB
  have e1 : resultant (nm B) A = (-1) ^ (B.natDegree * A.natDegree) *
      (A.leadingCoeff ^ B.natDegree * resultant (nm A) (nm B)) := by
    rw [resultant_comm, hdB]
    congr 1
    have := resultant_C_mul_left (nm A) (nm B) A.natDegree B.natDegree A.leadingCoeff
    rw [← eq_C_nm hA] at this
    rw [this, ← hdA, ← hdB]
  have e2 : resultant (nm A) B = B.leadingCoeff ^ A.natDegree * resultant (nm A) (nm B) := by
    have := resultant_C_mul_right (nm A) (nm B) (nm A).natDegree B.natDegree B.leadingCoeff
    rw [← eq_C_nm hB] at this
    rw [this, hdA, ← hdB]
  rw [e1, e2, chi_mul, chi_mul, chi_mul, chi_pow, chi_pow, chi_pow, chi_neg_one]
  have hs := chi_lc_sq hB
  calc (-1 : ℤ) ^ (B.natDegree * A.natDegree) *
        (chi A.leadingCoeff ^ B.natDegree * chi (resultant (nm A) (nm B)))
      = (-1 : ℤ) ^ (B.natDegree * A.natDegree) * chi A.leadingCoeff ^ B.natDegree *
        ((chi B.leadingCoeff * chi B.leadingCoeff) ^ A.natDegree *
          chi (resultant (nm A) (nm B))) := by rw [hs, one_pow]; ring
    _ = _ := by rw [mul_pow]; ring

lemma rho_mul_left {A B : P3} (hA : A ≠ 0) (hB : B ≠ 0) (D : P3) :
    rho (A * B) D = rho A D * rho B D := by
  unfold rho
  rw [natDegree_mul hA hB, leadingCoeff_mul, chi_mul]
  rw [add_mul, pow_add, pow_add, mul_pow]
  ring

lemma rho_comm (A B : P3) : rho A B = rho B A := by
  unfold rho
  rw [mul_comm A.natDegree B.natDegree]
  ring

lemma rho_mul_right {A B D : P3} (hB : B ≠ 0) (hD : D ≠ 0) :
    rho A (B * D) = rho A B * rho A D := by
  rw [rho_comm, rho_mul_left hB hD, rho_comm B, rho_comm D]

lemma rho_sq {A B : P3} (hA : A ≠ 0) (hB : B ≠ 0) : rho A B * rho A B = 1 := by
  unfold rho
  have hA2 := chi_lc_sq hA
  have hB2 := chi_lc_sq hB
  calc _ = ((-1 : ℤ) * -1) ^ (A.natDegree * B.natDegree) *
        (chi A.leadingCoeff * chi A.leadingCoeff) ^ B.natDegree *
        (chi B.leadingCoeff * chi B.leadingCoeff) ^ A.natDegree := by
          rw [mul_pow, mul_pow, mul_pow]; ring
    _ = 1 := by rw [hA2, hB2]; norm_num

lemma rho_monic_self {g : P3} (hg : g.Monic) : rho g g * rho (-1) g = 1 := by
  unfold rho
  rw [hg.leadingCoeff, natDegree_neg, natDegree_one, leadingCoeff_neg, leadingCoeff_one,
    chi_one, chi_neg_one]
  simp only [one_pow, mul_one, zero_mul, pow_zero, one_mul]
  rw [← pow_add]
  have : g.natDegree * g.natDegree + g.natDegree = g.natDegree * (g.natDegree + 1) := by ring
  rw [this, (Nat.even_mul_succ_self g.natDegree).neg_one_pow]

lemma nf_monic {N p : P3} (hp : p ∈ normalizedFactors N) : p.Monic := by
  have h1 := normalize_normalized_factor p hp
  have h0 : p ≠ 0 := (prime_of_normalized_factor p hp).ne_zero
  rw [← h1]
  exact monic_normalize h0

lemma prod_nf_monic {D : P3} (hD : D.Monic) : (normalizedFactors D).prod = D := by
  rw [prod_normalizedFactors_eq hD.ne_zero, hD.normalize_eq_self]

lemma jac_deg0 {A B : P3} (hB : B ≠ 0) (h : (C B.leadingCoeff⁻¹ * B).natDegree = 0) :
    Jc A B = 1 := by
  have h1 : nm B = 1 := eq_one_of_monic_natDegree_zero (nm_monic hB) h
  unfold Jc
  rw [h1, N_one, chi_one]

lemma jac_ncop {A B : P3} (hB : B ≠ 0) (h : ¬ IsCoprime A (C B.leadingCoeff⁻¹ * B)) :
    Jc A B = 0 := by
  unfold Jc
  have : resultant (nm B) A = 0 := by
    by_contra hne
    exact h ((N_ne_zero (nm_monic hB) A).mp hne).symm
  rw [this, chi_zero]

lemma jac_prod {A B : P3} (hB : B ≠ 0) :
    ∏ p ∈ (normalizedFactors (C B.leadingCoeff⁻¹ * B)).toFinset,
      chi (resultant p (A % p)) ^ ((normalizedFactors (C B.leadingCoeff⁻¹ * B)).count p) =
      Jc A B := by
  have hm := nm_monic hB
  change ∏ p ∈ (normalizedFactors (nm B)).toFinset,
      chi (resultant p (A % p)) ^ ((normalizedFactors (nm B)).count p) =
      chi (resultant (nm B) A)
  have hmod : ∀ p ∈ (normalizedFactors (nm B)).toFinset,
      chi (resultant p (A % p)) ^ ((normalizedFactors (nm B)).count p) =
      chi (resultant p A) ^ ((normalizedFactors (nm B)).count p) := by
    intro p hp
    have hpm : p.Monic := nf_monic (Multiset.mem_toFinset.mp hp)
    congr 2
    conv_rhs => rw [← EuclideanDomain.mod_add_div A p]
    rw [N_add_mul hpm]
  rw [Finset.prod_congr rfl hmod,
    ← Finset.prod_multiset_map_count (normalizedFactors (nm B)) (fun p => chi (resultant p A))]
  have e : ((normalizedFactors (nm B)).map (fun p => chi (resultant p A))).prod =
      chiHom (((normalizedFactors (nm B)).map (fun p => resultant p A)).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [e, ← N_multiset _ (fun p hp => nf_monic hp), prod_nf_monic hm]
  rfl

lemma routeA (u v w z x y : P3) (h : u * z - v * w = 1) (hv : v ≠ 0) (hy : y ≠ 0)
    (hY : v * x + z * y ≠ 0) (hcop : IsCoprime v (v * x + z * y)) :
    Jc (u * x + w * y) (v * x + z * y) = Jc u v * Jc x y * rho (v * x + z * y) v *
      rho y ((v * x + z * y) * v) * rho (-1) (v * x + z * y) := by
  have s1 : (u * x + w * y) * v = C (-1) * y + (v * x + z * y) * u := by
    rw [C_neg, C_1]; linear_combination (-y) * h
  have e2 : Jc (u * x + w * y) (v * x + z * y) * Jc v (v * x + z * y) =
      Jc (C (-1)) (v * x + z * y) * Jc y (v * x + z * y) := by
    rw [← J_mul_left hY, s1, J_add_mul hY, J_mul_left hY]
  have e3 : Jc v (v * x + z * y) * Jc v (v * x + z * y) = 1 := J_sq hY hcop
  have e4 : Jc y (v * x + z * y) = rho (v * x + z * y) y * (Jc v y * Jc x y) := by
    rw [J_recip hy hY]
    congr 1
    rw [show v * x + z * y = v * x + y * z by ring, J_add_mul hy, J_mul_left hy]
  have e5 : Jc v (v * x + z * y) = rho (v * x + z * y) v * (Jc z v * Jc y v) := by
    rw [J_recip hv hY]
    congr 1
    rw [show v * x + z * y = z * y + v * x by ring, J_add_mul hv, J_mul_left hv]
  have hcuv : IsCoprime u v := ⟨z, -w, by linear_combination h⟩
  have e6 : Jc z v = Jc u v := by
    have h1 : Jc u v * Jc z v = 1 := by
      rw [← J_mul_left hv, show u * z = 1 + v * w by linear_combination h, J_add_mul hv,
        J_one hv]
    have h2 := J_sq hv hcuv
    calc Jc z v = (Jc u v * Jc u v) * Jc z v := by rw [h2, one_mul]
      _ = Jc u v * (Jc u v * Jc z v) := by ring
      _ = Jc u v := by rw [h1, mul_one]
  have hcvy : IsCoprime v y := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b * x, b * z, by linear_combination hab⟩
  have e7 : Jc v y * Jc y v = rho y v := by
    rw [J_recip hv hy]
    have := J_sq hv hcvy.symm
    calc rho y v * Jc y v * Jc y v = rho y v * (Jc y v * Jc y v) := by ring
      _ = rho y v := by rw [this, mul_one]
  have e8 : Jc (C (-1)) (v * x + z * y) = rho (-1) (v * x + z * y) := by
    rw [J_C hY]
    unfold rho
    rw [natDegree_neg, natDegree_one, leadingCoeff_neg, leadingCoeff_one]
    simp
  calc Jc (u * x + w * y) (v * x + z * y)
      = Jc (u * x + w * y) (v * x + z * y) *
          (Jc v (v * x + z * y) * Jc v (v * x + z * y)) := by rw [e3, mul_one]
    _ = (Jc (u * x + w * y) (v * x + z * y) * Jc v (v * x + z * y)) *
          Jc v (v * x + z * y) := by ring
    _ = (Jc (C (-1)) (v * x + z * y) * Jc y (v * x + z * y)) * Jc v (v * x + z * y) := by
          rw [e2]
    _ = (rho (-1) (v * x + z * y) * (rho (v * x + z * y) y * (Jc v y * Jc x y))) *
          (rho (v * x + z * y) v * (Jc z v * Jc y v)) := by rw [e8, e4, e5]
    _ = rho (-1) (v * x + z * y) * rho (v * x + z * y) y * rho (v * x + z * y) v * Jc x y *
          Jc z v * (Jc v y * Jc y v) := by ring
    _ = rho (-1) (v * x + z * y) * rho (v * x + z * y) y * rho (v * x + z * y) v * Jc x y *
          Jc u v * rho y v := by rw [e6, e7]
    _ = _ := by rw [rho_mul_right hY hv, rho_comm (v * x + z * y) y]; ring

lemma sl2_main (n : ℕ) : ∀ u v w z x y : P3, v.natDegree = n → u * z - v * w = 1 → v ≠ 0 →
    y ≠ 0 → v * x + z * y ≠ 0 →
    Jc (u * x + w * y) (v * x + z * y) = Jc u v * Jc x y * rho (v * x + z * y) v *
      rho y ((v * x + z * y) * v) * rho (-1) (v * x + z * y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u v w z x y hn h hv hy hY
  by_cases hcop : IsCoprime v (v * x + z * y)
  · exact routeA u v w z x y h hv hy hY hcop
  obtain ⟨p, hp, hpv, hpY⟩ : ∃ p : P3, Prime p ∧ p ∣ v ∧ p ∣ v * x + z * y := by
    by_contra hcon
    push Not at hcon
    exact hcop (isCoprime_of_prime_dvd (fun h0 => hv h0.1) hcon)
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨g, hgdef⟩ : ∃ g, g = normalize p := ⟨_, rfl⟩
  have hga : Associated g p := hgdef ▸ normalize_associated p
  have hgm : g.Monic := hgdef ▸ monic_normalize hp0
  have hg0 : g ≠ 0 := hgm.ne_zero
  have hgirr : Irreducible g := hga.symm.irreducible hp.irreducible
  have hgdeg : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hgirr)
  have hgv : g ∣ v := hga.dvd.trans hpv
  have hgY : g ∣ v * x + z * y := hga.dvd.trans hpY
  have hgz : IsCoprime g z := by
    have hvz : IsCoprime v z := ⟨-w, u, by linear_combination h⟩
    exact hvz.of_isCoprime_of_dvd_left hgv
  have hgy : g ∣ y := by
    apply hgz.dvd_of_dvd_mul_left
    have e : z * y = (v * x + z * y) - v * x := by ring
    rw [e]
    exact dvd_sub hgY (dvd_mul_of_dvd_left hgv x)
  obtain ⟨v1, rfl⟩ := hgv
  obtain ⟨y1, rfl⟩ := hgy
  have hv1 : v1 ≠ 0 := right_ne_zero_of_mul hv
  have hy1 : y1 ≠ 0 := right_ne_zero_of_mul hy
  have hYe : g * v1 * x + z * (g * y1) = g * (v1 * x + z * y1) := by ring
  have hY1 : v1 * x + z * y1 ≠ 0 := by
    intro h0; apply hY; rw [hYe, h0, mul_zero]
  have hdeg : v1.natDegree < n := by
    rw [← hn, natDegree_mul hg0 hv1]; omega
  have IH := ih v1.natDegree hdeg u v1 (w * g) z x y1 rfl (by linear_combination h) hv1 hy1 hY1
  have hXe : u * x + w * (g * y1) = u * x + w * g * y1 := by ring
  rw [hYe, hXe]
  generalize hYY : v1 * x + z * y1 = Y1 at IH hY1 ⊢
  have hXg : Jc (u * x + w * g * y1) g = Jc u g * Jc x g := by
    rw [show u * x + w * g * y1 = u * x + g * (w * y1) by ring, J_add_mul hg0, J_mul_left hg0]
  have hrho : rho (g * Y1) (g * v1) * rho (g * y1) (g * Y1 * (g * v1)) * rho (-1) (g * Y1) =
      rho Y1 v1 * rho y1 (Y1 * v1) * rho (-1) Y1 := by
    have key : rho (g * Y1) (g * v1) * rho (g * y1) (g * Y1 * (g * v1)) * rho (-1) (g * Y1) =
        (rho Y1 v1 * rho y1 (Y1 * v1) * rho (-1) Y1) *
          ((rho g g * rho (-1) g) * (rho g g * rho g g) * (rho g v1 * rho g v1) *
            (rho g Y1 * rho g Y1) * (rho y1 g * rho y1 g)) := by
      simp only [rho_mul_left hg0 hY1, rho_mul_left hg0 hy1, rho_mul_right hg0 hv1,
        rho_mul_right hg0 hY1, rho_mul_right (mul_ne_zero hg0 hY1) (mul_ne_zero hg0 hv1),
        rho_mul_right hY1 hv1]
      rw [rho_comm Y1 g]
      ring
    rw [key, rho_monic_self hgm, rho_sq hg0 hg0, rho_sq hg0 hv1, rho_sq hg0 hY1, rho_sq hy1 hg0]
    ring
  rw [J_mul_right hg0 hY1, hXg, IH, J_mul_right hg0 hv1, J_mul_right hg0 hy1]
  linear_combination (-(Jc u g * Jc u v1 * (Jc x g * Jc x y1))) * hrho

end
end EEJ

theorem Conjectures.TwinPrimes.F3bgcSl2JacobiReciprocity : (
by
  classical
  exact (
  let chi3 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
  let jacobi3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    if B = 0 then 0 else
      let Bm : Polynomial (ZMod 3) := Polynomial.C B.leadingCoeff⁻¹ * B;
      if Bm.natDegree = 0 then 1
      else if ¬IsCoprime A Bm then 0
      else ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors Bm).toFinset,
        let e := (UniqueFactorizationMonoid.normalizedFactors Bm).count p;
        let s := chi3 (Polynomial.resultant p (A % p));
        s ^ e;
  let rho3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    ((-1 : ℤ) ^ (A.natDegree * B.natDegree)) *
      (chi3 A.leadingCoeff ^ B.natDegree) * (chi3 B.leadingCoeff ^ A.natDegree);
  (∀ (u v w z x y : Polynomial (ZMod 3)),
    u * z - v * w = 1 → v ≠ 0 → y ≠ 0 →
    let X := u * x + w * y;
    let Y := v * x + z * y;
    Y ≠ 0 →
    jacobi3 X Y = jacobi3 u v * jacobi3 x y * rho3 Y v * rho3 y (Y * v) * rho3 (-1) Y)
)) := by
  intro chi3 jacobi3 rho3 u v w z x y h hv hy X Y hY
  have hjac : ∀ A B : Polynomial (ZMod 3), B ≠ 0 → jacobi3 A B = EEJ.Jc A B := by
    intro A B hB
    simp only [jacobi3]
    rw [if_neg hB]
    split_ifs with h1 h2
    · exact (EEJ.jac_deg0 hB h1).symm
    · exact EEJ.jac_prod hB
    · exact (EEJ.jac_ncop hB h2).symm
  rw [hjac X Y hY, hjac u v hv, hjac x y hy]
  exact EEJ.sl2_main _ u v w z x y rfl h hv hy hY
