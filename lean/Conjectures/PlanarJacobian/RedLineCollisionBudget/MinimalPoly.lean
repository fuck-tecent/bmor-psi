import Mathlib

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

/-! ### Bivariate polynomials as `(Polynomial k)[Y]` -/

abbrev B (k : Type*) [CommRing k] := Polynomial (Polynomial k)

def evalB {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (x y : S) : B k →+* S :=
  Polynomial.eval₂RingHom (Polynomial.aeval x).toRingHom y

def substX {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (x : S) :
    B k →+* Polynomial S :=
  Polynomial.mapRingHom (Polynomial.aeval x).toRingHom

@[simp] lemma evalB_C {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x y : S) (a : Polynomial k) :
    evalB x y (Polynomial.C a) = Polynomial.aeval x a := by
  simp [evalB]

@[simp] lemma evalB_X {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (x y : S) :
    evalB x y (Polynomial.X : B k) = y := by
  simp [evalB]

lemma eval_substX {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x y : S) (F : B k) :
    (substX x F).eval y = evalB x y F := by
  simp [substX, evalB, Polynomial.eval_map]

lemma substX_monic {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x : S) {F : B k} (hF : F.Monic) : (substX x F).Monic :=
  hF.map _

lemma substX_natDegree_of_monic {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [Nontrivial S] (x : S) {F : B k} (hF : F.Monic) :
    (substX x F).natDegree = F.natDegree :=
  hF.natDegree_map _

lemma substX_derivative {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x : S) (F : B k) :
    (substX x F).derivative = substX x F.derivative := by
  simp [substX, Polynomial.derivative_map]

lemma aeval_eq_comp {k : Type*} [CommRing k] (p a : Polynomial k) :
    Polynomial.aeval p a = a.comp p := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, Polynomial.add_comp, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.algebraMap_eq]

lemma evalB_eq_sum {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (x y : S) (F : B k) :
    evalB x y F = ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.aeval x (F.coeff i) * y ^ i := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
  simp [map_sum, map_mul, map_pow, evalB_X]

/-! ### 1. Free rank-`n` basis of `k[t]` over `k[p]` -/

lemma comp_injective_of_natDegree_pos {k : Type*} [Field k] {p : Polynomial k}
    (hp : 0 < p.natDegree) : Function.Injective (fun a : Polynomial k => a.comp p) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b).comp p = 0 := by rw [Polynomial.sub_comp, hab, sub_self]
  by_contra hne
  have h0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  by_cases hd : (a - b).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.C_comp] at hsub
    have hc0 : (a - b).coeff 0 = 0 := Polynomial.C_eq_zero.mp hsub
    exact h0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc0, map_zero])
  · have hdeg := Polynomial.natDegree_comp (p := a - b) (q := p)
    rw [hsub, Polynomial.natDegree_zero] at hdeg
    have : 0 < (a - b).natDegree * p.natDegree := Nat.mul_pos (Nat.pos_of_ne_zero hd) hp
    omega

lemma comp_ne_zero_of_ne_zero {k : Type*} [Field k] {p : Polynomial k}
    (hp : 0 < p.natDegree) {a : Polynomial k} (ha : a ≠ 0) : a.comp p ≠ 0 := by
  intro h
  apply ha
  exact comp_injective_of_natDegree_pos hp (by simpa using h)

private lemma exists_p_expansion {k : Type*} [Field k] {p : Polynomial k}
    (hp : p.Monic) (hn : 0 < p.natDegree) (f : Polynomial k) :
    ∃ c : Fin p.natDegree → Polynomial k,
      f = ∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ) := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases hlt : d < p.natDegree
    · refine ⟨fun i => Polynomial.C (f.coeff i), ?_⟩
      simp only [Polynomial.C_comp]
      rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (f.coeff i) * Polynomial.X ^ i) p.natDegree]
      conv_lhs => rw [Polynomial.as_sum_range' f p.natDegree (by omega)]
      simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
    · have hge : p.natDegree ≤ d := by omega
      have hdiv : f %ₘ p + p * (f /ₘ p) = f := Polynomial.modByMonic_add_div f p
      have hr_lt : (f %ₘ p).natDegree < p.natDegree := by
        by_cases hr0 : f %ₘ p = 0
        · simpa [hr0] using hn
        · have hdeg := Polynomial.degree_modByMonic_lt f hp
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp.ne_zero] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      have hq_lt : (f /ₘ p).natDegree < d := by
        by_cases hq0 : f /ₘ p = 0
        · simp [hq0]; omega
        · have hdeg : (f /ₘ p).natDegree = f.natDegree - p.natDegree :=
            Polynomial.natDegree_divByMonic f hp
          omega
      obtain ⟨b, hb⟩ := ih (f /ₘ p).natDegree hq_lt (f /ₘ p) rfl
      refine ⟨fun i => Polynomial.C ((f %ₘ p).coeff i) + Polynomial.X * b i, ?_⟩
      have hr_eq : f %ₘ p =
          ∑ i : Fin p.natDegree, Polynomial.C ((f %ₘ p).coeff i) * Polynomial.X ^ (i : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun i => Polynomial.C ((f %ₘ p).coeff i) * Polynomial.X ^ i) p.natDegree]
        conv_lhs => rw [Polynomial.as_sum_range' (f %ₘ p) p.natDegree (by omega)]
        simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
      conv_lhs => rw [← hdiv, hr_eq, hb, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
      ring

private lemma unique_p_expansion {k : Type*} [Field k] {p : Polynomial k}
    (hn : 0 < p.natDegree) (c : Fin p.natDegree → Polynomial k)
    (hsum : (∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ)) = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra hex_ne
  push Not at hex_ne
  let S : Finset (Fin p.natDegree) := Finset.univ.filter (fun i => c i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let degFn : Fin p.natDegree → ℕ := fun i => (c i).natDegree * p.natDegree + (i : ℕ)
  obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S degFn hSne
  have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  let D := degFn i₀
  have hcoeff0 : (∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ)).coeff D = 0 := by
    rw [hsum, Polynomial.coeff_zero]
  change (Polynomial.lcoeff k D)
    (∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ)) = 0 at hcoeff0
  rw [map_sum] at hcoeff0
  have hterm_deg : ∀ i ∈ S, ((c i).comp p * Polynomial.X ^ (i : ℕ)).natDegree = degFn i := by
    intro i hi
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hcp : (c i).comp p ≠ 0 := comp_ne_zero_of_ne_zero hn hci
    rw [Polynomial.natDegree_mul hcp (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have hsingle : ∑ i : Fin p.natDegree, (Polynomial.lcoeff k D) ((c i).comp p * Polynomial.X ^ (i : ℕ)) =
      ((c i₀).comp p * Polynomial.X ^ (i₀ : ℕ)).coeff D := by
    rw [Finset.sum_eq_single i₀]
    · rfl
    · intro j _ hji
      change ((c j).comp p * Polynomial.X ^ (j : ℕ)).coeff D = 0
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        have hle : degFn j ≤ D := hmax j hjS
        have hne_deg : degFn j ≠ D := by
          intro heq
          have hmod : degFn j % p.natDegree = degFn i₀ % p.natDegree :=
            congrArg (· % p.natDegree) heq
          simp only [degFn, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt,
            Nat.mod_eq_of_lt i₀.isLt] at hmod
          exact hji (Fin.ext hmod)
        have hlt : ((c j).comp p * Polynomial.X ^ (j : ℕ)).natDegree < D := by
          rw [hterm_deg j hjS]; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsingle] at hcoeff0
  have hlead : ((c i₀).comp p * Polynomial.X ^ (i₀ : ℕ)).coeff D =
      ((c i₀).comp p * Polynomial.X ^ (i₀ : ℕ)).leadingCoeff := by
    dsimp only [D]
    rw [← hterm_deg i₀ hi₀S]; rfl
  rw [hlead] at hcoeff0
  have hne_term : (c i₀).comp p * Polynomial.X ^ (i₀ : ℕ) ≠ 0 :=
    mul_ne_zero (comp_ne_zero_of_ne_zero hn hi₀_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
  exact Polynomial.leadingCoeff_ne_zero.mpr hne_term hcoeff0

lemma exists_unique_p_expansion {k : Type*} [Field k] {p : Polynomial k}
    (hp : p.Monic) (hn : 0 < p.natDegree) (f : Polynomial k) :
    ∃! c : Fin p.natDegree → Polynomial k,
      f = ∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ) := by
  obtain ⟨c, hc⟩ := exists_p_expansion hp hn f
  refine ⟨c, hc, fun c' hc' => ?_⟩
  funext i
  have hdiff : ∑ j : Fin p.natDegree, (c' j - c j).comp p * Polynomial.X ^ (j : ℕ) = 0 := by
    have : (∑ j : Fin p.natDegree, (c' j).comp p * Polynomial.X ^ (j : ℕ)) -
        (∑ j : Fin p.natDegree, (c j).comp p * Polynomial.X ^ (j : ℕ)) = 0 := by
      rw [← hc', ← hc, sub_self]
    rw [← Finset.sum_sub_distrib] at this
    convert this using 1
    apply Finset.sum_congr rfl
    intro j _; rw [Polynomial.sub_comp]; ring
  exact sub_eq_zero.mp (unique_p_expansion hn (fun j => c' j - c j) hdiff i)

def pCoord {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (f : Polynomial k) : Fin p.natDegree → Polynomial k :=
  Classical.choose (exists_unique_p_expansion hp hn f)

lemma pCoord_spec {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (f : Polynomial k) :
    f = ∑ i : Fin p.natDegree, (pCoord hp hn f i).comp p * Polynomial.X ^ (i : ℕ) :=
  (Classical.choose_spec (exists_unique_p_expansion hp hn f)).1

lemma pCoord_unique {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (f : Polynomial k) (c : Fin p.natDegree → Polynomial k)
    (hc : f = ∑ i : Fin p.natDegree, (c i).comp p * Polynomial.X ^ (i : ℕ)) :
    c = pCoord hp hn f :=
  (Classical.choose_spec (exists_unique_p_expansion hp hn f)).2 c hc

lemma pCoord_add {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (f g : Polynomial k) :
    pCoord hp hn (f + g) = pCoord hp hn f + pCoord hp hn g := by
  symm
  apply pCoord_unique hp hn (f + g)
  simp only [Pi.add_apply, Polynomial.add_comp, add_mul, Finset.sum_add_distrib]
  rw [← pCoord_spec hp hn f, ← pCoord_spec hp hn g]

lemma pCoord_comp_mul {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic)
    (hn : 0 < p.natDegree) (a f : Polynomial k) :
    pCoord hp hn (a.comp p * f) = fun i => a * pCoord hp hn f i := by
  symm
  apply pCoord_unique hp hn (a.comp p * f)
  simp only [Polynomial.mul_comp, mul_assoc, ← Finset.mul_sum]
  rw [← pCoord_spec hp hn f]

lemma pCoord_X_pow {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : Fin p.natDegree) :
    pCoord hp hn (Polynomial.X ^ (r : ℕ)) = Pi.single r 1 := by
  symm
  apply pCoord_unique hp hn (Polynomial.X ^ (r : ℕ))
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ r) h

/-! ### 2. Characteristic polynomial `minPolyB` and Cayley–Hamilton -/

def mulMatrix {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (q : Polynomial k) : Matrix (Fin p.natDegree) (Fin p.natDegree) (Polynomial k) :=
  fun i j => pCoord hp hn (q * Polynomial.X ^ (j : ℕ)) i

def minPolyB {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (q : Polynomial k) : B k :=
  (mulMatrix hp hn q).charpoly

lemma minPolyB_monic {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic)
    (hn : 0 < p.natDegree) (q : Polynomial k) : (minPolyB hp hn q).Monic :=
  Matrix.charpoly_monic _

lemma minPolyB_natDegree {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic)
    (hn : 0 < p.natDegree) (q : Polynomial k) : (minPolyB hp hn q).natDegree = p.natDegree := by
  simp [minPolyB, Matrix.charpoly_natDegree_eq_dim]

lemma evalB_minPolyB {k : Type*} [Field k] {p : Polynomial k} (hp : p.Monic)
    (hn : 0 < p.natDegree) (q : Polynomial k) : evalB p q (minPolyB hp hn q) = 0 := by
  let M := mulMatrix hp hn q
  let φ : Polynomial k →+* Polynomial k := (Polynomial.aeval p).toRingHom
  let Mp : Matrix (Fin p.natDegree) (Fin p.natDegree) (Polynomial k) := M.map φ
  let v : Fin p.natDegree → Polynomial k := fun i => Polynomial.X ^ (i : ℕ)
  have hv_step : Matrix.vecMul v Mp = q • v := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Mp, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      v, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_comp, M, mulMatrix]
    conv_rhs => rw [pCoord_spec hp hn (q * Polynomial.X ^ (j : ℕ))]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hv_pow : ∀ r : ℕ, Matrix.vecMul v (Mp ^ r) = q ^ r • v := by
    intro r
    induction r with
    | zero => funext j; simp [Matrix.vecMul_one]
    | succ r ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hv_step, smul_smul, pow_succ]
  have hCH : Polynomial.aeval M (minPolyB hp hn q) = 0 := Matrix.aeval_self_charpoly M
  have hCH_map : ∑ r ∈ Finset.range ((minPolyB hp hn q).natDegree + 1),
      φ ((minPolyB hp hn q).coeff r) • (Mp ^ r) = 0 := by
    have hpow : ∀ r : ℕ, (M ^ r).map φ = Mp ^ r := by
      intro r
      induction r with
      | zero => funext a b; simp [Matrix.one_apply]
      | succ r ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
    have h1 : (Polynomial.aeval M (minPolyB hp hn q)).map φ = 0 := by
      rw [hCH]; funext i j; simp
    have h2 : (Polynomial.aeval M (minPolyB hp hn q)) =
        ∑ r ∈ Finset.range ((minPolyB hp hn q).natDegree + 1),
          ((minPolyB hp hn q).coeff r) • (M ^ r) := by
      conv_lhs => rw [(minPolyB hp hn q).as_sum_range_C_mul_X_pow]
      simp [map_sum, map_mul, map_pow, Algebra.smul_def]
    rw [h2] at h1
    funext i j
    have hij := congrArg (fun A : Matrix _ _ _ => A i j) h1
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, map_sum, map_mul] at hij ⊢
    rw [← hij]
    apply Finset.sum_congr rfl
    intro r _
    have hrij := congrArg (fun A : Matrix _ _ _ => A i j) (hpow r)
    simpa [Matrix.map_apply] using congrArg (φ ((minPolyB hp hn q).coeff r) * ·) hrij.symm
  have hmul : Matrix.vecMul v (∑ r ∈ Finset.range ((minPolyB hp hn q).natDegree + 1),
      φ ((minPolyB hp hn q).coeff r) • (Mp ^ r)) = 0 := by
    rw [hCH_map, Matrix.vecMul_zero]
  have hmul' : (evalB p q (minPolyB hp hn q)) • v = 0 := by
    rw [evalB_eq_sum, Finset.sum_smul]
    rw [← hmul]
    rw [Matrix.vecMul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.vecMul_smul, hv_pow r, smul_smul]
    rfl
  have h0 := congrFun hmul' ⟨0, hn⟩
  simpa [v] using h0

/-! ### 3. Pseudo-division and minimality (divisibility) when `k[p, q] = k[t]` -/

lemma exists_H_of_mem_adjoin {k : Type*} [CommRing k] (p q : Polynomial k)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k))) :
    ∃ H : B k, evalB p q H = Polynomial.X := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hX
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨Polynomial.C Polynomial.X, by simp⟩
    · exact ⟨Polynomial.X, by simp⟩
  · intro c
    exact ⟨Polynomial.C (Polynomial.C c), by simp [Polynomial.algebraMap_eq]⟩
  · rintro _ _ _ _ ⟨H₁, h1⟩ ⟨H₂, h2⟩
    exact ⟨H₁ + H₂, by simp [map_add, h1, h2]⟩
  · rintro _ _ _ _ ⟨H₁, h1⟩ ⟨H₂, h2⟩
    exact ⟨H₁ * H₂, by simp [map_mul, h1, h2]⟩

lemma pseudo_div_evalB {k : Type*} [Field k] (p q : Polynomial k)
    {R : B k} (_hR0 : R ≠ 0) (hReval : evalB p q R = 0) (A : B k) :
    ∃ (N : ℕ) (Rem : B k),
      evalB p q Rem = (R.leadingCoeff.comp p) ^ N * evalB p q A ∧
      ∀ j, R.natDegree ≤ j → Rem.coeff j = 0 := by
  induction hd : A.natDegree using Nat.strong_induction_on generalizing A with
  | _ d ih =>
    by_cases hlt : d < R.natDegree
    · refine ⟨0, A, by simp, fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    · by_cases hA0 : A = 0
      · refine ⟨0, 0, by simp [hA0], fun j _ => by simp⟩
      · have hge : R.natDegree ≤ d := by omega
        let A₁ : B k := Polynomial.C R.leadingCoeff * A -
            Polynomial.C A.leadingCoeff * Polynomial.X ^ (d - R.natDegree) * R
        have hA₁_lt : A₁ = 0 ∨ A₁.natDegree < d := by
          by_cases h0 : A₁ = 0
          · exact Or.inl h0
          · right
            have hcoeff_ge : ∀ j, d ≤ j → A₁.coeff j = 0 := by
              intro j hj
              simp only [A₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
              by_cases hjeq : j = d
              · rw [hjeq]
                have hle : d - R.natDegree ≤ d := by omega
                rw [ite_eq_left hle, Nat.sub_sub_self hge]
                have hcA : A.coeff d = A.leadingCoeff := by rw [← hd]; rfl
                have hcR : R.coeff R.natDegree = R.leadingCoeff := rfl
                rw [hcA, hcR]; ring
              · have hjgt : d < j := by omega
                have hA_j : A.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have hR_j : R.coeff (j - (d - R.natDegree)) = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hA_j, mul_zero, ite_eq_left (by omega), hR_j, mul_zero, sub_self]
            by_contra hnotlt
            have hge' : d ≤ A₁.natDegree := by omega
            have hlc0 : A₁.leadingCoeff = 0 := hcoeff_ge A₁.natDegree hge'
            exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc0
        have hevA₁ : evalB p q A₁ = R.leadingCoeff.comp p * evalB p q A := by
          simp only [A₁, map_sub, map_mul, map_pow, evalB_C, evalB_X, hReval, mul_zero, sub_zero,
            aeval_eq_comp]
        rcases hA₁_lt with h0 | hlt'
        · refine ⟨1, 0, ?_, fun j _ => by simp⟩
          rw [map_zero, pow_one, ← hevA₁, h0, map_zero]
        · obtain ⟨N, Rem, hRem_ev, hRem_deg⟩ := ih A₁.natDegree hlt' A₁ rfl
          refine ⟨N + 1, Rem, ?_, hRem_deg⟩
          rw [hRem_ev, hevA₁, pow_succ]; ring

lemma evalB_ne_zero_of_natDegree_lt {k : Type*} [Field k] {p : Polynomial k}
    (hp : p.Monic) (hn : 0 < p.natDegree) (q : Polynomial k)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k)))
    {R : B k} (hR0 : R ≠ 0) (hRdeg : R.natDegree < p.natDegree) :
    evalB p q R ≠ 0 := by
  classical
  intro hReval
  set n := p.natDegree
  set d := R.natDegree
  by_cases hd0 : d = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hReval hR0
    rw [evalB_C, aeval_eq_comp] at hReval
    have hc0 : R.coeff 0 = 0 := comp_injective_of_natDegree_pos hn (by simpa using hReval)
    exact hR0 (by simp [hc0])
  · obtain ⟨H, hH⟩ := exists_H_of_mem_adjoin p q hX
    let K := FractionRing (Polynomial k)
    let ι : Polynomial k →+* K := algebraMap (Polynomial k) K
    let φ : Polynomial k → (Fin n → K) := fun f i => ι (pCoord hp hn f i)
    have hφ_add : ∀ f g, φ (f + g) = φ f + φ g := by
      intro f g; ext i; simp [φ, pCoord_add]
    have hφ_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial k),
        φ (∑ a ∈ s, f a) = ∑ a ∈ s, φ (f a) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        funext i; simp only [Finset.sum_empty, φ, Pi.zero_apply]
        have h0 : pCoord hp hn 0 = 0 := by
          symm; apply pCoord_unique hp hn 0; simp
        simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ_add, ih]
    have hφ_comp_mul : ∀ a f, φ (a.comp p * f) = ι a • φ f := by
      intro a f; funext i; simp [φ, pCoord_comp_mul]
    have hφ_X_pow : ∀ r : Fin n, φ (Polynomial.X ^ (r : ℕ)) = Pi.single r (1 : K) := by
      intro r; funext i
      simp only [φ, pCoord_X_pow]
      by_cases h : i = r
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    let Sgen : Finset (Fin n → K) := Finset.univ.image (fun j : Fin d => φ (q ^ (j : ℕ)))
    let W : Submodule K (Fin n → K) := Submodule.span K (Sgen : Set (Fin n → K))
    have hsingle_mem : ∀ r : Fin n, Pi.single r (1 : K) ∈ W := by
      intro r
      obtain ⟨N, Rem, hRem_ev, hRem_deg⟩ := pseudo_div_evalB p q hR0 hReval (H ^ (r : ℕ))
      rw [map_pow, hH] at hRem_ev
      have hRem_sum : evalB p q Rem = ∑ j : Fin d, (Rem.coeff (j : ℕ)).comp p * q ^ (j : ℕ) := by
        rw [evalB_eq_sum]
        have hfin : ∑ j ∈ Finset.range (Rem.natDegree + 1),
            Polynomial.aeval p (Rem.coeff j) * q ^ j =
            ∑ j ∈ Finset.range d, Polynomial.aeval p (Rem.coeff j) * q ^ j := by
          by_cases hle : Rem.natDegree + 1 ≤ d
          · apply Finset.sum_subset (Finset.range_mono hle)
            intro j _ hj
            rw [Finset.mem_range] at hj
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
          · symm
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro j _ hj
            rw [Finset.mem_range] at hj
            rw [hRem_deg j (by omega), map_zero, zero_mul]
        rw [hfin, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _; rw [aeval_eq_comp]
      have hpow_comp : (R.leadingCoeff.comp p) ^ N = (R.leadingCoeff ^ N).comp p := by
        rw [Polynomial.pow_comp]
      rw [hRem_sum, hpow_comp] at hRem_ev
      have hφ_eq := congrArg φ hRem_ev
      rw [hφ_sum Finset.univ _, hφ_comp_mul, hφ_X_pow] at hφ_eq
      have hsum_mem : (∑ j : Fin d, φ ((Rem.coeff (j : ℕ)).comp p * q ^ (j : ℕ))) ∈ W := by
        apply Submodule.sum_mem
        intro j _
        rw [hφ_comp_mul]
        exact Submodule.smul_mem W _ (Submodule.subset_span
          (Finset.mem_coe.mpr (by dsimp only [Sgen]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      rw [hφ_eq] at hsum_mem
      have hlc_ne : ι (R.leadingCoeff ^ N) ≠ 0 := by
        have h1 : R.leadingCoeff ^ N ≠ 0 := pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        intro h0
        exact h1 (IsFractionRing.injective (Polynomial k) K (by simpa [ι] using h0))
      have hinv := Submodule.smul_mem W (ι (R.leadingCoeff ^ N))⁻¹ hsum_mem
      rwa [inv_smul_smul₀ hlc_ne] at hinv
    have hW_top : W = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : K) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem W fun r _ => Submodule.smul_mem W (v r) (hsingle_mem r)
    have hle : Module.finrank K (Fin n → K) ≤ d := by
      calc Module.finrank K (Fin n → K)
          = Module.finrank K (⊤ : Submodule K (Fin n → K)) := (finrank_top K (Fin n → K)).symm
        _ = Module.finrank K W := by rw [hW_top]
        _ ≤ (Sgen : Set (Fin n → K)).toFinset.card := finrank_span_le_card (Sgen : Set (Fin n → K))
        _ = Sgen.card := congrArg Finset.card (by ext x; simp)
        _ ≤ (Finset.univ : Finset (Fin d)).card := by dsimp only [Sgen]; exact Finset.card_image_le
        _ = d := Fintype.card_fin d
    rw [Module.finrank_fin_fun] at hle
    omega

lemma minPolyB_dvd_of_evalB_eq_zero {k : Type*} [Field k] {p : Polynomial k}
    (hp : p.Monic) (hn : 0 < p.natDegree) (q : Polynomial k)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k)))
    {G : B k} (hG : evalB p q G = 0) :
    minPolyB hp hn q ∣ G := by
  set F := minPolyB hp hn q
  have hFmon : F.Monic := minPolyB_monic hp hn q
  have hdiv := Polynomial.modByMonic_add_div G F
  set R := G %ₘ F
  have hRev : evalB p q R = 0 := by
    have := congrArg (evalB p q) hdiv
    rw [map_add, map_mul, evalB_minPolyB hp hn q, zero_mul, add_zero, hG] at this
    exact this
  have hR0 : R = 0 := by
    by_contra hne
    have hdeg := Polynomial.degree_modByMonic_lt G hFmon
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hFmon.ne_zero,
      minPolyB_natDegree] at hdeg
    exact evalB_ne_zero_of_natDegree_lt hp hn q hX hne (WithBot.coe_lt_coe.mp hdeg) hRev
  refine ⟨G /ₘ F, ?_⟩
  have h1 := hdiv
  rw [hR0, zero_add] at h1
  exact h1.symm

/-! ### 4. Partial derivatives on `B k` and the Trace Trick -/

def dX {k : Type*} [CommRing k] (G : B k) : B k :=
  ∑ i ∈ G.support, Polynomial.monomial i (G.coeff i).derivative

lemma dX_coeff {k : Type*} [CommRing k] (G : B k) (i : ℕ) :
    (dX G).coeff i = (G.coeff i).derivative := by
  classical
  unfold dX
  change (Polynomial.lcoeff (Polynomial k) i)
    (∑ j ∈ G.support, Polynomial.monomial j (G.coeff j).derivative) = (G.coeff i).derivative
  rw [map_sum]
  have hterm : ∀ j, (Polynomial.lcoeff (Polynomial k) i)
      (Polynomial.monomial j (G.coeff j).derivative) =
      if j = i then (G.coeff j).derivative else 0 := fun j => by
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hi : i ∈ G.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd hi h
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.derivative_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

lemma dX_add {k : Type*} [CommRing k] (F G : B k) : dX (F + G) = dX F + dX G :=
  AddMonoidAlgebra.ext (Finsupp.ext fun i => by simp [dX_coeff])

lemma dX_sub {k : Type*} [CommRing k] (F G : B k) : dX (F - G) = dX F - dX G :=
  AddMonoidAlgebra.ext (Finsupp.ext fun i => by simp [dX_coeff])

lemma dX_C {k : Type*} [CommRing k] (a : Polynomial k) :
    dX (Polynomial.C a) = Polynomial.C a.derivative := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [dX_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma dX_X {k : Type*} [CommRing k] : dX (Polynomial.X : B k) = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [dX_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

lemma dX_mul {k : Type*} [CommRing k] (F G : B k) :
    dX (F * G) = dX F * G + F * dX G := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [dX_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  rw [Polynomial.derivative_mul, dX_coeff, dX_coeff]

lemma dX_pow {k : Type*} [CommRing k] (F : B k) (n : ℕ) :
    dX (F ^ n) = (n : B k) * F ^ (n - 1) * dX F := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : B k) = Polynomial.C 1 := by simp
    rw [h1, dX_C, Polynomial.derivative_one, map_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    cases n with
    | zero =>
      simp [pow_one]
    | succ n =>
      rw [pow_succ, dX_mul, ih]
      simp only [Nat.add_one_sub_one, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

def liftPoly {k : Type*} [CommRing k] (f : Polynomial k) (H : B k) : B k :=
  f.eval₂ (Polynomial.C.comp Polynomial.C) H

lemma evalB_liftPoly {k : Type*} [CommRing k] (p q : Polynomial k) (f : Polynomial k) (H : B k) :
    evalB p q (liftPoly f H) = f.comp (evalB p q H) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    unfold liftPoly at ha hb ⊢
    rw [Polynomial.eval₂_add, map_add, Polynomial.add_comp, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    unfold liftPoly
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.algebraMap_eq]

lemma dX_liftPoly {k : Type*} [CommRing k] (f : Polynomial k) (H : B k) :
    dX (liftPoly f H) = liftPoly f.derivative H * dX H := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    unfold liftPoly at ha hb ⊢
    rw [Polynomial.eval₂_add, dX_add, Polynomial.derivative_add, Polynomial.eval₂_add, add_mul,
      ha, hb]
  | monomial n c =>
    simp only [liftPoly, Polynomial.eval₂_monomial, RingHom.comp_apply,
      Polynomial.derivative_monomial]
    rw [dX_mul, dX_C, Polynomial.derivative_C, map_zero, zero_mul, zero_add, dX_pow]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_one_sub_one, map_mul, map_natCast]
      ring

lemma derivative_liftPoly {k : Type*} [CommRing k] (f : Polynomial k) (H : B k) :
    (liftPoly f H).derivative = liftPoly f.derivative H * H.derivative := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    unfold liftPoly at ha hb ⊢
    rw [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, Polynomial.eval₂_add, add_mul,
      ha, hb]
  | monomial n c =>
    simp only [liftPoly, Polynomial.eval₂_monomial, RingHom.comp_apply,
      Polynomial.derivative_monomial]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_one_sub_one, map_mul, map_natCast]
      ring

lemma derivative_evalB {k : Type*} [CommRing k] (p q : Polynomial k) (G : B k) :
    (evalB p q G).derivative =
      evalB p q (dX G) * p.derivative + evalB p q G.derivative * q.derivative := by
  induction G using Polynomial.induction_on' with
  | add A B hA hB =>
    simp only [map_add, dX_add, hA, hB]; ring
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon, map_mul, map_pow, evalB_C, evalB_X, aeval_eq_comp, Polynomial.derivative_mul,
      Polynomial.derivative_comp, Polynomial.derivative_pow]
    rw [dX_mul, dX_C, dX_pow, dX_X, mul_zero, mul_zero, add_zero]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    simp only [map_mul, map_pow, map_natCast, evalB_C, evalB_X, aeval_eq_comp]
    ring

theorem exists_minimal_poly {k : Type*} [Field k] [CharZero k]
    {p q : Polynomial k} (hp : p.Monic) (hn : 0 < p.natDegree)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k))) :
    ∃ F H : B k,
      F.Monic ∧
      F.natDegree = p.natDegree ∧
      evalB p q F = 0 ∧
      evalB p q H = Polynomial.X ∧
      (∀ G : B k, evalB p q G = 0 → F ∣ G) ∧
      (∀ G : B k, G ≠ 0 → G.natDegree < p.natDegree → evalB p q G ≠ 0) ∧
      evalB p q F.derivative ≠ 0 ∧
      (evalB p q F.derivative).natDegree = p.natDegree - 1 := by
  obtain ⟨H, hH⟩ := exists_H_of_mem_adjoin p q hX
  let F : B k := minPolyB hp hn q
  have hFmon : F.Monic := minPolyB_monic hp hn q
  have hFdeg : F.natDegree = p.natDegree := minPolyB_natDegree hp hn q
  have hFev : evalB p q F = 0 := evalB_minPolyB hp hn q
  have hFdvd : ∀ G : B k, evalB p q G = 0 → F ∣ G :=
    fun G hG => minPolyB_dvd_of_evalB_eq_zero hp hn q hX hG
  have hFmin : ∀ G : B k, G ≠ 0 → G.natDegree < p.natDegree → evalB p q G ≠ 0 :=
    fun G hG hlt => evalB_ne_zero_of_natDegree_lt hp hn q hX hG hlt
  -- Trace trick!
  have hdvd1 : F ∣ (Polynomial.C Polynomial.X - liftPoly p H) := by
    apply hFdvd
    rw [map_sub, evalB_C, evalB_liftPoly, hH, aeval_eq_comp, Polynomial.X_comp, Polynomial.comp_X,
      sub_self]
  have hdvd2 : F ∣ (Polynomial.X - liftPoly q H) := by
    apply hFdvd
    rw [map_sub, evalB_X, evalB_liftPoly, hH, Polynomial.comp_X, sub_self]
  obtain ⟨A, hA⟩ := hdvd1
  obtain ⟨B', hB'⟩ := hdvd2
  -- Apply dX to first identity and evaluate at (p, q)
  have heq1 : (1 : Polynomial k) - p.derivative * evalB p q (dX H) =
      evalB p q A * evalB p q (dX F) := by
    have h1 := congrArg (fun G => evalB p q (dX G)) hA
    rw [dX_sub, dX_C, Polynomial.derivative_X, dX_liftPoly, dX_mul] at h1
    simp only [map_sub, map_add, map_mul, map_one, evalB_liftPoly, hH,
      Polynomial.comp_X, hFev, zero_mul, add_zero] at h1
    linear_combination h1
  -- Apply dY (derivative) to second identity and evaluate at (p, q)
  have heq2 : (1 : Polynomial k) - q.derivative * evalB p q H.derivative =
      evalB p q B' * evalB p q F.derivative := by
    have h2 := congrArg (fun G => evalB p q G.derivative) hB'
    rw [Polynomial.derivative_sub, Polynomial.derivative_X, derivative_liftPoly,
      Polynomial.derivative_mul] at h2
    simp only [map_sub, map_add, map_mul, map_one, evalB_liftPoly, hH,
      Polynomial.comp_X, hFev, zero_mul, add_zero] at h2
    linear_combination h2
  -- Chain rule on H and F
  have hchainH : evalB p q (dX H) * p.derivative + evalB p q H.derivative * q.derivative = 1 := by
    have := derivative_evalB p q H
    rw [hH, Polynomial.derivative_X] at this
    exact this.symm
  have hchainF : evalB p q (dX F) * p.derivative + evalB p q F.derivative * q.derivative = 0 := by
    have := derivative_evalB p q F
    rw [hFev, Polynomial.derivative_zero] at this
    exact this.symm
  -- Sum heq1 + heq2 gives A * F_X + B' * F_Y = 1
  have hbez : evalB p q A * evalB p q (dX F) + evalB p q B' * evalB p q F.derivative = 1 := by
    linear_combination -heq1 - heq2 - hchainH
  -- Express F_X and F_Y via J(F, H)
  let JFH : Polynomial k :=
    evalB p q (dX F) * evalB p q H.derivative - evalB p q F.derivative * evalB p q (dX H)
  have hFX : evalB p q (dX F) = JFH * q.derivative := by
    dsimp only [JFH]
    linear_combination -(evalB p q (dX F)) * hchainH + evalB p q (dX H) * hchainF
  have hFY : evalB p q F.derivative = -JFH * p.derivative := by
    dsimp only [JFH]
    linear_combination -(evalB p q F.derivative) * hchainH + evalB p q H.derivative * hchainF
  have hJFH_unit : IsUnit JFH := by
    refine isUnit_iff_exists_inv.mpr ⟨evalB p q A * q.derivative - evalB p q B' * p.derivative, ?_⟩
    linear_combination hbez - evalB p q A * hFX - evalB p q B' * hFY
  have hJFH_ne : JFH ≠ 0 := hJFH_unit.ne_zero
  have hJFH_deg : JFH.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hJFH_unit
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun r : Polynomial k => r.coeff (p.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hn] at hcoeff
    have hlc : p.coeff p.natDegree = 1 := hp.leadingCoeff
    rw [hlc, one_mul] at hcoeff
    have hcast : ((p.natDegree - 1 : ℕ) : k) + 1 = (p.natDegree : k) := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [hcast] at hcoeff
    exact Nat.cast_ne_zero.mpr hn.ne' hcoeff
  have hp'_deg : p.derivative.natDegree = p.natDegree - 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_derivative_le p
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, Polynomial.coeff_natDegree,
        hp.leadingCoeff, one_mul]
      have hcast : ((p.natDegree - 1 : ℕ) : k) + 1 = (p.natDegree : k) := by
        exact_mod_cast Nat.sub_add_cancel hn
      rw [hcast]
      exact Nat.cast_ne_zero.mpr hn.ne'
  have hFY_ne : evalB p q F.derivative ≠ 0 := by
    rw [hFY]
    exact mul_ne_zero (neg_ne_zero.mpr hJFH_ne) hp'_ne
  have hFY_deg : (evalB p q F.derivative).natDegree = p.natDegree - 1 := by
    rw [hFY, Polynomial.natDegree_mul (neg_ne_zero.mpr hJFH_ne) hp'_ne,
      Polynomial.natDegree_neg, hJFH_deg, zero_add, hp'_deg]
  exact ⟨F, H, hFmon, hFdeg, hFev, hH, hFdvd, hFmin, hFY_ne, hFY_deg⟩

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
