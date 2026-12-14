import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLeftGap.Helpers

namespace AlpogeAquilaLeftGap

noncomputable def F_left_fn (N a q t D k l B B_S : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
      (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l),
    ∑ m ∈ s.divisors.filter (fun m =>
      B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
        p ^ m.factorization p) ≤ B_S),
      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)

lemma F_left_fn_eq_sum_m1_m2 (N a q t D k l B B_S : ℕ) (I : Finset ℕ)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hcopk : k.Coprime (a * q)) (hcopl : l.Coprime (a * t))
    (hdvd : k.gcd l ∣ max q t - min q t) :
    F_left_fn N a q t D k l B B_S I =
      ((k.gcd l : ℝ) / ((k : ℝ) * (l : ℝ))) *
        ∑ m₁ ∈ (Finset.Icc 1 B_S).filter (fun m₁ => m₁ ∣ k),
          ∑ m₂ ∈ l.divisors.filter (fun m₂ => m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) l = m₁),
            discE N a q t D m₁ m₂ I := by
  unfold F_left_fn
  dsimp only
  obtain ⟨b₀, hb₀, huniq⟩ := crt_system_unique_and_exists N a q t k l hk hl hcopk hcopl hdvd
  have hb_sing : (Finset.range (k.lcm l)).filter (fun b : ℕ =>
      (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l) = {b₀} := by
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨huniq b, fun h => h ▸ hb₀⟩
  rw [hb_sing, Finset.sum_singleton]
  have hs_ne : k.lcm l ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have hm_filt : (k.lcm l).divisors.filter (fun m =>
      B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ l),
        p ^ m.factorization p) ≤ B_S) =
      (k.lcm l).divisors.filter (fun m => B < m ∧ splitM1 m l ≤ B_S) := by
    ext m
    simp only [Finset.mem_filter]
    rw [splitM1_eq_prod_not_dvd (by omega : l ≠ 0)]
  rw [hm_filt]
  have hsum_disc : ∑ m ∈ (k.lcm l).divisors.filter (fun m => B < m ∧ splitM1 m l ≤ B_S),
        ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          (((I.filter (fun r => r.Coprime D ∧ r % d = b₀ % d)).card : ℝ) -
            ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ))) =
      ∑ m ∈ (k.lcm l).divisors.filter (fun m => B < m ∧ splitM1 m l ≤ B_S),
        discE N a q t D (splitM1 m l) (splitM2 m l) I := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1.1 (Nat.lcm_pos hk hl)
    have hmul : splitM1 m l * splitM2 m l = m := splitM1_mul_splitM2 (by omega) l
    have hb₀' := (Finset.mem_filter.mp hb₀).2
    have hbm : b₀ % m = canonResidue N a q t (splitM1 m l) (splitM2 m l) :=
      mod_eq_canonResidue hk hl hm1 hcopk hcopl hm.1.1 hb₀'.1 hb₀'.2
    unfold discE
    simp only [hmul]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hmod_eq : b₀ % d = canonResidue N a q t (splitM1 m l) (splitM2 m l) % d := by
      rw [← hbm, Nat.mod_mod_of_dvd b₀ (Nat.dvd_of_mem_divisors hd)]
    rw [hmod_eq]
  rw [hsum_disc]
  have hbij : ∑ m ∈ (k.lcm l).divisors.filter (fun m => B < m ∧ splitM1 m l ≤ B_S),
        discE N a q t D (splitM1 m l) (splitM2 m l) I =
      ∑ m₁ ∈ (Finset.Icc 1 B_S).filter (fun m₁ => m₁ ∣ k),
        ∑ m₂ ∈ l.divisors.filter (fun m₂ => m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) l = m₁),
          discE N a q t D m₁ m₂ I := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun m _ => ⟨splitM1 m l, splitM2 m l⟩) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Nat.mem_divisors] at hm
      have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1.1 (Nat.lcm_pos hk hl)
      have hmul : splitM1 m l * splitM2 m l = m := splitM1_mul_splitM2 (by omega) l
      have hm1_pos : 1 ≤ splitM1 m l := by
        by_contra h0; have : splitM1 m l = 0 := by omega
        rw [this, zero_mul] at hmul; omega
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨⟨hm1_pos, hm.2.2⟩, (dvd_lcm_iff_splitM1_dvd (by omega) (by omega) (by omega)).mp hm.1.1⟩,
        ⟨splitM2_dvd (by omega) (by omega), by omega⟩,
        splitM1_coprime_splitM2 m l, hmul.symm ▸ hm.2.1, by rw [hmul]⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have h1 : 1 ≤ m₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₁).1) (Nat.lcm_pos hk hl)
      have h2 : 1 ≤ m₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₂).1) (Nat.lcm_pos hk hl)
      rw [← splitM1_mul_splitM2 (by omega : m₁ ≠ 0) l, ← splitM1_mul_splitM2 (by omega : m₂ ≠ 0) l,
          heq.1, heq.2]
    · intro ⟨m₁, m₂⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hy
      rcases hy with ⟨⟨⟨hm1_1, hm1_BS⟩, hm1_k⟩, ⟨hm2_l, _⟩, hcop12, hB_lt, hsp1⟩
      have hm2_1 : 1 ≤ m₂ := Nat.pos_of_dvd_of_pos hm2_l hl
      have hm_1 : 1 ≤ m₁ * m₂ := Nat.mul_pos hm1_1 hm2_1
      have hsp2 : splitM2 (m₁ * m₂) l = m₂ := by
        have hmul := splitM1_mul_splitM2 (by omega : m₁ * m₂ ≠ 0) l
        rw [hsp1] at hmul
        exact Nat.eq_of_mul_eq_mul_left hm1_1 hmul
      refine ⟨m₁ * m₂, ?_, Sigma.ext hsp1 (heq_of_eq hsp2)⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨(dvd_lcm_iff_splitM1_dvd (by omega) (by omega) (by omega)).mpr (hsp1.symm ▸ hm1_k), hs_ne⟩,
        hB_lt, hsp1.symm ▸ hm1_BS⟩
    · intro _ _; rfl
  rw [hbij]
  have hgl : ((k.gcd l : ℝ) * (k.lcm l : ℝ)) = (k : ℝ) * (l : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm k l
  have hs_pos : (0 : ℝ) < (k.lcm l : ℝ) := by exact_mod_cast Nat.lcm_pos hk hl
  have hkl_pos : (0 : ℝ) < (k : ℝ) * (l : ℝ) := by positivity
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  rw [inv_eq_one_div, div_eq_div_iff (ne_of_gt hs_pos) (ne_of_gt hkl_pos)]
  linarith

lemma lcm_div_gcd_eq {m₁ g x₂ : ℕ} (hm₁ : 1 ≤ m₁) (hg : 1 ≤ g) (hx₂ : 1 ≤ x₂) :
    (m₁ / m₁.gcd x₂).lcm (g / g.gcd x₂) = m₁.lcm g / (m₁.lcm g).gcd x₂ := by
  have hm1' : 1 ≤ m₁ / m₁.gcd x₂ := Nat.div_pos (Nat.gcd_le_left x₂ hm₁) (Nat.gcd_pos_of_pos_left x₂ hm₁)
  have hg' : 1 ≤ g / g.gcd x₂ := Nat.div_pos (Nat.gcd_le_left x₂ hg) (Nat.gcd_pos_of_pos_left x₂ hg)
  have hlhs_ne : (m₁ / m₁.gcd x₂).lcm (g / g.gcd x₂) ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have hM : 1 ≤ m₁.lcm g := Nat.lcm_pos hm₁ hg
  have hrhs_ne : m₁.lcm g / (m₁.lcm g).gcd x₂ ≠ 0 :=
    ne_of_gt (Nat.div_pos (Nat.gcd_le_left x₂ hM) (Nat.gcd_pos_of_pos_left x₂ hM))
  apply Nat.eq_of_factorization_eq hlhs_ne hrhs_ne
  intro p
  rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply,
      Nat.factorization_div (Nat.gcd_dvd_left m₁ x₂),
      Nat.factorization_div (Nat.gcd_dvd_left g x₂),
      Nat.factorization_div (Nat.gcd_dvd_left (m₁.lcm g) x₂),
      Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
      Nat.factorization_gcd (by omega) (by omega),
      Nat.factorization_gcd (by omega) (by omega),
      Nat.factorization_gcd (by omega) (by omega),
      Finsupp.inf_apply, Finsupp.inf_apply, Finsupp.inf_apply,
      Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply]
  omega

lemma dvd_mul_iff_div_gcd_dvd {m a b : ℕ} (hm : 1 ≤ m) :
    m ∣ a * b ↔ m / m.gcd b ∣ a := by
  set d := m.gcd b
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left b hm
  have hcop : (m / d).Coprime (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m b)).symm
  have hb_eq : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m b)).symm
  constructor
  · intro h
    rw [hm_eq, hb_eq] at h
    have h' : d * (m / d) ∣ d * (a * (b / d)) := by
      have : a * (d * (b / d)) = d * (a * (b / d)) := by ring
      rwa [← this]
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hd_pos).mp h')
  · intro h
    rw [hm_eq, hb_eq]
    have : a * (d * (b / d)) = d * (a * (b / d)) := by ring
    rw [this]
    exact Nat.mul_dvd_mul_left d (dvd_mul_of_dvd_left h _)

lemma gcd_mul_eq_iff {x₁ x₂ l g : ℕ}
    (hg : 1 ≤ g) (hgl : g ∣ l) (hx₂g : x₂.gcd l ∣ g) :
    (x₁ * x₂).gcd l = g ↔ (g / x₂.gcd g) ∣ x₁ ∧ (x₁ / (g / x₂.gcd g)).Coprime (l / g) := by
  have hg2_eq : x₂.gcd l = x₂.gcd g :=
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left x₂ l) hx₂g)
      (Nat.dvd_gcd (Nat.gcd_dvd_left x₂ g) (dvd_trans (Nat.gcd_dvd_right x₂ g) hgl))
  set g₂ := x₂.gcd g
  set g₁ := g / g₂
  set l' := l / g
  set x₂' := x₂ / g₂
  have hg₂_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right x₂ hg
  have hg₂g : g₂ ∣ g := Nat.gcd_dvd_right x₂ g
  have hg_eq : g = g₂ * g₁ := (Nat.mul_div_cancel' hg₂g).symm
  have hx₂_eq : x₂ = g₂ * x₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ g)).symm
  have hl_eq : l = g₂ * (g₁ * l') := by
    have : l = g * l' := (Nat.mul_div_cancel' hgl).symm
    rw [this, hg_eq, mul_assoc]
  have hcop_x₂' : x₂'.Coprime (g₁ * l') := by
    have h1 : x₂.gcd l = g₂ := hg2_eq
    rw [hx₂_eq, hl_eq, Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg₂_pos (by simpa using h1)
  have hgcd_eq : (x₁ * x₂).gcd l = g₂ * x₁.gcd (g₁ * l') := by
    rw [hx₂_eq, hl_eq]
    have : x₁ * (g₂ * x₂') = g₂ * (x₁ * x₂') := by ring
    rw [this, Nat.gcd_mul_left]
    congr 1
    exact hcop_x₂'.gcd_mul_right_cancel x₁
  have hg₁_pos : 1 ≤ g₁ := Nat.div_pos (Nat.le_of_dvd hg hg₂g) hg₂_pos
  rw [hgcd_eq, hg_eq]
  constructor
  · intro h
    have h1 : x₁.gcd (g₁ * l') = g₁ := Nat.eq_of_mul_eq_mul_left hg₂_pos h
    have hd : g₁ ∣ x₁ := h1 ▸ Nat.gcd_dvd_left x₁ (g₁ * l')
    refine ⟨hd, ?_⟩
    have hx₁_eq : x₁ = g₁ * (x₁ / g₁) := (Nat.mul_div_cancel' hd).symm
    rw [hx₁_eq, Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg₁_pos (by simpa using h1)
  · rintro ⟨hd, hcop⟩
    congr 1
    have hx₁_eq : x₁ = g₁ * (x₁ / g₁) := (Nat.mul_div_cancel' hd).symm
    conv_lhs => rw [hx₁_eq]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

lemma moebius_mul_eq_ite {u n : ℕ} :
    (ArithmeticFunction.moebius (u * n) : ℝ) =
      if n.Coprime u then (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius n : ℝ)
      else 0 := by
  by_cases hcop : n.Coprime u
  · rw [ite_eq_left hcop, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm]
    push_cast; rfl
  · rw [ite_eq_right hcop]
    have hnot_sq : ¬ Squarefree (u * n) := by
      have hg : u.gcd n ≠ 1 := fun h1 => hcop (Nat.coprime_iff_gcd_eq_one.mpr (by rwa [Nat.gcd_comm]))
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      intro hsq
      exact hp.not_isUnit (hsq p (Nat.mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left u n))
        (dvd_trans hpg (Nat.gcd_dvd_right u n))))
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]

lemma x1_sum_strip_and_bound {K_M C_E δ : ℝ} (hKM : 0 < K_M) (hCE : 0 < C_E) (hδ : 0 < δ)
    (hM : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (53/100 : ℝ))
    (hEuler : ∀ P : ℕ, 1 ≤ P →
      (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) ≤ C_E * (P : ℝ) ^ δ)
    (N a q J K G R l g m₁ x₂ : ℕ)
    (hN : 1 ≤ N) (ha : 1 ≤ a) (hq : 1 ≤ q) (hG : 1 ≤ G) (hR : 1 ≤ R)
    (hl : 1 ≤ l) (hg : 1 ≤ g) (hgl : g ∣ l) (hm₁ : 1 ≤ m₁) (hx₂ : 1 ≤ x₂)
    (hx₂g : x₂.gcd l ∣ g)
    (hJ : 2 * (m₁.lcm g) ≤ J) :
    |∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
        x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
        R * g ≤ G * (x₁ * x₂ * l) ∧ (x₁ * x₂).gcd l = g ∧ m₁ ∣ x₁ * x₂),
        (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)| ≤
      (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ)) *
        (7 * K_M * C_E * ((m₁.lcm g * (a * q * N) * l : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ))) := by
  set X1Set := (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
    x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
    R * g ≤ G * (x₁ * x₂ * l) ∧ (x₁ * x₂).gcd l = g ∧ m₁ ∣ x₁ * x₂)
  set g₁ := g / x₂.gcd g
  set l' := l / g
  set m₁' := m₁ / m₁.gcd x₂
  set u := m₁'.lcm g₁
  have hM1_pos : 1 ≤ m₁.lcm g := Nat.lcm_pos hm₁ hg
  have hu_eq : u = m₁.lcm g / (m₁.lcm g).gcd x₂ := by
    have hgcomm : x₂.gcd g = g.gcd x₂ := Nat.gcd_comm x₂ g
    change (m₁ / m₁.gcd x₂).lcm (g / x₂.gcd g) = m₁.lcm g / (m₁.lcm g).gcd x₂
    rw [hgcomm]
    exact lcm_div_gcd_eq hm₁ hg hx₂
  have hu_pos : 1 ≤ u := by
    rw [hu_eq]
    exact Nat.div_pos (Nat.gcd_le_left x₂ hM1_pos) (Nat.gcd_pos_of_pos_left x₂ hM1_pos)
  have hu_dvd_M : u ∣ m₁.lcm g := by rw [hu_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ x₂)
  have hu_le_M : u ≤ m₁.lcm g := Nat.le_of_dvd hM1_pos hu_dvd_M
  have hg₁_dvd_u : g₁ ∣ u := Nat.dvd_lcm_right m₁' g₁
  have hl'_pos : 1 ≤ l' := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have hJ_pos : 1 ≤ J := by omega
  by_cases hcond : (u / g₁).Coprime l' ∧ u.Coprime (a * q * N)
  · set L₁ := max J (max (K / x₂) ((R * g - 1) / (G * x₂ * l)))
    set U₁ := N / x₂
    have hL₁_ge_J : J ≤ L₁ := le_max_left _ _
    have hX1_iff : ∀ x₁ : ℕ, x₁ ∈ X1Set ↔
        x₁ ∈ Finset.Ioc L₁ U₁ ∧ u ∣ x₁ ∧ (x₁ / u).Coprime (a * q * N * l') := by
      intro x₁
      simp only [X1Set, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hGx2l : 0 < G * x₂ * l := Nat.mul_pos (Nat.mul_pos hG hx₂) hl
      have hK_iff : K < x₁ * x₂ ↔ K / x₂ < x₁ := (Nat.div_lt_iff_lt_mul hx₂).symm
      have hR_iff : R * g ≤ G * (x₁ * x₂ * l) ↔ (R * g - 1) / (G * x₂ * l) < x₁ := by
        have hRg : 1 ≤ R * g := Nat.mul_pos hR hg
        have hmul : G * (x₁ * x₂ * l) = x₁ * (G * x₂ * l) := by ring
        rw [hmul, Nat.div_lt_iff_lt_mul hGx2l]; omega
      have hU_iff : x₁ * x₂ ≤ N ↔ x₁ ≤ N / x₂ := (Nat.le_div_iff_mul_le hx₂).symm
      have hx₁_le_N : x₁ * x₂ ≤ N → x₁ ≤ N := fun h => le_trans (Nat.le_mul_of_pos_right x₁ hx₂) h
      have hgcd_iff := gcd_mul_eq_iff hg hgl hx₂g (x₁ := x₁)
      have hm1_iff := dvd_mul_iff_div_gcd_dvd hm₁ (a := x₁) (b := x₂)
      constructor
      · rintro ⟨⟨hJx, _⟩, hxN, hcopN, hKx, hRx, hgcd, hm1x⟩
        have hL1 : L₁ < x₁ := by simp only [L₁, max_lt_iff]; exact ⟨by omega, hK_iff.mp hKx, hR_iff.mp hRx⟩
        have ⟨hg1x, hcopl'⟩ := hgcd_iff.mp hgcd
        have hux : u ∣ x₁ := Nat.lcm_dvd (hm1_iff.mp hm1x) hg1x
        have hquot_eq : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
          have h1 : x₁ = u * (x₁ / u) := (Nat.mul_div_cancel' hux).symm
          conv_lhs => rw [h1]
          exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
        rw [hquot_eq, Nat.coprime_mul_iff_left] at hcopl'
        exact ⟨⟨hL1, hU_iff.mp hxN⟩, hux,
          Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hux) hcopN) hcopl'.2⟩
      · rintro ⟨⟨hL1, hU1⟩, hux, hcop⟩
        have hJx : J + 1 ≤ x₁ := by have : J < x₁ := lt_of_le_of_lt (le_max_left _ _) hL1; omega
        have hxN : x₁ * x₂ ≤ N := hU_iff.mpr hU1
        have hKx : K < x₁ * x₂ := hK_iff.mpr (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL1)
        have hRx : R * g ≤ G * (x₁ * x₂ * l) :=
          hR_iff.mpr (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hL1)
        have hx₁_eq : x₁ = u * (x₁ / u) := (Nat.mul_div_cancel' hux).symm
        have hcopN : x₁.Coprime (a * q * N) := by
          rw [hx₁_eq]
          exact Nat.Coprime.mul_left hcond.2 (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ l') hcop)
        have hcopl' : (x₁ / g₁).Coprime l' := by
          have hquot_eq : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
            conv_lhs => rw [hx₁_eq]
            exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
          rw [hquot_eq]
          exact Nat.Coprime.mul_left hcond.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_left l' _) hcop)
        exact ⟨⟨hJx, hx₁_le_N hxN⟩, hxN, hcopN, hKx, hRx,
          hgcd_iff.mpr ⟨dvd_trans hg₁_dvd_u hux, hcopl'⟩,
          hm1_iff.mpr (dvd_trans (Nat.dvd_lcm_left m₁' g₁) hux)⟩
    set P := u * (a * q * N) * l'
    have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.mul_pos hu_pos (Nat.mul_pos (Nat.mul_pos ha hq) hN)) hl'_pos
    have hP_le : P ≤ m₁.lcm g * (a * q * N) * l :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hu_le_M) (Nat.div_le_self l g)
    have hsum_rew : ∑ x₁ ∈ X1Set, (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ) =
        ((ArithmeticFunction.moebius u : ℝ) / (u : ℝ)) *
          ∑ n ∈ Finset.Ioc (L₁ / u) (U₁ / u),
            (if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0) / (n : ℝ) := by
      rw [Finset.mul_sum]
      have hbij : ∑ x₁ ∈ X1Set, (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ) =
          ∑ n ∈ (Finset.Ioc (L₁ / u) (U₁ / u)).filter (fun n => n.Coprime (a * q * N * l')),
            (ArithmeticFunction.moebius (u * n) : ℝ) / ((u * n : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun x₁ _ => x₁ / u) ?_ ?_ ?_ ?_
        · intro x₁ hx₁
          obtain ⟨hIoc, hux, hcop⟩ := (hX1_iff x₁).mp hx₁
          obtain ⟨hL1, hU1⟩ := Finset.mem_Ioc.mp hIoc
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          refine ⟨⟨?_, Nat.div_le_div_right hU1⟩, hcop⟩
          have hx_eq : x₁ = u * (x₁ / u) := (Nat.mul_div_cancel' hux).symm
          rw [Nat.div_lt_iff_lt_mul hu_pos]; linarith
        · intro x₁ hx₁ x₂' hx₂' hq
          rw [← Nat.mul_div_cancel' ((hX1_iff x₁).mp hx₁).2.1,
              ← Nat.mul_div_cancel' ((hX1_iff x₂').mp hx₂').2.1, hq]
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
          refine ⟨u * n, ?_, Nat.mul_div_cancel_left n hu_pos⟩
          rw [hX1_iff]
          refine ⟨Finset.mem_Ioc.mpr ⟨?_, le_trans (Nat.mul_le_mul_left u hn.1.2) (Nat.mul_div_le U₁ u)⟩,
            dvd_mul_right u n, by rw [Nat.mul_div_cancel_left n hu_pos]; exact hn.2⟩
          have := (Nat.div_lt_iff_lt_mul hu_pos).mp hn.1.1; linarith
        · intro x₁ hx₁; rw [Nat.mul_div_cancel' ((hX1_iff x₁).mp hx₁).2.1]
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [moebius_mul_eq_ite]
      have hP_iff : n.Coprime P ↔ n.Coprime u ∧ n.Coprime (a * q * N * l') := by
        simp only [P, Nat.coprime_mul_iff_right]; tauto
      by_cases hcn : n.Coprime (a * q * N * l')
      · by_cases hcu : n.Coprime u
        · have hcP : n.Coprime P := hP_iff.mpr ⟨hcu, hcn⟩
          rw [ite_eq_left hcn, ite_eq_left hcu, ite_eq_left hcP]; push_cast; ring
        · have hcP : ¬ n.Coprime P := fun h => hcu (hP_iff.mp h).1
          rw [ite_eq_left hcn, ite_eq_right hcu, ite_eq_right hcP]; ring
      · have hcP : ¬ n.Coprime P := fun h => hcn (hP_iff.mp h).2
        rw [ite_eq_right hcn, ite_eq_right hcP]; ring
    rw [hsum_rew, abs_mul]
    set M₀ := K_M * (C_E * (P : ℝ) ^ δ)
    have hM₀_nn : 0 ≤ M₀ := by positivity
    have hpsum : ∀ k : ℕ,
        |∑ n ∈ Finset.Icc 1 k, if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0| ≤
          M₀ * (k : ℝ) ^ (53/100 : ℝ) := by
      intro k
      rw [← Finset.sum_filter]
      exact le_trans (abs_sum_moebius_coprime_le hKM hM k P hP_pos)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hEuler P hP_pos) (le_of_lt hKM)) (by positivity))
    have hLu_pos : 1 ≤ L₁ / u := by
      have : 2 * u ≤ L₁ := le_trans (Nat.mul_le_mul_left 2 hu_le_M) (le_trans hJ hL₁_ge_J)
      exact Nat.div_pos (by omega) hu_pos
    have habel := abel_sum_Ioc_le
      (fun n => if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0)
      M₀ hM₀_nn hpsum (L₁ / u) (U₁ / u) hLu_pos
    have hLu_ge : (J : ℝ) / (2 * (m₁.lcm g : ℝ)) ≤ ((L₁ / u : ℕ) : ℝ) := by
      have h1 : L₁ < u * (L₁ / u) + u := by
        have hdm := Nat.div_add_mod L₁ u; have hlt := Nat.mod_lt L₁ hu_pos; omega
      have h2 : L₁ ≤ 2 * u * (L₁ / u) := by
        have : u ≤ u * (L₁ / u) := Nat.le_mul_of_pos_right u hLu_pos; linarith
      have h3 : (J : ℝ) ≤ (2 * (m₁.lcm g : ℝ)) * ((L₁ / u : ℕ) : ℝ) := by
        calc (J : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁_ge_J
          _ ≤ ((2 * u * (L₁ / u) : ℕ) : ℝ) := by exact_mod_cast h2
          _ = 2 * (u : ℝ) * ((L₁ / u : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 2 * (m₁.lcm g : ℝ) * ((L₁ / u : ℕ) : ℝ) := by
              have : (u : ℝ) ≤ (m₁.lcm g : ℝ) := by exact_mod_cast hu_le_M
              nlinarith [Nat.cast_nonneg (α := ℝ) (L₁ / u)]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m₁.lcm g : ℝ))).mpr (by linarith)
    have hrpow_le : ((L₁ / u : ℕ) : ℝ) ^ (-(47/100 : ℝ)) ≤
        ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hLu_ge (by norm_num))
    have hP_rpow : (P : ℝ) ^ δ ≤ ((m₁.lcm g * (a * q * N) * l : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP_le) (le_of_lt hδ)
    have hμu : |(ArithmeticFunction.moebius u : ℝ) / (u : ℝ)| ≤
        ((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ) := by
      rw [abs_div, abs_of_pos (by exact_mod_cast hu_pos : (0 : ℝ) < (u : ℝ))]
      have hμ1 : |(ArithmeticFunction.moebius u : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u)
      have hu_inv : (1 : ℝ) / (u : ℝ) = ((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ) := by
        have hmul : ((m₁.lcm g).gcd x₂ : ℝ) * (u : ℝ) = (m₁.lcm g : ℝ) := by
          exact_mod_cast (by rw [hu_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ x₂))
        rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
      exact le_trans (div_le_div_of_nonneg_right hμ1 (by positivity)) (le_of_eq hu_inv)
    have habel' : |∑ n ∈ Finset.Ioc (L₁ / u) (U₁ / u),
          (if n.Coprime P then (ArithmeticFunction.moebius n : ℝ) else 0) / (n : ℝ)| ≤
        7 * K_M * C_E * ((m₁.lcm g * (a * q * N) * l : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ)) := by
      calc |∑ n ∈ Finset.Ioc (L₁ / u) (U₁ / u), _|
          ≤ 7 * M₀ * ((L₁ / u : ℕ) : ℝ) ^ (-(47/100 : ℝ)) := habel
        _ ≤ 7 * (K_M * (C_E * ((m₁.lcm g * (a * q * N) * l : ℕ) : ℝ) ^ δ)) *
              ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ)) := by
            refine mul_le_mul ?_ hrpow_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_rpow (le_of_lt hCE))
                (le_of_lt hKM)) (by norm_num)
        _ = 7 * K_M * C_E * ((m₁.lcm g * (a * q * N) * l : ℕ) : ℝ) ^ δ *
              ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ)) := by ring
    exact mul_le_mul hμu habel' (abs_nonneg _) (by positivity)
  · have hemp : X1Set = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x₁ hx₁
      simp only [X1Set, Finset.mem_filter] at hx₁
      have ⟨hg1x, hcopl'⟩ := (gcd_mul_eq_iff hg hgl hx₂g).mp hx₁.2.2.2.2.2.1
      have hux : u ∣ x₁ := Nat.lcm_dvd ((dvd_mul_iff_div_gcd_dvd hm₁).mp hx₁.2.2.2.2.2.2) hg1x
      have hcop_uN : u.Coprime (a * q * N) := Nat.Coprime.coprime_dvd_left hux hx₁.2.2.1
      have hquot : u / g₁ ∣ x₁ / g₁ := by
        have h1 : x₁ = u * (x₁ / u) := (Nat.mul_div_cancel' hux).symm
        have h2 : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
          conv_lhs => rw [h1]; exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
        rw [h2]; exact dvd_mul_right _ _
      exact hcond ⟨Nat.Coprime.coprime_dvd_left hquot hcopl', hcop_uN⟩
    rw [hemp, Finset.sum_empty, abs_zero]; positivity

lemma sum_x2_gcd_vonMangoldt_le (M₁ N : ℕ) (hM₁ : 1 ≤ M₁) (hN : 3 ≤ N) :
    (∑ x₂ ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((M₁.gcd x₂ : ℝ) / (M₁ : ℝ))) ≤
      (M₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) / (M₁ : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hpart : ∑ x₂ ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((M₁.gcd x₂ : ℝ) / (M₁ : ℝ)) =
      ∑ d₂ ∈ M₁.divisors,
        ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => M₁.gcd x₂ = d₂),
          (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x₂ => M₁.gcd x₂) (t := M₁.divisors)]
    · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun x₂ hx₂ => by rw [(Finset.mem_filter.mp hx₂).2]))
    · intro x₂ _; exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left M₁ x₂, by omega⟩
  rw [hpart]
  calc ∑ d₂ ∈ M₁.divisors, _
      ≤ ∑ _d₂ ∈ M₁.divisors, (2 * (Real.log (N : ℝ)) ^ 2) / (M₁ : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro d₂ hd₂
        have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
        have hsub : (Finset.Icc 1 N).filter (fun x₂ => M₁.gcd x₂ = d₂) ⊆
            (Finset.Icc 1 N).filter (fun x₂ => d₂ ∣ x₂) := by
          intro x₂ hx₂; simp only [Finset.mem_filter] at hx₂ ⊢
          exact ⟨hx₂.1, hx₂.2 ▸ Nat.gcd_dvd_right M₁ x₂⟩
        have h1 : ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => M₁.gcd x₂ = d₂),
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) ≤
            ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => d₂ ∣ x₂),
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x₂ _ _ => by
            have := ArithmeticFunction.vonMangoldt_nonneg (n := x₂); positivity)
        have h2 : ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => d₂ ∣ x₂),
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) =
            ∑ k ∈ Finset.Icc 1 (N / d₂),
              (ArithmeticFunction.vonMangoldt (d₂ * k) / ((d₂ * k : ℕ) : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) := by
          refine Finset.sum_bij (fun x₂ _ => x₂ / d₂) ?_ ?_ ?_ ?_
          · intro x₂ hx₂; simp only [Finset.mem_filter, Finset.mem_Icc] at hx₂ ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hx₂.1.1 hx₂.2) hd₂_pos, Nat.div_le_div_right hx₂.1.2⟩
          · intro a ha b hb h
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
          · intro k hk; simp only [Finset.mem_Icc] at hk
            refine ⟨d₂ * k, ?_, Nat.mul_div_cancel_left k hd₂_pos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨Nat.mul_pos hd₂_pos hk.1, le_trans (Nat.mul_le_mul_left d₂ hk.2) (Nat.mul_div_le N d₂)⟩,
              dvd_mul_right d₂ k⟩
          · intro x₂ hx₂; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2]
        have h3 : ∑ k ∈ Finset.Icc 1 (N / d₂),
              (ArithmeticFunction.vonMangoldt (d₂ * k) / ((d₂ * k : ℕ) : ℝ)) * ((d₂ : ℝ) / (M₁ : ℝ)) ≤
            ((Real.log (N : ℝ)) / (M₁ : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          calc ∑ k ∈ Finset.Icc 1 (N / d₂), _
              ≤ ∑ k ∈ Finset.Icc 1 (N / d₂), ((Real.log (N : ℝ)) / (M₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                refine Finset.sum_le_sum ?_
                intro k hk
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hdk_le : d₂ * k ≤ N :=
                  le_trans (Nat.mul_le_mul_left d₂ (Finset.mem_Icc.mp hk).2) (Nat.mul_div_le N d₂)
                have hΛ : ArithmeticFunction.vonMangoldt (d₂ * k) ≤ Real.log (N : ℝ) :=
                  le_trans ArithmeticFunction.vonMangoldt_le_log
                    (Real.log_le_log (by positivity) (by exact_mod_cast hdk_le))
                have heq : (ArithmeticFunction.vonMangoldt (d₂ * k) / ((d₂ * k : ℕ) : ℝ)) *
                    ((d₂ : ℝ) / (M₁ : ℝ)) =
                    (ArithmeticFunction.vonMangoldt (d₂ * k) / (M₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                  push_cast
                  have hd₂0 : (d₂ : ℝ) ≠ 0 := by positivity
                  have hk0 : (k : ℝ) ≠ 0 := by positivity
                  have hM0 : (M₁ : ℝ) ≠ 0 := by positivity
                  field_simp [hd₂0, hk0, hM0]
                rw [heq]
                exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hΛ (by positivity)) (by positivity)
            _ = ((Real.log (N : ℝ)) / (M₁ : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / d₂), (1 : ℝ) / (k : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ ((Real.log (N : ℝ)) / (M₁ : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Icc_subset_Icc_right (Nat.div_le_self N d₂)) (fun _ _ _ => by positivity))
                  (by positivity)
        have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have := harmonic_sum_le N (by omega); linarith
        calc ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => M₁.gcd x₂ = d₂), _
            ≤ ((Real.log (N : ℝ)) / (M₁ : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
              le_trans h1 (h2 ▸ h3)
          _ ≤ ((Real.log (N : ℝ)) / (M₁ : ℝ)) * (2 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = (2 * (Real.log (N : ℝ)) ^ 2) / (M₁ : ℝ) := by ring
    _ = (M₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) / (M₁ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_y_dvd_w_le (M₂ N : ℕ) (hM₂ : 1 ≤ M₂) (hN : 3 ≤ N) :
    (∑ y ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun y : ℕ × ℕ =>
        y.1 * y.2 ≤ N ∧ M₂ ∣ y.1 * y.2),
      |(ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2| /
        ((y.1 * y.2 : ℕ) : ℝ)) ≤
      (2 * (Real.log (N : ℝ)) ^ 2) / (M₂ : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  set YSet := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun y : ℕ × ℕ =>
    y.1 * y.2 ≤ N ∧ M₂ ∣ y.1 * y.2)
  have hpart : ∑ y ∈ YSet,
        |(ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2| /
          ((y.1 * y.2 : ℕ) : ℝ) =
      ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l),
        ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l),
          |(ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2| / (l : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ℕ × ℕ => y.1 * y.2)
          (t := (Finset.Icc 1 N).filter (fun l => M₂ ∣ l))]
    · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]))
    · intro y hy; simp only [YSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy ⊢
      exact ⟨⟨Nat.mul_pos hy.1.1.1 hy.1.2.1, hy.2.1⟩, hy.2.2⟩
  rw [hpart]
  have hinner : ∀ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l),
      (∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l),
        |(ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2| / (l : ℝ)) ≤
        Real.log (N : ℝ) / (l : ℝ) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hstep1 : ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l),
          |(ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2| ≤
        ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l),
          ArithmeticFunction.vonMangoldt y.2 := by
      refine Finset.sum_le_sum (fun y _ => ?_)
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hμ : |(ArithmeticFunction.moebius y.1 : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := y.1)
      calc |(ArithmeticFunction.moebius y.1 : ℝ)| * ArithmeticFunction.vonMangoldt y.2
          ≤ 1 * ArithmeticFunction.vonMangoldt y.2 :=
            mul_le_mul_of_nonneg_right hμ ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt y.2 := one_mul _
    have hinj : Set.InjOn (fun y : ℕ × ℕ => y.2) (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁.1 * y₁.2 = l := (Finset.mem_filter.mp hy₁).2
      have h2 : y₂.1 * y₂.2 = l := (Finset.mem_filter.mp hy₂).2
      have hy1_pos : 0 < y₁.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1).2).1
      have h2' : y₂.1 * y₁.2 = l := by dsimp only at heq; rw [heq]; exact h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hy1_pos (h1.trans h2'.symm)) heq
    have hsub : (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)).image (fun y : ℕ × ℕ => y.2) ⊆
        l.divisors := by
      intro d hd; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨⟨y.1, by linarith [(Finset.mem_filter.mp hy).2]⟩, by omega⟩
    calc ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), _
        ≤ ∑ y ∈ YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l), ArithmeticFunction.vonMangoldt y.2 := hstep1
      _ = ∑ d ∈ (YSet.filter (fun y : ℕ × ℕ => y.1 * y.2 = l)).image (fun y : ℕ × ℕ => y.2),
            ArithmeticFunction.vonMangoldt d :=
          (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ l.divisors, ArithmeticFunction.vonMangoldt d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (l : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hl.1.1) (by exact_mod_cast hl.1.2)
  calc ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l), _
      ≤ ∑ l ∈ (Finset.Icc 1 N).filter (fun l => M₂ ∣ l), Real.log (N : ℝ) / (l : ℝ) :=
        Finset.sum_le_sum hinner
    _ = (Real.log (N : ℝ) / (M₂ : ℝ)) * ∑ k ∈ Finset.Icc 1 (N / M₂), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l _ => l / M₂) ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd hl.1.1 hl.2) hM₂, Nat.div_le_div_right hl.1.2⟩
        · intro a ha b hb h
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
        · intro k hk; simp only [Finset.mem_Icc] at hk
          refine ⟨M₂ * k, ?_, Nat.mul_div_cancel_left k hM₂⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.mul_pos hM₂ hk.1, le_trans (Nat.mul_le_mul_left M₂ hk.2) (Nat.mul_div_le N M₂)⟩,
            dvd_mul_right M₂ k⟩
        · intro l hl
          have hmul : ((M₂ : ℝ) * ((l / M₂ : ℕ) : ℝ)) = (l : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hl).2
          rw [← hmul]; ring
    _ ≤ (Real.log (N : ℝ) / (M₂ : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N M₂)) (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (Real.log (N : ℝ) / (M₂ : ℝ)) * (2 * Real.log (N : ℝ)) := by
        have := harmonic_sum_le N (by omega); exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * (Real.log (N : ℝ)) ^ 2) / (M₂ : ℝ) := by ring

lemma mul_le_lcm_mul_lcm {m₁ m₂ g : ℕ} (hg : 1 ≤ g) (hcop : m₁.Coprime m₂) :
    m₁ * m₂ * g ≤ m₁.lcm g * m₂.lcm g := by
  have h1 : m₁.gcd g * m₁.lcm g = m₁ * g := Nat.gcd_mul_lcm m₁ g
  have h2 : m₂.gcd g * m₂.lcm g = m₂ * g := Nat.gcd_mul_lcm m₂ g
  have hcop_g : (m₁.gcd g).Coprime (m₂.gcd g) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left m₁ g)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left m₂ g) hcop)
  have hle : m₁.gcd g * m₂.gcd g ≤ g :=
    Nat.le_of_dvd hg (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right m₁ g) (Nat.gcd_dvd_right m₂ g))
  have hprod : (m₁.gcd g * m₂.gcd g) * (m₁.lcm g * m₂.lcm g) = g * (m₁ * m₂ * g) := by
    calc (m₁.gcd g * m₂.gcd g) * (m₁.lcm g * m₂.lcm g)
        = (m₁.gcd g * m₁.lcm g) * (m₂.gcd g * m₂.lcm g) := by ring
      _ = (m₁ * g) * (m₂ * g) := by rw [h1, h2]
      _ = g * (m₁ * m₂ * g) := by ring
  exact Nat.le_of_mul_le_mul_left (by rw [← hprod]; exact Nat.mul_le_mul_right _ hle) hg

def S_fn (N a q J : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
    x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))

noncomputable def w_fn (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2

lemma sum_m2_y_disc_le {C_div δ : ℝ} (hCdiv : 0 < C_div) (hδ : 0 < δ)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (N a t B_S g m₁ : ℕ) (I : Finset ℕ) (Y0 : Finset (ℕ × ℕ))
    (hN : 3 ≤ N) (hg_pos : 1 ≤ g) (hm1_pos : 1 ≤ m₁) (hm1_le : m₁ ≤ B_S)
    (hI_lt : ∀ r ∈ I, a * r * t < N)
    (hY0_sub : ∀ y ∈ Y0, 1 ≤ y.1 ∧ y.1 ≤ N ∧ 1 ≤ y.2 ∧ y.2 ≤ N ∧ y.1 * y.2 ≤ N) :
    (∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
      (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
        |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
      ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
      ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
        ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))) ≤
    (C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
      (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
  have hM1_pos : 1 ≤ m₁.lcm g := Nat.lcm_pos hm1_pos hg_pos
  have hstep1 : (∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
        (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
          |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
        ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
        ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
          ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))) ≤
      (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        ∑ m₂ ∈ Finset.Icc 1 N,
          (1 / (m₂ : ℝ)) *
            ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂), _
        ≤ ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
            (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
              ((1 / (m₂ : ℝ)) *
                ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro m₂ hm₂
          have hm2_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
          have hcop12 : m₁.Coprime m₂ := (Finset.mem_filter.mp hm₂).2
          have hM2_pos : 1 ≤ m₂.lcm g := Nat.lcm_pos hm2_pos hg_pos
          have hsub_y : Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2) ⊆
              ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun y : ℕ × ℕ =>
                y.1 * y.2 ≤ N ∧ m₂.lcm g ∣ y.1 * y.2) := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy ⊢
            have hyB := hY0_sub y hy.1
            exact ⟨⟨⟨hyB.1, hyB.2.1⟩, ⟨hyB.2.2.1, hyB.2.2.2.1⟩⟩, hyB.2.2.2.2,
              Nat.lcm_dvd hy.2.2 hy.2.1⟩
          have hysum : ∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
                |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ) ≤
              (2 * (Real.log (N : ℝ)) ^ 2) / ((m₂.lcm g : ℕ) : ℝ) :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_y (fun _ _ _ => by positivity))
              (sum_y_dvd_w_le (m₂.lcm g) N hM2_pos hN)
          have hcancel : ((g : ℝ) * (m₁ : ℝ)) / (((m₂.lcm g : ℕ) : ℝ) * ((m₁.lcm g : ℕ) : ℝ)) ≤
              1 / (m₂ : ℝ) := by
            have hden1 : (0 : ℝ) < ((m₂.lcm g : ℕ) : ℝ) * ((m₁.lcm g : ℕ) : ℝ) := by positivity
            have hden2 : (0 : ℝ) < (m₂ : ℝ) := by positivity
            rw [div_le_div_iff₀ hden1 hden2, one_mul]
            have hle : g * m₁ * m₂ ≤ m₂.lcm g * m₁.lcm g := by
              calc g * m₁ * m₂ = m₁ * m₂ * g := by ring
                _ ≤ m₁.lcm g * m₂.lcm g := mul_le_lcm_mul_lcm hg_pos hcop12
                _ = m₂.lcm g * m₁.lcm g := mul_comm _ _
            exact_mod_cast hle
          have hsumr_nn : 0 ≤ ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
          calc (∑ y ∈ _, |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                ((m₁ : ℝ) * (m₁.divisors.card : ℝ) * ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter _, (d₂ : ℝ))
              ≤ ((2 * (Real.log (N : ℝ)) ^ 2) / ((m₂.lcm g : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                  ((m₁ : ℝ) * (m₁.divisors.card : ℝ) * ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter _, (d₂ : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hysum (by positivity))
                  (mul_nonneg (by positivity) hsumr_nn)
            _ = (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
                  ((((g : ℝ) * (m₁ : ℝ)) / (((m₂.lcm g : ℕ) : ℝ) * ((m₁.lcm g : ℕ) : ℝ))) *
                    ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter _, (d₂ : ℝ)) := by ring
            _ ≤ (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
                  ((1 / (m₂ : ℝ)) * ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter _, (d₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcancel hsumr_nn) (by positivity)
      _ ≤ ∑ m₂ ∈ Finset.Icc 1 N,
            (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
              ((1 / (m₂ : ℝ)) *
                ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m₂ _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))))
  have hstep2 : (∑ m₂ ∈ Finset.Icc 1 N,
        (1 / (m₂ : ℝ)) *
          ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) ≤
      (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
    have hsw_r : (∑ m₂ ∈ Finset.Icc 1 N,
          (1 / (m₂ : ℝ)) *
            ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) =
        ∑ r ∈ I, ∑ m₂ ∈ Finset.Icc 1 N,
          ∑ d₂ ∈ (N - a * r * t).divisors,
            if d₂ ∣ m₂ then (d₂ : ℝ) / (m₂ : ℝ) else 0 := by
      have h1 : ∀ m₂ ∈ Finset.Icc 1 N,
          (1 / (m₂ : ℝ)) * ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ) =
          ∑ r ∈ I, ∑ d₂ ∈ (N - a * r * t).divisors,
            if d₂ ∣ m₂ then (d₂ : ℝ) / (m₂ : ℝ) else 0 := by
        intro m₂ hm₂
        have hm2_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro r hr
        have hsub_pos : 1 ≤ N - a * r * t := by have := hI_lt r hr; omega
        have hfilt_eq : m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t) =
            (N - a * r * t).divisors.filter (fun d₂ => d₂ ∣ m₂) := by
          ext d₂; simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨fun ⟨⟨hd1, _⟩, hd2⟩ => ⟨⟨hd2, by omega⟩, hd1⟩,
                 fun ⟨⟨hd2, _⟩, hd1⟩ => ⟨⟨hd1, by omega⟩, hd2⟩⟩
        rw [hfilt_eq, ← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d₂ _ => by ring)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hsw_r]
    calc (∑ r ∈ I, ∑ m₂ ∈ Finset.Icc 1 N,
            ∑ d₂ ∈ (N - a * r * t).divisors, if d₂ ∣ m₂ then (d₂ : ℝ) / (m₂ : ℝ) else 0)
        = ∑ r ∈ I, ∑ d₂ ∈ (N - a * r * t).divisors,
            ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => d₂ ∣ m₂), (d₂ : ℝ) / (m₂ : ℝ) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun d₂ _ => (Finset.sum_filter _ _).symm)
      _ ≤ ∑ r ∈ I, (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hsub_pos : 1 ≤ N - a * r * t := by have := hI_lt r hr; omega
          have hsub_le : N - a * r * t ≤ N := Nat.sub_le N _
          calc ∑ d₂ ∈ (N - a * r * t).divisors,
                  ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => d₂ ∣ m₂), (d₂ : ℝ) / (m₂ : ℝ)
              ≤ ∑ _d₂ ∈ (N - a * r * t).divisors, (2 * Real.log (N : ℝ)) :=
                Finset.sum_le_sum (fun d₂ hd₂ => sum_m2_div_le_log d₂ N (Nat.pos_of_mem_divisors hd₂) hN)
            _ = ((N - a * r * t).divisors.card : ℝ) * (2 * Real.log (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact le_trans (hDiv _ hsub_pos)
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsub_le) (le_of_lt hδ))
                    (le_of_lt hCdiv))
      _ = (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hm1_div : (m₁.divisors.card : ℝ) ≤ C_div * (B_S : ℝ) ^ δ :=
    le_trans (hDiv m₁ hm1_pos) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm1_le) (le_of_lt hδ)) (le_of_lt hCdiv))
  calc ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂), _
      ≤ (m₁.divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          ((I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ (C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          ((I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_div (by positivity)) (by positivity)
    _ = (C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by ring

lemma inner_xy_sum_bound_left {K_M C_E C_div δ : ℝ}
    (hKM : 0 < K_M) (hCE : 0 < C_E) (hCdiv : 0 < C_div) (hδ : 0 < δ)
    (hM : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (53/100 : ℝ))
    (hEuler : ∀ P : ℕ, 1 ≤ P →
      (∏ p ∈ P.primeFactors, (1 - (p : ℝ) ^ (-(53/100 : ℝ)))⁻¹) ≤ C_E * (P : ℝ) ^ δ)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (N a h q t J K G R B B_S : ℕ) (I : Finset ℕ)
    (hN : 3 ≤ N) (ha : 1 ≤ a) (hq : 1 ≤ q) (ht : 1 ≤ t) (hqt : q ≠ t)
    (hG : 1 ≤ G) (hR : 1 ≤ R) (hB1 : 1 ≤ B) (hBS1 : 1 ≤ B_S)
    (hJ : 2 * (B_S * G) ≤ J)
    (hI_lt : ∀ r ∈ I, a * r * t < N) :
    |∑ x ∈ (S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
      ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
        K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
        (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
        (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
        w_fn x * w_fn y *
          F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I| ≤
      ((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
        (C_div * (B_S : ℝ) ^ δ) *
        (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) *
        (C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        (2 * (Real.log (N : ℝ)) ^ 2) *
        (7 * K_M * C_E * (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) := by
  set X0 := (S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2)
  set Y0 := (S_fn N a t J).filter (fun y : ℕ × ℕ => K < y.1 * y.2)
  set GSet := (max q t - min q t).divisors.filter (fun g => g ≤ G)
  set M1Set := (Finset.Icc 1 B_S).filter (fun m₁ => m₁.Coprime (a * q))
  have hBSG1 : 1 ≤ B_S * G := Nat.mul_pos hBS1 hG
  have hJ1 : 1 ≤ J := by omega
  have hqt_pos : 1 ≤ max q t - min q t := by
    rcases lt_or_gt_of_ne hqt with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]; omega
    · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]; omega
  have hswap : ∑ x ∈ X0,
        ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
          K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
          (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
          (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I =
      ∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
        ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
          m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
          (w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
            ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
              w_fn x / ((x.1 * x.2 : ℕ) : ℝ) := by
    have h1 : ∑ x ∈ X0,
          ∑ y ∈ (S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
            w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I =
        ∑ y ∈ Y0, ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I := by
      have hL : ∀ x ∈ X0,
          (S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) =
          Y0.filter (fun y : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) := by
        intro x _; ext y; simp only [Y0, Finset.mem_filter]; tauto
      calc ∑ x ∈ X0, _ = ∑ x ∈ X0, ∑ y ∈ Y0.filter (fun y : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
              (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
              w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I :=
            Finset.sum_congr rfl (fun x hx => by rw [hL x hx])
        _ = ∑ x ∈ X0, ∑ y ∈ Y0,
              if R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
                (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t
              then w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I
              else 0 := Finset.sum_congr rfl (fun x _ => Finset.sum_filter _ _)
        _ = ∑ y ∈ Y0, ∑ x ∈ X0,
              if R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
                (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t
              then w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I
              else 0 := Finset.sum_comm
        _ = ∑ y ∈ Y0, ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
              (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
              w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I :=
            Finset.sum_congr rfl (fun y _ => (Finset.sum_filter _ _).symm)
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro y hy
    have hyP := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
    have hy12 := Finset.mem_product.mp hyP.1
    have hl_pos : 1 ≤ y.1 * y.2 :=
      Nat.mul_pos (by have := (Finset.mem_Icc.mp hy12.1).1; omega)
        (by have := (Finset.mem_Icc.mp hy12.2).1; omega)
    have hcopl : (y.1 * y.2).Coprime (a * t) :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_right (a * t) N) hyP.2.2
    have hfib : ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I =
        ∑ g ∈ GSet, ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧ (x.1 * x.2).gcd (y.1 * y.2) = g),
          w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => (x.1 * x.2).gcd (y.1 * y.2)) (t := GSet)]
      · refine Finset.sum_congr rfl (fun g hg => by
          congr 1; ext x; simp only [GSet, Finset.mem_filter, Nat.mem_divisors] at hg ⊢
          exact ⟨fun ⟨⟨hx, hR', _, _⟩, hgx⟩ => ⟨hx, hR', hgx⟩,
                 fun ⟨hx, hR', hgx⟩ => ⟨⟨hx, hR', hgx ▸ hg.2, hgx ▸ hg.1.1⟩, hgx⟩⟩)
      · intro x hx; simp only [GSet, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
        exact ⟨⟨hx.2.2.2, by omega⟩, hx.2.2.1⟩
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro g hg
    have hinner : ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧ (x.1 * x.2).gcd (y.1 * y.2) = g),
          w_fn x * w_fn y * F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I =
        ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
            R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧ (x.1 * x.2).gcd (y.1 * y.2) = g),
          ∑ m₁ ∈ M1Set,
            if m₁ ∣ x.1 * x.2 then
              ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
                m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
                (w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
                  (w_fn x / ((x.1 * x.2 : ℕ) : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hxP := Finset.mem_filter.mp (Finset.mem_filter.mp hx.1).1
      have hx12 := Finset.mem_product.mp hxP.1
      have hk_pos : 1 ≤ x.1 * x.2 :=
        Nat.mul_pos (by have := (Finset.mem_Icc.mp hx12.1).1; omega)
          (by have := (Finset.mem_Icc.mp hx12.2).1; omega)
      have hcopk : (x.1 * x.2).Coprime (a * q) :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right (a * q) N) hxP.2.2
      have hgdvd : (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t := by
        rw [hx.2.2]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hg).1
      rw [F_left_fn_eq_sum_m1_m2 N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I
            hk_pos hl_pos hcopk hcopl hgdvd, hx.2.2]
      have hm1_eq : (Finset.Icc 1 B_S).filter (fun m₁ => m₁ ∣ x.1 * x.2) =
          M1Set.filter (fun m₁ => m₁ ∣ x.1 * x.2) := by
        ext m₁; simp only [M1Set, Finset.mem_filter]
        exact ⟨fun ⟨hI, hd⟩ => ⟨⟨hI, Nat.Coprime.coprime_dvd_left hd hcopk⟩, hd⟩,
               fun ⟨⟨hI, _⟩, hd⟩ => ⟨hI, hd⟩⟩
      rw [hm1_eq, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m₁ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m₂ _ => by ring)
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m₁ _
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m₂ _
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) (fun _ _ => rfl)
  rw [hswap]
  set K_x : ℝ :=
    (C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
      (7 * K_M * C_E * (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
        ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)))
  have hKx_nn : 0 ≤ K_x := by positivity
  have hterm_bound : ∀ y ∈ Y0, ∀ g ∈ GSet, ∀ m₁ ∈ M1Set,
      ∀ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
        m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
      |(w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
        ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
          R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
          (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
          w_fn x / ((x.1 * x.2 : ℕ) : ℝ)| ≤
        K_x * (if g ∣ y.1 * y.2 then
          (|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
            ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
            ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
              ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))
        else 0) := by
    intro y hy g hg m₁ hm₁ m₂ hm₂
    by_cases hgl : g ∣ y.1 * y.2
    · rw [ite_eq_left hgl]
      have hyP := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
      have hy12 := Finset.mem_product.mp hyP.1
      have hl_pos : 1 ≤ y.1 * y.2 :=
        Nat.mul_pos (by have := (Finset.mem_Icc.mp hy12.1).1; omega)
          (by have := (Finset.mem_Icc.mp hy12.2).1; omega)
      have hl_le : y.1 * y.2 ≤ N := hyP.2.1
      have hcopl : (y.1 * y.2).Coprime (a * t) :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right (a * t) N) hyP.2.2
      have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
      have hg_le : g ≤ G := (Finset.mem_filter.mp hg).2
      have hm1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
      have hm1_pos : 1 ≤ m₁ := hm1_Icc.1
      have hm1_le : m₁ ≤ B_S := hm1_Icc.2
      have hm1_cop : m₁.Coprime (a * q) := (Finset.mem_filter.mp hm₁).2
      have hm2_filt := Finset.mem_filter.mp hm₂
      have hm2_dvd : m₂ ∣ y.1 * y.2 := Nat.dvd_of_mem_divisors hm2_filt.1
      have hm2_pos : 1 ≤ m₂ := Nat.pos_of_mem_divisors hm2_filt.1
      have hcop12 : m₁.Coprime m₂ := hm2_filt.2.1
      have hm2_ge2 : 2 ≤ m₁ * m₂ := by have := hm2_filt.2.2.1; omega
      have hm2_cop : m₂.Coprime (a * t) := Nat.Coprime.coprime_dvd_left hm2_dvd hcopl
      have hM1_pos : 1 ≤ m₁.lcm g := Nat.lcm_pos hm1_pos hg_pos
      have hM1_le_BG : m₁.lcm g ≤ B_S * G :=
        le_trans (Nat.le_of_dvd (Nat.mul_pos hm1_pos hg_pos) (Nat.lcm_dvd_mul m₁ g))
          (Nat.mul_le_mul hm1_le hg_le)
      have hdisc := abs_discE_le_sum_r_divisors N a q t (h * N) m₁ m₂ I
        hm1_pos hm2_pos hm2_ge2 hcop12 hm1_cop hm2_cop hI_lt
      have hx_sum : |∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
            w_fn x / ((x.1 * x.2 : ℕ) : ℝ)| ≤ K_x / ((m₁.lcm g : ℕ) : ℝ) := by
        have hsplit_x : ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
                R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
              w_fn x / ((x.1 * x.2 : ℕ) : ℝ) =
            ∑ x₂ ∈ (Finset.Icc (J + 1) N).filter (fun x₂ =>
                x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g),
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                ∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
                  x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                  R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧
                  (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂),
                  (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ) := by
          have hset_eq : X0.filter (fun x : ℕ × ℕ =>
                R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2) =
              ((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                (x.2.Coprime (a * q * N) ∧ x.2.gcd (y.1 * y.2) ∣ g) ∧
                (x.1 * x.2 ≤ N ∧ x.1.Coprime (a * q * N) ∧ K < x.1 * x.2 ∧
                 R * g ≤ G * (x.1 * x.2 * (y.1 * y.2)) ∧
                 (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2)) := by
            ext x; simp only [X0, S_fn, Finset.mem_filter]
            constructor
            · rintro ⟨⟨⟨hxP, hxN, hcop⟩, hKx⟩, hRx, hgx, hm1x⟩
              have hcop12 := Nat.coprime_mul_iff_left.mp hcop
              have hx2g : x.2.gcd (y.1 * y.2) ∣ g := by
                rw [← hgx]; exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left x.2 x.1))
                  (Nat.gcd_dvd_right _ _)
              have hRg : R * g ≤ G * (x.1 * x.2 * (y.1 * y.2)) := by
                have hglcm : g * (x.1 * x.2).lcm (y.1 * y.2) = x.1 * x.2 * (y.1 * y.2) := by
                  rw [← hgx]; exact Nat.gcd_mul_lcm _ _
                calc R * g ≤ G * (x.1 * x.2).lcm (y.1 * y.2) * g := Nat.mul_le_mul_right g hRx
                  _ = G * (g * (x.1 * x.2).lcm (y.1 * y.2)) := by ring
                  _ = G * (x.1 * x.2 * (y.1 * y.2)) := by rw [hglcm]
              exact ⟨hxP, ⟨hcop12.2, hx2g⟩, hxN, hcop12.1, hKx, hRg, hgx, hm1x⟩
            · rintro ⟨hxP, ⟨hcop2, _⟩, hxN, hcop1, hKx, hRg, hgx, hm1x⟩
              have hRx : R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) := by
                have hglcm : g * (x.1 * x.2).lcm (y.1 * y.2) = x.1 * x.2 * (y.1 * y.2) := by
                  rw [← hgx]; exact Nat.gcd_mul_lcm _ _
                have hmul : R * g ≤ (G * (x.1 * x.2).lcm (y.1 * y.2)) * g := by
                  calc R * g ≤ G * (x.1 * x.2 * (y.1 * y.2)) := hRg
                    _ = G * (g * (x.1 * x.2).lcm (y.1 * y.2)) := by rw [hglcm]
                    _ = (G * (x.1 * x.2).lcm (y.1 * y.2)) * g := by ring
                exact Nat.le_of_mul_le_mul_right hmul hg_pos
              exact ⟨⟨⟨hxP, hxN, Nat.Coprime.mul_left hcop1 hcop2⟩, hKx⟩, hRx, hgx, hm1x⟩
          rw [hset_eq, Finset.sum_filter, Finset.sum_product_right, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x₂ _ => ?_)
          by_cases hx2c : x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g
          · rw [ite_eq_left hx2c, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun x₁ _ => ?_)
            by_cases hx1c : x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧ (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂
            · have hboth : (x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g) ∧
                (x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                  R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧ (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂) :=
                ⟨hx2c, hx1c⟩
              rw [ite_eq_left hboth, ite_eq_left hx1c]; unfold w_fn; push_cast; ring
            · have hnot : ¬ ((x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g) ∧
                (x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                  R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧ (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂)) :=
                fun h => hx1c h.2
              rw [ite_eq_right hnot, ite_eq_right hx1c]
          · rw [ite_eq_right hx2c]
            refine Finset.sum_eq_zero (fun x₁ _ => ?_)
            have hnot : ¬ ((x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g) ∧
                (x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                  R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧ (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂)) :=
              fun h => hx2c h.1
            rw [ite_eq_right hnot]
        rw [hsplit_x]
        set C_x1 : ℝ := 7 * K_M * C_E * (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
            ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))
        have hCx1_nn : 0 ≤ C_x1 := by positivity
        have h1 : |∑ x₂ ∈ (Finset.Icc (J + 1) N).filter (fun x₂ =>
                x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g),
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                ∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
                  x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                  R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧
                  (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂),
                  (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)| ≤
            (∑ x₂ ∈ Finset.Icc 1 N,
              (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ))) * C_x1 := by
          calc |∑ x₂ ∈ _, _|
              ≤ ∑ x₂ ∈ (Finset.Icc (J + 1) N).filter (fun x₂ =>
                  x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g),
                |(ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                  ∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
                    x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                    R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧
                    (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂),
                    (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x₂ ∈ (Finset.Icc (J + 1) N).filter (fun x₂ =>
                  x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g),
                ((ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                  (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ))) * C_x1 := by
                refine Finset.sum_le_sum ?_
                intro x₂ hx₂
                have hx₂_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx₂).1
                have hx₂_pos : 1 ≤ x₂ := by omega
                have hx₂g : x₂.gcd (y.1 * y.2) ∣ g := (Finset.mem_filter.mp hx₂).2.2
                rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
                have hstrip := x1_sum_strip_and_bound hKM hCE hδ hM hEuler
                  N a q J K G R (y.1 * y.2) g m₁ x₂ (by omega) ha hq hG hR hl_pos hg_pos hgl hm1_pos
                  hx₂_pos hx₂g (le_trans (Nat.mul_le_mul_left 2 hM1_le_BG) hJ)
                have hP_le : ((m₁.lcm g * (a * q * N) * (y.1 * y.2) : ℕ) : ℝ) ^ δ ≤
                    (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ :=
                  Real.rpow_le_rpow (by positivity)
                    (by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_right _ hM1_le_BG) hl_le)
                    (le_of_lt hδ)
                have hJ_le : ((J : ℝ) / (2 * (m₁.lcm g : ℝ))) ^ (-(47/100 : ℝ)) ≤
                    ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) := by
                  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
                    (div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le_BG) (by norm_num)))
                    (by norm_num))
                have hstrip' : |∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
                      x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                      R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧
                      (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂),
                      (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)| ≤
                    (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ)) * C_x1 :=
                  le_trans hstrip (mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul_of_nonneg_left hP_le (by positivity))
                      hJ_le (by positivity) (by positivity)) (by positivity))
                calc (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                        |∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ : ℕ =>
                          x₁ * x₂ ≤ N ∧ x₁.Coprime (a * q * N) ∧ K < x₁ * x₂ ∧
                          R * g ≤ G * (x₁ * x₂ * (y.1 * y.2)) ∧
                          (x₁ * x₂).gcd (y.1 * y.2) = g ∧ m₁ ∣ x₁ * x₂),
                          (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)|
                    ≤ (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                        ((((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ)) * C_x1) :=
                      mul_le_mul_of_nonneg_left hstrip'
                        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
                  _ = ((ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                        (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ))) * C_x1 := by ring
            _ = (∑ x₂ ∈ (Finset.Icc (J + 1) N).filter (fun x₂ =>
                  x₂.Coprime (a * q * N) ∧ x₂.gcd (y.1 * y.2) ∣ g),
                (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                  (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ))) * C_x1 := by rw [← Finset.sum_mul]
            _ ≤ (∑ x₂ ∈ Finset.Icc 1 N,
                  (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
                    (((m₁.lcm g).gcd x₂ : ℝ) / (m₁.lcm g : ℝ))) * C_x1 :=
                mul_le_mul_of_nonneg_right
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (fun x₂ hx₂ => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₂).1).1; omega,
                      (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₂).1).2⟩)
                    (fun x₂ _ _ => mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
                      (by positivity))) hCx1_nn
        have h2 := sum_x2_gcd_vonMangoldt_le (m₁.lcm g) N hM1_pos hN
        have h3 : (((m₁.lcm g).divisors.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) / (m₁.lcm g : ℝ)) ≤
            (C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_trans (hDiv _ hM1_pos) (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM1_le_BG) (le_of_lt hδ))
              (le_of_lt hCdiv))) (by positivity)) (by positivity)
        have hfin : ((C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) / ((m₁.lcm g : ℕ) : ℝ)) * C_x1 =
            K_x / ((m₁.lcm g : ℕ) : ℝ) := by simp only [K_x, C_x1]; ring
        exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right (le_trans h2 h3) hCx1_nn) (le_of_eq hfin))
      rw [abs_mul, abs_mul, abs_mul, abs_div,
          abs_of_pos (by exact_mod_cast hl_pos : (0 : ℝ) < ((y.1 * y.2 : ℕ) : ℝ)),
          abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ))]
      calc (|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * |discE N a q t (h * N) m₁ m₂ I| *
            |∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
              w_fn x / ((x.1 * x.2 : ℕ) : ℝ)|
          ≤ (|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) *
              ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) *
              (K_x / ((m₁.lcm g : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdisc (by positivity))
              hx_sum (abs_nonneg _) (by positivity)
        _ = K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
              ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))) := by ring
    · rw [ite_eq_right hgl, mul_zero]
      have hemp : X0.filter (fun x : ℕ × ℕ =>
          R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
          (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hgl ((Finset.mem_filter.mp hx).2.2.1 ▸ Nat.gcd_dvd_right (x.1 * x.2) (y.1 * y.2))
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
  have htri : |∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
        ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
          m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
          (w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
            ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
              R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
              (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
              w_fn x / ((x.1 * x.2 : ℕ) : ℝ)| ≤
      K_x * ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
        ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
          (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
            |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
          ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
          ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
            ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)) := by
    have h1 : |∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
          ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
            m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
            (w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
              ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
                R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
                w_fn x / ((x.1 * x.2 : ℕ) : ℝ)| ≤
        ∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
          ∑ m₂ ∈ ((Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂)),
            if g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2 then
              K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                  ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)))
            else 0 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun y hy => ?_))
      have hyP := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
      have hy12 := Finset.mem_product.mp hyP.1
      have hl_pos : 1 ≤ y.1 * y.2 :=
        Nat.mul_pos (by have := (Finset.mem_Icc.mp hy12.1).1; omega)
          (by have := (Finset.mem_Icc.mp hy12.2).1; omega)
      have hl_le : y.1 * y.2 ≤ N := hyP.2.1
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun g hg => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m₁ hm₁ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hsub_m2 : (y.1 * y.2).divisors.filter (fun m₂ =>
            m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁) ⊆
          (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂) := by
        intro m₂ hm₂
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hm₂ ⊢
        exact ⟨⟨Nat.pos_of_dvd_of_pos hm₂.1.1 hl_pos, le_trans (Nat.le_of_dvd hl_pos hm₂.1.1) hl_le⟩,
          hm₂.2.1⟩
      calc ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
              m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
              |(w_fn y / ((y.1 * y.2 : ℕ) : ℝ)) * (g : ℝ) * discE N a q t (h * N) m₁ m₂ I *
                ∑ x ∈ X0.filter (fun x : ℕ × ℕ =>
                  R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                  (x.1 * x.2).gcd (y.1 * y.2) = g ∧ m₁ ∣ x.1 * x.2),
                  w_fn x / ((x.1 * x.2 : ℕ) : ℝ)|
          ≤ ∑ m₂ ∈ (y.1 * y.2).divisors.filter (fun m₂ =>
              m₁.Coprime m₂ ∧ B < m₁ * m₂ ∧ splitM1 (m₁ * m₂) (y.1 * y.2) = m₁),
              if g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2 then
                K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                  ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                    ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)))
              else 0 := by
            refine Finset.sum_le_sum (fun m₂ hm₂ => ?_)
            have hm2_dvd : m₂ ∣ y.1 * y.2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₂).1
            have hb := hterm_bound y hy g hg m₁ hm₁ m₂ hm₂
            by_cases hgl : g ∣ y.1 * y.2
            · rw [ite_eq_left hgl] at hb
              rw [ite_eq_left ⟨hgl, hm2_dvd⟩]; exact hb
            · rw [ite_eq_right hgl, mul_zero] at hb
              rw [ite_eq_right (fun h => hgl h.1)]; exact hb
        _ ≤ ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
              if g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2 then
                K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                  ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                    ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)))
              else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_m2 (fun m₂ _ _ => by
              split_ifs
              · refine mul_nonneg hKx_nn (mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_)
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
              · exact le_rfl)
    refine le_trans h1 (le_of_eq ?_)
    have hsw : (∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
          ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
            if g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2 then
              K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                  ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)))
            else 0) =
        ∑ g ∈ GSet, ∑ m₁ ∈ M1Set, ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
          ∑ y ∈ Y0,
            if g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2 then
              K_x * ((|w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) * ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
                ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                  ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m₁ _ => Finset.sum_comm)
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    rw [← Finset.sum_filter]
    conv_rhs => rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  have hgm1_bound : ∀ g ∈ GSet, ∀ m₁ ∈ M1Set,
      (∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
        (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
          |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
        ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
        ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
          ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))) ≤
      (C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) := by
    intro g hg m₁ hm₁
    have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
    have hm1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
    refine sum_m2_y_disc_le hCdiv hδ hDiv N a t B_S g m₁ I Y0 hN hg_pos hm1_Icc.1 hm1_Icc.2 hI_lt ?_
    intro y hy
    simp only [Y0, S_fn, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy
    exact ⟨by omega, hy.1.1.1.2, by omega, hy.1.1.2.2, hy.1.2.1⟩
  have houter : (∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
        ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
          (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
            |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
          ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
          ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
            ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))) ≤
      ((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
        ((C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) := by
    calc ∑ g ∈ GSet, ∑ m₁ ∈ M1Set,
            ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂),
              (∑ y ∈ Y0.filter (fun y : ℕ × ℕ => g ∣ y.1 * y.2 ∧ m₂ ∣ y.1 * y.2),
                |w_fn y| / ((y.1 * y.2 : ℕ) : ℝ)) *
              ((g : ℝ) / ((m₁.lcm g : ℕ) : ℝ)) *
              ((m₁ : ℝ) * (m₁.divisors.card : ℝ) *
                ∑ r ∈ I, ∑ d₂ ∈ m₂.divisors.filter (fun d₂ => d₂ ∣ N - a * r * t), (d₂ : ℝ))
        ≤ ∑ _g ∈ GSet, ∑ _m₁ ∈ M1Set,
            ((C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
              (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) :=
          Finset.sum_le_sum (fun g hg => Finset.sum_le_sum (fun m₁ hm₁ => hgm1_bound g hg m₁ hm₁))
      _ = (GSet.card : ℝ) * (M1Set.card : ℝ) *
            ((C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
              (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
            ((C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
              (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hGc : (GSet.card : ℝ) ≤ ((max q t - min q t).divisors.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
          have hMc : (M1Set.card : ℝ) ≤ (B_S : ℝ) := by
            have h1 : M1Set.card ≤ (Finset.Icc 1 B_S).card := Finset.card_filter_le _ _
            have h2 : (Finset.Icc 1 B_S).card = B_S := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel B_S 1
            exact_mod_cast h2 ▸ h1
          exact mul_le_mul hGc hMc (by positivity) (by positivity)
  calc |∑ y ∈ Y0, ∑ g ∈ GSet, ∑ m₁ ∈ M1Set, ∑ m₂ ∈ _, _|
      ≤ K_x * ∑ g ∈ GSet, ∑ m₁ ∈ M1Set, ∑ m₂ ∈ (Finset.Icc 1 N).filter (fun m₂ => m₁.Coprime m₂), _ := htri
    _ ≤ K_x * (((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
          ((C_div * (B_S : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
            (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left houter hKx_nn
    _ = ((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
          (C_div * (B_S : ℝ) ^ δ) *
          (I.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) *
          (C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
          (2 * (Real.log (N : ℝ)) ^ 2) *
          (7 * K_M * C_E * (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
            ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) := by
        simp only [K_x]; ring

lemma exists_nat_rpow_ge (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → c ≤ (N : ℝ) ^ α := by
  refine ⟨⌈c ^ (1 / α)⌉₊ + 1, ?_⟩
  intro N hN
  have h1 : c ^ (1 / α) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈c ^ (1 / α)⌉₊ ≤ N))
  calc c = (c ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul (le_of_lt hc), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
    _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hα)

end AlpogeAquilaLeftGap
