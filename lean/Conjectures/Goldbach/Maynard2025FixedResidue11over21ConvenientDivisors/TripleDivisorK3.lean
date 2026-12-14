import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorK3Part1
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
private def K3InnerDef (f₁ : ℤ) (f₂ H₁' H₂' H₃' : ℕ) (P₁ P₂ P₃ : ℕ → Prop)
    (M_fin : Finset ℕ) (α' : ℕ → ℂ) (q'' : ℕ) : ℂ :=
  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q''), α' m *
    ∑ k₁'' ∈ (Finset.Icc 1 H₁').filter (fun k => P₁ k ∧ Nat.Coprime k q''),
      ∑ k₂'' ∈ (Finset.Icc 1 H₂').filter (fun k => P₂ k ∧ Nat.Coprime k q''),
        ∑ k₃'' ∈ (Finset.Icc 1 H₃').filter (fun k => P₃ k ∧ Nat.Coprime k q''),
          Kl30 q'' ((f₁ : ZMod q'') * ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
               ((m : ZMod q'') * (f₂ : ZMod q''))⁻¹)

private lemma K3Sum_eq_sum_K3InnerDef (f₁ : ℤ) (f₂ Q₀ Q R₀ R H₁ H₂ H₃ : ℕ)
    (P₁ P₂ P₃ : ℕ → Prop) (M_fin : Finset ℕ) (c : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    K3Sum f₁ f₂ Q₀ Q R₀ R H₁ H₂ H₃ P₁ P₂ P₃ M_fin c α =
    ∑ q ∈ (Finset.Icc Q₀ Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (f₁.natAbs * f₂)),
      ∑ r ∈ (Finset.Icc R₀ R).filter (fun r => Squarefree (q * r) ∧ Nat.Coprime r (f₁.natAbs * f₂)),
        c q r * K3InnerDef f₁ f₂ H₁ H₂ H₃ P₁ P₂ P₃ M_fin α (q * r) := rfl



theorem norm_K2Sum_pair_le
    (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ L₁ U₁ L₂ U₂ : ℕ)
    (σ₁ σ₂ σ₃ : ℤ) (b₁' b₂' b₃' : ZMod d) (M_fin : Finset ℕ)
    (c_pair : ℕ → ℕ → ℂ) (w_q : ℕ → ℂ) (α : ℕ → ℂ)
    (_hd : 1 ≤ d) (hQ₀ : 1 ≤ Q₀) (_hQ : Q₀ ≤ Q') (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁)
    (hsq01 : Squarefree (d₀ * d₁)) (he₁ : e₁ ∣ d₁) (he₂ : e₂ ∣ d₁) (he₃ : e₃ ∣ d₁)
    (hσ₁ : σ₁ = -1 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1) (hσ₃ : σ₃ = -1 ∨ σ₃ = 1)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hw_le : ∀ q ∈ Finset.Icc Q₀ Q', ‖w_q q‖ ≤ 1)
    (hc_le : ∀ q₁ q₂, ‖c_pair q₁ q₂‖ ≤ 1)
    {B_each : ℝ} (hB_each : 0 ≤ B_each)
    (hK3 : ∀ (a₁ : ℕ), a₁ ∣ d₀ * d₁ → 1 ≤ a₁ →
      let a₂ := d₀ * d₁ / a₁
      let Q₁_lo := (L₁ + a₁ - 1) / a₁
      let Q₁_hi := U₁ / a₁
      let Q₂_lo := (L₂ + a₂ - 1) / a₂
      let Q₂_hi := U₂ / a₂
      1 ≤ Q₁_lo → Q₁_lo ≤ Q₁_hi → 1 ≤ Q₂_lo → Q₂_lo ≤ Q₂_hi →
      ∀ (c_k3 : ℕ → ℕ → ℂ), (∀ q₁' q₂', ‖c_k3 q₁' q₂'‖ ≤ 1) →
        ‖K3Sum (σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) ((d * d₁) ^ 3)
          Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
          (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (d₁ / e₁))
          (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (d₁ / e₂))
          (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (d₁ / e₃))
          M_fin c_k3 (fun m => if Nat.Coprime m (d₀ * d₁) then α m else 0)‖ ≤ B_each) :
    let c_merged (q : ℕ) : ℂ :=
      w_q q * ∑ q₁ ∈ Finset.Icc L₁ U₁, ∑ q₂ ∈ Finset.Icc L₂ U₂, if q₁ * q₂ = q then c_pair q₁ q₂ else 0
    ‖K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c_merged α‖ ≤
      ((d₀ * d₁).divisors.card : ℝ) * B_each := by
  intro c_merged
  have hd01_pos : 0 < d₀ * d₁ := Nat.mul_pos hd₀ hd₁
  let f₁ : ℤ := σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)
  let f₂ : ℕ := (d * d₁) ^ 3
  let α' (m : ℕ) : ℂ := if Nat.Coprime m (d₀ * d₁) then α m else 0
  let P₁ (k : ℕ) : Prop := (k : ZMod d) = b₁' ∧ Nat.Coprime k (d₁ / e₁)
  let P₂ (k : ℕ) : Prop := (k : ZMod d) = b₂' ∧ Nat.Coprime k (d₁ / e₂)
  let P₃ (k : ℕ) : Prop := (k : ZMod d) = b₃' ∧ Nat.Coprime k (d₁ / e₃)
  let InnerK (q'' : ℕ) : ℂ :=
    K3InnerDef f₁ f₂ (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃)) P₁ P₂ P₃ M_fin α' q''
  let Q''_set := (Finset.Icc ((Q₀ + d₀ * d₁ - 1) / (d₀ * d₁)) (Q' / (d₀ * d₁))).filter
    (fun q'' => Squarefree q'' ∧ Nat.Coprime q'' (a.natAbs * d * (d₀ * d₁)))

  have hK2_rew :
      K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c_merged α =
      ∑ a₁ ∈ (d₀ * d₁).divisors,
        let a₂ := d₀ * d₁ / a₁
        let Q₁_lo := (L₁ + a₁ - 1) / a₁
        let Q₁_hi := U₁ / a₁
        let Q₂_lo := (L₂ + a₂ - 1) / a₂
        let Q₂_hi := U₂ / a₂
        let c_k3 (q₁' q₂' : ℕ) : ℂ :=
          if Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
             Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁)) then
            ((((d₀ * d₁ * (q₁' * q₂') : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) *
              w_q (d₀ * d₁ * (q₁' * q₂')) * c_pair (a₁ * q₁') (a₂ * q₂')
          else 0
        K3Sum f₁ f₂ Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
          P₁ P₂ P₃ M_fin c_k3 α' := by



    have hinner_eq (q'' : ℕ) :
        (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
          ∑ k₁'' ∈ (Finset.Icc 1 (H₁ / (d₀ * e₁))).filter (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (q'' * (d₁ / e₁))),
            ∑ k₂'' ∈ (Finset.Icc 1 (H₂ / (d₀ * e₂))).filter (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (q'' * (d₁ / e₂))),
              ∑ k₃'' ∈ (Finset.Icc 1 (H₃ / (d₀ * e₃))).filter (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (q'' * (d₁ / e₃))),
                Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                     ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                     ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)) = InnerK q'' := by
      dsimp only [InnerK, K3InnerDef, α', f₁, f₂, P₁, P₂, P₃]
      have hmf : M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')) =
          (M_fin.filter (fun m => Nat.Coprime m q'')).filter (fun m => Nat.Coprime m (d₀ * d₁)) := by
        ext m; simp only [mem_filter, Nat.coprime_mul_iff_right]; tauto
      rw [hmf, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm01 : Nat.Coprime m (d₀ * d₁)
      · simp only [eq_true hm01, ↓reduceIte]
        have hk_f (H e : ℕ) (b : ZMod d) :
            (Finset.Icc 1 (H / (d₀ * e))).filter (fun k : ℕ => (k : ZMod d) = b ∧ Nat.Coprime k (q'' * (d₁ / e))) =
            (Finset.Icc 1 (H / (d₀ * e))).filter (fun k : ℕ => ((k : ZMod d) = b ∧ Nat.Coprime k (d₁ / e)) ∧ Nat.Coprime k q'') := by
          ext k; simp only [mem_filter, Nat.coprime_mul_iff_right]; tauto
        rw [hk_f H₁ e₁ b₁', hk_f H₂ e₂ b₂', hk_f H₃ e₃ b₃']
        refine congrArg (α m * ·) (sum_congr (by ext k; simp only [mem_filter]) fun _ _ =>
          sum_congr (by ext k; simp only [mem_filter]) fun _ _ =>
            sum_congr (by ext k; simp only [mem_filter]) fun _ _ => ?_)
        congr 1; push_cast; rfl
      · simp only [hm01, ↓reduceIte, zero_mul]

    let S_L := (Q''_set ×ˢ (Finset.Icc L₁ U₁ ×ˢ Finset.Icc L₂ U₂)).filter
      (fun x => x.2.1 * x.2.2 = d₀ * d₁ * x.1)
    have hLHS_eq :
        K2Sum a d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ σ₁ σ₂ σ₃ b₁' b₂' b₃' M_fin c_merged α =
        ∑ x ∈ S_L,
          ((((d₀ * d₁ * x.1 : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) *
            w_q (d₀ * d₁ * x.1) * c_pair x.2.1 x.2.2 * InnerK x.1 := by
      unfold K2Sum
      simp_rw [hinner_eq]
      dsimp only [S_L, c_merged, Q''_set]
      have hrew_q (α₀ β₀ γ₀ : ℂ) (F : ℕ → ℕ → ℂ) :
          α₀ * (β₀ * ∑ q₁ ∈ Finset.Icc L₁ U₁, ∑ q₂ ∈ Finset.Icc L₂ U₂, F q₁ q₂) * γ₀ =
          ∑ q₁ ∈ Finset.Icc L₁ U₁, ∑ q₂ ∈ Finset.Icc L₂ U₂, α₀ * β₀ * F q₁ q₂ * γ₀ := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      conv_rhs => rw [sum_filter, Finset.sum_product]
      refine sum_congr rfl fun q'' _ => ?_
      conv_rhs => rw [Finset.sum_product]
      rw [hrew_q _ _ (InnerK q'')]
      refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => by split_ifs <;> ring

    let S_R := (d₀ * d₁).divisors.sigma fun a₁ =>
      let a₂ := d₀ * d₁ / a₁
      ((Finset.Icc ((L₁ + a₁ - 1) / a₁) (U₁ / a₁)).filter
          (fun q₁' => Squarefree q₁' ∧ Nat.Coprime q₁' (f₁.natAbs * f₂))).sigma fun q₁' =>
        ((Finset.Icc ((L₂ + a₂ - 1) / a₂) (U₂ / a₂)).filter
          (fun q₂' => Squarefree (q₁' * q₂') ∧ Nat.Coprime q₂' (f₁.natAbs * f₂) ∧
            Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
            Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁))))
    have hRHS_eq :
        (∑ a₁ ∈ (d₀ * d₁).divisors,
          let a₂ := d₀ * d₁ / a₁
          let Q₁_lo := (L₁ + a₁ - 1) / a₁
          let Q₁_hi := U₁ / a₁
          let Q₂_lo := (L₂ + a₂ - 1) / a₂
          let Q₂_hi := U₂ / a₂
          let c_k3 (q₁' q₂' : ℕ) : ℂ :=
            if Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
               Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁)) then
              ((((d₀ * d₁ * (q₁' * q₂') : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) *
                w_q (d₀ * d₁ * (q₁' * q₂')) * c_pair (a₁ * q₁') (a₂ * q₂')
            else 0
          K3Sum f₁ f₂ Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
            P₁ P₂ P₃ M_fin c_k3 α') =
        ∑ y ∈ S_R,
          ((((d₀ * d₁ * (y.2.1 * y.2.2) : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) *
            w_q (d₀ * d₁ * (y.2.1 * y.2.2)) * c_pair (y.1 * y.2.1) ((d₀ * d₁ / y.1) * y.2.2) *
            InnerK (y.2.1 * y.2.2) := by
      dsimp only [S_R]
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_sigma]
      rw [K3Sum_eq_sum_K3InnerDef]
      refine sum_congr rfl fun q₁' _ => ?_
      have hf2 : ((Finset.Icc ((L₂ + d₀ * d₁ / a₁ - 1) / (d₀ * d₁ / a₁)) (U₂ / (d₀ * d₁ / a₁))).filter
          (fun q₂' => Squarefree (q₁' * q₂') ∧ Nat.Coprime q₂' (f₁.natAbs * f₂) ∧
            Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
            Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁)))) =
          ((Finset.Icc ((L₂ + d₀ * d₁ / a₁ - 1) / (d₀ * d₁ / a₁)) (U₂ / (d₀ * d₁ / a₁))).filter
            (fun q₂' => Squarefree (q₁' * q₂') ∧ Nat.Coprime q₂' (f₁.natAbs * f₂))).filter
          (fun q₂' => Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
            Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁))) := by
        ext q₂'; simp only [mem_filter]; tauto
      conv_rhs => rw [hf2, sum_filter]
      refine sum_congr rfl fun q₂' _ => ?_
      have hite_mul : ∀ (P : Prop) [Decidable P] (u v : ℂ), (if P then u else 0) * v = if P then u * v else 0 :=
        fun _ _ _ _ => by split_ifs <;> [rfl; exact zero_mul _]
      dsimp only [InnerK]
      exact hite_mul _ _ (K3InnerDef f₁ f₂ (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃)) P₁ P₂ P₃ M_fin α' (q₁' * q₂'))
    rw [hLHS_eq, hRHS_eq]

    have hcop_f1f2 (q'' : ℕ) (hc : Nat.Coprime q'' (a.natAbs * d * (d₀ * d₁))) :
        Nat.Coprime q'' (f₁.natAbs * f₂) := by
      have ha_c : Nat.Coprime q'' a.natAbs := hc.coprime_dvd_right ((dvd_mul_right a.natAbs d).trans (dvd_mul_right _ _))
      have hd_c : Nat.Coprime q'' d := hc.coprime_dvd_right ((dvd_mul_left d a.natAbs).trans (dvd_mul_right _ _))
      have hd1_c : Nat.Coprime q'' d₁ := hc.coprime_dvd_right ((dvd_mul_left d₁ d₀).trans (dvd_mul_left _ _))
      have hf1_eq : f₁.natAbs = a.natAbs * (e₁ * e₂ * e₃) := by
        dsimp only [f₁]
        have hσabs : (σ₁ * σ₂ * σ₃).natAbs = 1 := by
          rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> rcases hσ₃ with rfl | rfl <;> decide
        calc (σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)).natAbs
            = (σ₁ * σ₂ * σ₃).natAbs * a.natAbs * (e₁ * e₂ * e₃) := by
              simp only [Int.natAbs_mul, Int.natAbs_natCast]
          _ = a.natAbs * (e₁ * e₂ * e₃) := by rw [hσabs, one_mul]
      have hf1_c : Nat.Coprime q'' f₁.natAbs := by
        rw [hf1_eq]
        exact ha_c.mul_right (((hd1_c.coprime_dvd_right he₁).mul_right (hd1_c.coprime_dvd_right he₂)).mul_right
          (hd1_c.coprime_dvd_right he₃))
      have hf2_c : Nat.Coprime q'' f₂ := (hd_c.mul_right hd1_c).pow_right 3
      exact hf1_c.mul_right hf2_c

    refine Finset.sum_bij
      (fun x _ => ⟨Nat.gcd x.2.1 (d₀ * d₁), ⟨x.2.1 / Nat.gcd x.2.1 (d₀ * d₁),
        x.2.2 / (d₀ * d₁ / Nat.gcd x.2.1 (d₀ * d₁))⟩⟩)
      ?_ ?_ ?_ ?_
    ·
      rintro ⟨q'', ⟨q₁, q₂⟩⟩ hx
      obtain ⟨hx_prod, hmul_eq⟩ := mem_filter.mp hx
      obtain ⟨hq''_mem, hq12_mem⟩ := mem_product.mp hx_prod
      obtain ⟨hq''_I, hq''_sq, hq''_cop⟩ := mem_filter.mp hq''_mem
      obtain ⟨hq''_lo, hq''_hi⟩ := mem_Icc.mp hq''_I
      obtain ⟨hq1_I, hq2_I⟩ := mem_product.mp hq12_mem
      obtain ⟨hq1_lo, hq1_hi⟩ := mem_Icc.mp hq1_I
      obtain ⟨hq2_lo, hq2_hi⟩ := mem_Icc.mp hq2_I
      dsimp only at hq''_lo hq''_hi hq1_lo hq1_hi hq2_lo hq2_hi hmul_eq
      let a₁ := Nat.gcd q₁ (d₀ * d₁)
      let a₂ := d₀ * d₁ / a₁
      have ha1_dvd_01 : a₁ ∣ d₀ * d₁ := Nat.gcd_dvd_right q₁ (d₀ * d₁)
      have ha1_dvd_q1 : a₁ ∣ q₁ := Nat.gcd_dvd_left q₁ (d₀ * d₁)
      have ha1_pos : 0 < a₁ := Nat.gcd_pos_of_pos_right q₁ hd01_pos
      have ha12_eq : a₁ * a₂ = d₀ * d₁ := Nat.mul_div_cancel' ha1_dvd_01
      have ha2_pos : 0 < a₂ := Nat.div_pos (Nat.le_of_dvd hd01_pos ha1_dvd_01) ha1_pos
      have hcop_q1a1_a2 : Nat.Coprime (q₁ / a₁) a₂ := by
        have h1 : a₁ * Nat.gcd (q₁ / a₁) a₂ = a₁ := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha1_dvd_q1, ha12_eq]
        exact Nat.eq_of_mul_eq_mul_left ha1_pos (h1.trans (mul_one a₁).symm)
      have ha2_dvd_q2 : a₂ ∣ q₂ := by
        have h1 : a₁ * a₂ ∣ a₁ * ((q₁ / a₁) * q₂) := by
          rw [ha12_eq, ← mul_assoc, Nat.mul_div_cancel' ha1_dvd_q1, hmul_eq]; exact dvd_mul_right _ _
        have h2 : a₂ ∣ (q₁ / a₁) * q₂ := (mul_dvd_mul_iff_left ha1_pos.ne').mp h1
        exact hcop_q1a1_a2.symm.dvd_of_dvd_mul_left h2
      let q₁' := q₁ / a₁
      let q₂' := q₂ / a₂
      have hq1_eq : a₁ * q₁' = q₁ := Nat.mul_div_cancel' ha1_dvd_q1
      have hq2_eq : a₂ * q₂' = q₂ := Nat.mul_div_cancel' ha2_dvd_q2
      have hprod_eq : q₁' * q₂' = q'' := by
        apply Nat.eq_of_mul_eq_mul_left hd01_pos
        calc d₀ * d₁ * (q₁' * q₂') = (a₁ * q₁') * (a₂ * q₂') := by rw [← ha12_eq]; ring
          _ = q₁ * q₂ := by rw [hq1_eq, hq2_eq]
          _ = d₀ * d₁ * q'' := hmul_eq
      have hq1'_lo : (L₁ + a₁ - 1) / a₁ ≤ q₁' := by
        rw [Nat.div_le_iff_le_mul_add_pred ha1_pos, hq1_eq]; omega
      have hq1'_hi : q₁' ≤ U₁ / a₁ := Nat.div_le_div_right hq1_hi
      have hq2'_lo : (L₂ + a₂ - 1) / a₂ ≤ q₂' := by
        rw [Nat.div_le_iff_le_mul_add_pred ha2_pos, hq2_eq]; omega
      have hq2'_hi : q₂' ≤ U₂ / a₂ := Nat.div_le_div_right hq2_hi
      have hq12_sq : Squarefree (q₁' * q₂') := hprod_eq.symm ▸ hq''_sq
      have hq1'_sq : Squarefree q₁' := hq12_sq.of_mul_left
      have hq''_cop_f := hcop_f1f2 q'' hq''_cop
      have hq1'_cop_f : Nat.Coprime q₁' (f₁.natAbs * f₂) :=
        (hprod_eq.symm ▸ hq''_cop_f).coprime_dvd_left (dvd_mul_right q₁' q₂')
      have hq2'_cop_f : Nat.Coprime q₂' (f₁.natAbs * f₂) :=
        (hprod_eq.symm ▸ hq''_cop_f).coprime_dvd_left (dvd_mul_left q₂' q₁')
      have hq_lo_bound : Q₀ ≤ d₀ * d₁ * (q₁' * q₂') := by
        rw [hprod_eq]
        have h1 : Q₀ ≤ (Q₀ + d₀ * d₁ - 1) / (d₀ * d₁) * (d₀ * d₁) := by
          have hdm := Nat.div_add_mod (Q₀ + d₀ * d₁ - 1) (d₀ * d₁)
          have hmod := Nat.mod_lt (Q₀ + d₀ * d₁ - 1) hd01_pos
          have hmc := Nat.mul_comm ((Q₀ + d₀ * d₁ - 1) / (d₀ * d₁)) (d₀ * d₁)
          omega
        exact h1.trans ((Nat.mul_le_mul_right (d₀ * d₁) hq''_lo).trans_eq (Nat.mul_comm _ _))
      have hq_hi_bound : d₀ * d₁ * (q₁' * q₂') ≤ Q' := by
        rw [hprod_eq]; exact (Nat.mul_le_mul_left (d₀ * d₁) hq''_hi).trans (Nat.mul_div_le Q' (d₀ * d₁))
      exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨ha1_dvd_01, hd01_pos.ne'⟩,
        mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1'_lo, hq1'_hi⟩, hq1'_sq, hq1'_cop_f⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hq2'_lo, hq2'_hi⟩, hq12_sq, hq2'_cop_f,
            hq_lo_bound, hq_hi_bound, hprod_eq.symm ▸ hq''_cop⟩⟩⟩
    ·
      rintro ⟨q₁'', ⟨p₁, p₂⟩⟩ hx₁ ⟨q₂'', ⟨r₁, r₂⟩⟩ hx₂ heq
      have h1_mul : p₁ * p₂ = d₀ * d₁ * q₁'' := (mem_filter.mp hx₁).2
      have h2_mul : r₁ * r₂ = d₀ * d₁ * q₂'' := (mem_filter.mp hx₂).2
      have ha_eq : Nat.gcd p₁ (d₀ * d₁) = Nat.gcd r₁ (d₀ * d₁) := congrArg Sigma.fst heq
      have hinner_heq := (Sigma.mk.inj_iff.mp heq).2
      have hq_pair : (p₁ / Nat.gcd p₁ (d₀ * d₁), p₂ / (d₀ * d₁ / Nat.gcd p₁ (d₀ * d₁))) =
          (r₁ / Nat.gcd r₁ (d₀ * d₁), r₂ / (d₀ * d₁ / Nat.gcd r₁ (d₀ * d₁))) := by
        have h1 : (⟨p₁ / Nat.gcd p₁ (d₀ * d₁), p₂ / (d₀ * d₁ / Nat.gcd p₁ (d₀ * d₁))⟩ : Σ _ : ℕ, ℕ) =
            ⟨r₁ / Nat.gcd r₁ (d₀ * d₁), r₂ / (d₀ * d₁ / Nat.gcd r₁ (d₀ * d₁))⟩ := eq_of_heq hinner_heq
        exact Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
      have ha2_dvd (q₁ q₂ q'' : ℕ) (hm : q₁ * q₂ = d₀ * d₁ * q'') :
          (d₀ * d₁ / Nat.gcd q₁ (d₀ * d₁)) ∣ q₂ := by
        let a₁ := Nat.gcd q₁ (d₀ * d₁)
        have ha1_pos : 0 < a₁ := Nat.gcd_pos_of_pos_right q₁ hd01_pos
        have ha1_dvd_01 : a₁ ∣ d₀ * d₁ := Nat.gcd_dvd_right q₁ (d₀ * d₁)
        have ha1_dvd_q1 : a₁ ∣ q₁ := Nat.gcd_dvd_left q₁ (d₀ * d₁)
        have ha12 : a₁ * (d₀ * d₁ / a₁) = d₀ * d₁ := Nat.mul_div_cancel' ha1_dvd_01
        have hcop : Nat.Coprime (q₁ / a₁) (d₀ * d₁ / a₁) := by
          have h1 : a₁ * Nat.gcd (q₁ / a₁) (d₀ * d₁ / a₁) = a₁ := by
            rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha1_dvd_q1, ha12]
          exact Nat.eq_of_mul_eq_mul_left ha1_pos (h1.trans (mul_one a₁).symm)
        have h1 : a₁ * (d₀ * d₁ / a₁) ∣ a₁ * ((q₁ / a₁) * q₂) := by
          rw [ha12, ← mul_assoc, Nat.mul_div_cancel' ha1_dvd_q1, hm]; exact dvd_mul_right _ _
        exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left ha1_pos.ne').mp h1)
      have hp1_div : p₁ / Nat.gcd p₁ (d₀ * d₁) = r₁ / Nat.gcd r₁ (d₀ * d₁) := congrArg Prod.fst hq_pair
      have hp2_div : p₂ / (d₀ * d₁ / Nat.gcd p₁ (d₀ * d₁)) = r₂ / (d₀ * d₁ / Nat.gcd r₁ (d₀ * d₁)) :=
        congrArg Prod.snd hq_pair
      have hp1_eq : p₁ = r₁ := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ (d₀ * d₁)),
            ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ (d₀ * d₁)), hp1_div, ha_eq]
      have hp2_eq : p₂ = r₂ := by
        rw [← Nat.mul_div_cancel' (ha2_dvd p₁ p₂ q₁'' h1_mul),
            ← Nat.mul_div_cancel' (ha2_dvd r₁ r₂ q₂'' h2_mul), hp2_div, ha_eq]
      have hq''_eq : q₁'' = q₂'' := Nat.eq_of_mul_eq_mul_left hd01_pos
        (by rw [← h1_mul, ← h2_mul, hp1_eq, hp2_eq])
      subst hp1_eq; subst hp2_eq; subst hq''_eq; rfl
    ·
      rintro ⟨a₁, ⟨q₁', q₂'⟩⟩ hy
      obtain ⟨ha1_mem, hy2⟩ := mem_sigma.mp hy
      obtain ⟨hq1'_mem, hq2'_mem⟩ := mem_sigma.mp hy2
      have ha1_dvd : a₁ ∣ d₀ * d₁ := (Nat.mem_divisors.mp ha1_mem).1
      have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha1_dvd hd01_pos
      let a₂ := d₀ * d₁ / a₁
      have ha12_eq : a₁ * a₂ = d₀ * d₁ := Nat.mul_div_cancel' ha1_dvd
      have ha2_pos : 0 < a₂ := Nat.div_pos (Nat.le_of_dvd hd01_pos ha1_dvd) ha1_pos
      obtain ⟨hq1'_I, _, _⟩ := mem_filter.mp hq1'_mem
      obtain ⟨hq2'_I, hq12_sq, _, hq_lo, hq_hi, hq12_cop⟩ := mem_filter.mp hq2'_mem
      obtain ⟨hq1'_lo, hq1'_hi⟩ := mem_Icc.mp hq1'_I
      obtain ⟨hq2'_lo, hq2'_hi⟩ := mem_Icc.mp hq2'_I
      dsimp only at hq_lo hq_hi hq1'_lo hq1'_hi hq2'_lo hq2'_hi
      have hq1_lo : L₁ ≤ a₁ * q₁' := by
        have h1 : L₁ ≤ (L₁ + a₁ - 1) / a₁ * a₁ := by
          have hdm := Nat.div_add_mod (L₁ + a₁ - 1) a₁; have hmod := Nat.mod_lt (L₁ + a₁ - 1) ha1_pos
          have hmc := Nat.mul_comm ((L₁ + a₁ - 1) / a₁) a₁; omega
        exact h1.trans ((Nat.mul_le_mul_right a₁ hq1'_lo).trans_eq (Nat.mul_comm _ _))
      have hq1_hi : a₁ * q₁' ≤ U₁ := (Nat.mul_le_mul_left a₁ hq1'_hi).trans (Nat.mul_div_le U₁ a₁)
      have hq2_lo : L₂ ≤ a₂ * q₂' := by
        have h1 : L₂ ≤ (L₂ + a₂ - 1) / a₂ * a₂ := by
          have hdm := Nat.div_add_mod (L₂ + a₂ - 1) a₂; have hmod := Nat.mod_lt (L₂ + a₂ - 1) ha2_pos
          have hmc := Nat.mul_comm ((L₂ + a₂ - 1) / a₂) a₂; omega
        exact h1.trans ((Nat.mul_le_mul_right a₂ hq2'_lo).trans_eq (Nat.mul_comm _ _))
      have hq2_hi : a₂ * q₂' ≤ U₂ := (Nat.mul_le_mul_left a₂ hq2'_hi).trans (Nat.mul_div_le U₂ a₂)
      have hq''_lo : (Q₀ + d₀ * d₁ - 1) / (d₀ * d₁) ≤ q₁' * q₂' := by
        rw [Nat.div_le_iff_le_mul_add_pred hd01_pos]; omega
      have hq''_hi : q₁' * q₂' ≤ Q' / (d₀ * d₁) := by
        rw [Nat.le_div_iff_mul_le hd01_pos]; linarith [hq_hi]
      have hcop_a1_a2 : Nat.Coprime a₁ a₂ := by
        rw [← ha12_eq] at hsq01; exact (Nat.squarefree_mul_iff.mp hsq01).1
      have hcop_q1'_a2 : Nat.Coprime q₁' a₂ := by
        have h1 : Nat.Coprime (q₁' * q₂') (d₀ * d₁) := hq12_cop.coprime_dvd_right (dvd_mul_left _ _)
        exact (h1.coprime_dvd_left (dvd_mul_right q₁' q₂')).coprime_dvd_right ⟨a₁, by linarith [ha12_eq]⟩
      have hgcd_a1 : Nat.gcd (a₁ * q₁') (d₀ * d₁) = a₁ := by
        rw [← ha12_eq, Nat.gcd_mul_left, hcop_q1'_a2.gcd_eq_one, mul_one]
      refine ⟨(q₁' * q₂', (a₁ * q₁', a₂ * q₂')),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq''_lo, hq''_hi⟩, hq12_sq, hq12_cop⟩,
          mem_product.mpr ⟨mem_Icc.mpr ⟨hq1_lo, hq1_hi⟩, mem_Icc.mpr ⟨hq2_lo, hq2_hi⟩⟩⟩,
          by rw [← ha12_eq]; ring⟩, ?_⟩
      dsimp only
      have h1 : a₁ * q₁' / a₁ = q₁' := Nat.mul_div_cancel_left q₁' ha1_pos
      have h2 : a₂ * q₂' / a₂ = q₂' := Nat.mul_div_cancel_left q₂' ha2_pos
      simp only [hgcd_a1, h1]
      congr 1; exact Sigma.ext rfl (heq_of_eq (by simpa only [a₂] using h2))
    ·
      rintro ⟨q'', ⟨q₁, q₂⟩⟩ hx
      have hmul_eq : q₁ * q₂ = d₀ * d₁ * q'' := (mem_filter.mp hx).2
      let a₁ := Nat.gcd q₁ (d₀ * d₁)
      let a₂ := d₀ * d₁ / a₁
      have ha1_pos : 0 < a₁ := Nat.gcd_pos_of_pos_right q₁ hd01_pos
      have ha1_dvd_01 : a₁ ∣ d₀ * d₁ := Nat.gcd_dvd_right q₁ (d₀ * d₁)
      have ha1_dvd_q1 : a₁ ∣ q₁ := Nat.gcd_dvd_left q₁ (d₀ * d₁)
      have ha12_eq : a₁ * a₂ = d₀ * d₁ := Nat.mul_div_cancel' ha1_dvd_01
      have hcop : Nat.Coprime (q₁ / a₁) a₂ := by
        have h1 : a₁ * Nat.gcd (q₁ / a₁) a₂ = a₁ := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha1_dvd_q1, ha12_eq]
        exact Nat.eq_of_mul_eq_mul_left ha1_pos (h1.trans (mul_one a₁).symm)
      have ha2_dvd_q2 : a₂ ∣ q₂ := by
        have h1 : a₁ * a₂ ∣ a₁ * ((q₁ / a₁) * q₂) := by
          rw [ha12_eq, ← mul_assoc, Nat.mul_div_cancel' ha1_dvd_q1, hmul_eq]; exact dvd_mul_right _ _
        exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left ha1_pos.ne').mp h1)
      have hq1_eq : a₁ * (q₁ / a₁) = q₁ := Nat.mul_div_cancel' ha1_dvd_q1
      have hq2_eq : a₂ * (q₂ / a₂) = q₂ := Nat.mul_div_cancel' ha2_dvd_q2
      have hprod_eq : (q₁ / a₁) * (q₂ / a₂) = q'' := by
        apply Nat.eq_of_mul_eq_mul_left hd01_pos
        calc d₀ * d₁ * ((q₁ / a₁) * (q₂ / a₂)) = (a₁ * (q₁ / a₁)) * (a₂ * (q₂ / a₂)) := by rw [← ha12_eq]; ring
          _ = q₁ * q₂ := by rw [hq1_eq, hq2_eq]
          _ = d₀ * d₁ * q'' := hmul_eq
      dsimp only
      rw [hprod_eq, hq1_eq, hq2_eq]

  rw [hK2_rew]
  calc
    ‖∑ a₁ ∈ (d₀ * d₁).divisors, _‖ ≤ ∑ _a₁ ∈ (d₀ * d₁).divisors, B_each := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a₁ ha1 => ?_)
      have ha1_dvd : a₁ ∣ d₀ * d₁ := (Nat.mem_divisors.mp ha1).1
      have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha1_dvd hd01_pos
      let a₂ := d₀ * d₁ / a₁
      have ha2_pos : 0 < a₂ := Nat.div_pos (Nat.le_of_dvd hd01_pos ha1_dvd) ha1_pos
      let Q₁_lo := (L₁ + a₁ - 1) / a₁
      let Q₁_hi := U₁ / a₁
      let Q₂_lo := (L₂ + a₂ - 1) / a₂
      let Q₂_hi := U₂ / a₂
      have hQ1_lo_pos : 1 ≤ Q₁_lo := Nat.div_pos (by omega) ha1_pos
      have hQ2_lo_pos : 1 ≤ Q₂_lo := Nat.div_pos (by omega) ha2_pos
      by_cases hnonempty : Q₁_lo ≤ Q₁_hi ∧ Q₂_lo ≤ Q₂_hi
      · refine hK3 a₁ ha1_dvd ha1_pos hQ1_lo_pos hnonempty.1 hQ2_lo_pos hnonempty.2 _ fun q₁' q₂' => ?_
        split_ifs with hcond
        · obtain ⟨hlo, hhi, _⟩ := hcond
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hrat_le : ((d₀ * d₁ * (q₁' * q₂') : ℕ) : ℝ) / (Q' : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < Q'))]
            exact_mod_cast hhi
          have hw1 : ‖w_q (d₀ * d₁ * (q₁' * q₂'))‖ ≤ 1 := hw_le _ (mem_Icc.mpr ⟨hlo, hhi⟩)
          have h12 : ((d₀ * d₁ * (q₁' * q₂') : ℕ) : ℝ) / (Q' : ℝ) * ‖w_q (d₀ * d₁ * (q₁' * q₂'))‖ ≤ 1 :=
            (mul_le_mul hrat_le hw1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h12 (hc_le (a₁ * q₁') (a₂ * q₂')) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · rw [norm_zero]; exact zero_le_one
      ·
        have hzero : K3Sum f₁ f₂ Q₁_lo Q₁_hi Q₂_lo Q₂_hi (H₁ / (d₀ * e₁)) (H₂ / (d₀ * e₂)) (H₃ / (d₀ * e₃))
            P₁ P₂ P₃ M_fin (fun q₁' q₂' =>
              if Q₀ ≤ d₀ * d₁ * (q₁' * q₂') ∧ d₀ * d₁ * (q₁' * q₂') ≤ Q' ∧
                 Nat.Coprime (q₁' * q₂') (a.natAbs * d * (d₀ * d₁)) then
                ((((d₀ * d₁ * (q₁' * q₂') : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) *
                  w_q (d₀ * d₁ * (q₁' * q₂')) * c_pair (a₁ * q₁') (a₂ * q₂')
              else 0) α' = 0 := by
          unfold K3Sum
          rcases not_and_or.mp hnonempty with h1 | h2
          · have hemp : Finset.Icc Q₁_lo Q₁_hi = ∅ := Finset.Icc_eq_empty h1
            simp [hemp]
          · have hemp : Finset.Icc Q₂_lo Q₂_hi = ∅ := Finset.Icc_eq_empty h2
            simp [hemp]
        rw [hzero, norm_zero]; exact hB_each
    _ = ((d₀ * d₁).divisors.card : ℝ) * B_each := by rw [sum_const, nsmul_eq_mul]

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
