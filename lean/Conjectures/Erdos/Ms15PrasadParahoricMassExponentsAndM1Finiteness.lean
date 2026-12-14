import Mathlib
private theorem cobalt_rho (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    2/3 ≤ ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (-(2 * (k : ℤ)))) := by
  suffices 2/3 + (1/4:ℝ)^n / 3 ≤ ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (-(2 * (k : ℤ)))) by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hq2 : 4 ≤ q^2 := by nlinarith
    have est (k : ℕ) : q ^ (-(2 * (k : ℤ))) ≤ (1/4:ℝ)^k := by
      rw [zpow_neg, zpow_mul, zpow_natCast, show q^(2:ℤ) = q^2 by norm_cast, ← inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hq2
    have h : (1/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : 0 ≤ (1/4:ℝ)^n := by positivity
    calc
      _ ≤ (2/3 + (1/4:ℝ)^n / 3) * (1 - (1/4:ℝ)^(n+1)) := by
        rw [pow_succ]
        nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]
      _ ≤ _ := mul_le_mul ih (sub_le_sub_left (est (n+1)) _)
        (by rw [pow_succ]; linarith) (by exact le_trans (by positivity) ih)

private theorem cobalt_loc {r q : ℕ} {x : ℝ} (hr : 1 ≤ r)
    (h : 2 ≤ q ∧ (q:ℝ)^(r+1) / (q+1:ℝ) ≤ x) : 1 < x ∧ (q:ℝ) ≤ 2*x := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h.1
  have h₂ := pow_le_pow_right₀ (a := (q:ℝ)) (by linarith : (1:ℝ) ≤ q) (show 2 ≤ r+1 by omega)
  have hx := (div_le_iff₀ (by positivity : (0:ℝ) < q+1)).mp h.2
  constructor
  · by_contra! hb
    nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ q+1)]
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q+1)
    nlinarith

private theorem cobalt_prod (S : Finset ℕ) (f : ℕ → ℝ) (h : ∀ q ∈ S, 1 < f q) :
    1 ≤ S.prod f ∧ ∀ q ∈ S, f q ≤ S.prod f := by
  have aux (T : Finset ℕ) (ht : T ⊆ S) : 1 ≤ T.prod f := by
    simpa using Finset.prod_le_prod₀ (s := T) (f := fun _ => (1:ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i hi => (h i (ht hi)).le)
  refine ⟨aux S (by exact fun _ h => h), fun q hq => ?_⟩
  have hh := aux (S.erase q) (Finset.erase_subset _ _)
  exact (le_mul_of_one_le_right (by linarith [h q hq]) hh).trans_eq
    (Finset.mul_prod_erase S f hq)

theorem Conjectures.Erdos.Ms15PrasadParahoricMassExponentsAndM1Finiteness : ((∀ (r : ℕ) (q : ℝ),
  4 ≤ r → 2 ≤ q →
  let rhoSO : ℝ :=
    (1 - q ^ (-(r : ℤ))) *
      (Finset.Icc 1 (r - 1)).prod (fun k => 1 - q ^ (-(2 * (k : ℤ))))
  let rhoSp4 : ℝ :=
    (Finset.Icc 1 4).prod (fun k => 1 - (q ^ 2) ^ (-(2 * (k : ℤ))))
  1 / 2 < rhoSO ∧
  (rhoSO)⁻¹ < 2 ∧
  2 * (rhoSO)⁻¹ < q ^ (r + 1) / (q + 1) ∧
  1 / 2 ≤ rhoSp4 ∧
  (q ^ 32 / rhoSp4) / q ^ 36 ≤ 2 / q ^ 4) ∧
(∀ (e r D_F : ℕ) (S : Finset ℕ) (loc : ℕ → ℝ) (c0 C : ℝ),
  1 ≤ e → 1 ≤ r → 1 ≤ D_F → 0 < c0 → 0 < C →
  (∀ q ∈ S, 2 ≤ q ∧ ((q : ℝ) ^ (r + 1)) / ((q : ℝ) + 1) ≤ loc q) →
  c0 * (2 : ℝ) ^ (-(2 * (e : ℤ))) * (D_F : ℝ) ^ r * S.prod loc ≤ C →
  let M_bound : ℝ := C * (2 : ℝ) ^ (2 * (e : ℤ)) / c0
  (D_F : ℝ) ≤ M_bound ∧ ∀ q ∈ S, (q : ℝ) ≤ 2 * M_bound) ∧
(∀ (β γ : Type) (albertType : β → Fin 4)
   (dimCap blockRank centerDeg discF discE : β → ℕ)
   (badPlaces : β → Finset ℕ) (archConst blockMass : β → ℝ)
   (localFactor : β → ℕ → ℝ) (algClass : β → γ),
  (∀ b : β,
    1 ≤ dimCap b ∧ 1 ≤ blockRank b ∧ 1 ≤ centerDeg b ∧ centerDeg b ≤ 2 * dimCap b ∧
    1 ≤ discF b ∧ 1 ≤ discE b ∧ 0 < archConst b ∧
    (∀ q ∈ badPlaces b, 2 ≤ q ∧
      ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
    (match (albertType b : ℕ) with
     | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | 2 => archConst b *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | _ => archConst b *
            (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b)) →
  (∀ s : ℕ, 1 ≤ s → ∃ a_min : ℝ, 0 < a_min ∧ ∀ b : β, dimCap b ≤ s → a_min ≤ archConst b) →
  (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
    ∃ D_max : ℕ, ∀ b : β, dimCap b ≤ s → blockMass b ≤ C →
      discF b ≤ D_max ∧ discE b ≤ D_max) →
  (∀ s D_max Q_max : ℕ,
    ({c : γ | ∃ b : β, dimCap b ≤ s ∧ discF b ≤ D_max ∧ discE b ≤ D_max ∧
      badPlaces b ⊆ Finset.Icc 2 Q_max ∧ algClass b = c}).Finite) →
  (∀ b : β,
    1 ≤ dimCap b ∧ 1 ≤ centerDeg b ∧ 1 ≤ discF b ∧ 1 ≤ discE b ∧
    0 < archConst b ∧
    (∀ q ∈ badPlaces b,
      2 ≤ q ∧ 1 < localFactor b q ∧
      ((q : ℝ) ^ (blockRank b + 1)) / ((q : ℝ) + 1) ≤ localFactor b q) ∧
    (match (albertType b : ℕ) with
     | 0 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | 1 => archConst b * (2 : ℝ) ^ (-(2 * (centerDeg b : ℤ))) *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b - 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | 2 => archConst b *
            (discF b : ℝ) ^ ((blockRank b * (2 * blockRank b + 1) : ℕ) / 2) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b
     | _ => archConst b *
            (discF b : ℝ) ^ (((blockRank b ^ 2 - 1 : ℕ) / 2 : ℕ)) *
            (badPlaces b).prod (fun q => localFactor b q) ≤ blockMass b)) ∧
  (∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 0 < C →
    ({c : γ | ∃ b : β, dimCap b ≤ s ∧ blockMass b ≤ C ∧ algClass b = c}).Finite))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro r q hr hq A B
    have hq0 : 0 < q := by linarith
    have hq1 : 1 ≤ q := by linarith
    have hA : 1/2 < A := by
      have h4 : (16:ℝ) ≤ q^r := calc
        _ = (2:ℝ)^4 := by norm_num
        _ ≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
        _ ≤ _ := pow_le_pow_right₀ hq1 hr
      have h15 : (15:ℝ)/16 ≤ 1 - q ^ (-(r:ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        linarith [(inv_le_inv₀ (by positivity : 0 < q^r) (by norm_num : (0:ℝ)<16)).mpr h4]
      exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 15/16 * (2/3))
        (mul_le_mul h15 (cobalt_rho q hq (r-1)) (by norm_num) (by linarith))
    have hi : A⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have hB : 1/2 ≤ B := le_trans (by norm_num : (1:ℝ)/2 ≤ 2/3) (cobalt_rho (q^2) (by nlinarith) 4)
    refine ⟨hA, hi, ?_, hB, ?_⟩
    · have h4 : (16:ℝ) ≤ q^r := calc
        _ = (2:ℝ)^4 := by norm_num
        _ ≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
        _ ≤ _ := pow_le_pow_right₀ hq1 hr
      rw [lt_div_iff₀ (by positivity), pow_succ]
      nlinarith
    · have hb : 0 < B := by linarith
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
      change q^36 ≤ _
      nlinarith [mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ q^36)]
  · intro e r D S loc c C _ hr hd hc _ hl h M
    obtain ⟨hp,hs⟩ := cobalt_prod S loc (fun i hi => (cobalt_loc hr (hl i hi)).1)
    have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
    have hd2 : (D:ℝ) ≤ (D:ℝ)^r := le_self_pow₀ hd1 (by omega)
    have hub : (D:ℝ)^r * S.prod loc ≤ M := by
      unfold M
      rw [le_div_iff₀ hc, ← div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*(e:ℤ)))]
      rw [zpow_neg] at h
      convert h using 1
      ring
    constructor
    · exact hd2.trans ((le_mul_of_one_le_right (by positivity) hp).trans hub)
    · intro q hq
      have hx := (hs q hq).trans ((le_mul_of_one_le_left (by linarith : 0 ≤ S.prod loc)
        (hd1.trans hd2)).trans hub)
      linarith [(cobalt_loc hr (hl q hq)).2]
  · intro β γ typ dim r e D E S arch mass f cls data lower disc fin
    constructor
    · intro b
      obtain ⟨hd, hr, he, _, hD, hE, ha, loc, hm⟩ := data b
      exact ⟨hd, he, hD, hE, ha, fun q hq =>
        ⟨(loc q hq).1, (cobalt_loc hr (loc q hq)).1, (loc q hq).2⟩, hm⟩
    intro s hs C hc
    obtain ⟨a, ha, hl⟩ := lower s hs
    obtain ⟨d, hd⟩ := disc s hs C hc
    let L := a * (2:ℝ)^(-(4*(s:ℤ)))
    have hL : 0 < L := by unfold L; positivity
    obtain ⟨Q, hQ⟩ := exists_nat_gt (2 * (C/L))
    apply (fin s d Q).subset
    rintro c ⟨b, hdim, hmass, hcls⟩
    obtain ⟨df,de⟩ := hd b hdim hmass
    refine ⟨b, hdim, df, de, ?_, hcls⟩
    obtain ⟨_, hr, _, he, hD, _, ha', loc, hm⟩ := data b
    obtain ⟨hprod, hle⟩ := cobalt_prod (S b) (f b) (fun q hq => (cobalt_loc hr (loc q hq)).1)
    have hpow : (2:ℝ)^(-(4*(s:ℤ))) ≤ (2:ℝ)^(-(2*(e b:ℤ))) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hx : L ≤ arch b * (2:ℝ)^(-(2*(e b:ℤ))) :=
      mul_le_mul (hl b hdim) hpow (by positivity) ha'.le
    have hy : L ≤ arch b := by
      apply hx.trans
      apply mul_le_of_le_one_right ha'.le
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have haux (u : ℝ) (k : ℕ) (hu : L ≤ u) :
        L * (S b).prod (f b) ≤ u * (D b:ℝ)^k * (S b).prod (f b) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact hu.trans (le_mul_of_one_le_right (hL.le.trans hu)
        (one_le_pow₀ (by exact_mod_cast hD)))
    have hb : L * (S b).prod (f b) ≤ mass b := by
      split at hm <;> apply le_trans _ hm <;> apply haux <;> first | exact hx | exact hy
    have hu : (S b).prod (f b) ≤ C/L := (le_div_iff₀ hL).mpr ((mul_comm _ _).le.trans (hb.trans hmass))
    intro q hq
    refine Finset.mem_Icc.mpr ⟨(loc q hq).1, ?_⟩
    have hq' := (hle q hq).trans hu
    have bound : (q:ℝ) ≤ Q := by linarith [(cobalt_loc hr (loc q hq)).2]
    exact_mod_cast bound
