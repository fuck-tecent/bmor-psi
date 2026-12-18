import Conjectures.Goldbach.AlreadFourTerm.Abc.WindowAverages
import Conjectures.Goldbach.AlreadFourTerm.Abc.NormEstimates
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M44421 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section chain
variable {ι κ φ : Type} {n s k : ℕ}
theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) = null p (ResGeo.PFC p) n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j :=
  rfl
theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j →
      ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
theorem subfieldWittVector (p : ℕ) [Fact p.Prime] (y : sgA ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) y) (supId (κ := κ) (φ := φ) (s := s) p n F) =
      ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVecE5 (p := p) (S := ResGeo.PFC p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepVec.wittIffCoeff.1 ht v.1.2 v.2
private theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u
  all_goals first | exact le_rfl | exact hn
end chain
section constants
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCImpl
  split_ifs
  · exact le_rfl
  · positivity
theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCImpl k := by
  unfold eCImpl; positivity
theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity
theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arTuple k s i ≤ arTuple k s j := by
  unfold arTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCImpl k) := div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith
private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  unfold constantSizeC; positivity
end constants
section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial
theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith
theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
theorem rMemSubmodDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep} (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
section htdefLeTrans
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
theorem inrInl_35 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ)
    (hc : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ subgroupAux_10 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := by
  intro l hl
  have key : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [eisensteinSeriesUpperHalfPlane, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (addBound_32 hn l)) h
theorem hcongAux : EvalDistinctCardCond := by
  intro h1 lamAux_79 h1f h2 h9Aux h10Aux h11Aux ι κ φ _ _ _ n s k hι hκ hφ hn0Aux hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hPowBd4 hcong hdpImpl hMatBd hOneBound_44 elimSym_2 F hF
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ _ s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨hCountEq, hθ, -, hLeIffValLeVal_2, -, hPowEqBy_19, -⟩ := h11Aux k s hk hsk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have hLeIffValLeVal := h9Aux ι κ φ n s k hι hκ hφ hn0Aux hnk hsk z ρ u g τ γ x p N y' elimSym_2 (fun c => (hρ c).1) hu hp hN hPowBd4
    hcong i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl L))))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [subfieldWittVector p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ φ n s) N y' (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = submodSubgroup_2 κ n L := by
    simp only [submodSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 h1f h2 h11Aux ι κ φ n s k hι hκ hφ hn0Aux hnk hsk z ρ u x p N y' dp dq hρ hu hp hN hPowBd4 hcong
    hdpImpl hMatBd hOneBound_44 i'
  have hMem_22 : smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i') ≤ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := φ) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := φ) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := φ) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hInrEq_21 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (subgroupAux_10 (ι := ι) (φ := φ) κ i') (subgroupAux_10 (ι := ι) (φ := φ) κ L)
      (intermediateFieldAux_2 k s * N) (inrInl_35 p hn0Aux z ρ u y' hcong i' L hiL) hsub
    exact fun Q hQ => hInrEq_21 hQ
  have hcomapA := h1 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) (submodSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ φ n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ φ n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hOneLeExp : intermediateFieldAux_2 k s / 2 ≤ 1 := by linarith [intermediateFieldBound_2 k s 0]
  have hpowA : (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) hOneLeExp hcard
  have bAux_3 : arTuple k s (i' : ℕ) / (constantSizeC k : ℝ) ≤ arTuple k s s / (constantSizeC k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (arithmeticConstantTupleLt k).le
  linarith
end htdefLeTrans
end Arithmetic.ConstTuple
end
end
/- P.M98974 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBImpl b l) l
def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'
def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WVD.elim2 B' m (l * T) ((l + c) * T) T P
def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l
def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l
def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q
def FacMonic2 : Prop := ∀ S N₁ : ℕ, PrimeCharPCond_46 S N₁ (inlAux_14 S N₁)
def MonicCondCond_2 : Prop := ∀ s m l κ : ℕ, PrimeInfiniteCond_3 s m l → PrimeCharPCond_46 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  modularCard.IsDomIsUnit (s + 1) l m κ
end Arithmetic.E.MonicCond
end
end
/- P.M70776 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
def MaxCond_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
def MaxCond_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x * y) (w + w')
def MaxCond_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x + y) (max w w' + 1)
def CardCondCond_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
def CardCond_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
def CardCond_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
def CardCond_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)
def PrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
def PrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
def PrimesCardCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) → S.EvalGtNcard (s.card * m) fun P => ∀ i ∈ s, r i P
def PrimesCardCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.EvalGtNcard m q → m < S.W.card → ∃ P ∈ S.W, q P
def PrimesLogCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
def PrimesLogCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.EvalGtNcard (2 * T / ε) fun P => f P ≤ ε
def ExpIsUnitCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcard (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))
open Classical in
def resLog_2 {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ResGeo.ExpSr (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ ResGeo.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ResGeo.ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → ResGeo.MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResGeo.lo ((Real.log J)⁻¹ ^ 2) l *
            ResGeo.winMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            ResGeo.sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5
def LogResLogCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ), d.NumMap c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  resLog_2 d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J
def ContainsSpecialLinearLogCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.NumMap c₀ → LogScale n b C c₀ J (Real.log J) →
  resLog_2 d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n 10 2 b C J →
  ∃ W : PairUpper d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀
def max18 (M n : ℕ) : ℕ := max (max n 10) M
def rootsAux_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + max18 M n + 5
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
def maxAux_13 (M n : ℕ) : ℕ := max (rootsAux_2 M n * cW n) (10 * ((n + 4) * 10 + 21))
def maxSubmod (M n : ℕ) : ℕ := maxAux_13 M n + 10 * (rootsAux_2 M n + 30) + rootsAux_2 M n * cW n
def Sm16 (M n : ℕ) : ℕ := maxSubmod M n ^ 2 + 10 ^ 6 * (max18 M n + 1) ^ 3 + maxAux_13 M n + 11 * n + 20 + 10 ^ 30
def sm72 (M n : ℕ) : ℕ := 3 ^ Sm16 M n
def SubmodPowerSeriesCond : Prop := ∀ (M n : ℕ) (J : ℝ), (sm72 M n : ℝ) ≤ J → pSL ≤ Real.log J ∧
  10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (rootsAux_2 M n * cW n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → LogScale n (rootsAux_2 M n) (maxAux_13 M n) c₀ J (Real.log J)
def SubmodMaxCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (c₀ : ℝ) (M : ℕ), d.NumMap c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (sm72 M n : ℝ) ≤ J →
    ∃ W : PairUpper d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = rootsAux_2 M n ∧ W.C = maxAux_13 M n ∧ W ∈ {W : PairUpper d n | pSL ≤ W.t}
def ErrPrimes : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (suppLeLog : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimesSmErr d W.c₀ W.b W.C W.J (zilberHeights W.J W.Λ) W.ζ j z (ResGeo.sm60 z 0) y suppLeLog err
def PrNeZero82 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
  𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)
def PrimesCond_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)
def SrMem : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n),
  ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧
  PPM.zetaA (srMem W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberHeights W.J W.Λ ∧
  PPM.zetaA (srMem W.J) W.Λ ≤ 2 / 5 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2
def primes5 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n)
def srMem7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def srMem2 : ℝ := 3 / √W.t
def srCard2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def srCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def srCard3 : ℝ := √(2 * n) * srMem W.J * (lePrimes W.b W.J : ℝ)
def srCard4 (k : ℕ) (s : ℝ) : ℝ := srMem W.J * (n * zilberHeights W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lePrimes W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairUpper
def ExpBd : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (idealNeZero J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primes5 J) \ B).card ∧
    ∀ P ∈ primes5 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def PrimesCondCond_3 : Prop := PrimesCond_4 → ExpBd
def PrimesMonomial6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * zilberHeights W.J W.Λ * z + W.srCard2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primes5 W.J, P ∉ B → ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard
def ErrH : Prop := ErrPrimes → PrimesMonomial6
def Primes3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n),
  (∀ P ∈ primes5 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    Ar5 (W.ζ P) (zilberHeights W.J W.Λ) α γ a k (W.srCard4 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def PrimesH : Prop := PrNeZero82 → Primes3
def SrMemSm : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n), ∀ P ∈ primes5 W.J,
  SmOnePt (W.ζ P) (zilberHeights W.J W.Λ) (srMem3 W.J W.Λ) (lePrimes W.b W.J) ∧
  PPM.ValMvP (W.ζ' P) (PPM.zetaA (srMem W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.srCard3 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    LocU (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a
def CardSizesH : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (W : PairUpper d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : Frobenius d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'
def Primes2 : Prop := ExpBd → PrimesMonomial6 → Primes3 → SrMemSm → SrMem → CardSizesH
def ContainsSpecialLinearLamCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ), PowSqLe S b J t →
  LogScale n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algIndepEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binBd p ≤ S.lam / t ^ 6
def MaxCondCardCondCond : Prop :=
  MaxCond_10 ∧ MaxCond_15 ∧ MaxCond_14 ∧ CardCondCond_17 ∧ CardCond_41 ∧ CardCond_34 ∧ CardCond_32 ∧
  PrimesCond ∧ PrimesCond_2 ∧ PrimesCardCond_5 ∧ PrimesCardCond_6 ∧ PrimesLogCond_6 ∧ PrimesLogCond_7 ∧ ExpIsUnitCond ∧
  SubmodMaxCond ∧ CardSizesH ∧ ContainsSpecialLinearLamCond
end Arithmetic.E
end
end
/- P.M83401 -/
section
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg
theorem maxLeTrans_2 (hE : ContainsSpecialLinearLogCond) (hL : LogResLogCond) (hA : SubmodPowerSeriesCond) : SubmodMaxCond := by
  intro A d c₀ M hc hM n J hJA
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hJA
  have m1 : n ≤ max18 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have prodEqMul : 10 ≤ max18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have maxLeMaxRightMap : M ≤ max18 M n := le_max_right _ _
  have modelA : (2 : ℝ) ≤ (max18 M n : ℝ) := by exact_mod_cast (show 2 ≤ max18 M n by omega)
  have sizeAux : c₀ ≤ (max18 M n : ℝ) := hM.trans (by exact_mod_cast maxLeMaxRightMap)
  have lifts := hL d c₀ hc n 10 (max18 M n) (rootsAux_2 M n) (cW n) 2 J le_rfl m1 prodEqMul modelA sizeAux le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (rootsAux_2 M n) (maxAux_13 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show pSL ≤ Real.log W.J
  rw [hW]
  exact h0
theorem arithmeticAux_292 (h : Primes2) (i : PrimesCondCond_3) (ii : ErrH) (liftsAux : PrimesH) (lieLeNorm : SrMemSm) (k : SrMem)
    (w : PrimesCond_4) (l : ErrPrimes) (c : PrNeZero82) : CardSizesH :=
  h (i w) (ii l) (liftsAux c) lieLeNorm k
theorem analyticAtAux_42 (b1A : MaxCond_10) (b2A : MaxCond_15) (b3A : MaxCond_14) (b4A : CardCondCond_17) (ptLePow : CardCond_41) (phiA : CardCond_34) (phi2 : CardCond_32)
    (m1 : PrimesCond) (prodEqMul : PrimesCond_2) (maxLeMaxRightMap : PrimesCardCond_5) (modelA : PrimesCardCond_6) (sizeAux : PrimesLogCond_6) (modelAux_3 : PrimesLogCond_7)
    (lieAux_5 : ExpIsUnitCond) (w1A : ContainsSpecialLinearLogCond) (w2A : LogResLogCond) (smSym : SubmodPowerSeriesCond) (analyticAtA : Primes2) (l1 : ErrPrimes)
    (l2A : PrNeZero82) (expLeNorm : PrimesCond_4) (logLeMul : SrMem) (e1 : PrimesCondCond_3) (e2 : ErrH) (e3A : PrimesH) (e4 : SrMemSm)
    (evalEqOne : ContainsSpecialLinearLamCond) : MaxCondCardCondCond :=
  ⟨b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, m1, prodEqMul, maxLeMaxRightMap, modelA, sizeAux, modelAux_3, lieAux_5, maxLeTrans_2 w1A w2A smSym, arithmeticAux_292 analyticAtA e1 e2 e3A e4 logLeMul expLeNorm l1 l2A, evalEqOne⟩
end Arithmetic.E
end
end
/- P.M03282 -/
section
noncomputable section
namespace Arithmetic.E
open APF
def AuxConstantCond : Prop := ∀ n m : ℕ, n ≤ m → sm72 2000 n ≤ auxiliaryConstant m
def AuxConstantPowerSeries : Prop := ∀ {A : AGG} (d : ArakDeg A), d.NumMap 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
    ∃ W : PairUpper d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = rootsAux_2 2000 n ∧ W.C = maxAux_13 2000 n ∧ W ∈ {W : PairUpper d n | pSL ≤ W.t}
theorem leTransAux_6 (hW : SubmodMaxCond) (hF : AuxConstantCond) : AuxConstantPowerSeries := by
  intro A d hd n m J hnm hJA
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) hJA
end Arithmetic.E
end
end
/- P.M52416 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def FamA (S : Frobenius d n) (Z : σ → sm16) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E, ZMod2 ((P : ℕ) ^ n) Z E p
abbrev MvPolyIsAlgCond (A : AGG) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F
def SubApp2 (S : Frobenius d n) (w : MvPolyIsAlgCond A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : sgEquiv), LocU (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)
def ZModCondDistCond (S : Frobenius d n) (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p → dist (A.reduceFil P y) (w P E) ≤ e
def SmBd (S : Frobenius d n) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ZModCondDistCond S Z (fun P E => S.ζ P E a) y e p m
def sections (S : Frobenius d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
def valLtOne (S : Frobenius d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)
def htKImpl (S : Frobenius d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logAck) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
end Arithmetic.E.InlH
end
end
/- P.M79558 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
def SubmodFamCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π → FamA S Z (π + ∑ α, 2 * Real.exp (n * S.real18 - z α)) 0
def SubmodFamCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    FamA S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → FamA S (sm42 Z α γ β χ) p (m + 2 * T)
def SubmodMatrixCond_8 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    FamA S Z p m → S.EvalGtNcard m' (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    FamA S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')
def HtTransferA : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (y y' : A.M.F), S.SmH y → S.SmH y' →
    S.EvalGtNcard S.lamBinEntropy_2 fun P => A.scalarIm P y y' ≤ S.η ∧
      dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ≤ S.algIndepEqZero ∧
      dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧
      cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y' + S.algIndepEqZero ^ 2 / 2
def SubmodPrimesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (P : Nat.Primes) (E E' : σ → MSS → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → ZMod2 ((P : ℕ) ^ n) Z E p → ZMod2 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.binBd (p + p')
def PrimesSubmodCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → LocU (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = valLtOne S a b ∧ radius (S.ζ P E a) = valLtOne S a 0 ∧
      cPair (S.ζ P E a) (S.ζ P E b) = sections S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
def ArithInlCondCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2
def SubmodSizesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → Sized (Z α) (z α) π → S.real26 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(ξ : ℝ) * S.hEvenA⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.logAck) ∧
      ∀ P ∈ S.W, ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.binBd (S.real26 + π + p)) + 2
def SubmodSizesCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.hEvenA⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.ratFuncSubmodule → S.real26 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ htKImpl S z a ∧
      SmBd S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.real26 + π + p)) + Fintype.card (σ × Fin n) * (2 + S.algIndepEqZero)) p
        (2 * htKImpl S z a / S.η)
def ArithInlCondCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin n → ℝ≥0), SubApp2 S (fun P E => S.ζ P E a) ∧ SubApp2 S fun P E => S.ζ' P E a
def SubmodCond_23 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), ZModCondDistCond S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → ZModCondDistCond S Z w y e' p' m'
def SubmodCond_37 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z (fun P E => (w P E).negShift) y.negShift e p m
def SubmodLocCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m → SubApp2 S w → (∀ α, Loc (Z α)) →
    S.EvalGtNcard m fun P => ∀ (g : sgEquiv) E, ZMod2 ((P : ℕ) ^ n) (submodAux_21 g Z) E p → dist (A.reduceFil P (g • y)) (w P E) ≤ e
def SubmodSubgroupEquivCond_6 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (g : sgEquiv), ZModCondDistCond S Z w y e p m → SubApp2 S w → (∀ α, Loc (Z α)) → ZModCondDistCond S (submodAux_21 g Z) w (g • y) e p m
def SubmodCond_33 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → sm16) (π : ℝ), ZModCondDistCond S Z w y e p m → saMvP Z Z' π → ZModCondDistCond S Z' w y e (p - π) m
def SubmodDistCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ), ZModCondDistCond S Z w y e p m → dist y' y ≤ e' → ZModCondDistCond S Z w y' (e + e') p m
def SubmodDistCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (e' : ℝ), ZModCondDistCond S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, LocU (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') → ZModCondDistCond S Z w' y (e + e') p m
def SubmodPrimesCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (Y : τ → sm16) (v : MvPolyIsAlgCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModCondDistCond S Y v y e p m →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    ZModCondDistCond S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')
def SubmodCond_34 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (y' : A.M.F) (e' m' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' →
    ZModCondDistCond S Z (fun P E => (APF.RMA.box (w P E) (w' P E))) ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
def SubmodMCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    ∃ P ∈ S.W, ∃ E, LocU (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.algIndepEqZero
def SubmodCond_44 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → SmBd S Z a y.negShift e p m
def SubmodRangeCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) → SmBd S Z a y e p m
def SubmodExpCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    (SmBd S Z a y e p m → SmBd S (sm42 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (SmBd S (sm42 Z α γ β χ) a y e p m → SmBd S Z a y e p (m + 2 * T))
def SubmodExpCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    SmBd S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    SmBd S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)
def SubmodCond_45 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' →
    SmBd S Z (a + b) ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
def SubmodCond_31 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    SmBd S Z a y e p m → SmBd S Z (ξ • a) (ξ • y) (ξ * e) p m
def SubmodMCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧
      |cPair y y' - sections S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2
def SubmodPrimesCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F) (mvPolynomialPowerSeries : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.W, ∀ x, A.reduceFil P (f x) = mvPolynomialPowerSeries P (A.reduceFil P x)) →
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m
def SubmodMCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |cPair y.negShift y'.negShift - sections S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2 + e * e'
def SubmodMCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    SmBd S Z a y e p m → FamA S Z p m'' → m + m'' < S.W.card →
    |radius y - valLtOne S a 0| ≤ e ∧ |radius y.negShift - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
def SubmodCond_43 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → ZModCondDistCond S Z (fun P E => S.ζ' P E a) y (e + S.eXA * ∑ x, (a x : ℝ)) p m
def SubgroupEquivSupportMonom : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R : ℕ) (g : sgEquiv), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) R ∧ d.D (g • y) = d.D y
def SupportMonomCond_4 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R k : ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated ((k : ℝ≥0) • y) ∧ BinFm.IntStep ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y
def HeightTransferSubmodCond : Prop :=
  SubmodFamCond_4 ∧ SubmodFamCond_3 ∧ SubmodMatrixCond_8 ∧ HtTransferA ∧ SubmodPrimesCond_2 ∧ PrimesSubmodCond ∧ ArithInlCondCond ∧ SubmodSizesCond_2 ∧ SubmodSizesCond ∧ ArithInlCondCond_3 ∧
  SubmodCond_23 ∧ SubmodCond_37 ∧ SubmodLocCond_7 ∧ SubmodSubgroupEquivCond_6 ∧ SubmodCond_33 ∧ SubmodDistCond_2 ∧ SubmodDistCond_3 ∧ SubmodPrimesCond_3 ∧ SubmodCond_34 ∧ SubmodMCond_2 ∧
  SubmodCond_44 ∧ SubmodRangeCond ∧ SubmodExpCond_2 ∧ SubmodExpCond_4 ∧ SubmodCond_45 ∧ SubmodCond_31 ∧ SubmodMCond_3 ∧ SubmodMCond_4 ∧ SubmodCond_43 ∧ SubmodPrimesCond_4 ∧ SubmodMCond ∧ SubgroupEquivSupportMonom ∧ SupportMonomCond_4
def SubmodContainsSpecialLinear_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → LocMes Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    FamA S Z (π + J⁻¹) 0
def SubmodContainsSpecialLinear_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y ⌊t ^ (b + 16)⌋₊ ∧ S.SmH y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      SmBd S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)
def ArithInlCondCond_2 : Prop := SubmodContainsSpecialLinear_4 ∧ SubmodContainsSpecialLinear_3
end Arithmetic.E.InlH
end
end
/- P.M44110 -/
section
namespace Arithmetic.E.InlH
def HeightTransferCond_32 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodFamCond_4
def HeightTransferCond_38 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodFamCond_3
def HeightTransferCond_29 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodMatrixCond_8
def HeightTransferCond_36 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA
def HeightTransferCond_28 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_2
def HeightTransferCond_31 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → PrimesSubmodCond
def HeightTransferCond_35 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithInlCondCond
def HeightTransferCond_51 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithInlCondCond_3
def HeightTransferCond_42 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_2 → ArithInlCondCond_3 → SubmodSizesCond_2
def HeightTransferCond_30 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodPrimesCond_2 → ArithInlCondCond_3 → SubmodSizesCond_2 → SubmodSizesCond
def SubmodCondCond_17 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_23
def SubmodCondCond_20 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_37
def SubmodCondCond_31 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLocCond_7
def HeightTransferCond_46 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLocCond_7 → SubmodSubgroupEquivCond_6
def HeightTransferCond_44 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_33
def HeightTransferCond_37 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond_2
def HeightTransferCond_40 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond_3
def HeightTransferCond_49 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_3
def HeightTransferCond_47 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodCond_34
def HeightTransferCond_48 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodMCond_2
def SubmodCondCond_26 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_37 → SubmodCond_44
def HeightTransferCond_41 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodRangeCond
def HeightTransferCond_39 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodExpCond_2
def HeightTransferCond_43 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodExpCond_4
def HeightTransferCond_45 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_34 → SubmodCond_45
def HeightTransferCond_34 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_31
def HeightTransferCond_33 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → PrimesSubmodCond → SubmodMCond_2 → SubmodMCond_3
def SubmodMCondSubmod : Prop := SubmodCondZSubmod → MaxCondCardCondCond → PrimesSubmodCond → SubmodMCond_4
def SubmodCondSubmodCond : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_43
def SubmodMCondCond_2 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_4
def SubmodMCondCond : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodMCond_3 → SubmodMCond_4 → SubmodMCond
def ArithInlCondCond_7 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubgroupEquivSupportMonom
def ArithInlCondCond_6 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SupportMonomCond_4
def ArithInlCondCond_4 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodContainsSpecialLinear_4
def ArithInlCondCond_5 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodContainsSpecialLinear_3
end Arithmetic.E.InlH
end
/- P.M06163 -/
section
namespace Arithmetic.E.InlH
theorem transferHeightTransfer_2 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond)
    (transferAux_37 : HeightTransferCond_32)
    (transferAux_27 : HeightTransferCond_38)
    (transferAux_21 : HeightTransferCond_29)
    (transferAux_8 : HeightTransferCond_36)
    (transferAux_24 : HeightTransferCond_28)
    (transferAux_6 : HeightTransferCond_31)
    (transferAux_15 : HeightTransferCond_35)
    (transferAux_5 : HeightTransferCond_51)
    (transferAux_20 : HeightTransferCond_42)
    (transferAux_9 : HeightTransferCond_30)
    (transferAux_38 : SubmodCondCond_17)
    (transferAux_10 : SubmodCondCond_20)
    (transferAux_7 : SubmodCondCond_31)
    (transferAux_34 : HeightTransferCond_46)
    (transferAux_35 : HeightTransferCond_44)
    (transferAux_32 : HeightTransferCond_37)
    (transferAux_26 : HeightTransferCond_40)
    (transferAux_13 : HeightTransferCond_49)
    (transferAux_28 : HeightTransferCond_47)
    (transferAux_31 : HeightTransferCond_48)
    (transferAux_30 : SubmodCondCond_26)
    (transferAux_12 : HeightTransferCond_41)
    (transferAux_25 : HeightTransferCond_39)
    (transferAux_19 : HeightTransferCond_43)
    (transferAux_29 : HeightTransferCond_45)
    (transferAux_17 : HeightTransferCond_34)
    (transferAux_14 : HeightTransferCond_33)
    (transferAux_23 : SubmodMCondSubmod)
    (transferAux_36 : SubmodCondSubmodCond)
    (transferAux_18 : SubmodMCondCond_2)
    (transferAux_22 : SubmodMCondCond)
    (transferAux_4 : ArithInlCondCond_7)
    (transferAux_11 : ArithInlCondCond_6) :
    HeightTransferSubmodCond := by
  have hTransfer_4 : SubmodFamCond_4 := transferAux_37 hV hW
  have hTransfer_3 : SubmodFamCond_3 := transferAux_27 hV hW
  have hTransfer_6 : SubmodMatrixCond_8 := transferAux_21 hV hW
  have transfer : HtTransferA := transferAux_8 hV hW
  have hTransfer_8 : SubmodPrimesCond_2 := transferAux_24 hV hW
  have gramAux_4 : PrimesSubmodCond := transferAux_6 hV hW
  have keyUnfold : ArithInlCondCond := transferAux_15 hV hW
  have zModZeta : ArithInlCondCond_3 := transferAux_5 hV hW
  have hCompAux : SubmodSizesCond_2 := transferAux_20 hV hW hTransfer_8 zModZeta
  have hTransferEq_2 : SubmodSizesCond := transferAux_9 hV hW transfer hTransfer_8 zModZeta hCompAux
  have submodCond_8 : SubmodCond_23 := transferAux_38 hV hW
  have liftRes : SubmodCond_37 := transferAux_10 hV hW
  have hTransfer_10 : SubmodLocCond_7 := transferAux_7 hV hW
  have hTransfer : SubmodSubgroupEquivCond_6 := transferAux_34 hV hW hTransfer_10
  have subAddCancel : SubmodCond_33 := transferAux_35 hV hW
  have distDistLeMul : SubmodDistCond_2 := transferAux_32 hV hW
  have distTriangle : SubmodDistCond_3 := transferAux_26 hV hW
  have hTransfer_9 : SubmodPrimesCond_3 := transferAux_13 hV hW
  have hyHB_2 : SubmodCond_34 := transferAux_28 hV hW transfer
  have mHy : SubmodMCond_2 := transferAux_31 hV hW transfer
  have hLiftResEq : SubmodCond_44 := transferAux_30 hV hW liftRes
  have hTransfer_2 : SubmodRangeCond := transferAux_12 hV hW
  have hTransfer_7 : SubmodExpCond_2 := transferAux_25 hV hW
  have hTransfer_5 : SubmodExpCond_4 := transferAux_19 hV hW
  have hSubmodCondEq_7 : SubmodCond_45 := transferAux_29 hV hW hyHB_2
  have hSubmodCondEq_2 : SubmodCond_31 := transferAux_17 hV hW
  have hTransferEq : SubmodMCond_3 := transferAux_14 hV hW transfer gramAux_4 mHy
  have hGramEq : SubmodMCond_4 := transferAux_23 hV hW gramAux_4
  have hSubmodCondEq_8 : SubmodCond_43 := transferAux_36 hV hW
  have distLeMul_48 : SubmodPrimesCond_4 := transferAux_18 hV hW
  have hSubmodMCondEq : SubmodMCond := transferAux_22 hV hW hTransferEq hGramEq
  have arithmeticInlCond_2 : SubgroupEquivSupportMonom := transferAux_4 hV hW
  have smulLeOfEq : SupportMonomCond_4 := transferAux_11 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem arithmeticInlCond (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (transferAux_16 : ArithInlCondCond_4) (transferAux_33 : ArithInlCondCond_5) :
    ArithInlCondCond_2 :=
  ⟨transferAux_16 hV hW hR, transferAux_33 hV hW hR⟩
end Arithmetic.E.InlH
end
/- P.M91498 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
def DisjointRenamingCond (I : Finset MAI) (g : sgEquiv) : Prop := ∃ K : Finset MAI, Disjoint I K ∧ Renaming g.1 K
def SmBd2 (S : Frobenius d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
def NatDegreeBddDegreeCond_2 (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
def LeadInlCarrier (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16) (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResGeo.smSz I)
structure SubgroupEquivBoxPminData (S : Frobenius d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ ((APF.RMA.box (y) (z)))
  inv : ∀ (g : sgEquiv) (y : A.M.F), DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.SmH y → Φ y ≤ a * radius y.negShift
end Arithmetic.E.UnivFilterH
end
end
/- P.M85672 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
def SubmodSubgroupEquivCond_4 : Prop :=
  ∀ {Γ : Type} (E : MSS → Γ) (I K K' : Finset MAI) (g : sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MAI) : Set MAI) → ResGeo.EquivPermH g K K' → Indep E (ResGeo.smSz I) →
    Indep (moveVar g E) E ∧ Indep (ResGeo.pairV (moveVar g E) E) (ResGeo.smSz I)
def MetricSpaceMulActionCond : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {Γ : Type} (E : MSS → Γ) (w : X) (g g' : sgEquiv),
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E → Indep (moveVar g' E) E → dist w (g • w) = dist w (g' • w)
def SubgroupEquivDisjointCond : Prop :=
  ∀ {A : AGG} (y : A.M.F), A.IsFinGenerated y → ∀ N : Finset MAI, ∃ (g : sgEquiv) (N' : Finset MAI), Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * radius y.negShift ^ 2 ∧
    ∀ {Γ : Type} (E : MSS → Γ), DependsOn E (N : Set MAI) → DependsOn (moveVar g E) (N' : Set MAI)
def SubgroupEquivCardCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ),
    S.SmH y → SmBd2 S I y e m → 0 ≤ e → m + 2 * S.lamBinEntropy_2 < S.W.card →
    ∃ g : sgEquiv, DisjointRenamingCond I g ∧ radius ((APF.RMA.box (y) (g • y))).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) ∧
      SmBd2 S I ((APF.RMA.box (y) (g • y))) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
def SubgroupEquivCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    SubgroupEquivBoxPminData S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lamBinEntropy_2 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.IsFinGenerated y → BinFm.IntStep y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.ratFuncSubmodule →
      2 ^ j * (D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition → SmBd2 S I y e m → 0 ≤ e → m + 2 * j * S.lamBinEntropy_2 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.negShift + 4 * j * (a + 2 * a') * (e + S.algIndepEqZero) + μ
def ArithCond_81 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (I : Finset MAI) (y : A.M.F) (e m e' m' : ℝ),
    SmBd2 S I y e m → e ≤ e' → m ≤ m' → SmBd2 S I y e' m'
def NeZeroSubmodCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → sm16) (I I' : Finset MAI) (E₀ : σ → MSS → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MAI)) → Disjoint I I' → ZMod2 q V E₀ p →
    ∃ E : σ → MSS → ZMod q, ZMod2 q V E p ∧ Indep (fun ω α => E α ω) (ResGeo.smSz I)
def SubmodSubgroupEquivCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16)
    (g : sgEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → LeadInlCarrier S I F g p m' → SmBd2 S I (g⁻¹ • y) e (m + m')
def SubmodPrimesCond_5 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → sm16) (Z : τ → sm16) (w : MvPolyIsAlgCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModCondDistCond S Z w y e p m → SubApp2 S w →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBddDegreeCond_2 S F y e p (m + m')
def SubmodCond_42 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y y' : A.M.F)
    (e e' p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F y' e' p m' → S.SmH y → S.SmH y' →
    NatDegreeBddDegreeCond_2 S F ((APF.RMA.box (y) (y'))) (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
def SubmodCond_26 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (ξ • y) (ξ * e) p m
def SubmodDistCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y y' : A.M.F)
    (e e' p m : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → dist y' y ≤ e' → NatDegreeBddDegreeCond_2 S F y' (e + e') p m
def SubmodCond_24 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m e' p' m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → NatDegreeBddDegreeCond_2 S F y e' p' m'
def SubmodLipschitzWithCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : APF.L2F.PrimesPmin φ), LipschitzWith 1 φ →
    NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (APF.L2F.comp φ hφ y) e p m
def SubmodCondCond_2 : Prop :=
  SubmodSubgroupEquivCond_4 ∧ MetricSpaceMulActionCond ∧ SubgroupEquivDisjointCond ∧ SubgroupEquivCardCond ∧ SubgroupEquivCond ∧ ArithCond_81 ∧
  NeZeroSubmodCond_3 ∧ SubmodSubgroupEquivCond_7 ∧ SubmodPrimesCond_5 ∧ SubmodCond_42 ∧ SubmodCond_26 ∧ SubmodDistCond ∧ SubmodCond_24 ∧ SubmodLipschitzWithCond
end Arithmetic.E.UnivFilterH
end
end
/- P.M64945 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
def ArithCond_106 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_4
def ArithCond_113 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → MetricSpaceMulActionCond
def ArithCond_85 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubgroupEquivDisjointCond
def ArithCond_108 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodSubgroupEquivCond_4 → MetricSpaceMulActionCond → SubgroupEquivDisjointCond → SubgroupEquivCardCond
def SubmodCondCond_15 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithCond_81
def SubmodCondCond_16 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubgroupEquivCardCond → SubgroupEquivCond
def SubmodCondCond_23 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → NeZeroSubmodCond_3
def SubmodCondCond_21 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_7
def SubmodCondCond_7 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodPrimesCond_5
def SubmodCondCond_8 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_42
def SubmodCondCond_11 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_26
def SubmodCondCond_12 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond
def SubmodCondCond_27 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_24
def ArithCond_92 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLipschitzWithCond
end Arithmetic.E.UnivFilterH
end
/- P.M03444 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
theorem arithmeticAux_119 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_69 : ArithCond_106)
    (argumentAux_71 : ArithCond_113)
    (argumentAux_84 : ArithCond_85)
    (argumentAux_74 : ArithCond_108)
    (argumentAux_80 : SubmodCondCond_15)
    (argumentAux_49 : SubmodCondCond_16)
    (argumentAux_73 : SubmodCondCond_23)
    (argumentAux_53 : SubmodCondCond_21)
    (argumentAux_58 : SubmodCondCond_7)
    (argumentAux_72 : SubmodCondCond_8)
    (argumentAux_56 : SubmodCondCond_11)
    (argumentAux_66 : SubmodCondCond_12)
    (argumentAux_60 : SubmodCondCond_27)
    (argumentAux_57 : ArithCond_92) : SubmodCondCond_2 := by
  have hIntermediate_2 : SubmodSubgroupEquivCond_4 := argumentAux_69 hV hW
  have hIntermediate_7 : MetricSpaceMulActionCond := argumentAux_71 hV hW
  have hIntermediate_10 : SubgroupEquivDisjointCond := argumentAux_84 hV hW
  have hIntermediate : SubgroupEquivCardCond := argumentAux_74 hV hW hR hIntermediate_2 hIntermediate_7 hIntermediate_10
  have hIntermediate_6 : ArithCond_81 := argumentAux_80 hV hW
  have hIntermediate_5 : SubgroupEquivCond := argumentAux_49 hV hW hR hIntermediate
  have hIntermediate_4 : NeZeroSubmodCond_3 := argumentAux_73 hV hW
  have hIntermediate_3 : SubmodSubgroupEquivCond_7 := argumentAux_53 hV hW
  have hIntermediate_8 : SubmodPrimesCond_5 := argumentAux_58 hV hW hR
  have hSubmodCondEq_10 : SubmodCond_42 := argumentAux_72 hV hW hR
  have hSubmodCondEq_11 : SubmodCond_26 := argumentAux_56 hV hW
  have hIntermediate_11 : SubmodDistCond := argumentAux_66 hV hW
  have hSubmodCondEq_9 : SubmodCond_24 := argumentAux_60 hV hW
  have hIntermediate_12 : SubmodLipschitzWithCond := argumentAux_57 hV hW
  exact ⟨hIntermediate_2, hIntermediate_7, hIntermediate_10, hIntermediate, hIntermediate_5, hIntermediate_6, hIntermediate_4, hIntermediate_3, hIntermediate_8,
    hSubmodCondEq_10, hSubmodCondEq_11, hIntermediate_11, hSubmodCondEq_9, hIntermediate_12⟩
end Arithmetic.E.UnivFilterH
end
/- P.M89267 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
structure RealDep {A : AGG} (d : ArakDeg A) (n : ℕ) where
  S : Frobenius d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realAux_2 : ℝ
  realAux_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ
def eNNRealId {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) : τ → sm16 := fun β ω => φ (fun α => Z α ω) β
def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SmLiftH {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def SgSm {A : AGG} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
namespace RealDep
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n)
def lam : ℝ := K.S.lam
def erA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def SubmodCond_8 (c : ℕ) (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def SmSmH2 (y : A.M.F) : Prop := BinFm.IntStep y K.ρ₀ ∧ d.D y ≤ K.D₁
def SubmodSubmodCondCond (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def ssrMvP {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.SubmodCond_8 c y ∧ SmBd K.S Z a y e (i * K.π) (c * K.μ)
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  hJBound : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  eXA : 0 ≤ K.S.eXA ∧ K.S.eXA * (K.Q : ℝ) ^ 2 ≤ K.erA 60
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.realAux_2) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π
  logDetEqMax : 0 ≤ K.realAux_2 ∧ 0 ≤ K.S.real18 ∧ K.realAux_2 + K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2 ≤ K.realAux_5 ∧ K.realAux_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.realAux_2 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.realAux_5 + i * K.L ∈ K.S.sizes
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀
def StdSubmodCond : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z a y (K.erA 60) 100 1 ∧ d.D y ≤ K.affHt z a + K.erA 60 * K.lam * K.J
structure SubmodFactorialBoundCardSizesData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  hElimGt : LocMes Z z 0
  facBd : ∀ δ, K.realAux_2 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  completionE : z γ + K.realAux_2 ≤ z α
  cardGt2 : K.SmSmH2 y
  residueEqZero : K.ssrMvP Z a y (K.erA 60) 100 1
  ilImpl : SubMem (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def SubmodExpCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmodFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.ssrMvP (sm42 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.erA 60)) 98 2) ∧
    K.S.EvalGtNcard K.μ fun q => ∀ m : ℕ, dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.erA 60
def SubmodExpCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmodFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.ssrMvP (sm42 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.erA 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * BdH.logRel A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.LamLowDepData
  gMemPow : K.StdSubmodCond
  step : K.SubmodExpCond_7
  con : K.SubmodExpCond_12
end RealDep
def insertRange_3 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def insertRange_5 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13))
def insertRangeSubmod {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : RealDep d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := insertRange_3 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure sm22 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : PowSqLe S b J t
  facBd : LogScale n b C S.c₀ J t
  hLe_4 : 100 ≤ Q
  nStrictBound : 0 < n
  addBd6 : n ≤ Q
  hPowBd14 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = insertRange_5 J t Q
end Arithmetic.E.UFRep
end
end
/- P.M39727 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
structure DepTauDep (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q
def dep3 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0
section depAux_150
variable (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DepMatrixCarrier : Type := InrD dep × Fin (K.Q ^ 13 + 1)
abbrev toLexA : Type := DepMatrixCarrier K dep ⊕ mat2 dep
def rangeInc (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def zModGtSub (β : InrD dep) : ℕ → toLexA K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def logLeRk2 : toLexA K dep → ℝ
  | .inl x => K.realAux_5 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realAux_5
  | .inr (_, true) => K.realAux_2
def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1.1) then dep3 (G.InrD.matDep x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def aevalEqCoeff : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
def depAux_5 : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => dep3 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
def algMap : mat2 dep → toLexA K dep
  | (β, false) => zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
def polyMvP (ω : ι → ℝ≥0) : mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.InrD.submatId β) = τ (G.InrD.submatId β) then dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j else 0
  | ((_, false), _) => 0
def depAux_19 (ω : ι → ℝ≥0) : toLexA K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polyMvP K dep τ ω (x, j)
def depAux_8 (u : ℤ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def dep11 (z : ι → ℤ) : (toLexA K dep → ℤ) → toLexA K dep → ℤ :=
  topBot (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
def depAux_21 (y : ι → ℤ) : (toLexA K dep → ℤ) → toLexA K dep → ℤ :=
  topBot (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β => y (G.InrD.submatId β)
structure DepSmDep where
  I : Finset MAI
  I' : Finset MAI
  Z : toLexA K dep → sm16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x, DependsOn (Z (.inl x)) (I : Set MAI)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x)) (I' : Set MAI)
  hElimGt : LocMes Z (logLeRk2 K dep) 0
  depFilter : LocMes (Z ∘ algMap K dep τ) (logLeRk2 K dep ∘ algMap K dep τ) 0
  inlDep : K.ssrMvP (Z ∘ Sum.inl) (rangeInclusionDep K dep τ) y₀ (K.erA 60) 100 1
  depAux_9 : K.ssrMvP Z (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1
  toPDet : K.SmSmH2 yp ∧ K.ssrMvP Z (depAux_5 K dep τ) yp (K.erA 60) 100 1
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ algMap K dep τ) (polyMvP K dep τ ω) (Θ ω) (K.erA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (depAux_19 K dep τ ω) (Θ ω) (K.erA 60) 100 1
variable {K dep τ}
def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep → sm16 := R.Z ∘ algMap K dep τ
def DepSmDep.homCoords (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • ((APF.RMA.box (R.y₀) (R.Θ ω))))
structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm (A := A) (q := q) R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (zModGtSub K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
def DepSmDep.RampProfiles (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.homCoords q m) (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150
section Laws
variable (K : RealDep d n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q) (F : mat2 dep → sm16)
def ExpLogCond (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def ExpLogCond_2 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmodSubmodCondCond y → 0 ≤ e → UnivFilterH.NatDegreeBddDegreeCond_2 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -logAux_2 d q Λ y ≤ K.erA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erA 40 * K.J
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.erA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erA 10 * K.J ∧ saMvP (submodAux_21 h F) (G.rkE dep z F) K.π
def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.erA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.erA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * cPair v.negShift x.negShift - K.erA 10 * K.J * radius v.negShift ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws
structure DepPrimesMatrixDepData (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : mat2 dep → sm16
  wittVec4 : mat2 dep → ℝ
  PrimrecConstCond : ι → ℕ
  mv : (ι → ℤ) → sgEquiv
  mem : q ∈ K.S.W
  intE : (A.pl q).intE Λ = 0
  hElimGt : LocMes F wittVec4 0
  size : ∀ α, wittVec4 α ∈ K.S.sizes ∧ K.realAux_2 ≤ wittVec4 α
  completionE : ∀ β, wittVec4 (β, true) + K.realAux_2 ≤ wittVec4 (β, false)
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCond l * Real.log (q : ℕ) ∧ PrimrecConstCond l * Real.log (q : ℕ) ≤ 2 * K.J
  exFilter : mv 0 = 1
  submodMatrixDep : ∀ z, ExpLogCond K q PrimrecConstCond z → saMvP (submodAux_21 (mv z) F) (G.rkE dep z F) K.π
  evalBd : LogDistCond K q Λ
  top : LamMatrixCond_2 K q Λ F
  mvP4 : DepMatrixCond_5 K q Λ F wittVec4
  small : SubgroupEquivLogCond K q PrimrecConstCond Λ F
def valuationEqAeval_2 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (PrimrecConstCond : ι → ℕ) (z : ι → ℤ) (E : mat2 dep → MSS → ZMod N) : mat2 dep → MSS → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.InrD.submatId β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ PrimrecConstCond (G.InrD.submatId β) * E (β, true) ω
abbrev matrixDep_5 (A : AGG) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def DepCond_2 {dep : ι → ℕ} (s t : InrD dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β
namespace DepPrimesMatrixDepData
variable {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
abbrev IntLog (z : ι → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond z
def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntLog z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erA 10 * K.J
def SrLam (x : G.DepTight dep (ι → ℤ)) : Prop := a.IntLog x.y ∧ DepCond_2 x.s x.t
def matDep2 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := poly2 d a.q (a.mv z • a.Λ) T
def specialisesElim (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 A n (mat2 dep) :=
  fun P E => (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCond z E) (G.wt dep s t)).step b
def submodAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 A n (mat2 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.StepGen T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ZMod2 ((P : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.red P T) (U P E) ≤ ϱ
def SubgroupEquivLocCond (U : matrixDep_5 A n (mat2 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧ K.ssrMvP a.F (G.wt dep s t) (x s t) (K.erA 60) 100 1 ∧
    d.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤ K.Q * K.lam ∧
    logAux_2 d a.q a.Λ (x s t) ≤ 2 * K.erA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.erA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → ℤ)) : A.M.Sub Unit :=
  cardPos2 A (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
def DepSubMembershipFinDepData.coordPart (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → ℤ)) : matrixDep_5 A n (mat2 dep) := a.specialisesElim x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData
end Arithmetic.E.UFRep
end
end
/- P.M03238 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
def LamExpCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def SubmodCond_52 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).LamLowDepData
def SubmodCond_58 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).StdSubmodCond
def SubmodCond_57 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).SubmodExpCond_7
def SubmodCond_59 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).SubmodExpCond_12
structure LowMidMonoBotData {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) : Prop where
  low : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 60 → K.S.SmH y
  mid : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 10 → K.SubmodSubmodCondCond y
  submodCond_6 : ∀ y, K.SubmodSubmodCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmodCond_8 c y → c ≤ c' → K.SubmodCond_8 c' y
  mv : ∀ (g : sgEquiv) y, A.IsFinGenerated y → d.D (g • y) = d.D y ∧ radius (g • y).negShift = radius y.negShift ∧ (∀ c, K.SubmodCond_8 c y → K.SubmodCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmodSubmodCondCond y → K.SubmodSubmodCondCond (g • y))
  box : ∀ c c' y y', K.SubmodCond_8 c y → K.SubmodCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmodCond_8 (c + c' + 1) ((APF.RMA.box (y) (y')))
  smul : ∀ (N : ℕ) c y, K.SubmodCond_8 c y → K.SubmodCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, A.IsFinGenerated y → K.SmSmH2 y → K.SubmodCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmodCond_8 c y → A.StepGen (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.StepGen T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmodCond_8 1 x →
    K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmodSubmodCondCond ((APF.RMA.box (x) ((N : ℝ≥0) • L2F.ofLatEl T)))
  zero : K.SubmodCond_8 0 0
def ArithCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → LowMidMonoBotData K
structure MonoSubgroupEquivLocBotData {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → sm16) a y e e' i i' c c', K.ssrMvP Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z a y e' i' c'
  mv : ∀ (Z : σ → sm16) a y e i c (g : sgEquiv), (∀ α, Loc (Z α)) → K.ssrMvP Z a y e i c → K.ssrMvP (submodAux_21 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → sm16) a y e i c, saMvP Z Z' K.π → K.ssrMvP Z a y e (i + 1) c → K.ssrMvP Z' a y e i c
  box : ∀ (Z : σ → sm16) a b y y' e e' i c c', K.ssrMvP Z a y e i c → K.ssrMvP Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z (a + b) ((APF.RMA.box (y) (y'))) (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → sm16) a y e i c (N : ℕ), K.ssrMvP Z a y e i c → K.ssrMvP Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ (Z : σ → sm16) a y e i, K.SmSmH2 y → K.ssrMvP Z a y e i 1 → K.ssrMvP Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → sm16) i, K.ssrMvP Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.ssrMvP (Z ∘ f) b y e i c → K.ssrMvP Z a y e i c
  levelAux : ∀ (Z : σ → sm16) a y e i c, K.ssrMvP Z a y e i c → UnivFilterH.NatDegreeBddDegreeCond_2 K.S Z y e (i * K.π) (c * K.μ)
def ArithCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], MonoSubgroupEquivLocBotData K σ
def SubgroupEquivCardCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → sm16) (z : σ → ℝ) (g : sgEquiv),
  LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  FamA K.S Z K.π 0 ∧ FamA K.S Z (10 * K.π) 0 ∧ (saMvP (submodAux_21 g Z) Z' K.π → FamA K.S Z' (10 * K.π) 0)
def FamDistCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), FamA K.S Z (10 * K.π) 0 → K.ssrMvP Z a y e i c → K.ssrMvP Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - sections K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
def TopBotCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → sm16) (z : σ → ℝ), SmLiftH top bot → Fintype.card B ≤ K.Q → LocMes Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.realAux_2) ≤ Real.exp (z (top β))) →
  ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot top bot c) Z) (K.π / 4)
def TopBotCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), SmLiftH top bot →
  (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
  (K.ssrMvP (eNNRealId (topBot top bot c) Z) a y e i m ↔ K.ssrMvP Z a y e i m)
def DepCond_10 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep → sm16)
  (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = 0) →
  (K.ssrMvP (G.rkE dep z F) (ξ • G.wt dep s t) y e i m ↔ K.ssrMvP F (ξ • G.wt dep s t) y e i m)
def PrimesLocCond : Prop := ∀ {A : AGG} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : A.X q), (∀ α, Loc (Z α)) →
  SgSm Z pt id 0 0 ∧ (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : A.X q), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
def StdLogCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.SubmodFactorialBoundCardSizesData Z z α γ a y → K.S.EvalGtNcard K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.realAux_2 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → SgSm (A := A) (q := q) Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
def PrimesSubCond_2 : Prop := ∀ {A : AGG} (d : ArakDeg A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.LogLog C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R → A.StepGen T → (A.pl q).intE Λ = 0 →
  (A.pl q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -logAux_2 d q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X → logAux_2 d q Λ x ≤ Y →
  k * poly2 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
def PrimesSubgroupEquivCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.StepGen S → A.StepGen K → (A.pl q).intE p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → poly2 d q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, poly2 d q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ poly2 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  boundCondPrimesLog A q S K ≤ J * c * RLat.rel S K - poly2 d q (g • Λ) S - poly2 d q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')
end Arithmetic.E.UFRep
end
end
/- P.M08375 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zModGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zModGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, logLeRk2 K dep x ∈ K.S.sizes ∧ K.realAux_2 ≤ logLeRk2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ algMap K dep τ = G.rkE dep z (v ∘ algMap K dep τ)
  hDepEqInl_2 : ∀ y v x, depAux_21 K dep y v (.inl x) = v (.inl x)
  hDepEq_4 : ∀ u y v, depAux_8 K dep τ u (depAux_21 K dep y v) ∘ algMap K dep τ =
    G.rkE dep (fun l => y l * u ^ rangeInc K τ l) (depAux_8 K dep τ u v ∘ algMap K dep τ)
  hDepEq_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false))
structure DepLamAllDepData : Prop where
  topE : valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realAux_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depAux_13 : ∀ (N : ℕ) (s t : InrD dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end
def DepCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → RangeInclusionDepDepData K dep τ
def DepCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepFinrankEqInlDepData K dep τ
def DepCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepLamAllDepData K dep τ
def DepCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexA K dep × Fin n → ℝ≥0,
    (∀ α j, a (algMap K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (algMap K dep τ) → a x = 0) ∧
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.erA 10 * K.lam * K.J) ≤
      ℓ * sections K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
def DepStdCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → Nonempty (DepSmDep K dep τ)
def DepStdCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (rkBd7 : List (ι → ℝ≥0)) (M : ℤ), rkBd7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), ValH R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ rkBd7, R.RampProfiles q ω
def DepPrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (q : Nat.Primes) (Z : toLexA K dep → sm16) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm Z pt
    (fun v => Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + u * v (zModGtSub K dep β i))) p δ) →
  SgSm Z pt (depAux_8 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def DepPrimesCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : sgEquiv, saMvP (submodAux_21 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.homCoords q m) (R.homCoords q m) ≤ m * (3 * K.erA 60)) ∧
  LogDistCond K q (R.homCoords q m)
def DepPrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : sgEquiv),
  saMvP (submodAux_21 g R.Z) (eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → UnivFilterH.LeadInlCarrier K.S R.I R.F g⁻¹ (10 * K.π) 1
def DepPrimesCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
  UnivFilterH.SubgroupEquivBoxPminData K.S R.I (fun y => -logAux_2 d q (R.homCoords q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.erA 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def DepPrimesCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → LamMatrixCond_2 K q (R.homCoords q m) R.F
def DepPrimesCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → DepMatrixCond_5 K q (R.homCoords q m) R.F (logLeRk2 K dep ∘ algMap K dep τ)
def DepPrimesCond_9 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.homCoords q m) R.F
def DepPrimesCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.RampProfiles q ω →
  MatrixDepCond K q (R.homCoords q m) R.F ω (R.sub19 q m ω)
def DepPrimesCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : sgEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.erA 10 * K.J
def DepPrimesCond_10 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → sgEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) z →
    saMvP (submodAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧ saMvP (submodAux_21 (mv z) R.F) (G.rkE dep z R.F) K.π
def DepStdCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : ℤ), rkBd7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : DepPrimesMatrixDepData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω
end Arithmetic.E.UFRep
end
end
/- P.M59175 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
theorem primesCond_2 : PrimesCond := by
  intro A d n S m m' q q' h hm hqqAux
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 => hqqAux P hP (hq P hP logHt8)⟩
theorem hBHq : PrimesCond_2 := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHt8
    exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
theorem primesCard : PrimesCardCond_5 := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi => hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
theorem cardTransLt : PrimesCardCond_6 := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW logHt8⟩
theorem arithmeticAux_110 : PrimesLogCond_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩
theorem filterLeT_2 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (APF.Ultralimits.PrimesCard2.logBd26 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h
theorem filterLeDivIff : PrimesLogCond_7 := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHt8 => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [filterLeT_2 S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact logHt8 (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)
theorem filterPrimes_3 : ExpIsUnitCond := by
  classical
  intro A d n S u T hu0 logNumField_3
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHt8 => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (APF.Ultralimits.PrimesCard2.prBd hu0 logNumField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left
end Arithmetic.E.PairUpper
end
end
/- P.M87947 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmodPrimesCond_3
open Arithmetic.E Arithmetic.E.InlH
theorem hBCard_2 : HeightTransferCond_49 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    exact hT P hP logHt8.1 _ (hH _ Z E p Y (Φ P) hE hs hc)
end Arithmetic.E.InlH.WinWt.SubmodPrimesCond_3
end
/- P.M01320 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem Arithmetic.AbsCast.mulLeLam_3 (hn : 0 < n) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) ∧ s.srMem ≤ 1 / √s.t := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.arithmeticSubIff_5,
    Arithmetic.AbsCast.evalE9 (768 * √n) (κ + 2) (Arithmetic.AbsCast.mulLeSubring_6 n) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
  clear hAddLeArith_2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(winMass s.srMem) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBd2
  · calc s.srMem = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.logPos3
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
        dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo s.srMem s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', hAr2, hlab⟩ := Arithmetic.AbsCast.supportMonomLeLam hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hlab,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBd73 hPowBd75
  clear hAr2
  obtain ⟨z, R, fin, int, hR, mean, hD, opTgt⟩ := hlab _ _ _ _ U.isRat4 U.isRat5 hPowBd73 hPowBd75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valStrictBd _, fun v => suppMonomialIff.1
    ((stepH3 (U.g v)).2 (suppMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul5 fun v => (d.actAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt opTgt).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine distBd48 (𝒮 p) hj hα U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [TranscendentalEval.lab, DenseD.isoEqEq, DenseD.coneMatEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]
set_option maxHeartbeats 1200000 in
theorem Arithmetic.AbsCast.admEqRange (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, hAr2, hlab⟩ := Arithmetic.AbsCast.logPos3 (n := n) hA h₀
  obtain ⟨c₂, hArBd, hRkE⟩ := Arithmetic.AbsCast.logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hlab,
    hRkE,
    Arithmetic.AbsCast.sumLeDist (n := n) hA h₀ C₁,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.lamBd 1 c₁ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s hlab hRkE hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  clear hAr2 hArBd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hRkE := hRkE (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.srMem s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_),
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.srMem s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).negShift - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBd79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBd79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul5 h₁]
theorem Arithmetic.AbsCast.polynomialEqIdeal (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.val5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        ((APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p))))) ≤
        ε₁ + ε₂ + 12 * s.tiA 1 + 2 * s.srMem * √(winMass s.srMem) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hAr2, hInjBound⟩ := Arithmetic.AbsCast.admEqRange (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hInjBound,
    Arithmetic.AbsCast.mulLeLam_3 (n := n) hn κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalE9 2 κ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.valPos13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPAux 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ diffExp hα hα' hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : sm12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ diffExp
    ⟨by linarith, hα'⟩ hPowBd73 hPowBd75
  have hti : s.tiA 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.srMem s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiA 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPAux) (powNonneg U.lift₂ hnPAux)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeRk small hnPAux
    have hβ : k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) ≤ lo s.srMem s.lam * √(winMass s.srMem) / (8 * √n * √s.t) :=
      calc _ = lo s.srMem s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) +
            lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.val5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [AGG.resE]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.srMem s.lam * (12 * s.tiA 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBd2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end
end
end
/- P.M25981 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
def Arithmetic.AbsCast.SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def Arithmetic.AbsCast.KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yo, sm7 (𝒮 p).T j (s.erA a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.erA a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.erA a * s.lam
def Arithmetic.AbsCast.SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j (s.erA a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.erA a * s.lam
def Arithmetic.AbsCast.SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedFun 𝒮 (s.erA a) (s.erA a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def Arithmetic.AbsCast.SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.val5 * j * z + s.lam ^ c)
end
end
end
