import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.PairAD
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Defs

/-!
# Sharp Lemma 5.2 interpolation for `sharpKA` and `sharpTR`

Mirrors `KcShiftProp71WeightedCount.TypeII.C2.Red.ChainCount` and `PairAD`, replacing
`KA`/`Apow`/`TR` by `sharpKA`/`sharpApow`/`sharpTR` and reusing `KT_herm`, `block_eq_normSq`,
`stateSet_filter_pos`, `exists_chain`, `mem_stateSet_pos`, `chain_endpoints_card_le`, and
`lem52_finset` verbatim.
-/

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp

open Finset KcShiftTII KcShiftTII.C2Red KcThm26.MinRed Classical

lemma sharpKA_herm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u)
    (u u' : (ℕ × ℕ) × ℕ) :
    sharpKA x N k lam η ψ A₀ h J D Y g u' u =
      star (sharpKA x N k lam η ψ A₀ h J D Y g u u') := by
  classical
  unfold sharpKA KT
  by_cases hg : sharpGoodState x N k lam D Y u.2 (rFib N g u.1) ∧
      sharpGoodState x N k lam D Y u'.2 (rFib N g u'.1)
  · have hg' : sharpGoodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        sharpGoodState x N k lam D Y u.2 (rFib N g u.1) := ⟨hg.2, hg.1⟩
    simp only [hg, hg', and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      simp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ AY x N k lam Y ∧ u'.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := Int.neg_ediv_of_dvd hcond.2.2.2.2
      rw [hdiv_neg, Hmin_conj_symm hψ_even (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ AY x N k lam Y ∧ u.2 / d ∈ AY x N k lam Y ∧ D ≤ d ∧
          d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (sharpGoodState x N k lam D Y u'.2 (rFib N g u'.1) ∧
        sharpGoodState x N k lam D Y u.2 (rFib N g u.1)) := fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

lemma sharpKA_ne_zero_det {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hN : N ≠ 0)
    {u u' : (ℕ × ℕ) × ℕ} (hK : sharpKA x N k lam η ψ A₀ h J D Y g u u' ≠ 0) :
    |(u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)| < 10 * ((D * Y : ℕ) : ℤ) * |N| := by
  classical
  unfold sharpKA at hK
  split_ifs at hK with hg
  swap; · exact absurd rfl hK
  unfold KT at hK
  simp only at hK
  split_ifs at hK with hc
  swap; · exact absurd rfl hK
  obtain ⟨_, _, hDd, hd2, hdvd⟩ := hc
  set d := Nat.gcd u.2 u'.2
  set dt : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hHm : Hmin x N ψ A₀ Y (dt / (d : ℤ)) (u'.2 / d) (u.2 / d) ≠ 0 := right_ne_zero_of_mul hK
  unfold Hmin at hHm
  split_ifs at hHm with hNd
  swap; · exact absurd rfl hHm
  have hψ0 : ψ (((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) ≠ 0 := by
    intro h0; apply hHm; rw [h0]; simp
  have hlt : |(((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)))| < 5 := by
    by_contra hge; push Not at hge; exact hψ0 (hψ.2.2.1 _ hge)
  have hNY : (0 : ℝ) < |(N : ℝ) * (Y : ℝ)| := by
    rw [abs_pos]; exact mul_ne_zero (by exact_mod_cast hN) (by positivity)
  rw [abs_div, div_lt_iff₀ hNY] at hlt
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hq : dt = (d : ℤ) * (dt / (d : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hlt' : |dt / (d : ℤ)| < 5 * |N| * (Y : ℤ) := by
    have : ((|dt / (d : ℤ)| : ℤ) : ℝ) < ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y : ℝ))] at hlt
      linarith
    exact_mod_cast this
  rw [hq, abs_mul, abs_of_pos hdpos]
  have hd2' : (d : ℤ) < 2 * (D : ℤ) := by exact_mod_cast hd2
  have hY' : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast hY
  have hN' : (0 : ℤ) < |N| := abs_pos.mpr hN
  push_cast
  calc (d : ℤ) * |dt / (d : ℤ)| ≤ (d : ℤ) * (5 * |N| * (Y : ℤ)) :=
        mul_le_mul_of_nonneg_left hlt'.le hdpos.le
    _ < 2 * (D : ℤ) * (5 * |N| * (Y : ℤ)) := by
        apply mul_lt_mul_of_pos_right hd2'; positivity
    _ = 10 * ((D : ℤ) * (Y : ℤ)) * |N| := by ring

theorem sharp_interaction_card_le (h51 : Lem51Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J D Y M₁ M₂ g R : ℕ} (hψ : IsCutoff ψ)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁) (hR : 1 ≤ R) (hN : N ≠ 0)
    (hherm : ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
      sharpKA x N k lam η ψ A₀ h J D Y g u' u = star (sharpKA x N k lam η ψ A₀ h J D Y g u u'))
    (Sset : Finset ((ℕ × ℕ) × ℕ)) (hSS : Sset ⊆ stateSet x N k lam J D Y M₁ M₂ g)
    (hinj : ∀ u ∈ Sset, ∀ u' ∈ Sset, u.1 = u'.1 → u = u') :
    ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (sharpKA x N k lam η ψ A₀ h J D Y g) R w u ≠ 0 ∧
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (sharpKA x N k lam η ψ A₀ h J D Y g) R w u' ≠ 0)).card
        : ℝ) ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) := by
  classical
  intro u hu
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := sharpKA x N k lam η ψ A₀ h J D Y g
  set F := Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)
  have huS : u ∈ S := hSS hu
  have hpos_u := mem_stateSet_pos huS
  have hT := chain_endpoints_card_le h51 N hN g (D * Y) R (D * Y * M₁)
    (Nat.mul_pos hD hY) hR (Nat.mul_pos (Nat.mul_pos hD hY) hM) u.1 hpos_u.2 (F.image Prod.fst)
    (by
      intro v' hv'
      obtain ⟨u', hu'F, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hu'S0, w, hwS, hw1, hw2⟩ := Finset.mem_filter.mp hu'F
      have hu'S : u' ∈ S := hSS hu'S0
      have hw1' : matPow S K R u w ≠ 0 := by
        rw [matPow_herm S K hherm R hwS huS]; exact (star_ne_zero).mpr hw1
      obtain ⟨c1, c10, c1R, c1S, c1K⟩ := exists_chain S K R u w huS hwS hw1'
      obtain ⟨c2, c20, c2R, c2S, c2K⟩ := exists_chain S K R w u' hwS hu'S hw2
      let ch : ℕ → (ℕ × ℕ) × ℕ := fun i => if i ≤ R then c1 i else c2 (i - R)
      have chS : ∀ i, i ≤ 2 * R → ch i ∈ S := by
        intro i hi
        by_cases hiR : i ≤ R
        · simp only [ch, hiR, if_true]; exact c1S i hiR
        · simp only [ch, hiR, if_false]; exact c2S _ (by omega)
      have chK : ∀ i, i < 2 * R → K (ch i) (ch (i + 1)) ≠ 0 := by
        intro i hi
        by_cases hiR : i < R
        · simp only [ch, show i ≤ R by omega, show i + 1 ≤ R by omega, if_true]; exact c1K i hiR
        · by_cases hiR' : i = R
          · subst hiR'
            simp only [ch, le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false,
              show i + 1 - i = 0 + 1 by omega]
            rw [c1R, ← c20]; exact c2K 0 (by omega)
          · simp only [ch, show ¬ i ≤ R by omega, show ¬ i + 1 ≤ R by omega, if_false,
              show i + 1 - R = (i - R) + 1 by omega]
            exact c2K _ (by omega)
      refine ⟨fun i => (ch i).1, ?_, ?_, ?_, ?_⟩
      · simp [ch, c10]
      · simp only [ch, show ¬ 2 * R ≤ R by omega, if_false, show 2 * R - R = R by omega, c2R]
      · intro i hi
        obtain ⟨hb, hf⟩ := mem_stateSet_pos (chS i hi)
        unfold boxD at hb
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        refine ⟨hb.1.1, ?_, hf.1⟩
        have := hb.1.2; nlinarith
      · intro i hi
        exact sharpKA_ne_zero_det hψ hD hY hN (chK i hi))
  have hcard : F.card = (F.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  rw [hcard]
  exact hT

lemma sharpApow_eq_matPow {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y M₁ M₂ g : ℕ} (m : ℕ) :
    sharpApow x N k lam η ψ A₀ h J D Y M₁ M₂ g m =
      matPow (stateSet x N k lam J D Y M₁ M₂ g) (sharpKA x N k lam η ψ A₀ h J D Y g) m := by
  rw [matPow_eq_natRec]; rfl

lemma sharpTR_eq_real {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) :
    sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂ =
      ((∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
        kappaJ x N k lam J * ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
          ‖∑ u' ∈ (stateSet x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v),
            matPow (stateSet x N k lam J D Y M₁ M₂ g) (sharpKA x N k lam η ψ A₀ h J D Y g) R w u'‖ ^ 2
        : ℝ) : ℂ) := by
  classical
  unfold sharpTR
  push_cast
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun v hv => ?_))
  congr 1
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := sharpKA x N k lam η ψ A₀ h J D Y g
  have hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u') :=
    fun u _ u' _ => sharpKA_herm hψ_even u u'
  have hP : S.filter (fun u => u.1 = v) ⊆ S := Finset.filter_subset _ _
  have hb := block_eq_normSq S K hK R _ hP
  push_cast at hb
  rw [← hb, stateSet_filter_pos v hv]
  have hinj : Set.InjOn (fun c : ℕ => (v, c))
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)) :=
    fun a _ b _ hab => (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [sharpApow_eq_matPow]

theorem sharpPairA_le (h51 : Lem51Stmt) (h52 : Lem52Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ}
    (f : (ℕ × ℕ) × ℕ → ℂ) (s : ℝ) (hκ : 0 ≤ kappaJ x N k lam J) (hs0 : 0 ≤ s)
    (hs : ∀ u, ‖f u‖ ≤ s) (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁)
    (hR : 1 ≤ R) (hN : N ≠ 0)
    (huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u) :
    ‖∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
        ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
          star (f u) * sharpKA x N k lam η ψ A₀ h J D Y g u u' * f u'‖ ≤
      (kappaJ x N k lam J * ∑ g ∈ Finset.range N.natAbs,
          ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * s ^ 2 *
          ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hψ_even : ∀ u, ψ (-u) = ψ u := hψ.2.2.2.1
  set κ := kappaJ x N k lam J
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθ
  set Kc : ℝ := 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let S := fun g => stateSet x N k lam J D Y M₁ M₂ g
  let K := fun g => sharpKA x N k lam η ψ A₀ h J D Y g
  let Ss := fun g => (S g).filter (fun u => f u ≠ 0)
  let n := fun g => ∑ u ∈ S g, ‖f u‖ ^ 2
  let T := fun g => ∑ u ∈ Ss g, ∑ w ∈ S g, ‖matPow (S g) (K g) R w u‖ ^ 2
  have hn0 : ∀ g, 0 ≤ n g := fun g => Finset.sum_nonneg (fun _ _ => by positivity)
  have hT0 : ∀ g, 0 ≤ T g := fun g => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity))
  have hfib : ∀ g, ‖∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ ≤
      n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ := by
    intro g
    have hherm : ∀ u ∈ S g, ∀ u' ∈ S g, K g u' u = star (K g u u') :=
      fun u _ u' _ => sharpKA_herm hψ_even u u'
    have hSS : Ss g ⊆ S g := Finset.filter_subset _ _
    have hinj : ∀ u ∈ Ss g, ∀ u' ∈ Ss g, u.1 = u'.1 → u = u' := by
      intro u hu u' hu' he
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    have hcnt := sharp_interaction_card_le (R := R) h51 hψ hD hY hM hR hN hherm (Ss g) hSS hinj
    let fg : (ℕ × ℕ) × ℕ → ℂ := fun u => if u ∈ Ss g then f u else 0
    have hf0 : ∀ u, u ∉ Ss g → fg u = 0 := fun u hu => by simp [fg, hu]
    have hfgs : ∀ u, ‖fg u‖ ≤ s := fun u => by
      by_cases hu : u ∈ Ss g
      · simp only [fg, hu, if_true]; exact hs u
      · simp only [fg, hu, if_false, norm_zero]; exact hs0
    have hfg : ∀ u ∈ S g, fg u = f u := by
      intro u hu
      by_cases hne : f u = 0
      · simp [fg, hne]
      · simp [fg, Ss, hu, hne]
    have key := lem52_finset h52 (S g) (K g) hherm R hR (Ss g) hSS fg hf0 s hs0 hfgs Kc hcnt
    have e1 : (∑ u ∈ S g, ∑ u' ∈ S g, star (fg u) * K g u u' * fg u') =
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u' :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => by
        rw [hfg u hu, hfg u' hu']))
    have e2 : (∑ u ∈ S g, ‖fg u‖ ^ 2) = n g :=
      Finset.sum_congr rfl (fun u hu => by rw [hfg u hu])
    rw [e1, e2] at key
    exact key
  have hTR : (∑ g ∈ Finset.range N.natAbs, κ * T g) ≤ ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂‖ := by
    rw [sharpTR_eq_real hψ_even, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    set Q := fun v => ∑ w ∈ S g, ‖∑ u' ∈ (S g).filter (fun u => u.1 = v),
      matPow (S g) (K g) R w u'‖ ^ 2
    have hQ0 : ∀ v, 0 ≤ Q v := fun v => Finset.sum_nonneg (fun _ _ => by positivity)
    have hsingle : ∀ u ∈ Ss g, (S g).filter (fun u' => u'.1 = u.1) = {u} := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      ext u'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact huniq g u hu'.1 hu'.2 u' h1 h2
      · rintro rfl; exact ⟨hu'.1, rfl⟩
    have hTQ : T g = ∑ v ∈ (Ss g).image Prod.fst, Q v := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [Q, hsingle u hu, Finset.sum_singleton]
      · intro u hu u' hu' he
        have hu1 := Finset.mem_filter.mp hu
        have hu2 := Finset.mem_filter.mp hu'
        exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    rw [hTQ]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have := mem_stateSet_pos (Finset.mem_filter.mp hu).1
      exact Finset.mem_filter.mpr this
    · intro v _ _; exact hQ0 v
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos one_pos; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hsplit : ∀ g, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) =
      (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ := by
    intro g
    rw [Real.mul_rpow hκ (hn0 g), show Kc * s ^ 2 * (κ * T g) = κ * (Kc * s ^ 2 * T g) by ring,
      Real.mul_rpow hκ (by have := hT0 g; positivity)]
    have : κ = κ ^ (1 - θ) * κ ^ θ := by
      rw [← Real.rpow_add' hκ (by linarith), sub_add_cancel, Real.rpow_one]
    calc κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ)
        = (κ ^ (1 - θ) * κ ^ θ) * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
          rw [← this]
      _ = _ := by ring
  calc ‖∑ g ∈ Finset.range N.natAbs, (κ : ℂ) *
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖
      ≤ ∑ g ∈ Finset.range N.natAbs, ‖(κ : ℂ) *
          ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range N.natAbs, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
        exact mul_le_mul_of_nonneg_left (hfib g) hκ
    _ = ∑ g ∈ Finset.range N.natAbs, (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ :=
        Finset.sum_congr rfl (fun g _ => hsplit g)
    _ ≤ (∑ g ∈ Finset.range N.natAbs, κ * n g) ^ (1 - θ) *
          (∑ g ∈ Finset.range N.natAbs, Kc * s ^ 2 * (κ * T g)) ^ θ := by
        rw [hθ]
        exact holder_sum_rpow _ _ _ (fun g _ => mul_nonneg hκ (hn0 g))
          (fun g _ => by have := hT0 g; positivity) hR
    _ ≤ (κ * ∑ g ∈ Finset.range N.natAbs, n g) ^ (1 - θ) *
          (Kc * s ^ 2 * ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ θ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          apply Real.rpow_nonneg; exact mul_nonneg hκ (Finset.sum_nonneg (fun g _ => hn0 g)))
        apply Real.rpow_le_rpow (by
          have : 0 ≤ ∑ g ∈ Finset.range N.natAbs, κ * T g :=
            Finset.sum_nonneg (fun g _ => mul_nonneg hκ (hT0 g))
          positivity) _ hθ0.le
        exact mul_le_mul_of_nonneg_left hTR (by positivity)

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp
