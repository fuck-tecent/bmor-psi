import Mathlib
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Defs
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Basic
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Minor.Defs
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.TypeII.SquarePerronX
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52

/-!
# Assembly of `Prop34XStmt` from the seven uniform-in-N minor-arc blocks

Combines `ExciseXStmt`, `Lem93AbsXStmt`, `SabsPrimXStmt`, `SDSumXStmt`,
`MinBadXStmt`, `MinTransferXStmt`, and `MinContrXStmt` together with
`KcShiftTII.C2.lem51` and `KcShiftTII.C2.lem52` to prove `Prop34XStmt`
uniformly for all `N != 0` with `|N| <= M₁ M₂ / 250`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148.Minor

open KcShift148 KcShift148.TypeII KcShiftTII KcShiftTII.C2Red KcThm26.MinRed
open Classical

/-! ## Basic properties of `stateSetX`, `KAX`, `TRX` -/

lemma mem_stateSetX_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} :
    u ∈ stateSetX x N k lam J D Y M₁ M₂ g ↔
      u.1 ∈ (boxD D Y M₁ M₂).filter (inFiber N g) ∧ u.2 ∈ u.1.1.divisors ∧
        u.2 ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) u.2 := by
  classical
  unfold stateSetX
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨hv, hc.1, hc.2⟩
  · rintro ⟨hv, hc1, hc2⟩; exact ⟨u.1, hv, u.2, ⟨hc1, hc2⟩, rfl⟩

lemma mem_stateSetX_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} (hu : u ∈ stateSetX x N k lam J D Y M₁ M₂ g) :
    u.1 ∈ boxD D Y M₁ M₂ ∧ inFiber N g u.1 :=
  Finset.mem_filter.mp (mem_stateSetX_iff.mp hu).1

lemma KAX_herm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ}
    {J D Y g : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    KAX x N k lam η ψ A₀ h J D Y g u' u = star (KAX x N k lam η ψ A₀ h J D Y g u u') := by
  classical
  unfold KAX KTX
  by_cases hg : goodStateX x N k lam D Y u.2 (rFib N g u.1) ∧
      goodStateX x N k lam D Y u'.2 (rFib N g u'.1)
  · have hg' : goodStateX x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodStateX x N k lam D Y u.2 (rFib N g u.1) := ⟨hg.2, hg.1⟩
    simp only [hg, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      simp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ AYX x N k lam Y ∧ u'.2 / d ∈ AYX x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := Int.neg_ediv_of_dvd hcond.2.2.2.2
      rw [hdiv_neg, Hmin_conj_symm hψ_even (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ AYX x N k lam Y ∧ u.2 / d ∈ AYX x N k lam Y ∧ D ≤ d ∧
          d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodStateX x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodStateX x N k lam D Y u.2 (rFib N g u.1)) := fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

lemma KAX_ne_zero_det {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hN : N ≠ 0)
    {u u' : (ℕ × ℕ) × ℕ} (hK : KAX x N k lam η ψ A₀ h J D Y g u u' ≠ 0) :
    |(u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)| < 10 * ((D * Y : ℕ) : ℤ) * |N| := by
  classical
  unfold KAX at hK
  split_ifs at hK with hg
  swap; · exact absurd rfl hK
  unfold KTX at hK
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

lemma interaction_card_leX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J D Y M₁ M₂ g R : ℕ} (hψ : IsCutoff ψ)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁) (hR : 1 ≤ R) (hN : N ≠ 0)
    (hherm : ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ∀ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
      KAX x N k lam η ψ A₀ h J D Y g u' u = star (KAX x N k lam η ψ A₀ h J D Y g u u'))
    (Sset : Finset ((ℕ × ℕ) × ℕ)) (hSS : Sset ⊆ stateSetX x N k lam J D Y M₁ M₂ g)
    (hinj : ∀ u ∈ Sset, ∀ u' ∈ Sset, u.1 = u'.1 → u = u') :
    ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        matPow (stateSetX x N k lam J D Y M₁ M₂ g) (KAX x N k lam η ψ A₀ h J D Y g) R w u ≠ 0 ∧
        matPow (stateSetX x N k lam J D Y M₁ M₂ g) (KAX x N k lam η ψ A₀ h J D Y g) R w u' ≠ 0)).card
        : ℝ) ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) := by
  classical
  intro u hu
  set S := stateSetX x N k lam J D Y M₁ M₂ g
  set K := KAX x N k lam η ψ A₀ h J D Y g
  set F := Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)
  have huS : u ∈ S := hSS hu
  have hpos_u := mem_stateSetX_pos huS
  have hT := chain_endpoints_card_le KcShiftTII.lem51 N hN g (D * Y) R (D * Y * M₁)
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
        obtain ⟨hb, hf⟩ := mem_stateSetX_pos (chS i hi)
        unfold boxD at hb
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        refine ⟨hb.1.1, ?_, hf.1⟩
        have := hb.1.2; nlinarith
      · intro i hi
        exact KAX_ne_zero_det hψ hD hY hN (chK i hi))
  have hcard : F.card = (F.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  rw [hcard]
  push_cast at hT ⊢
  exact hT

lemma stateSetX_filter_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    (v : ℕ × ℕ) (hv : v ∈ (boxD D Y M₁ M₂).filter (inFiber N g)) :
    (stateSetX x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v) =
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) c)).image
        (fun c => (v, c)) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, stateSetX, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v', hv', c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨v, Finset.mem_filter.mp hv, c, hc, rfl⟩, rfl⟩

lemma ApowX_eq_matPow {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y M₁ M₂ g : ℕ} (m : ℕ) :
    ApowX x N k lam η ψ A₀ h J D Y M₁ M₂ g m =
      matPow (stateSetX x N k lam J D Y M₁ M₂ g) (KAX x N k lam η ψ A₀ h J D Y g) m := by
  rw [matPow_eq_natRec]; rfl

lemma TRX_eq_real {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) :
    TRX x N k lam η ψ A₀ h J R D Y M₁ M₂ =
      ((∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
        kappaJX x N k lam J * ∑ w ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          ‖∑ u' ∈ (stateSetX x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v),
            matPow (stateSetX x N k lam J D Y M₁ M₂ g) (KAX x N k lam η ψ A₀ h J D Y g) R w u'‖ ^ 2
        : ℝ) : ℂ) := by
  classical
  unfold TRX
  push_cast
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun v hv => ?_))
  congr 1
  set S := stateSetX x N k lam J D Y M₁ M₂ g
  set K := KAX x N k lam η ψ A₀ h J D Y g
  have hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u') := fun u _ u' _ => KAX_herm hψ_even u u'
  have hP : S.filter (fun u => u.1 = v) ⊆ S := Finset.filter_subset _ _
  have hb := block_eq_normSq S K hK R _ hP
  push_cast at hb
  rw [← hb, stateSetX_filter_pos v hv]
  have hinj : Set.InjOn (fun c : ℕ => (v, c))
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) c)) :=
    fun a _ b _ hab => (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [ApowX_eq_matPow]

lemma pairAX_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ}
    (f : (ℕ × ℕ) × ℕ → ℂ) (s : ℝ) (hκ : 0 ≤ kappaJX x N k lam J) (hs0 : 0 ≤ s)
    (hs : ∀ u, ‖f u‖ ≤ s) (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁)
    (hR : 1 ≤ R) (hN : N ≠ 0)
    (huniq : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u) :
    ‖∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam J : ℂ) *
        ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          star (f u) * KAX x N k lam η ψ A₀ h J D Y g u u' * f u'‖ ≤
      (kappaJX x N k lam J * ∑ g ∈ Finset.range N.natAbs,
          ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * s ^ 2 *
          ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hψ_even : ∀ u, ψ (-u) = ψ u := hψ.2.2.2.1
  set κ := kappaJX x N k lam J
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθ
  set Kc : ℝ := 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let S := fun g => stateSetX x N k lam J D Y M₁ M₂ g
  let K := fun g => KAX x N k lam η ψ A₀ h J D Y g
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
      fun u _ u' _ => KAX_herm hψ_even u u'
    have hSS : Ss g ⊆ S g := Finset.filter_subset _ _
    have hinj : ∀ u ∈ Ss g, ∀ u' ∈ Ss g, u.1 = u'.1 → u = u' := by
      intro u hu u' hu' he
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    have hcnt := interaction_card_leX (R := R) hψ hD hY hM hR hN hherm (Ss g) hSS hinj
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
    have key := lem52_finset KcShiftTII.lem52 (S g) (K g) hherm R hR (Ss g) hSS fg hf0 s hs0
      hfgs Kc hcnt
    have e1 : (∑ u ∈ S g, ∑ u' ∈ S g, star (fg u) * K g u u' * fg u') =
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u' :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => by
        rw [hfg u hu, hfg u' hu']))
    have e2 : (∑ u ∈ S g, ‖fg u‖ ^ 2) = n g :=
      Finset.sum_congr rfl (fun u hu => by rw [hfg u hu])
    rw [e1, e2] at key
    exact key
  have hTR : (∑ g ∈ Finset.range N.natAbs, κ * T g) ≤ ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂‖ := by
    rw [TRX_eq_real hψ_even, Complex.norm_real, Real.norm_eq_abs]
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
      exact Finset.mem_filter.mpr (mem_stateSetX_pos (Finset.mem_filter.mp hu).1)
    · intro v _ _; exact hQ0 v
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos one_pos; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
  have hsplit : ∀ g, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) =
      (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ := by
    intro g
    rw [Real.mul_rpow hκ (hn0 g), show Kc * s ^ 2 * (κ * T g) = κ * (Kc * s ^ 2 * T g) by ring,
      Real.mul_rpow hκ (by have := hT0 g; positivity)]
    have : κ = κ ^ (1 - θ) * κ ^ θ := by
      rw [← Real.rpow_add' hκ (by linarith), sub_add_cancel, Real.rpow_one]
    calc κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ)
        = (κ ^ (1 - θ) * κ ^ θ) * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by rw [← this]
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
          (Kc * s ^ 2 * ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ θ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          apply Real.rpow_nonneg; exact mul_nonneg hκ (Finset.sum_nonneg (fun g _ => hn0 g)))
        apply Real.rpow_le_rpow (by
          have : 0 ≤ ∑ g ∈ Finset.range N.natAbs, κ * T g :=
            Finset.sum_nonneg (fun g _ => mul_nonneg hκ (hT0 g))
          positivity) _ hθ0.le
        exact mul_le_mul_of_nonneg_left hTR (by positivity)

lemma normSq_fDX_le {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ a b c₂ d₂ : ℕ}
    {α β : ℕ → ℂ} {A B : ℝ} (hN : N ≠ 0) (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B)
    (hcop : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, fD x ζ a b c₂ d₂ α β u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs) :
    (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        ‖fD x ζ a b c₂ d₂ α β u‖ ^ 2) ≤
      A ^ 2 * B ^ 2 *
        ((((Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card
          : ℕ) : ℝ) *
        ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) *
        ((CsetDX x N k lam J D Y M₁ b).card : ℝ) := by
  classical
  set f := fD x ζ a b c₂ d₂ α β
  set S := fun g => stateSetX x N k lam J D Y M₁ M₂ g
  set Im := (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
  set In := (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)
  set Cs := CsetDX x N k lam J D Y M₁ b
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hα 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hβ 0)
  set Act := (Finset.range N.natAbs).sigma (fun g => (S g).filter (fun u => f u ≠ 0))
  have hfval : ∀ u, f u ≠ 0 → (u.1.1 / u.2) ∈ Im ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ ∧
      f u = α (u.1.1 / u.2) * β u.1.2 := by
    intro u hu
    simp only [f, fD] at hu ⊢
    split_ifs at hu ⊢ with hc
    · exact ⟨hc.1, hc.2, rfl⟩
    · exact absurd rfl hu
  have hsum : (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ S g, ‖f u‖ ^ 2) =
      ∑ p ∈ Act, ‖f p.2‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]; ring
  have hle : ∀ p ∈ Act, ‖f p.2‖ ^ 2 ≤ A ^ 2 * B ^ 2 := by
    intro p hp
    have hp2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨_, _, he⟩ := hfval p.2 hp2
    rw [he, norm_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hβ _) 2) (by positivity) (by positivity)
  have hmap : ∀ p ∈ Act, (p.2.2, p.2.1.1 / p.2.2, p.2.1.2) ∈ Cs ×ˢ Im ×ˢ In := by
    intro p hp
    obtain ⟨hg, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hm, hn, he⟩ := hfval p.2 hne
    obtain ⟨hv, hdiv, hc8, hpc⟩ := mem_stateSetX_iff.mp huS
    have hbox := (Finset.mem_filter.mp hv).1
    unfold boxD at hbox
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
    have hcpos : 0 < p.2.2 := Nat.pos_of_mem_divisors hdiv
    have hdvd : p.2.2 ∣ p.2.1.1 := Nat.dvd_of_mem_divisors hdiv
    have hmb : p.2.1.1 / p.2.2 ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hm, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hc8⟩, hpc, ?_⟩
      calc D * Y * M₁ ≤ p.2.1.1 := hbox.1.1
        _ = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ p.2.2 * b := Nat.mul_le_mul_left _ hmb
    · refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      intro h0; apply hne; rw [he, h0, mul_zero]
  have hinj : Set.InjOn (fun p : (_ : ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.2, p.2.1.1 / p.2.2, p.2.1.2))
      (Act : Set ((_ : ℕ) × ((ℕ × ℕ) × ℕ))) := by
    intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hm, hn⟩ := hpq
    obtain ⟨hgp, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hgq, hq2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hqS, hqne⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hvp, hdp, _, _⟩ := mem_stateSetX_iff.mp hpS
    obtain ⟨hvq, hdq, _, _⟩ := mem_stateSetX_iff.mp hqS
    have hx : p.2.1.1 = q.2.1.1 := by
      calc p.2.1.1 = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdp)).symm
        _ = q.2.2 * (q.2.1.1 / q.2.2) := by rw [hm, hc]
        _ = q.2.1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdq)
    have hu : p.2 = q.2 := Prod.ext (Prod.ext hx hn) hc
    have hcp := hcop p.1 p.2 hpS hpne
    have hfp := (Finset.mem_filter.mp hvp).2.1
    have hfq := (Finset.mem_filter.mp hvq).2.1
    rw [hu] at hfp
    have hd : N ∣ ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
      have := dvd_sub hfp hfq
      have e : ((q.2.1.2 : ℤ) - (p.1 : ℤ) * (q.2.1.1 : ℤ)) -
          ((q.2.1.2 : ℤ) - (q.1 : ℤ) * (q.2.1.1 : ℤ)) = ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
        ring
      rwa [e] at this
    have hcop' : IsCoprime N (q.2.1.1 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      rw [hu] at hcp
      simpa [Int.gcd, Int.natAbs_natCast] using hcp
    have hd2 : N ∣ (q.1 : ℤ) - (p.1 : ℤ) := hcop'.dvd_of_dvd_mul_right hd
    have hlp := Finset.mem_range.mp hgp
    have hlq := Finset.mem_range.mp hgq
    have hg : p.1 = q.1 := by
      obtain ⟨t, ht⟩ := hd2
      have hNa : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      have hlt : |(q.1 : ℤ) - (p.1 : ℤ)| < |N| := by
        rw [← hNa, abs_lt]; constructor <;> omega
      rw [ht, abs_mul] at hlt
      have ht0 : t = 0 := by
        by_contra h0
        have : 1 ≤ |t| := Int.one_le_abs h0
        have hN0 : 0 < |N| := abs_pos.mpr hN
        nlinarith
      rw [ht0, mul_zero, sub_eq_zero] at ht
      exact_mod_cast ht.symm
    exact Sigma.ext hg (heq_of_eq hu)
  rw [hsum]
  calc ∑ p ∈ Act, ‖f p.2‖ ^ 2 ≤ ∑ _p ∈ Act, A ^ 2 * B ^ 2 := Finset.sum_le_sum hle
    _ = (Act.card : ℝ) * (A ^ 2 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Cs ×ˢ Im ×ˢ In).card : ℝ) * (A ^ 2 * B ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Finset.card_le_card_of_injOn _ hmap hinj
        exact_mod_cast this
    _ = _ := by
        rw [Finset.card_product, Finset.card_product]; push_cast; ring

/-! ## `isProdCardX` properties and coprimality without N-size restrictions -/

lemma isProdCardX_facts {x : ℝ} {N : ℤ} {k m c : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hc : isProdCardX x N k lam m c) :
    Squarefree c ∧ c.primeFactors.card = k * m ∧ Nat.Coprime c N.natAbs ∧
      ∀ p ∈ c.primeFactors,
        Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hc
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB0 hL1 hij
  have hSdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono (Finset.mem_powersetCard.mp (hS i)).1
      (Finset.mem_powersetCard.mp (hS j)).1
  set U : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion S with hUdef
  have hprod : ∏ i : Fin k, ∏ p ∈ S i, p = ∏ p ∈ U, p := by
    rw [hUdef, Finset.prod_biUnion hSdisj]
  have hprime : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact (mem_markSetX.mp ((Finset.mem_powersetCard.mp (hS i)).1 hpi)).2.1
  have hsq := KcThm26.MinRed.squarefree_prod_distinct_primes U id hprime (Set.injOn_id _)
  rw [hprod]
  refine ⟨by simpa using hsq.1, ?_, ?_, ?_⟩
  · have hpf : (∏ p ∈ U, p).primeFactors = U := by simpa using hsq.2
    rw [hpf, hUdef, Finset.card_biUnion hSdisj]
    have hcard : ∀ i : Fin k, (S i).card = m := fun i => (Finset.mem_powersetCard.mp (hS i)).2
    simp [hcard]
  · refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hmi := mem_markSetX.mp ((Finset.mem_powersetCard.mp (hS i)).1 hpi)
    exact hmi.2.1.coprime_iff_not_dvd.mpr hmi.2.2.2.2
  · intro p hp
    have hpf : (∏ p ∈ U, p).primeFactors = U := by simpa using hsq.2
    rw [hpf] at hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hmi := mem_markSetX.mp ((Finset.mem_powersetCard.mp (hS i)).1 hpi)
    have h1 := KcShiftTII.HA.lam_one_le hF hB0 hL1 ((i : ℕ) + 1) (by omega) (by omega)
    have hlk := KcShiftTII.HA.lam_mono hF hB0 hL1 ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
    exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr h1) hmi.2.2.1,
      hmi.2.2.2.1.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1]))⟩

lemma stateX_unique_of_fD_ne_zero {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    {u u' : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSetX x N k lam J D Y M₁ M₂ g)
    (hf : fD x ζ a b c₂ d₂ α β u ≠ 0)
    (hu' : u' ∈ stateSetX x N k lam J D Y M₁ M₂ g)
    (hpos : u'.1 = u.1) : u' = u := by
  classical
  obtain ⟨_, hdu, _, hpcu⟩ := mem_stateSetX_iff.mp hu
  obtain ⟨_, hdu', _, hpcu'⟩ := mem_stateSetX_iff.mp hu'
  obtain ⟨hsqu, hcardu, _, _⟩ := isProdCardX_facts hF hB0 hL1 hpcu
  obtain ⟨hsqu', hcardu', _, hbu'⟩ := isProdCardX_facts hF hB0 hL1 hpcu'
  have hm_rough : u.1.1 / u.2 = 1 ∨ Real.exp (Real.log x ^ ζ) < ((u.1.1 / u.2).minFac : ℝ) := by
    unfold fD at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2
    · exact absurd rfl hf
  have hdiv_eq : u.1.1 = u.2 * (u.1.1 / u.2) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)).symm
  have hsub : u'.2.primeFactors ⊆ u.2.primeFactors := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu' : p ∣ u'.2 := Nat.dvd_of_mem_primeFactors hp
    have hpx : p ∣ u.2 * (u.1.1 / u.2) := by
      rw [← hdiv_eq, ← hpos]
      exact hpu'.trans (Nat.dvd_of_mem_divisors hdu')
    have hp_lt : (p : ℝ) < Real.exp (Real.log x ^ ζ) :=
      (hbu' p hp).2.trans_lt (Real.exp_lt_exp.mpr hθζ)
    have hnotm : ¬ p ∣ (u.1.1 / u.2) := by
      intro hpm
      rcases hm_rough with hm1 | hmz
      · rw [hm1] at hpm; exact hpr.one_lt.ne' (Nat.dvd_one.mp hpm)
      · have hmf : (u.1.1 / u.2).minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le hpm
        have hmfr : ((u.1.1 / u.2).minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
        linarith
    have hpu : p ∣ u.2 := (hpr.dvd_mul.mp hpx).resolve_right hnotm
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpu, hsqu.ne_zero⟩
  have hpf_eq : u'.2.primeFactors = u.2.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardu, hcardu'])
  have hc_eq : u'.2 = u.2 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqu', hpf_eq,
      Nat.prod_primeFactors_of_squarefree hsqu]
  exact Prod.ext hpos hc_eq

/-- Uniform coprimality of `u.1.1` to `|N|` using `markSetX` and `CoeffsX` (no bound on `|N|`). -/
lemma coprime_first_of_fDX_ne_zero {x C ζ ζβ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hCo : CoeffsX x N C ζ ζβ a b c₂ d₂ α β)
    {u : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSetX x N k lam J D Y M₁ M₂ g)
    (hf : fD x ζ a b c₂ d₂ (fun m => star (α m)) β u ≠ 0) :
    Nat.Coprime u.1.1 N.natAbs := by
  obtain ⟨_, hdu, _, hpcu⟩ := mem_stateSetX_iff.mp hu
  obtain ⟨_, _, hcop_c, _⟩ := isProdCardX_facts hF hB0 hL1 hpcu
  have hα_ne : α (u.1.1 / u.2) ≠ 0 := by
    intro h0
    apply hf
    unfold fD
    split_ifs <;> simp [h0]
  have hcop_m : Nat.Coprime (u.1.1 / u.2) N.natAbs := by
    by_contra hnc
    exact hα_ne (hCo.2.2.1 (u.1.1 / u.2) (fun h => hnc h.2.2.2))
  have heq : u.1.1 = u.2 * (u.1.1 / u.2) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)).symm
  rw [heq]
  exact hcop_c.mul_left hcop_m

lemma dyadic_log_boundsX {x θ₂ ι ϱ B₀ : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθ0 : 0 < θ₂) (hι : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hk : 1 ≤ k)
    (hY1 : 1 ≤ Y) (hAY : (AYX x N k lam Y).Nonempty)
    (hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂)
    (hDy_le_L : 13 * (k : ℝ) * Real.log x ^ (θ₂ + ι) ≤ Real.log x) :
    Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂ ∧
    ((DyadicR x ι lam Y).card : ℝ) ≤ Real.log x ∧
    Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  obtain ⟨a₀, ha₀⟩ := hAY
  have hY_hi : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    have h1 := AYX_le_exp hF hB0 hL1 ha₀
    have h2 : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1).1
    linarith
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂ := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h4Y : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      push_cast
      calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul he2 hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
    have hlg := (Real.log_le_log (by positivity) h4Y).trans_eq (Real.log_exp _)
    linarith
  have hJle : (Jpar x ι : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hcard : ((DyadicR x ι lam Y).card : ℝ) ≤ L := by
    set J := Jpar x ι
    have hcard1 : (DyadicR x ι lam Y).card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
    have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
        (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul (by linarith) hlog4Y
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h2 : (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have := mul_le_mul_of_nonneg_left hlog2.le
        (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
      linarith
    have hcard_r : ((DyadicR x ι lam Y).card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by
      exact_mod_cast hcard1
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL1.le (by linarith)
    have h1le : (1 : ℝ) ≤ (k : ℝ) * L ^ (θ₂ + ι) := by nlinarith
    linarith
  have h2R : L ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1.le hθιϱ.le).trans
      (two_Rpar_ge x ϱ (by linarith) hL1.le)
  exact ⟨hlog4Y, hcard, h2R⟩

/-- `pairADX` at scale `D`, matching `pairTDX` with `KAX` in place of `KTX`. -/
def pairADX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KAX x N k lam η ψ A₀ h (Jpar x ι) D Y g u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

/-! ## Main assembly: `Prop34XStmt` from the seven uniform blocks -/

set_option maxHeartbeats 2500000 in
theorem prop34X_of_blocks
    (hexc : ExciseXStmt)
    (h93 : Lem93AbsXStmt)
    (hsabs : SabsPrimXStmt)
    (hsd : SDSumXStmt)
    (hbad : MinBadXStmt)
    (htr : MinTransferXStmt)
    (hctr : MinContrXStmt) :
    Prop34XStmt := by
  intro θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hζ56, hι, hθιϱ, hϱ1, hC, hE, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨_, hFt, hA0_gt1, _, _, ⟨h2t, htϱ⟩, hB1, hB2, _, hB1000⟩ := paramHypX_facts hP
  have hMP : MinorParamHyp θ₂ ζ ι ϱ := ⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩
  set A₀ := A0parX C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tparX C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hA0_pos : 0 < A₀ := by linarith
  have hA0_le : t + 1 ≤ A₀ := by rw [hA0def, htdef]; unfold A0parX; exact le_rfl
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB2ge : 2 ≤ B₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  -- Obtain uniform-in-N constants and thresholds from all 7 blocks
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ := hexc θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  obtain ⟨x_93, hx_933, h93_app⟩ := h93 θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  obtain ⟨Cs, hCs, x_sabs, hx_sabs3, hsabs_app⟩ := hsabs θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2ge hk
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ := hbad θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ B₀ F k hMP hB2ge hk hF0 η ψ hη hψ
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ t E₀ A₀ k hMP hE0_pos hE0_lt hA0_le hk h2t htϱ η ψ hη hψ
  -- Auxiliary uniform-in-N large-L threshold
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (520 : ℝ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) := by
    refine ((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (ev_rpow' 3 θ₂ ζ hθζ)).and
      (ev_rpow' 520 ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)
      |>.mono fun L h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set C93 : ℝ := 450 * (k : ℝ) * Cs with hC93def
  set Mtr : ℝ := 15 * Cctr + Ctr with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC93_pos : 0 < C93 := by positivity
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc (max x_93 x_sabs)) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
      (le_max_left _ _)) hx
  have hxx_sabs : x_sabs ≤ x :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, h3θζ, h520, h2θ, h13k⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith only [hL2]
  have hLpos : 0 < L := by linarith only [hL2]
  rw [Real.rpow_one] at h520 h13k
  have h26 : 26 * L ^ ζ ≤ (1 / 20 : ℝ) * L := by linarith only [h520]
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have h0 : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith only [h3θζ, h0]
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by nlinarith only [hk1r, h2θ]
  intro N hN lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAY
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hNX, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hx120 : 1 ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hx39 : 1 ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM₂lo20 : x ^ (1 / 20 : ℝ) ≤ (M₂ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hM₂lo
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hx120.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hx39.trans hM₂lo)
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  set V := VmassX x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJX x N k lam J := by
    unfold kappaJX; exact div_nonneg (by positivity) (pow_nonneg (VmassX_nonneg x N k lam) _)
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_boundsX hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRangesX x N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hNX, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 1: Excision
  have hP1 : ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  -- Piece 2: Lemma 9.3 + SabsPrimX
  have hP2 : ‖SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have h1 := h93_app x hxx_93 N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
    have h2 := hsabs_app x hxx_sabs N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
    have hι1 : ι < 1 := by linarith
    have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
      have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
        calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
          _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
          _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
      have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
        mul_le_mul hJle (by linarith) (by positivity) (by positivity)
      have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]; ring
      linarith
    have hexp : Real.exp (-(lam 1)) ≤ L ^ (-B₀) := exp_neg_le_rpow_shift hLpos hFam.1
    have hB_exp : ι + 1 + (4 * C + 3 * A₀ + 8) + E ≤ B₀ := by nlinarith
    have hLpow : L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 8) ≤ L ^ (-E) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    have hSabs0 : 0 ≤ SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β := by
      unfold SabsPrimX
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
        450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀)) := by
      have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
        hexp (Real.exp_pos _).le (by positivity)
      linarith
    calc ‖SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
            ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
            SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β := h1
      _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀))) *
            (Cs * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 * A₀ + 8)) :=
          mul_le_mul hpref h2 hSabs0 (by positivity)
      _ = C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            (L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 8)) := by rw [hC93def]; ring
      _ ≤ C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLpow (by positivity)
  -- Piece 3: Bad-state removal
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad N hN lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
        hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
                pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]; congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  -- Piece 4: Spectral reduction + Transfer + Contraction + SDSum
  have hB_ctr : 200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20) ≤ B₀ :=
    (paramHypX_sharp_B0 hP).2
  have hFam_ctr : Family x k lam
      (200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo20 hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMR := hDy_MR r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMR.2.2.2.2.2.2.2.2.2
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          stateX_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := pairAX_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      have hcop : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fDX_ne_zero hFam hB0_pos hL1 hCo hu hf
      have hnf := normSq_fDX_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJX x N k lam J * ((CsetDX x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJX x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetDX x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJX x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJX x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetDX x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]; field_simp [hDYpos.ne']; ring
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      have hMsup_bd : ∀ s t₀ rv : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ rv → rv < 1 →
          ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ (KcShiftTII.Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1
        have hc := hctr_app x hxx_ctr N hN lam hFam_ctr M₁ M₂ Y D hMR h hh
          s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr N hN A₀ lam hA0_pos hFam M₁ M₂ Y D hMR h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJX x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd N hN hNx lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  -- Final 4-way triangle inequality
  have hdecomp :
      ((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
        (((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
        (SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have htri2 := norm_add_le
    ((((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
  have htri3 := norm_add_le
    ((((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith only [htri1, htri2, htri3, hP1, hP2, hP3, hP4, hsum_eq]

end KcShift148.Minor
